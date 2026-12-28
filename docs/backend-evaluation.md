# ネイティブ LLVM バックエンドの最終評価

対応 Issue: https://github.com/isoshigi/emela/issues/4  
作業ブランチ: `pre-impl/project-binary-native`（段階的再設計: `pre-impl/project-binary-native-step1` / `-step2` / `-step3`）

本稿は [`docs/native-llvm-redesign.md`](native-llvm-redesign.md) の Step 1〜3、[`docs/native-llvm-review.md`](native-llvm-review.md) と [`docs/native-llvm-review-2.md`](native-llvm-review-2.md) の指摘修正、および直接 LIR → LLVM IR バックエンドの完了時点のアーキテクチャと評価を記録する。旧 NIR / Cranelift 構成の途中評価は git 履歴に残し、ここでは直接 LIR → LLVM IR 構成のみを扱う。§3 は直接 lowering・メタデータ・アロケータガード修正・`body_array` 追加後の最終計測結果である。仕様・最適化の枠組みは [`docs/optimization.md`](optimization.md) を参照。

## 1. 最終アーキテクチャ

```text
Core IR
  ↓ モノモルフ化・LIR パス群（emela-core / emela-lir）
emela-lir (Stage::Flow → Stage::RefCounted)
  ├─ 共通準備パイプライン `prepare::prepare_with_check`
  ├─ 共有解析 `analysis::values`（Layer 6 by-value 表現選択。Options::{c, wasm, llvm}）
  ├─ 共有配列表現 `ArrayElementForm` / `ArrayElementLayout`（word / inline all-scalar）
  ├─ 共有解析 `analysis::reach`（到達性・host import）
  ├─ 共有解析 `analysis::owned_append`（String.append + Drop の追記）
  ├─ 共有プロファイルシンボル `symbols::{Symbol, Symbols}`
  │
  ├──→ emela-codegen-wasm （LIR → WASM。HTTP service 用のルート選択のみ別準備）
  ├──→ emela-codegen-c    （LIR → C11。共有解析・`emela-runtime-c` を利用。C 回帰テスト用）
  └──→ emela-codegen-llvm （LIR → 薄い inkwell ビルダー → LLVM IR → ELF オブジェクト / ThinLTO bitcode）
         ・LIR ローカルは entry block の alloca、mem2reg/SROA で SSA を回復
         ・任意リーフ数の by-value 集約、構造化制御フローの直接展開
         ・ランタイムホットパスの LLVM IR 直接出力（rt_shims.ll）
         ・型付きメタデータ（!prof / 粗い TBAA / !invariant.load）
         ・`OptLevel::{None, Less, Default, Aggressive}`
                                   ↓ 選択した C コンパイラで固定 C ランタイムとリンク
                                  （Clang 互換: main.bc + C を -flto=thin、非 Clang / 失敗時: main.o + C）
                                実行ファイル
```

- **`emela-runtime-c`**: `emela_runtime.c` / `emela_unicode*.c` / `emela_runtime.h` / `emela.h`、ネイティブ境界チェック、ABI 定数 (`abi`) を独立クレートに集約。`emela-codegen-c` / `emela-codegen-llvm` / `emela-driver` が対等に依存する。`Agg -> Any` の view 用 `em_box_view` / `em_views_release` と所有 `Any` ボックス用 `em_desc_box_ref` もここで共有する。
- **`emela-lir`**: Core → `RefCounted` LIR の共通準備、Layer 6 `Values` 解析、到達性解析、`OwnedAppends` 解析、配列要素表現 `ArrayElementForm`、プロファイルシンボル `symbols` を共有する。`ArrayElementForm` は全スカラの record / tuple（ネストは平坦化）を 8 バイト slot 列の `Inline(ArrayElementLayout)` とし、`emela-runtime-c::abi` の配列 descriptor 契約（`EM_KIND_ARRAY`、`refs[0] = false`、`value_size = 8 * slots`）と要素 box descriptor 契約（`EM_KIND_FIELDS`、`refs` 全 false）を C / WASM / LLVM で共有する。`Values` の LLVM 用境界条件（scheduler・roots・suspends 結果・`can_produce_agg`・呼び出し引数伝播）も `Options::llvm(roots, scheduler)` に統合し、`emela-codegen-llvm/src/values.rs` は共有 `Layout` を専用 `Agg` 表へ変換する薄いアダプタのみとした。`emela_lir::symbols::{Symbol, Symbols}` は C / LLVM 共通のパス名・ロール・wrapper フラグ付きシンボルを作り、driver の `symbols.tsv` とプロファイラもこれを使う。
- **`emela-codegen-llvm`**: 旧 `emela-nir` / `emela-codegen-cranelift` / `emela-codegen-native` を撤去し、旧 `src/nir/` と `src/lower.rs` も削除した。`src/emit/` の薄い `inkwell` ビルダーラッパーが LIR を直接 LLVM IR に lower する。LIR ローカルは専用 entry block の `alloca` になり、LLVM の `mem2reg`/SROA が最適化時に SSA を回復する。`OptLevel::None` でも検証済みのスタック常駐 IR を出力し、private な SSA/CFG 中間表現や SSA 構築パスを持たない。ランタイム ABI カタログは `src/abi.rs` にあり、descriptor・layout・静的オブジェクト・entry・export・ステートマシンは `src/emit/` と `src/layout.rs` が LLVM モジュールへ直接出力する。ホットパス（RC・alloc・配列・tag・unique・cons・bytes・const・符号付き除算/剰余・符号拡張・浮動小数点 floor 等）は `src/rt_shims.ll` の LLVM IR として出力し、低速パスのみ `emela_runtime.c` の外部関数を呼ぶ。未使用シムは出力せず、`OptLevel::None` では `globaldce` のみ通して未参照の private シム・内部関数を落とす。
- **直接 lowering と型付き API**: ビルダーは `LocalId` / `BlockId` / `Value` の型付きハンドルだけを保ち、命令はその場で LLVM IR へ発行する。ランタイム呼び出しは `src/abi.rs` の `RuntimeFn` / `RuntimeGlobal` 型付き enum カタログで宣言し、`em_nrt_*` → `emela_rt_*` のシム解決は `RuntimeFn::shim` を使う。ABI オフセット・`EM_KIND_*`・`EM_HOST_*`・`EM_REPR_*` は `emela_runtime_c::abi` を参照する。
- **文字列補間と計測ビルド**: `RuntimeOp::Concat` の一時配列は LLVM entry block の `alloca` になり、ヒープ確保・解放しない。アロケータとセル解放シムのガードは `EmitOptions::alloc_guard` のビルドモードで切り替える。`AllocGuard::Normal` はシム読込前にガードロードと分岐を除き、通常ビルドでは全最適化レベルでガードの分岐を持たない。`AllocGuard::Runtime` は C ランタイムが公開する `emela_rt_alloc_guarded` / `emela_rt_cell_guarded` 定数を読み、`-DEMELA_ALLOC_STATS` / ASan ビルドで `emela_runtime.h` と同じ計測・低速経路を取る。`CoreNative` は C コンパイラのフラグからモードを選び、`emela compiler emit` は常に Normal を使う。
- **IR 生成規律とメタデータ**: `em_desc` / 文字列リテラル / 静的オブジェクトは `constant`、ヒープヘッダ・8 バイトスロット・配列要素は `align 8`、GEP は `inbounds`、アロケータ戻り値に `noalias` / `nonnull`、低速・異常経路に `cold` / `noreturn`、`nounwind` を付与する。FMA 融合は仕様のビット一致を保つ設定を維持する。ビルダーの型付きメタデータ API により、`!prof` の分岐重みは構造的に低温な経路（defect / failure / bounds / null / 割り当て・copy-on-write の slow path）だけに付き、ループや一般分岐には付かない。TBAA は `Static` / `HeapHeader` / `HeapSlot` / `Stack` / `MutableGlobal` の粗い 5 種で、`em_word` の union・type-punned・runtime view を危険に分割せず、closure / string / bytes のデータには付けない。`!invariant.load` は `rt_shims.ll` の不変 descriptor フィールドロードだけに付き、ヒープヘッダ・スロット・`em_const`・可変グローバル・スケジューラ・bin には付けない。
- **公開 API とネイティブ配線**: `emit` / `emit_bitcode` / `emit_output` を公開し、`EmitOptions` は `opt` / `alloc_guard` / `profiling` を持つ。`LlvmOutput` は `object` / `bitcode` / `symbols` / `bundled` / `host_files` を返し、`compile*` も `EmitOptions` を受け取る。ベンチは `emit_output` を 1 回だけ呼ぶ。`emit_bitcode` は inkwell 経由で LLVM パス `assign-guid,embed-bitcode<thinlto;emit-summary>` を実行し、外部 LLVM CLI なしで ThinLTO モジュールサマリ付き bitcode を作る。`CoreNative` は `Backend` / `TestBackend` を実装して `Target::Native` と CLI に配線し、`CoreC` は C 回帰テスト用に残す。`CoreNative` は `main.o` と `main.bc` を出力し、選択した `EMELA_CC` / `cc` が Clang 互換なら `main.bc` + runtime/bundled/host C を固定フラグと `-flto=thin` でリンクし、非 Clang または ThinLTO リンク失敗時は同じコンパイラで `main.o` + C のリンクへフォールバックする。PATH の `clang` で代替しない。E9101 / E9103 は両経路で維持する。`emela compiler` の JSON には `"llvm": {object, bitcode}` が入り、`files` に `main.bc`、`cc.sources` の先頭は `main.o` になる。`emela doctor` は必須の C コンパイラに加えて任意の `thin_lto` 可用性をテキストと JSON の `optional.thin_lto` に出すが、失敗させない。
- **プロファイリング**: `emela_lir::symbols` のシンボルを使い、LLVM プロファイリングビルドは C と同じシンボル・順序・ロール・wrapper フラグを出力する。ELF 関数名は Emela のパスシンボルにし、プロファイリングビルドでは `noinline` を付け、モジュールの全定義関数に `frame-pointer="all"` を付ける。driver は `symbols.tsv` を書き、プロファイラも共有シンボルを使う。LLVM のテスト main は C と揃えてプロファイリングビルドだけ `em_test_start` を出力する。
- **`emela-backend-bench`**: C (`cc -O2`) vs LLVM (`O0`/`O1`/`O2`/`O3`) を実パイプラインで比較する。E2 の `Array[Body]` 更新と fold を行う `body_array` を計算集約ワークロードに追加し、C のフラグに `-ffp-contract=off` を含めた。C の生成時間は `emela-codegen-c` の公開 API が Core IR しか受け取らないため Core → LIR 準備を含み、LLVM は準備済み LIR からの `emit_output` を測る。

## 2. レビュー指摘への対応

### 2.1 不具合修正（P0 / P1）

- **`Builtin::ArraySet` の高速経路がデッドコードだった問題**: 要素型が参照かどうかを `LocalId` の `0` 比較ではなく型から判定する `elem_is_ref` に分離した。スカラ配列の `Array.set` は `emela_rt_array_owned_at` の高速分岐を通るようになり、最適化前 IR に `call i32 @emela_rt_array_owned_at` が現れることを `array_set_uses_the_owned_fast_path` で検証する。
- **`ArraySet` / `ArrayStoreUnchecked` / `ArrayFill` の境界**: `ArraySet` で宛先が `None` のときは返却配列を drop するようにした。`emela-lir::analysis::values` の LLVM 除外リストに `ArrayStoreUnchecked` を追加し、`ArrayFill` の boxed フォールバックはポインタ型の null を渡すよう修正した。
- **`@export(c, ...)` の lowering**:
  - 引数スロットを型に応じてロードするよう修正した（String/Bytes/Bool/Handle/Direct すべて。Bytes は `data` と `len` の 2 スロット、Unit は `t.params.first()` で安全に処理）。
  - `em_from_export_bytes(const uint8_t *data, size_t len, const char *function)` の宣言を修正し、`em_bytes_len` の戻り値を `I64` に修正した。
  - 文字列・バイト列変換失敗時の先行引数の drop を正常経路から異常終了ブロック (`fail_b`) へ移し、Use-After-Free を解消した。`Handle` 引数から作る host box も解放対象に含め、後続の String/Bytes が NULL のときリークしないようにした。
  - `em_to_export_bytes` を `em_bytes` 戻り値 (`Pair`) として宣言し、2 個の `I64` ローカルで受ける `ret_locals` ヘルパで処理した。
  - Bool 戻り値の比較型を `I32` に揃えた。`em_run` には thunk が値を返さないことに合わせて `EM_REPR_VOID` と `suspends = 0`（`false`）を渡す（C export は E5202 により常に非 suspend）。
  - String/Bytes/Bool/Float/UInt/UInt8/UInt64/Handle/Unit 戻り値と複数 String 引数（NULL 異常系を含む）を `exported_functions_across_the_c_boundary`、`Handle` 引数と NULL String の解放を `export_handle_argument_is_released_when_a_later_string_is_null`、`em_run` の引数を `export_run_uses_void_repr_and_never_suspends` で検証した。
- **`@external(c, ...)` の NUL バイト異常経路**: `em_cstr` が NULL を返す異常終了ブロック (`err_b`) を正常な戻り値変換ブロックから分離し、未初期化結果への変換（`em_from_host_string` / `em_from_host_bytes` / `em_host_box`）が走らないようにした。String/NUL 引数で戻り値が String/Bytes/Handle の 3 ケースを `external_string_with_nul_defects_without_converting_a_result` で検証した。
- **`LirValue::Coerce` の `Agg` / `Any` / スカラ変換**:
  - スカラ間は `self.load`（整数をポインタとしてロード）を `entry::word_to_repr` に置き換えた。
  - `Agg -> Any` は値を box したうえで slot 0 を所有する `Any` ボックス（descriptor の `refs = {true}`）で包み、変換サイトごとの view slot に作成参照を記録して、return 時と後続反復での上書き時に解放する。`Any -> Agg` は slot 0 を unbox し、`Any -> Void` は値の作業をせず RC に解放を任せる。往復とリークを `aggregate_any_round_trip_does_not_leak` で検証した。
  - C バックエンドの `Agg -> Any` も、by-value の変換元変数ごとにランタイムの `em_views` を持ち、`em_box_view` で所有 `Any` ボックス（通常の参照カウントを持つ `em_desc_box_ref`）の作成参照を記録し、変換元の drop・上書き・return で `em_views_release` するよう修正した。`emela-runtime-c` の ABI テスト `the_any_box_descriptor_contract_matches_the_runtime` と C 側の `values` / `alloc` テストで往復・ループ・suspend・fail 時の解放を検証する。
- **その他の境界型**: `external_host_boundary_types_round_trip` で Bool/Bytes/Handle の外部関数往復とリークチェックを追加した。

### 2.2 `rt_shims.ll` と公開 API

- `emela_rt_const_enter_pair` の `alloca` を `slow:` から `entry:` 先頭へ移動した。
- 未使用シム 12 件（`const_enter`, `iadd/isub/imul/ineg`, `ladd/lsub/lmul/lneg`, `float_ceil/round/truncate`）と対応する宣言を削除し、`OptLevel::None` で `globaldce` を実行するようにした。
- `emela_rt_bytes_get_or` に `readonly willreturn` を付与し、`emela_rt_alloc_in` の fresh 経路を `emela_rt_alloc` 呼び出しへ簡素化した。
- `const_wrapper` は `em_const_enter_pair` の返却値 `entered[0]` を使い、`end_b` での `cell_p + 8` 再ロードを廃止した。
- テストコードの `DUMP_IR` デバッグ残骸と旧 NIR / Cranelift コメントを削除・更新した。`emela-codegen-wasm` の独自準備パイプラインは HTTP service ルートと `WasmOptions` の都合で意図的に別管理である旨をコメントし、`inline_functions` は C 固有ヒントとして `docs/optimization.md` に記載した。
- テストを追加した: `@export(c, ...)` 全境界型・複数 String の NULL 異常系、`Entry::Tests`（テストランナープロトコル）、`@external(c, ...)` の NUL バイト異常系、`ArraySet` 高速経路の IR 検証、`rt_shims.ll` と `abi` 定数の一致検証。

### 2.3 直接 lowering への整理と計測

- **private IR の撤去**: `src/nir/` と `src/lower.rs` を削除し、`src/emit/` の薄い `inkwell` ビルダー (`FnBuilder`) が LIR を直接 LLVM IR に lower する。LIR ローカルは専用 entry block の `alloca` になり、`mem2reg` / SROA が最適化時に SSA を回復する。`OptLevel::None` でも有効なスタック常駐 IR を出力し、private SSA/CFG 中間表現や SSA 構築パスを持たない。ビルダーが保つのは `LocalId` / `BlockId` / `Value` の Rust 側ハンドルだけである。
- **型付き ABI カタログ**: `src/abi.rs` に `RuntimeFn` / `RuntimeGlobal` と C ABI シグネチャ・シム名の対応を置き、`em_nrt_*` 文字列 prefix マッチを廃止した。descriptor・layout・静的オブジェクト・entry / export / ステートマシンは `src/emit/` と `src/layout.rs` が LLVM モジュールへ直接出力する。オフセット・`EM_KIND_*`・`EM_HOST_*`・`EM_REPR_*` は `emela_runtime_c::abi` を参照し、`rt_shims.ll` のレイアウト定数とガード定数は `shims_ir_matches_the_runtime_abi` で照合する。
- **`RuntimeOp::Concat` のスタック化**: 文字列補間の parts 配列を LLVM entry block の `alloca` として確保し、`concatenation_uses_a_stack_slot` で IR 上の `alloca`、`em_string_concat` 呼び出し、`emela_rt_alloc` / `emela_rt_drop_block` が無いことを検証する。
- **計測ガードのビルドモード**: `emela_runtime.h` は `EM_ASAN` / `EMELA_ALLOC_STATS` に応じた定数を公開し、`emela_runtime.c` がその値を定義する。LLVM は `EmitOptions::alloc_guard` で `AllocGuard::Normal` と `AllocGuard::Runtime` を切り替える。Normal はシム読込前にガードロードと分岐を除き、通常ビルドでは全最適化レベルでゼロオーバーヘッドにする。Runtime は定数を読み、計測・ASan ビルドで fast path の割り当て（cons 等）も数え、ASan ビルドではセルを bin に入れない。`CoreNative` は C コンパイラの `-DEMELA_ALLOC_STATS` / `-fsanitize=address` フラグからモードを選び、`emela compiler emit` は常に Normal を使う。`alloc_guard_modes_fold_or_read_runtime_guards` が両モードの IR を、`measurement_build_reports_fast_path_and_concat_allocations` が fast path の `cons` 集計、`concat` 一時オブジェクトが存在しないこと、String 割り当て数を検証する。
- **テストハーネスのパイプ読み取り**: `emela-codegen-llvm` と `emela-codegen-c` のテストは子プロセスの stdout/stderr を待機中に並行して読み取り、パイプ容量（この環境では 8 KiB）を超える出力でデッドロックしないようにした。

### 2.4 配列要素インライン集約 (E2) の共有表現化

- **共有 LIR 表現**: `emela-lir::array` に `ArrayElementForm::{Word, Inline}` / `ArrayElementLayout` を追加し、`all_scalar` をネストした全スカラ record / tuple まで拡張した。C バックエンドは C の by-value レイアウトを持つ要素に共有 `ArrayElementForm` の `Inline` レイアウトを使い、C 構造体からの `value_size` 導出と要素 box descriptor の独自構築をやめた（`values = false` の boxed モードは従来どおり word 要素）。WASM バックエンドも共有フォームから stride と descriptor を生成し、既存の pin 出力（`emitted_inline_array_bytes_do_not_change`）を維持する。`Options::inline_array_elements` の dead field は削除した。
- **ランタイム契約**: `emela-runtime-c::abi` に `array_descriptor_fields` / `array_element_descriptor` を追加し、C ランタイムの `em_array_*_agg` が読む `refs[0]`・`value_size`・要素 box descriptor を共有フォームから導出する。`abi::tests::the_array_descriptor_contract_matches_the_runtime` で契約を検証する。
- **LLVM lowering**: `Array.from_list` / `concat` / `slice` / `new` は共有 descriptor を使い、`fill` は値の葉をスタック slot に並べて `em_array_fill_agg`、`to_list` は `em_array_to_list_agg`、`get` は `em_array_get_agg`、`set` は owned fast path で要素 bytes を直接書き込み、slow path は `em_array_set_agg` を呼ぶ。by-value の `Agg` 宛先の `ArrayGetOr` / `ArrayLoadUnchecked` は bounds test の後で要素ポインタから葉を直接ロードし box を作らない。要素型が別の理由（cell subtree など）で boxed の場合は `em_array_get_or_agg` / `em_array_load_unchecked_agg` + `em_box_value` を使い、ネスト要素が boxed の場合は 1 word の参照要素へフォールバックする。`ArrayMapRange` は inline 要素を直接格納し、boxed の closure 結果は defect を確認してから slot をコピーし box を解放する。`Values` の LLVM 除外解析は `ArrayGetOr` / `ArrayLoadUnchecked` / `ArrayStoreUnchecked` を aggregate 生成・消費として許可し、配列組み込みの要素引数を boxed に追い出さないようにした。`ArraySet` は宛先が `None` なら返却配列を drop し、`ArrayFill` の boxed フォールバックはポインタ型の null を使う。
- **テスト**: `inline_array_elements_round_trip_and_agree_with_the_boxed_form`（O0/O2、record・tuple・ネスト・Mixed の from_list / get / get_or / load_unchecked / set / slice / concat / to_list / repeat / map_range）、`inline_array_elements_runtime_operations_agree`、`inline_array_elements_allocate_no_object_per_element`（`-DEMELA_ALLOC_STATS` で Body は list literal の 2 個のみ、要素ごとの box なし）、`inline_array_elements_use_the_shared_runtime_contract`（最適化前 IR の `_agg` 呼び出しと直接読みの確認）、`inline_array_elements_work_when_the_element_type_is_boxed_elsewhere`（State の cell により boxed になる要素型の inline 配列読み・書きと、ネスト要素の word フォールバック、リーク）を追加した。ベンチマークには `Array[Body]` の更新と fold を行う `body_array` を追加した。

### 2.5 メタデータ（Stage 3）

- **型付きビルダーメタデータ**: `!prof` / `!tbaa` / `!invariant.load` をビルダーの型付きロード・ストア・分岐 API から付与する。`!prof` の分岐重みは、defect / failure / bounds / null / 割り当て・copy-on-write の slow path など LIR の構造から低温と分かる経路だけに付ける。ループ・backedge・一般的な条件分岐には付けない。`metadata_branch_weights_avoid_loops` でループ分岐に `!prof` がないことを検証する。
- **粗い TBAA**: `Static` / `HeapHeader` / `HeapSlot` / `Stack` / `MutableGlobal` の互いに素な 5 区画だけを使う。`em_word` の union、`Float` / `Int64` / record / 配列 / boxed 値 / runtime view はすべて `HeapSlot` を共有し、type-punned view を安全でない形で分割しない。closure・文字列・bytes のデータ、および由来が静的に決まらないアクセスには TBAA を付けない。`!invariant.load` は `rt_shims.ll` の不変 descriptor フィールドのロードだけに付け、ヒープヘッダ・ヒープスロット・`em_const` セル・可変グローバル・スケジューラテーブル・bin には付けない。
- **テスト**: `metadata_is_conservative_and_accurate` が最適化前 IR の TBAA 区画、descriptor の `!invariant.load`、ヘッダ・スロットに `!invariant.load` が付かないこと、normal ビルドでガードが消えること、export の null 分岐の重みを検証する。`metadata_branch_weights_avoid_loops` と `invariant_descriptor_load_is_folded_or_hoisted` が分岐重みの限定と、最適化後に不変 descriptor ロードが畳まれるかループ外へ巻き上げられることを検証する。

### 2.6 ThinLTO bitcode とネイティブ配線（Stage 4・5）

- **bitcode 生成**: `emit_bitcode` と `LlvmOutput::bitcode` を公開し、`assign-guid,embed-bitcode<thinlto;emit-summary>` を inkwell / LLVM ライブラリ経由で実行して ThinLTO モジュールサマリ付き bitcode を生成する。外部 LLVM CLI は使わない。bitcode は native target の triple と data layout を持ち、`emit_output` は object を先に生成してから bitcode パスを回すため object に埋め込み定数は入らない。`bitcode_has_magic_target_triple_and_data_layout`、`bitcode_carries_a_thinlto_module_summary`、`bitcode_links_with_clang_thin_lto`、`bitcode_respects_alloc_guard_modes` が検証する。
- **`CoreNative` の配線**: `CoreNative` が `Backend<CoreModule>` と `TestBackend<TestModule>` を実装し、`Target::Native` と CLI の `build` / `run` / `test` に配線された。`CoreC` は C 回帰テスト用に残る。出力は `main.o` と `main.bc`（`files` に両方、`cc.sources` の先頭は `main.o`）。
- **リンク経路**: `EMELA_CC` / `cc` で選択したコンパイラ（PATH 上の `clang` に置き換えない）の `--version` を読んで Clang 互換を判定する。Clang 互換なら `main.bc` + runtime/bundled/host C を固定フラグと `-flto=thin` でリンクする。非 Clang、または ThinLTO リンクが失敗した場合は同じコンパイラで `main.o` + C へフォールバックする。E9101 / E9103 は両経路で維持する。`clang_uses_bitcode_thinlto_and_other_compilers_fall_back_to_the_object`、`clang_thinlto_failure_falls_back_to_the_object_link`、`real_clang_uses_thinlto_and_passes_the_leak_check`、`real_gcc_falls_back_to_the_object_and_passes_the_leak_check`、`allocation_stats_build_selects_the_runtime_guard`、`asan_builds_run_on_both_link_paths` が検証する。
- **`emela compiler` と `emela doctor`**: `emela compiler` の JSON は native で `"llvm": {object: "main.o", bitcode: "main.bc"}` を返し、`files` に `main.bc` を含め、`cc.sources` の先頭を `main.o` にする。`emela compiler emit` は `EMELA_CC` / `EMELA_CC_ARGS` を読まず常に Normal の alloc guard を使う。`emela doctor` は必須の C コンパイラに加えて、選択したコンパイラの ThinLTO 可用性を任意項目としてテキストと JSON の `optional.thin_lto` に出す。この項目は必須状態や終了コードを変えない。
- **プロファイリングの共有シンボル**: `Symbol` / `Symbols` を `emela_lir::symbols` に移し、C と LLVM の両バックエンドと driver の `symbols.tsv`・プロファイラが共有する。LLVM プロファイリングビルドは C と同じシンボル・順序・ロール・wrapper フラグを出し、ELF 関数名を Emela のパスシンボルにする。Emela 由来関数には `noinline` を付け、モジュールの全定義関数に `frame-pointer="all"` を付ける。LLVM のテスト main は C と同じくプロファイリングビルドだけ `em_test_start` を出す。`test_main_emits_start_only_when_profiling`、`profiling_symbols_and_frame_pointers`、`profiling_symbols_include_state_machine_roles`、`native_symbols_are_the_paths_of_the_functions_and_match_c`、`native_program_is_profiled_and_folds_wrappers`、`native_tests_are_profiled_as_one_run`、`profiling_build_uses_profile_flags_and_writes_a_valid_table`、`profiling_with_clang_keeps_profile_flags_and_thinlto`、`real_clang_profile_build_uses_thinlto_and_passes_the_leak_check`、`real_gcc_profile_build_uses_the_object_and_passes_the_leak_check` が検証する。

## 3. ベンチマーク

### 3.1 計測方法とワークロード規模

`cargo run -p emela-backend-bench --release -- real` で、Core → 準備済み `RefCounted` LIR → ELF オブジェクト → 固定ランタイムとのリンク → 実行（`EMELA_LEAK_CHECK=1`）までを実パイプラインで計測する。コンパイル時間は 5 回の最良値、実行時間は 5 プロセスの中央値。全 14 プログラムで C 基準と出力・終了コードが一致することを検証する。計算集約ワークロードには E2 の共有配列レイアウトを使う `body_array`（`Array[Body]` の更新と fold、100,000 要素 × 400 ラウンド、C 約 61 ms）を含む 9 プログラム、既定コーパス 5 プログラムを計測した。数値は直接 lowering、メタデータ、アロケータガード修正、`body_array` 追加後の新鮮な計測である。

- 環境: Linux 7.3.11-300.fc45.x86_64 / AMD Ryzen 7 5700X（8C16T）/ gcc 16.2.1 / LLVM 23.1.8 / rustc 1.99.0。
- プロセス起動・動的リンク・`em_start`/`em_exit` の固定費は約 0.75 ms であり、短いコーパスプログラムは実行時間の大半が起動時間になる。そのためレビュー指摘に従い、計算集約ワークロードは C `-O2` で 55〜113 ms にスケールし、集計を「計算集約ワークロード」と「コーパス」に分離した。
- C の生成時間は `emela-codegen-c::compile_with_lir` が Core IR しか公開 API に持たないため Core → LIR 準備（`prepare_with_check`）を再実行する時間を含む。LLVM の `emit_output` 列は準備済み LIR からの出力のみを測る。C のコンパイルフラグは driver と同じく `-ffp-contract=off` を含む。
- リンク時間は全行で約 24〜28 ms。本節の表はメタデータ ON・object リンクでの計測である。メタデータ ON/OFF と object/ThinLTO の比較は別ハーネス `variants` で行い、§3.7 に示す。メタデータの保守性は IR テストで検証している（§2.5・§4）。

| ワークロード | 主なループ規模 |
|---|---|
| `matmul` | n = 720（N^3 の Float 行列積） |
| `records3` | 30,000,000 反復（3 リーフ `Vec3`） |
| `string_append` | 10,000,000 回の 1 バイト追記 |
| `array_pipeline` | 1,000,000 要素の map/map/sort/fold |
| `tree` | n = 20,000 の BST insert/sum |
| `bench_loops` | 35,000,000 反復のネスト計算ループを 10 回 |
| `bench_arrays` | 400,000 要素の map/map/sort/fold パイプライン |
| `bench_records` | 50,000,000 反復（2 リーフ `Pair`） |
| `body_array` | 100,000 要素の `Array[Body]` を 400 ラウンド更新し fold |

### 3.2 計算集約ワークロードの実行時間

| プログラム | C (`cc -O2`) | LLVM O0 | LLVM O1 | LLVM O2 | LLVM O3 | O2 / C |
|---|---:|---:|---:|---:|---:|---:|
| `matmul` | 95.99 | 8747.12 | 228.35 | 103.78 | 102.83 | 1.08x |
| `records3` | 76.43 | 1856.52 | 76.42 | 85.24 | 85.25 | 1.12x |
| `string_append` | 89.00 | 101.58 | 88.45 | 91.52 | 93.51 | 1.03x |
| `array_pipeline` | 91.70 | 685.25 | 68.72 | 50.73 | 49.63 | 0.55x |
| `tree` | 66.45 | 460.61 | 73.56 | 74.51 | 73.81 | 1.12x |
| `bench_loops` | 87.42 | 15174.09 | 59.62 | 32.49 | 32.46 | 0.37x |
| `bench_arrays` | 54.94 | 282.20 | 47.02 | 39.85 | 40.55 | 0.73x |
| `bench_records` | 113.45 | 2442.28 | 113.58 | 183.89 | 191.47 | 1.62x |
| `body_array` | 61.32 | 1892.76 | 59.73 | 40.76 | 41.02 | 0.66x |

### 3.3 計算集約ワークロードのコンパイル時間

C 列は C ソース生成 + `cc -O2 -c`（C の行は Core → LIR 準備を含む）、LLVM 列は同じ準備済み LIR からの `emit_output`（LIR→object）:

| プログラム | C 生成+`cc -O2` (ms) | LLVM O0 | LLVM O1 | LLVM O2 | LLVM O3 | O2 / C |
|---|---:|---:|---:|---:|---:|---:|
| `matmul` | 123.97 | 6.72 | 31.87 | 46.43 | 45.49 | 0.37x |
| `records3` | 39.43 | 3.87 | 8.94 | 10.72 | 10.75 | 0.27x |
| `string_append` | 33.61 | 2.63 | 6.46 | 7.27 | 7.29 | 0.22x |
| `array_pipeline` | 142.35 | 7.55 | 35.51 | 47.48 | 45.09 | 0.33x |
| `tree` | 55.32 | 4.50 | 12.30 | 13.84 | 14.29 | 0.25x |
| `bench_loops` | 37.61 | 3.02 | 10.12 | 14.50 | 18.91 | 0.39x |
| `bench_arrays` | 152.34 | 8.22 | 39.82 | 52.91 | 53.61 | 0.35x |
| `bench_records` | 35.73 | 3.09 | 7.53 | 8.83 | 8.84 | 0.25x |
| `body_array` | 72.60 | 6.39 | 19.94 | 24.19 | 25.59 | 0.33x |

全列（コンパイル / リンク / オブジェクトサイズ / 実行時間 / 出力）:

| Program | Backend | LIR→object (ms) | Link (ms) | Object (B) | Exec (ms) | Result |
|---|---|---:|---:|---:|---:|---|
| matmul | LLVM O0 | 6.72 | 25.50 | 16480 | 8747.12 | 720 19828695834.0 |
| matmul | LLVM O1 | 31.87 | 24.91 | 4592 | 228.35 | 720 19828695834.0 |
| matmul | LLVM O2 | 46.43 | 24.71 | 6288 | 103.78 | 720 19828695834.0 |
| matmul | LLVM O3 | 45.49 | 25.49 | 6312 | 102.83 | 720 19828695834.0 |
| matmul | C baseline (gen incl. LIR 1.4 + cc 122.6) | 123.97 | 25.61 | 6880 | 95.99 | 720 19828695834.0 |
| records3 | LLVM O0 | 3.87 | 25.46 | 6952 | 1856.52 | 1.4066724797209735 0.0 0.0 0.0 |
| records3 | LLVM O1 | 8.94 | 25.61 | 3200 | 76.42 | 1.4066724797209735 0.0 0.0 0.0 |
| records3 | LLVM O2 | 10.72 | 25.99 | 3360 | 85.24 | 1.4066724797209735 0.0 0.0 0.0 |
| records3 | LLVM O3 | 10.75 | 25.22 | 3360 | 85.25 | 1.4066724797209735 0.0 0.0 0.0 |
| records3 | C baseline (gen incl. LIR 0.3 + cc 39.1) | 39.43 | 25.01 | 4224 | 76.43 | 1.4066724797209735 0.0 0.0 0.0 |
| string_append | LLVM O0 | 2.63 | 26.02 | 3832 | 101.58 | 10000000 |
| string_append | LLVM O1 | 6.46 | 25.30 | 2320 | 88.45 | 10000000 |
| string_append | LLVM O2 | 7.27 | 25.67 | 2384 | 91.52 | 10000000 |
| string_append | LLVM O3 | 7.29 | 25.21 | 2416 | 93.51 | 10000000 |
| string_append | C baseline (gen incl. LIR 0.2 + cc 33.4) | 33.61 | 24.15 | 3232 | 89.00 | 10000000 |
| array_pipeline | LLVM O0 | 7.55 | 26.14 | 18144 | 685.25 | -1043469427 1000000 |
| array_pipeline | LLVM O1 | 35.51 | 25.79 | 4168 | 68.72 | -1043469427 1000000 |
| array_pipeline | LLVM O2 | 47.48 | 25.94 | 4472 | 50.73 | -1043469427 1000000 |
| array_pipeline | LLVM O3 | 45.09 | 25.57 | 4296 | 49.63 | -1043469427 1000000 |
| array_pipeline | C baseline (gen incl. LIR 1.6 + cc 140.8) | 142.35 | 25.08 | 8544 | 91.70 | -1043469427 1000000 |
| tree | LLVM O0 | 4.50 | 26.23 | 8168 | 460.61 | 589190000 |
| tree | LLVM O1 | 12.30 | 25.95 | 3464 | 73.56 | 589190000 |
| tree | LLVM O2 | 13.84 | 26.26 | 3464 | 74.51 | 589190000 |
| tree | LLVM O3 | 14.29 | 25.74 | 3488 | 73.81 | 589190000 |
| tree | C baseline (gen incl. LIR 0.4 + cc 54.9) | 55.32 | 25.24 | 5656 | 66.45 | 589190000 |
| bench_loops | LLVM O0 | 3.02 | 24.85 | 4040 | 15174.09 | 1361012372 |
| bench_loops | LLVM O1 | 10.12 | 25.21 | 1680 | 59.62 | 1361012372 |
| bench_loops | LLVM O2 | 14.50 | 24.44 | 2392 | 32.49 | 1361012372 |
| bench_loops | LLVM O3 | 18.91 | 25.30 | 2360 | 32.46 | 1361012372 |
| bench_loops | C baseline (gen incl. LIR 0.3 + cc 37.3) | 37.61 | 24.12 | 2592 | 87.42 | 1361012372 |
| bench_arrays | LLVM O0 | 8.22 | 25.93 | 19944 | 282.20 | 19199751 400000 |
| bench_arrays | LLVM O1 | 39.82 | 24.87 | 4776 | 47.02 | 19199751 400000 |
| bench_arrays | LLVM O2 | 52.91 | 25.58 | 5128 | 39.85 | 19199751 400000 |
| bench_arrays | LLVM O3 | 53.61 | 25.38 | 5224 | 40.55 | 19199751 400000 |
| bench_arrays | C baseline (gen incl. LIR 1.7 + cc 150.7) | 152.34 | 25.12 | 9160 | 54.94 | 19199751 400000 |
| bench_records | LLVM O0 | 3.09 | 25.22 | 5752 | 2442.28 | 1059.3214849920394 2.44e-321 |
| bench_records | LLVM O1 | 7.53 | 25.39 | 2704 | 113.58 | 1059.3214849920394 2.44e-321 |
| bench_records | LLVM O2 | 8.83 | 25.60 | 2800 | 183.89 | 1059.3214849920394 2.44e-321 |
| bench_records | LLVM O3 | 8.84 | 25.76 | 2800 | 191.47 | 1059.3214849920394 2.44e-321 |
| bench_records | C baseline (gen incl. LIR 0.3 + cc 35.4) | 35.73 | 24.18 | 3576 | 113.45 | 1059.3214849920394 2.44e-321 |
| body_array | LLVM O0 | 6.39 | 25.59 | 14784 | 1892.76 | 100000 400 1215734.0512365082 |
| body_array | LLVM O1 | 19.94 | 25.66 | 4224 | 59.73 | 100000 400 1215734.0512365082 |
| body_array | LLVM O2 | 24.19 | 24.92 | 4080 | 40.76 | 100000 400 1215734.0512365082 |
| body_array | LLVM O3 | 25.59 | 25.29 | 5304 | 41.02 | 100000 400 1215734.0512365082 |
| body_array | C baseline (gen incl. LIR 0.7 + cc 71.9) | 72.60 | 25.01 | 6128 | 61.32 | 100000 400 1215734.0512365082 |

### 3.4 既定コーパス 5 プログラム

実行時間 (ms):

| プログラム | C (`cc -O2`) | LLVM O0 | LLVM O1 | LLVM O2 | LLVM O3 | O2 / C |
|---|---:|---:|---:|---:|---:|---:|
| `array` | 0.95 | 1.05 | 0.98 | 0.93 | 0.93 | 0.98x |
| `array_compose` | 0.96 | 1.01 | 0.95 | 0.93 | 0.95 | 0.97x |
| `suspend_resume` | 0.88 | 0.98 | 0.85 | 0.88 | 0.85 | 1.00x |
| `core_numeric` | 0.74 | 0.76 | 0.73 | 0.71 | 0.74 | 0.96x |
| `unsigned` | 0.87 | 0.87 | 0.86 | 0.84 | 0.86 | 0.97x |

コンパイル時間 (ms):

| プログラム | C 生成+`cc -O2` (ms) | LLVM O0 | LLVM O1 | LLVM O2 | LLVM O3 | O2 / C |
|---|---:|---:|---:|---:|---:|---:|
| `array` | 1072.27 | 60.69 | 521.27 | 693.83 | 728.43 | 0.65x |
| `array_compose` | 3128.79 | 247.47 | 1626.23 | 2135.83 | 2223.21 | 0.68x |
| `suspend_resume` | 2844.45 | 233.80 | 1484.00 | 1881.08 | 1969.78 | 0.66x |
| `core_numeric` | 38.91 | 11.85 | 12.80 | 12.40 | 12.67 | 0.32x |
| `unsigned` | 575.09 | 37.73 | 251.20 | 340.33 | 347.02 | 0.59x |

全列（コンパイル / リンク / オブジェクトサイズ / 実行時間 / 出力）:

| Program | Backend | LIR→object (ms) | Link (ms) | Object (B) | Exec (ms) | Result |
|---|---|---:|---:|---:|---:|---|
| array | LLVM O0 | 60.69 | 25.45 | 195136 | 1.05 | ok |
| array | LLVM O1 | 521.27 | 24.11 | 124712 | 0.98 | ok |
| array | LLVM O2 | 693.83 | 24.72 | 114976 | 0.93 | ok |
| array | LLVM O3 | 728.43 | 23.89 | 127352 | 0.93 | ok |
| array | C baseline (gen incl. LIR 11.6 + cc 1060.7) | 1072.27 | 25.01 | 109112 | 0.95 | ok |
| array_compose | LLVM O0 | 247.47 | 26.29 | 653424 | 1.01 | ok |
| array_compose | LLVM O1 | 1626.23 | 24.55 | 375784 | 0.95 | ok |
| array_compose | LLVM O2 | 2135.83 | 25.01 | 382424 | 0.93 | ok |
| array_compose | LLVM O3 | 2223.21 | 26.21 | 398448 | 0.95 | ok |
| array_compose | C baseline (gen incl. LIR 36.5 + cc 3092.3) | 3128.79 | 26.44 | 318288 | 0.96 | ok |
| suspend_resume | LLVM O0 | 233.80 | 28.13 | 606640 | 0.98 | ok |
| suspend_resume | LLVM O1 | 1484.00 | 25.67 | 362384 | 0.85 | ok |
| suspend_resume | LLVM O2 | 1881.08 | 25.53 | 362352 | 0.88 | ok |
| suspend_resume | LLVM O3 | 1969.78 | 25.84 | 382376 | 0.85 | ok |
| suspend_resume | C baseline (gen incl. LIR 35.1 + cc 2809.3) | 2844.45 | 26.31 | 306080 | 0.88 | ok |
| core_numeric | LLVM O0 | 11.85 | 24.92 | 42472 | 0.76 | ok |
| core_numeric | LLVM O1 | 12.80 | 23.17 | 976 | 0.73 | ok |
| core_numeric | LLVM O2 | 12.40 | 23.77 | 976 | 0.71 | ok |
| core_numeric | LLVM O3 | 12.67 | 23.40 | 976 | 0.74 | ok |
| core_numeric | C baseline (gen incl. LIR 2.2 + cc 36.7) | 38.91 | 24.04 | 2712 | 0.74 | ok |
| unsigned | LLVM O0 | 37.73 | 25.06 | 119472 | 0.87 | ok |
| unsigned | LLVM O1 | 251.20 | 24.60 | 69088 | 0.86 | ok |
| unsigned | LLVM O2 | 340.33 | 23.98 | 68848 | 0.84 | ok |
| unsigned | LLVM O3 | 347.02 | 24.69 | 70776 | 0.86 | ok |
| unsigned | C baseline (gen incl. LIR 6.0 + cc 569.1) | 575.09 | 24.26 | 68936 | 0.87 | ok |

### 3.5 C 比幾何平均

#### 計算集約ワークロード

| Backend | Compile / C | Exec / C |
|---|---:|---:|
| LLVM O0 | 0.07x | 16.22x |
| LLVM O1 | 0.24x | 1.01x |
| LLVM O2 | 0.30x | 0.85x |
| LLVM O3 | 0.31x | 0.85x |

#### コーパス 5 プログラム（起動時間支配。コンパイル時間・サイズの参考）

| Backend | Compile / C | Exec / C |
|---|---:|---:|
| LLVM O0 | 0.09x | 1.06x |
| LLVM O1 | 0.45x | 1.00x |
| LLVM O2 | 0.56x | 0.98x |
| LLVM O3 | 0.58x | 0.99x |

### 3.6 分析

- **全体**: 計算集約 9 ワークロードの C 比実行時間幾何平均は LLVM O2 で **0.85x**（O1 1.01x、O3 0.85x）、コンパイルは **0.30x**（O1 0.24x、O3 0.31x）となった。O1 は C と同等、O2 は C よりやや速い。O0 はコンパイル 0.07x と最速だが実行は 16.22x で、以前のように個別ループで 40 倍超になることはなく、`array_pipeline` は旧 3907 ms から 685 ms に短縮した（`bench_records` は 2442 ms）。O0 との折り合いは O1 以上で取る。O0 は未使用シム削除と `globaldce` により小規模プログラムのオブジェクトサイズを削減している。
- **主な内訳**: `matmul` は C 95.99 ms / O2 103.78 ms（約 1.08x）、`string_append` は C 89.00 ms / O2 91.52 ms（約 1.03x）と同等。`array_pipeline` は C 91.70 ms / O2 50.73 ms（約 0.55x）、`bench_arrays` は C 54.94 ms / O2 39.85 ms（約 0.73x）、`bench_loops` は C 87.42 ms / O2 32.49 ms（約 0.37x）で C より速い。`body_array` は C 61.32 ms / O2 40.76 ms（約 0.66x）、オブジェクトサイズ 4080 B 対 C 6128 B、コンパイル 24.19 ms 対 C 72.60 ms。`records3` は C 76.43 ms / O2 85.24 ms（約 1.12x、O1 は 76.42 ms で約 1.00x）。`tree` は C 66.45 ms / O2 74.51 ms（約 1.12x、再実行では C 68.35 ms / O2 72.92 ms で約 1.07x）で、ガード `Normal` の fold により以前の 1.18x から約 1.07〜1.12x まで回復した。
- **残差**: `bench_records` は LLVM O2 183.89 ms / C 113.45 ms（約 1.62x）だが、O1 は 113.58 ms（約 1.00x）で C と同等である。最適化前後の IR によって確認した原因は、O2 で LLVM の SLP ベクトル化が 2 幅 Float の `Pair` ループを `<2 x double>` と shufflevector / extractelement に変換し、この CPU では O1 のスカラループより遅くなることである。これは正しさの問題ではなく、今後の最適化課題とする。
- **コーパス**: 5 プログラムは起動時間支配で、LLVM O2 の実行は C 比 0.98x、コンパイルは 0.56x である。実行時間の大半はプロセス起動・動的リンク・`em_start`/`em_exit` の固定費（約 0.75 ms）で決まる。
- **計測条件**: リンク時間は全行で約 24〜28 ms。メタデータは既定で ON であり（`MetadataMode::On`）、本節 §3.1〜§3.6 の表はメタデータ ON・object リンクでの計測である。NIR 撤去・直接 lowering とメタデータは同じ段階で導入されたため、本表の数値では両者の寄与を分離していないが、メタデータの ON/OFF は `MetadataMode` で切り替えて別途比較しており、§3.7 に示す。メタデータの保守性は IR テスト（`metadata_is_conservative_and_accurate`、`metadata_branch_weights_avoid_loops`、`invariant_descriptor_load_is_folded_or_hoisted`）で検証している。

### 3.7 metadata と ThinLTO の比較（LLVM O2）

計算集約 9 ワークロード（`matmul`、`records3`、`string_append`、`array_pipeline`、`tree`、`bench_loops`、`bench_arrays`、`bench_records`、`body_array`）について、メタデータ ON/OFF × object/ThinLTO の 36 行を `cargo run -p emela-backend-bench --release -- variants` で計測した。

- 計測条件: コンパイラは同じ Clang 23.1.8、最適化は LLVM O2、`EMELA_LEAK_CHECK=1`。メタデータ ON/OFF とリンク経路 object（`main.o` + runtime/bundled/host C） / ThinLTO（`main.bc` + runtime/bundled/host C を `-flto=thin`）の行列を、同じ Clang 互換コンパイラと driver フラグ `-std=c11 -O2 -ffp-contract=off -fno-strict-aliasing -pthread -I.` および `-lm` でビルドした。期待結果はチェックイン済みの `.expected` または C 基準（同じ C バックエンドとコンパイラ）から取り、全バリアントで照合した。
- Codegen は準備済み LIR からの `emit_output` 5 回の最良値で、どのバリアントでも object と ThinLTO bitcode の両方を出力する時間を含む。Link は Clang のコンパイル兼リンク全体を 5 回実行した最良値で、runtime・helper・bundled/host C を毎回コンパイルし `-lm` を付ける（object 行は object、ThinLTO 行は bitcode を `-flto=thin` でリンクする）。Execution は `EMELA_LEAK_CHECK=1` で 5 回実行した中央値。Object / Bitcode は各行のメタデータモードで出力された main ファイルのサイズ、Exe はリンク後の実行ファイルサイズである。
- このハーネスの Link 列は毎回 C ランタイムのコンパイルを含むビルド全体の時間であり、純粋なリンクフェーズだけの比較ではない。ThinLTO で速く実行ファイルが大幅に小さいのは、Clang の LTO による不要コード除去を含むビルド全体の効果である。

| Program | Metadata | Link | Codegen (ms) | Link (ms) | Object (B) | Bitcode (B) | Exe (B) | Exec (ms) | Result |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| matmul | on | object | 46.32 | 535.13 | 6288 | 14204 | 96528 | 102.13 | ok |
| matmul | off | object | 45.57 | 539.32 | 6312 | 13324 | 96528 | 103.37 | ok |
| matmul | on | ThinLTO | 46.32 | 437.16 | 6288 | 14204 | 29328 | 102.82 | ok |
| matmul | off | ThinLTO | 45.57 | 434.05 | 6312 | 13324 | 29328 | 103.23 | ok |
| records3 | on | object | 10.63 | 540.07 | 3360 | 6324 | 92400 | 85.30 | ok |
| records3 | off | object | 10.34 | 540.85 | 3376 | 5924 | 92400 | 85.29 | ok |
| records3 | on | ThinLTO | 10.63 | 419.17 | 3360 | 6324 | 24752 | 85.36 | ok |
| records3 | off | ThinLTO | 10.34 | 411.65 | 3376 | 5924 | 24752 | 85.30 | ok |
| string_append | on | object | 7.11 | 537.76 | 2384 | 5296 | 92432 | 88.13 | ok |
| string_append | off | object | 6.91 | 542.87 | 2416 | 4984 | 92432 | 87.82 | ok |
| string_append | on | ThinLTO | 7.11 | 398.44 | 2384 | 5296 | 24672 | 91.62 | ok |
| string_append | off | ThinLTO | 6.91 | 395.72 | 2416 | 4984 | 24672 | 91.30 | ok |
| array_pipeline | on | object | 47.61 | 539.32 | 4472 | 14504 | 92400 | 50.32 | ok |
| array_pipeline | off | object | 45.90 | 542.23 | 4328 | 13212 | 92400 | 58.51 | ok |
| array_pipeline | on | ThinLTO | 47.61 | 417.19 | 4472 | 14504 | 28920 | 55.41 | ok |
| array_pipeline | off | ThinLTO | 45.90 | 414.97 | 4328 | 13212 | 28920 | 56.85 | ok |
| tree | on | object | 13.68 | 537.78 | 3464 | 8372 | 92560 | 74.33 | ok |
| tree | off | object | 13.31 | 538.55 | 3480 | 7556 | 92560 | 73.33 | ok |
| tree | on | ThinLTO | 13.68 | 399.59 | 3464 | 8372 | 24784 | 74.21 | ok |
| tree | off | ThinLTO | 13.31 | 397.08 | 3480 | 7556 | 24784 | 72.93 | ok |
| bench_loops | on | object | 14.56 | 539.51 | 2392 | 5268 | 92232 | 32.53 | ok |
| bench_loops | off | object | 14.33 | 537.59 | 2392 | 5084 | 92232 | 32.59 | ok |
| bench_loops | on | ThinLTO | 14.56 | 399.33 | 2392 | 5268 | 24400 | 32.52 | ok |
| bench_loops | off | ThinLTO | 14.33 | 396.62 | 2392 | 5084 | 24400 | 32.48 | ok |
| bench_arrays | on | object | 52.81 | 541.11 | 5128 | 16052 | 96496 | 39.89 | ok |
| bench_arrays | off | object | 50.67 | 539.46 | 5000 | 14612 | 96496 | 43.11 | ok |
| bench_arrays | on | ThinLTO | 52.81 | 419.63 | 5128 | 16052 | 29168 | 39.13 | ok |
| bench_arrays | off | ThinLTO | 50.67 | 420.46 | 5000 | 14612 | 29168 | 40.59 | ok |
| bench_records | on | object | 8.86 | 538.76 | 2800 | 5644 | 92400 | 176.30 | ok |
| bench_records | off | object | 8.63 | 541.96 | 2816 | 5320 | 92400 | 176.04 | ok |
| bench_records | on | ThinLTO | 8.86 | 411.70 | 2800 | 5644 | 24752 | 175.47 | ok |
| bench_records | off | ThinLTO | 8.63 | 412.29 | 2816 | 5320 | 24752 | 173.96 | ok |
| body_array | on | object | 24.10 | 539.43 | 4080 | 9144 | 92496 | 49.19 | ok |
| body_array | off | object | 22.08 | 541.74 | 4000 | 8516 | 92496 | 58.11 | ok |
| body_array | on | ThinLTO | 24.10 | 423.17 | 4080 | 9144 | 29184 | 49.24 | ok |
| body_array | off | ThinLTO | 22.08 | 422.27 | 4000 | 8516 | 29184 | 61.28 | ok |

バリアント間の比（9 プログラムの幾何平均）:

| 比較 | Codegen | Link | Exe size | Exec |
|---|---:|---:|---:|---:|
| metadata off / on | 0.97x | 1.00x | 1.00x | 1.04x |
| ThinLTO / object | 1.00x | 0.76x | 0.28x | 1.01x |

- **メタデータ ON/OFF**: メタデータ ON が既定である。OFF/ON の幾何平均は Codegen 0.97x、Link 1.00x、Exe サイズ 1.00x、Exec 1.04x で、メタデータを OFF にするとコンパイルはわずかに速く bitcode は小さく object は同程度かわずかに小さいが、実行時間は平均で約 4% 遅くなる（ON が約 4% 速い）。差が大きいのは `array_pipeline`（object: ON 50.32 ms / OFF 58.51 ms）と `body_array`（object: ON 49.19 ms / OFF 58.11 ms）で、他のワークロードはノイズの範囲でほぼ中立である。ThinLTO でも同じ傾向（`array_pipeline` ON 55.41 ms / OFF 56.85 ms、`body_array` ON 49.24 ms / OFF 61.28 ms）だが、`array_pipeline` の差は object より小さい。全 36 行で出力・終了コードの差はなく、既定を ON のままとする。
- **ThinLTO / object**: Codegen は 1.00x（全バリアントが同じ `emit_output` で object と bitcode の両方を出力するため）、Exec は 1.01x で実行時間はほぼ中立である。Link は 0.76x（ThinLTO 約 400〜437 ms 対 object 約 535〜542 ms）、Exe サイズは 0.28x（ThinLTO 約 24〜29 KB 対 object 約 92〜96 KB）で、前述のとおりランタイム C のコンパイルを含むビルド全体で ThinLTO が有利になる。両経路の機能は、リークチェック・ASAN・計測ビルド・プロファイリングのテストを含めて検証している。

## 4. 検証

- `cargo fmt --all --check`: 通過
- `cargo check --workspace --all-targets`: 通過（警告ゼロ）
- 全ワークスペースクレートのテスト（このフォローアップ前）: `cargo test --workspace --all-targets --no-fail-fast -- --test-threads=4` で 3983 passed / 1 failed / 11 ignored。唯一の失敗は既存の `emela doctor` 並列実行競合（`Text file busy`）で、失敗した doctor テストと `emela-driver --lib` 全体を直列再実行して 133 passed / 0 failed を確認した。`emela-codegen-llvm` は 29 passed / 9 ignored で、**376/376** コーパスパリティ（188 プログラム × `OptLevel::None` / `Default`、`EMELA_LEAK_CHECK=1`）を含む。`emela-codegen-c` の実行テスト・スナップショット・`values`・`sra`、`emela-codegen-wasm`、`emela-lir`、`emela-runtime-c`、`emela-driver`、`emela-cli` のテストも含む。
- 追加テスト（LLVM / runtime）: `exported_functions_across_the_c_boundary`、`export_handle_argument_is_released_when_a_later_string_is_null`、`export_run_uses_void_repr_and_never_suspends`、`external_string_with_nul_defects_without_converting_a_result`、`external_host_boundary_types_round_trip`、`array_set_uses_the_owned_fast_path`、`aggregate_any_round_trip_does_not_leak`、`alloc_guard_modes_fold_or_read_runtime_guards`、`concatenation_uses_a_stack_slot`、`measurement_build_reports_fast_path_and_concat_allocations`、`test_runner_protocol_and_entry_tests`、`test_main_emits_start_only_when_profiling`、`compile_with_options_honors_the_opt_level`、`metadata_is_conservative_and_accurate`、`metadata_branch_weights_avoid_loops`、`invariant_descriptor_load_is_folded_or_hoisted`、`metadata_off_omits_all_metadata`、`metadata_on_keeps_expected_metadata`、`metadata_off_keeps_alloc_guard_modes_working`、`bitcode_has_magic_target_triple_and_data_layout`、`bitcode_carries_a_thinlto_module_summary`、`bitcode_links_with_clang_thin_lto`、`bitcode_respects_alloc_guard_modes`、`profiling_symbols_and_frame_pointers`、`profiling_symbols_include_state_machine_roles`、E2 の `inline_array_elements_round_trip_and_agree_with_the_boxed_form` / `inline_array_elements_runtime_operations_agree` / `inline_array_elements_allocate_no_object_per_element` / `inline_array_elements_use_the_shared_runtime_contract` / `inline_array_elements_work_when_the_element_type_is_boxed_elsewhere`、`rt_shims::tests::shims_ir_matches_the_runtime_abi`、`abi::tests::allocator_guard_constants_match_the_runtime`、`abi::tests::the_array_descriptor_contract_matches_the_runtime`、`abi::tests::the_any_box_descriptor_contract_matches_the_runtime`
- 追加テスト（driver / CLI）: `build_writes_the_object_runtime_and_executable`、`allocation_stats_build_selects_the_runtime_guard`、`asan_builds_run_on_both_link_paths`、`clang_uses_bitcode_thinlto_and_other_compilers_fall_back_to_the_object`、`clang_thinlto_failure_falls_back_to_the_object_link`、`real_clang_uses_thinlto_and_passes_the_leak_check`、`real_gcc_falls_back_to_the_object_and_passes_the_leak_check`、`profiling_build_uses_profile_flags_and_writes_a_valid_table`、`profiling_with_clang_keeps_profile_flags_and_thinlto`、`real_clang_profile_build_uses_thinlto_and_passes_the_leak_check`、`real_gcc_profile_build_uses_the_object_and_passes_the_leak_check`、`native_symbols_are_the_paths_of_the_functions_and_match_c`、`native_program_is_profiled_and_folds_wrappers`、`native_tests_are_profiled_as_one_run`、`optional_thinlto_follows_the_selected_compiler_and_never_fails_native`、`alloc_guard_is_requested_by_measurement_or_asan_flags`
- CLI 契約の明示確認: Clang ThinLTO と GCC フォールバックの両経路で build / run / test が成功することを確認した。`--no-opt` の差分は空。プロファイリングの `symbols.tsv` に `Main.main` / `Main.main$entry` が含まれ、割り当て統計の合計はサンプルで 6、driver テストでも確認した。ASAN は Clang で動作し、GCC は `libasan` 不在のため実行できない。仕様差分は空で、`scripts/spec check` の既存 E4108 は本作業に起因しない。
- ベンチマークは `body_array` を含む 14 プログラム（計算集約 9 + コーパス 5）× 5 バックエンド構成で測定し、全件で C 基準と出力・終了コードを照合した（`EMELA_LEAK_CHECK=1`、§3）。
- フォローアップ（メタデータ ON/OFF 切り替えと `variants` ベンチの追加）後の検証: `emela-codegen-llvm` ユニットテスト 2/2、`llvm_backend` 統合テスト 32 passed / 11 ignored、全 376 件のコーパスパリティ（`OptLevel::None` / `Default`）が通過した。`cargo check --workspace --all-targets` も通過している。`cargo run -p emela-backend-bench --release -- variants` を実行し、§3.7 の 36 行を取得した。ワークスペース全体のテストはフォローアップ後に再実行しておらず、上記はフォローアップ前の結果である。

## 5. 残る制約と今後の課題

- **メタデータの保守的範囲と既定**: TBAA は 5 区画の粗い分割で、`em_word` の union や type-punned / runtime view を細かく分けず、closure / string / bytes データには付けない。`!prof` は構造的に低温な経路だけに付き、ループや一般分岐に重みを付けない。`!invariant.load` は `rt_shims.ll` の不変 descriptor フィールドロードに限定する。PGO やより細かいエイリアス解析は対象外。メタデータは既定で ON（`MetadataMode::On`）であり、ON/OFF の比較は §3.7 で実施した。OFF は Codegen 0.97x・bitcode が小さく object は同程度かわずかに小さい一方、Exec は ON/OFF 比 1.04x（ON が幾何平均で約 4% 速い）で、特に `array_pipeline` と `body_array` で ON が有利だった。全バリアントで出力・終了コードの差はなく、既定を ON のままとする。直接 lowering とメタデータは同じ段階で導入されたため、§3.1〜§3.6 の C 比表では両者の寄与を分離していないが、§3.7 がメタデータ単独の効果を分離している。
- **`bench_records` の SLP 残差**: LLVM O2 では 2 幅 Float の `Pair` ループが SLP ベクトル化され、`<2 x double>` と shufflevector / extractelement を使う形が O1 のスカラループより遅くなる（C 比 O2 約 1.62x、O1 約 1.00x）。正しさの問題ではなく、SLP の挙動を踏まえた今後の最適化課題である。
- **固定 C ランタイムと ThinLTO**: ランタイム本体 `emela_runtime.c` は C 資産のまま共有する。プログラムの ThinLTO bitcode とランタイム・host C の `-flto=thin` リンクは Clang 互換の選択コンパイラで行い、非 Clang または ThinLTO リンク失敗時は `main.o` のオブジェクトリンクへフォールバックする。§3.7 のハーネス（ランタイム C のコンパイルを含むビルド全体）では ThinLTO は object 比で Link 0.76x・Exe サイズ 0.28x・Exec 1.01x だったが、この Link は純粋なリンクフェーズではない点に注意する。ランタイム自体の Rust 化は別課題。
- **デバッグ情報 (DWARF)**: LLVM 生成関数の DWARF は未実装。プロファイリングビルドは ELF のパスシンボル、`noinline`、`frame-pointer="all"`、C 側の `-g -fno-omit-frame-pointer`、`symbols.tsv` でスタックを解決する。
- **C バックエンドの位置付け**: `CoreC` は C 回帰テストとパリティ検証用に残る。`emela-codegen-c` は準備済み LIR からの C 出力公開 API を持たないため、ベンチマークの C 生成時間は Core → LIR 準備を含む（§3.1）。
- **CLI / 仕様**: `CoreNative` の `Target::Native` と CLI への配線は完了した。追加の観測可能な CLI・言語仕様の変更は `emela-lang/spec` の proposal が必要で、本作業の対象外。
