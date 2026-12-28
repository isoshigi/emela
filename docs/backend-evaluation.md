# ネイティブ LLVM バックエンドの最終評価

対応 Issue: https://github.com/isoshigi/emela/issues/4  
作業ブランチ: `pre-impl/project-binary-native`（段階的再設計: `pre-impl/project-binary-native-step1` / `-step2` / `-step3`）

本稿は [`docs/native-llvm-redesign.md`](native-llvm-redesign.md) の Step 1〜3 と、[`docs/native-llvm-review.md`](native-llvm-review.md) の指摘修正を反映した時点の最終アーキテクチャと性能評価を記録する。旧 NIR / Cranelift 構成の途中評価は git 履歴に残し、ここでは直接 LIR → LLVM IR 構成のみを扱う。仕様・最適化の枠組みは [`docs/optimization.md`](optimization.md) を参照。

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
  │
  ├──→ emela-codegen-wasm （LIR → WASM。HTTP service 用のルート選択のみ別準備）
  ├──→ emela-codegen-c    （LIR → C11。共有解析・`emela-runtime-c` を利用）
  └──→ emela-codegen-llvm （LIR → モジュール内 SSA 中間表現 → LLVM IR → ELF オブジェクト）
         ・任意リーフ数の by-value 集約、構造化制御フローの直接展開
         ・ランタイムホットパスの LLVM IR 直接出力（外部シム廃止）
         ・`OptLevel::{None, Less, Default, Aggressive}`
                                   ↓ cc で固定 C ランタイムとリンク
                                実行ファイル
```

- **`emela-runtime-c`**: `emela_runtime.c` / `emela_unicode*.c` / `emela_runtime.h` / `emela.h`、ネイティブ境界チェック、ABI 定数 (`abi`) を独立クレートに集約。`emela-codegen-c` / `emela-codegen-llvm` / `emela-driver` が対等に依存する。
- **`emela-lir`**: Core → `RefCounted` LIR の共通準備、Layer 6 `Values` 解析、到達性解析、`OwnedAppends` 解析、配列要素表現 `ArrayElementForm` を共有する。`ArrayElementForm` は全スカラの record / tuple（ネストは平坦化）を 8 バイト slot 列の `Inline(ArrayElementLayout)` とし、`emela-runtime-c::abi` の配列 descriptor 契約（`EM_KIND_ARRAY`、`refs[0] = false`、`value_size = 8 * slots`）と要素 box descriptor 契約（`EM_KIND_FIELDS`、`refs` 全 false）を C / WASM / LLVM で共有する。`Values` の LLVM 用境界条件（scheduler・roots・suspends 結果・`can_produce_agg`・呼び出し引数伝播）も `Options::llvm(roots, scheduler)` に統合し、`emela-codegen-llvm/src/nir/values.rs` は共有 `Layout` を専用 `Agg` 表へ変換する薄いアダプタのみとした。
- **`emela-codegen-llvm`**: 旧 `emela-nir` / `emela-codegen-cranelift` / `emela-codegen-native` を撤去し、LIR からモジュール内の専用 SSA 中間表現 (`src/nir/`) を経て LLVM IR を直接生成する。ホットパス（RC・alloc・配列・tag・unique・cons・bytes・const・符号付き除算/剰余・符号拡張・浮動小数点 floor 等）は `src/rt_shims.ll` の LLVM IR として出力し、低速パスのみ `emela_runtime.c` の外部関数を呼ぶ。未使用シムは出力せず、`OptLevel::None` では `globaldce` のみ通して未参照の private シム・内部関数を落とす。
- **内部 SSA 中間表現の型安全化**: `LocalId` / `BlockId` / `FuncId` / `DataId` / `ExternId` / `AggId` を newtype にし、`as usize` の暗黙変換を `.index()` に統一した。ランタイム呼び出しは `RuntimeFn` / `RuntimeGlobal` の型付き enum カタログで宣言し、`em_nrt_*` → `emela_rt_*` のシム解決も文字列 prefix ではなく `Extern::shim` を使う。`#![allow(dead_code)]` と未使用の IR 命令・ビルダーメソッド・ABI 項目を削除した。
- **文字列補間と計測ビルド**: `RuntimeOp::Concat` の一時配列は NIR の `Op::StackSlot` から LLVM entry block の `alloca` になり、ヒープ確保・解放しない。`emela_rt_alloc` / `emela_rt_cell_free` シムは C ランタイムが公開する `emela_rt_alloc_guarded` / `emela_rt_cell_guarded` 定数を読み、`EM_ASAN` / `-DEMELA_ALLOC_STATS` ビルドで `emela_runtime.h` と同じ低速経路を取る。
- **ABI 定数の一元化**: オフセット・`EM_KIND_*`・`EM_HOST_*`・`EM_REPR_*` は `emela_runtime_c::abi` を参照し、`rt_shims.ll` のレイアウト定数も単体テスト `shims_ir_matches_the_runtime_abi` で `abi` と一致することを検証する。
- **IR 生成規律**: `em_desc` / 文字列リテラル / 静的オブジェクトは `constant`、ヒープヘッダ・8 バイトスロット・配列要素は `align 8`、GEP は `inbounds`、アロケータ戻り値に `noalias` / `nonnull`、低速・異常経路に `cold` / `noreturn`、`nounwind` を付与。FMA 融合は仕様のビット一致を保つ設定を維持する。
- **公開 API**: `emit` に加えて C 資産も返す `emit_output`、および `OptLevel` を指定できる `compile_with_options` を追加した。ベンチは `emit_output` を 1 回だけ呼び、資産収集のための重複コンパイルを行わない。
- **`emela-backend-bench`**: C (`cc -O2`) vs LLVM (`O0`/`O1`/`O2`/`O3`) を実パイプラインで比較する。計算集約ワークロード 8 本は C 基準で 63〜136 ms にスケールし、起動時間支配のコーパス 5 本と別グループとして幾何平均を集計する。

## 2. レビュー指摘への対応

### 2.1 不具合修正（P0 / P1）

- **`Builtin::ArraySet` の高速経路がデッドコードだった問題**: 要素型が参照かどうかを `LocalId` の `0` 比較ではなく型から判定する `elem_is_ref` に分離した。スカラ配列の `Array.set` は `emela_rt_array_owned_at` の高速分岐を通るようになり、最適化前 IR に `call i32 @emela_rt_array_owned_at` が現れることを `array_set_uses_the_owned_fast_path` で検証する。
- **`@export(c, ...)` の lowering**:
  - 引数スロットを型に応じてロードするよう修正した（String/Bytes/Bool/Handle/Direct すべて。Bytes は `data` と `len` の 2 スロット、Unit は `t.params.first()` で安全に処理）。
  - `em_from_export_bytes(const uint8_t *data, size_t len, const char *function)` の宣言を修正し、`em_bytes_len` の戻り値を `I64` に修正した。
  - 文字列・バイト列変換失敗時の先行引数の drop を正常経路から異常終了ブロック (`fail_b`) へ移し、Use-After-Free を解消した。
  - `em_to_export_bytes` を `em_bytes` 戻り値 (`Pair`) として宣言し、2 個の `I64` ローカルで受ける `ret_locals` ヘルパで処理した。
  - Bool 戻り値の比較型を `I32` に揃え、`em_run` の `suspends` に `f.suspends` を反映した。
  - String/Bytes/Bool/Float/UInt/UInt8/UInt64/Handle/Unit 戻り値と複数 String 引数（NULL 異常系を含む）を `exported_functions_across_the_c_boundary` で網羅した。
- **`@external(c, ...)` の NUL バイト異常経路**: `em_cstr` が NULL を返す異常終了ブロック (`err_b`) を正常な戻り値変換ブロックから分離し、未初期化結果への変換（`em_from_host_string` / `em_from_host_bytes` / `em_host_box`）が走らないようにした。String/NUL 引数で戻り値が String/Bytes/Handle の 3 ケースを `external_string_with_nul_defects_without_converting_a_result` で検証した。
- **スカラ間 `LirValue::Coerce`**: `self.load`（整数をポインタとしてロード）を `entry::word_to_repr` に置き換えた。
- **その他の境界型**: `external_host_boundary_types_round_trip` で Bool/Bytes/Handle の外部関数往復とリークチェックを追加した。

### 2.2 `rt_shims.ll` と公開 API

- `emela_rt_const_enter_pair` の `alloca` を `slow:` から `entry:` 先頭へ移動した。
- 未使用シム 12 件（`const_enter`, `iadd/isub/imul/ineg`, `ladd/lsub/lmul/lneg`, `float_ceil/round/truncate`）と対応する宣言を削除し、`OptLevel::None` で `globaldce` を実行するようにした。
- `emela_rt_bytes_get_or` に `readonly willreturn` を付与し、`emela_rt_alloc_in` の fresh 経路を `emela_rt_alloc` 呼び出しへ簡素化した。
- `const_wrapper` は `em_const_enter_pair` の返却値 `entered[0]` を SSA ローカル経由で使い、`end_b` での `cell_p + 8` 再ロードを廃止した。
- テストコードの `DUMP_IR` デバッグ残骸と旧 NIR / Cranelift コメントを削除・更新した。`emela-codegen-wasm` の独自準備パイプラインは HTTP service ルートと `WasmOptions` の都合で意図的に別管理である旨をコメントし、`inline_functions` は C 固有ヒントとして `docs/optimization.md` に記載した。
- テストを追加した: `@export(c, ...)` 全境界型・複数 String の NULL 異常系、`Entry::Tests`（テストランナープロトコル）、`@external(c, ...)` の NUL バイト異常系、`ArraySet` 高速経路の IR 検証、`rt_shims.ll` と `abi` 定数の一致検証。

### 2.3 内部 IR の整理と計測

- **ID の newtype 化**: `nir/ir.rs` の 6 種の ID をすべて `u32` の別型にし、ベクタ添字は `.index()` だけで行う。`ArraySet` の `refs == 0` のような ID の値比較を型で防ぐ。
- **ランタイム関数カタログの enum 化**: `nir/abi.rs` の `em_nrt_*` 文字列マッチを `RuntimeFn`（154 関数）と `RuntimeGlobal`（6 グローバル）の enum に置き換え、C 名・C ABI シグネチャ・`emela_rt_*` シム名を 1 か所で定義する。ホスト C 関数の宣言だけが文字列名を使う。
- **未使用コードの削除**: `#![allow(dead_code)]` を外し、未使用だった `Op::Select`、`Value::{Func, Extern}`、`CmpOp::Flt/Fle/Fgt/Fge`、`IntBinOp::{SDiv, SRem}`、`F64BinOp::Rem`、`Symbol::Extern`、未使用ビルダーメソッド・ABI 項目を削除して警告ゼロにした。
- **`RuntimeOp::Concat` のスタック化**: 文字列補間の parts 配列を `Op::StackSlot { bytes, align }` で確保し、LLVM の entry block（phi の後）に `alloca` として配置する。`concatenation_uses_a_stack_slot` で IR 上の `alloca`、`em_string_concat` 呼び出し、`emela_rt_alloc` / `emela_rt_drop_block` が無いことを検証する。
- **計測ガード**: `emela_runtime.h` は `EM_ASAN` / `EMELA_ALLOC_STATS` に応じた定数を公開し、`emela_runtime.c` がその値を定義する。LLVM シムはこれを読むため、統計ビルドでも fast path の割り当て（cons 等）が数えられ、ASan ビルドではセルを bin に入れない。`measurement_build_reports_fast_path_and_concat_allocations` が `-DEMELA_ALLOC_STATS` ランタイムで fast path の `cons` 集計、`concat` 一時オブジェクトが存在しないこと、String 割り当て数を検証する。
- **テストハーネスのパイプ読み取り**: `emela-codegen-llvm` と `emela-codegen-c` のテストは子プロセスの stdout/stderr を待機中に並行して読み取り、パイプ容量（この環境では 8 KiB）を超える出力でデッドロックしないようにした。

### 2.4 配列要素インライン集約 (E2) の共有表現化

- **共有 LIR 表現**: `emela-lir::array` に `ArrayElementForm::{Word, Inline}` / `ArrayElementLayout` を追加し、`all_scalar` をネストした全スカラ record / tuple まで拡張した。C バックエンドは C の by-value レイアウトを持つ要素に共有 `ArrayElementForm` の `Inline` レイアウトを使い、C 構造体からの `value_size` 導出と要素 box descriptor の独自構築をやめた（`values = false` の boxed モードは従来どおり word 要素）。WASM バックエンドも共有フォームから stride と descriptor を生成し、既存の pin 出力（`emitted_inline_array_bytes_do_not_change`）を維持する。`Options::inline_array_elements` の dead field は削除した。
- **ランタイム契約**: `emela-runtime-c::abi` に `array_descriptor_fields` / `array_element_descriptor` を追加し、C ランタイムの `em_array_*_agg` が読む `refs[0]`・`value_size`・要素 box descriptor を共有フォームから導出する。`abi::tests::the_array_descriptor_contract_matches_the_runtime` で契約を検証する。
- **LLVM lowering**: `Array.from_list` / `concat` / `slice` / `new` は共有 descriptor を使い、`fill` は値の葉をスタック slot に並べて `em_array_fill_agg`、`to_list` は `em_array_to_list_agg`、`get` は `em_array_get_agg`、`set` は owned fast path で要素 bytes を直接書き込み、slow path は `em_array_set_agg` を呼ぶ。by-value の `Agg` 宛先の `ArrayGetOr` / `ArrayLoadUnchecked` は bounds test の後で要素ポインタから葉を直接ロードし box を作らない。要素型が別の理由（cell subtree など）で boxed の場合は `em_array_get_or_agg` / `em_array_load_unchecked_agg` + `em_box_value` を使い、ネスト要素が boxed の場合は 1 word の参照要素へフォールバックする。`ArrayMapRange` は inline 要素を直接格納し、boxed の closure 結果は defect を確認してから slot をコピーし box を解放する。`Values` の LLVM 除外解析は `ArrayGetOr` / `ArrayLoadUnchecked` を aggregate 生成として許可し、配列組み込みの要素引数を boxed に追い出さないようにした。
- **テスト**: `inline_array_elements_round_trip_and_agree_with_the_boxed_form`（O0/O2、record・tuple・ネスト・Mixed の from_list / get / get_or / load_unchecked / set / slice / concat / to_list / repeat / map_range）、`inline_array_elements_runtime_operations_agree`、`inline_array_elements_allocate_no_object_per_element`（`-DEMELA_ALLOC_STATS` で Body は list literal の 2 個のみ、要素ごとの box なし）、`inline_array_elements_use_the_shared_runtime_contract`（最適化前 IR の `_agg` 呼び出しと直接読みの確認）、`inline_array_elements_work_when_the_element_type_is_boxed_elsewhere`（State の cell により boxed になる要素型の inline 配列読み・書きと、ネスト要素の word フォールバック、リーク）を追加した。

## 3. ベンチマーク

### 3.1 計測方法とワークロード規模

`cargo run -p emela-backend-bench --release -- real` で、Core → 準備済み `RefCounted` LIR → ELF オブジェクト → 固定ランタイムとのリンク → 実行（`EMELA_LEAK_CHECK=1`）までを実パイプラインで計測する。コンパイル時間は 5 回の最良値、実行時間は 5 プロセスの中央値。全プログラムで C 基準と出力・終了コードが一致することを検証する。

- 環境: Linux 7.3.11-300.fc45.x86_64 / AMD Ryzen 7 5700X（8C16T）/ gcc 16.2.1 / LLVM 23.1.8 / rustc 1.99.0。
- プロセス起動・動的リンク・`em_start`/`em_exit` の固定費は約 0.75 ms であり、短いコーパスプログラムは実行時間の大半が起動時間になる。そのためレビュー指摘に従い、計算集約ワークロードは C `-O2` で 63〜136 ms にスケールし、集計を「計算集約ワークロード」と「コーパス」に分離した。

| ワークロード | 主なループ規模 |
|---|---|
| `matmul` | n = 720（N^3 の Float 行列積） |
| `records3` | 30,000,000 反復（3 リーフ `Vec3`） |
| `string_append` | 10,000,000 回の 1 バイト追記 |
| `array_pipeline` | 1,000,000 要素の map/map/sort/fold |
| `tree` | n = 20,000 の BST insert/sum |
| `bench_loops` | 30,000,000 反復のネスト計算ループ |
| `bench_arrays` | 400,000 要素のパイプライン |
| `bench_records` | 50,000,000 反復（2 リーフ `Pair`） |

### 3.2 計算集約ワークロードの実行時間

| プログラム | C (`cc -O2`) | LLVM O0 | LLVM O1 | LLVM O2 | LLVM O3 | O2 / C |
|---|---:|---:|---:|---:|---:|---:|
| `matmul` | 104.06 | 7678.16 | 242.45 | 109.07 | 109.73 | 1.05x |
| `records3` | 77.81 | 415.89 | 77.70 | 87.99 | 86.78 | 1.13x |
| `string_append` | 97.89 | 107.44 | 95.92 | 97.51 | 98.80 | 1.00x |
| `array_pipeline` | 106.39 | 3907.60 | 59.82 | 56.21 | 55.62 | 0.53x |
| `tree` | 73.89 | 260.12 | 86.63 | 87.53 | 86.38 | 1.18x |
| `bench_loops` | 96.23 | 5001.29 | 65.81 | 34.83 | 33.85 | 0.36x |
| `bench_arrays` | 62.72 | 1453.11 | 46.35 | 46.14 | 45.09 | 0.74x |
| `bench_records` | 135.24 | 581.90 | 130.14 | 124.26 | 122.62 | 0.92x |

### 3.3 計算集約ワークロードのコンパイル時間

C 列は C ソース生成 + `cc -O2 -c`、LLVM 列は同じ準備済み LIR からの `emit`:

| プログラム | C 生成+`cc -O2` (ms) | LLVM O0 | LLVM O1 | LLVM O2 | LLVM O3 | O2 / C |
|---|---:|---:|---:|---:|---:|---:|
| `matmul` | 137.26 | 6.18 | 33.42 | 47.51 | 48.07 | 0.35x |
| `records3` | 46.75 | 2.24 | 9.42 | 11.25 | 11.14 | 0.24x |
| `string_append` | 39.49 | 1.96 | 6.51 | 7.08 | 7.47 | 0.18x |
| `array_pipeline` | 163.61 | 7.13 | 41.17 | 60.20 | 64.57 | 0.37x |
| `tree` | 63.76 | 3.15 | 13.91 | 15.38 | 17.50 | 0.24x |
| `bench_loops` | 43.30 | 2.16 | 10.95 | 16.25 | 21.23 | 0.38x |
| `bench_arrays` | 172.03 | 7.73 | 44.55 | 67.29 | 72.66 | 0.39x |
| `bench_records` | 42.26 | 2.20 | 8.26 | 9.36 | 9.37 | 0.22x |

全列（コンパイル / リンク / オブジェクトサイズ / 実行時間 / 出力）:

| Program | Backend | LIR→object (ms) | Link (ms) | Object (B) | Exec (ms) | Result |
|---|---|---:|---:|---:|---:|---|
| matmul | LLVM O0 | 6.18 | 28.43 | 25368 | 7678.16 | 720 19828695834.0 |
| matmul | LLVM O1 | 33.42 | 28.02 | 4640 | 242.45 | 720 19828695834.0 |
| matmul | LLVM O2 | 47.51 | 28.21 | 6008 | 109.07 | 720 19828695834.0 |
| matmul | LLVM O3 | 48.07 | 28.26 | 6072 | 109.73 | 720 19828695834.0 |
| matmul | C baseline (gen 1.4 + cc 135.8) | 137.26 | 27.64 | 6880 | 104.06 | 720 19828695834.0 |
| records3 | LLVM O0 | 2.24 | 29.54 | 3680 | 415.89 | 1.4066724797209735 0.0 0.0 0.0 |
| records3 | LLVM O1 | 9.42 | 26.58 | 3200 | 77.70 | 1.4066724797209735 0.0 0.0 0.0 |
| records3 | LLVM O2 | 11.25 | 28.14 | 3360 | 87.99 | 1.4066724797209735 0.0 0.0 0.0 |
| records3 | LLVM O3 | 11.14 | 28.69 | 3360 | 86.78 | 1.4066724797209735 0.0 0.0 0.0 |
| records3 | C baseline (gen 0.4 + cc 46.3) | 46.75 | 27.78 | 4224 | 77.81 | 1.4066724797209735 0.0 0.0 0.0 |
| string_append | LLVM O0 | 1.96 | 32.13 | 2744 | 107.44 | 10000000 |
| string_append | LLVM O1 | 6.51 | 33.94 | 2320 | 95.92 | 10000000 |
| string_append | LLVM O2 | 7.08 | 29.62 | 2384 | 97.51 | 10000000 |
| string_append | LLVM O3 | 7.47 | 29.80 | 2416 | 98.80 | 10000000 |
| string_append | C baseline (gen 0.2 + cc 39.3) | 39.49 | 28.11 | 3232 | 97.89 | 10000000 |
| array_pipeline | LLVM O0 | 7.13 | 29.60 | 30656 | 3907.60 | -1043469427 1000000 |
| array_pipeline | LLVM O1 | 41.17 | 29.83 | 3800 | 59.82 | -1043469427 1000000 |
| array_pipeline | LLVM O2 | 60.20 | 27.94 | 4360 | 56.21 | -1043469427 1000000 |
| array_pipeline | LLVM O3 | 64.57 | 29.49 | 4264 | 55.62 | -1043469427 1000000 |
| array_pipeline | C baseline (gen 1.7 + cc 161.9) | 163.61 | 28.13 | 8544 | 106.39 | -1043469427 1000000 |
| tree | LLVM O0 | 3.15 | 28.87 | 5192 | 260.12 | 589190000 |
| tree | LLVM O1 | 13.91 | 28.66 | 3872 | 86.63 | 589190000 |
| tree | LLVM O2 | 15.38 | 28.65 | 3872 | 87.53 | 589190000 |
| tree | LLVM O3 | 17.50 | 28.26 | 3952 | 86.38 | 589190000 |
| tree | C baseline (gen 0.5 + cc 63.3) | 63.76 | 28.02 | 5656 | 73.89 | 589190000 |
| bench_loops | LLVM O0 | 2.16 | 29.02 | 2232 | 5001.29 | 1361012372 |
| bench_loops | LLVM O1 | 10.95 | 27.42 | 1680 | 65.81 | 1361012372 |
| bench_loops | LLVM O2 | 16.25 | 28.61 | 2392 | 34.83 | 1361012372 |
| bench_loops | LLVM O3 | 21.23 | 28.02 | 2360 | 33.85 | 1361012372 |
| bench_loops | C baseline (gen 0.3 + cc 43.0) | 43.30 | 28.69 | 2592 | 96.23 | 1361012372 |
| bench_arrays | LLVM O0 | 7.73 | 28.59 | 31888 | 1453.11 | 19199751 400000 |
| bench_arrays | LLVM O1 | 44.55 | 28.15 | 4544 | 46.35 | 19199751 400000 |
| bench_arrays | LLVM O2 | 67.29 | 27.22 | 5136 | 46.14 | 19199751 400000 |
| bench_arrays | LLVM O3 | 72.66 | 27.43 | 5216 | 45.09 | 19199751 400000 |
| bench_arrays | C baseline (gen 1.9 + cc 170.2) | 172.03 | 27.95 | 9160 | 62.72 | 19199751 400000 |
| bench_records | LLVM O0 | 2.20 | 29.89 | 3160 | 581.90 | 1059.3214849920394 2.44e-321 |
| bench_records | LLVM O1 | 8.26 | 28.87 | 2704 | 130.14 | 1059.3214849920394 2.44e-321 |
| bench_records | LLVM O2 | 9.36 | 28.71 | 2704 | 124.26 | 1059.3214849920394 2.44e-321 |
| bench_records | LLVM O3 | 9.37 | 27.00 | 2704 | 122.62 | 1059.3214849920394 2.44e-321 |
| bench_records | C baseline (gen 0.3 + cc 42.0) | 42.26 | 27.96 | 3576 | 135.24 | 1059.3214849920394 2.44e-321 |

### 3.4 既定コーパス 5 プログラム

実行時間 (ms):

| プログラム | C (`cc -O2`) | LLVM O0 | LLVM O1 | LLVM O2 | LLVM O3 | O2 / C |
|---|---:|---:|---:|---:|---:|---:|
| `array` | 1.08 | 1.18 | 1.08 | 1.11 | 1.20 | 1.03x |
| `array_compose` | 1.11 | 1.16 | 1.02 | 1.16 | 1.13 | 1.05x |
| `suspend_resume` | 0.97 | 1.03 | 1.07 | 0.95 | 0.97 | 0.98x |
| `core_numeric` | 0.89 | 0.92 | 0.84 | 0.84 | 0.90 | 0.94x |
| `unsigned` | 0.96 | 1.07 | 1.00 | 0.97 | 0.98 | 1.01x |

コンパイル時間 (ms):

| プログラム | C 生成+`cc -O2` (ms) | LLVM O0 | LLVM O1 | LLVM O2 | LLVM O3 | O2 / C |
|---|---:|---:|---:|---:|---:|---:|
| `array` | 1245.28 | 41.93 | 515.39 | 648.43 | 703.08 | 0.52x |
| `array_compose` | 3545.88 | 117.89 | 1726.39 | 2282.48 | 2358.29 | 0.64x |
| `suspend_resume` | 3340.41 | 114.04 | 1569.33 | 1949.32 | 2030.48 | 0.58x |
| `core_numeric` | 44.74 | 7.78 | 6.95 | 6.88 | 7.04 | 0.15x |
| `unsigned` | 652.38 | 19.66 | 238.51 | 302.53 | 322.06 | 0.46x |

全列（コンパイル / リンク / オブジェクトサイズ / 実行時間 / 出力）:

| Program | Backend | LIR→object (ms) | Link (ms) | Object (B) | Exec (ms) | Result |
|---|---|---:|---:|---:|---:|---|
| array | LLVM O0 | 41.93 | 29.24 | 146128 | 1.18 | ok |
| array | LLVM O1 | 515.39 | 28.86 | 120792 | 1.08 | ok |
| array | LLVM O2 | 648.43 | 28.08 | 131544 | 1.11 | ok |
| array | LLVM O3 | 703.08 | 30.22 | 134024 | 1.20 | ok |
| array | C baseline (gen 12.7 + cc 1232.6) | 1245.28 | 27.24 | 109112 | 1.08 | ok |
| array_compose | LLVM O0 | 117.89 | 30.14 | 298992 | 1.16 | ok |
| array_compose | LLVM O1 | 1726.39 | 28.78 | 420752 | 1.02 | ok |
| array_compose | LLVM O2 | 2282.48 | 29.40 | 422920 | 1.16 | ok |
| array_compose | LLVM O3 | 2358.29 | 29.21 | 452536 | 1.13 | ok |
| array_compose | C baseline (gen 41.7 + cc 3504.2) | 3545.88 | 29.19 | 318288 | 1.11 | ok |
| suspend_resume | LLVM O0 | 114.04 | 30.60 | 286144 | 1.03 | ok |
| suspend_resume | LLVM O1 | 1569.33 | 30.29 | 396328 | 1.07 | ok |
| suspend_resume | LLVM O2 | 1949.32 | 29.49 | 395232 | 0.95 | ok |
| suspend_resume | LLVM O3 | 2030.48 | 31.19 | 424624 | 0.97 | ok |
| suspend_resume | C baseline (gen 40.7 + cc 3299.7) | 3340.41 | 30.19 | 306080 | 0.97 | ok |
| core_numeric | LLVM O0 | 7.78 | 27.67 | 24040 | 0.92 | ok |
| core_numeric | LLVM O1 | 6.95 | 28.65 | 976 | 0.84 | ok |
| core_numeric | LLVM O2 | 6.88 | 27.86 | 976 | 0.84 | ok |
| core_numeric | LLVM O3 | 7.04 | 28.51 | 976 | 0.90 | ok |
| core_numeric | C baseline (gen 2.2 + cc 42.5) | 44.74 | 28.78 | 2712 | 0.89 | ok |
| unsigned | LLVM O0 | 19.66 | 27.36 | 58624 | 1.07 | ok |
| unsigned | LLVM O1 | 238.51 | 27.96 | 71128 | 1.00 | ok |
| unsigned | LLVM O2 | 302.53 | 27.34 | 71536 | 0.97 | ok |
| unsigned | LLVM O3 | 322.06 | 27.34 | 73000 | 0.98 | ok |
| unsigned | C baseline (gen 7.0 + cc 645.4) | 652.38 | 26.82 | 68936 | 0.96 | ok |

### 3.5 C 比幾何平均

#### 計算集約ワークロード

| Backend | Compile / C | Exec / C |
|---|---:|---:|
| LLVM O0 | 0.05x | 11.42x |
| LLVM O1 | 0.22x | 0.96x |
| LLVM O2 | 0.28x | 0.81x |
| LLVM O3 | 0.31x | 0.80x |

#### コーパス 5 プログラム（起動時間支配。コンパイル時間・サイズの参考）

| Backend | Compile / C | Exec / C |
|---|---:|---:|
| LLVM O0 | 0.05x | 1.07x |
| LLVM O1 | 0.35x | 1.00x |
| LLVM O2 | 0.43x | 1.00x |
| LLVM O3 | 0.45x | 1.03x |

### 3.6 分析

- **修正後の性能**: `ArraySet` の高速経路修正、共有 `OwnedAppends`、文字列補間のスタック化により、計算集約 8 ワークロードの C 比実行時間幾何平均は LLVM O2 で **0.81x**（O1 0.96x、O3 0.80x）、コンパイルは **0.28x** となった。`string_append` は C 97.89 ms / LLVM O2 97.51 ms（1.00x）、`matmul` は C 104.06 ms / LLVM O2 109.07 ms（1.05x）と同等。
- **ArraySet の IR 確認**: `array_set_uses_the_owned_fast_path` により、`Array.set` が `emela_rt_array_owned_at` の高速分岐を実際に生成することを検証済み。`array_pipeline` は 0.53x、`bench_arrays` は 0.74x（C 62.72 ms / O2 46.14 ms）、`bench_loops` は 0.36x で C より速い。
- **残差**: `records3` は LLVM O2 87.99 ms / C 77.81 ms（1.13x、O1 は 77.70 ms で C と同等）、`tree` は 87.53 ms / C 73.89 ms（1.18x）、`bench_records` は 124.26 ms / C 135.24 ms（0.92x）。`OptLevel::None` はインライン化が行われないため実行時間が大きく（単純なループでは C の数十倍）、コンパイル最速（C 比 0.05x）との折り合いは O1 以上で取る。O0 は未使用シム削除と `globaldce` により小規模プログラムのオブジェクトサイズを削減している。

## 4. 検証

- `cargo fmt --all --check`: 通過
- `cargo check --workspace --all-targets`: 通過（警告ゼロ）
- 全ワークスペースクレートのテスト: 通過（tmpfs 容量制限のため、デバッグ情報なし・`--no-fail-fast --test-threads=4` で分割実行。`emela-codegen-llvm` の **376/376** コーパスパリティ（188 プログラム × `OptLevel::None` / `Default`、`EMELA_LEAK_CHECK=1`）と追加テスト、`emela-codegen-c` の 207/207 実行テスト・スナップショット・`values`・`sra`、`emela-codegen-wasm` の 194 テスト、`emela-lir` の 138 + 300 テストと doctest、`emela-runtime-c` の 3 テスト等、全件成功）
- 追加テスト: `exported_functions_across_the_c_boundary`、`external_string_with_nul_defects_without_converting_a_result`、`external_host_boundary_types_round_trip`、`array_set_uses_the_owned_fast_path`、`concatenation_uses_a_stack_slot`、`measurement_build_reports_fast_path_and_concat_allocations`、`test_runner_protocol_and_entry_tests`、`compile_with_options_honors_the_opt_level`、E2 の `inline_array_elements_round_trip_and_agree_with_the_boxed_form` / `inline_array_elements_runtime_operations_agree` / `inline_array_elements_allocate_no_object_per_element` / `inline_array_elements_use_the_shared_runtime_contract` / `inline_array_elements_work_when_the_element_type_is_boxed_elsewhere`、`rt_shims::tests::shims_ir_matches_the_runtime_abi`、`abi::tests::allocator_guard_constants_match_the_runtime`、`abi::tests::the_array_descriptor_contract_matches_the_runtime` がすべて通過
- ベンチマーク 13 プログラム（計算集約 8 + コーパス 5）× 5 バックエンド = 65 構成すべてで出力・終了コードが C 基準と一致（`EMELA_LEAK_CHECK=1`）

## 5. 残る制約と今後の課題

- **生成 IR の `!prof` / TBAA / `!invariant.load`**: `rt_shims.ll` のホットパスには `!prof` があるが、LIR 生成分岐・ストアへの付与は未実施。O2 は `cold` 属性で低速経路を分離しており、現状の差は測定誤差内と判断した。
- **固定 C ランタイム**: `emela_runtime.c` は C 資産のまま共有しており、LLVM 単体での ThinLTO / bitcode 化は対象外。
- **デバッグ情報 (DWARF)**: 未実装。
- **CLI `--target` 統合**: 観測可能な仕様変更になるため本再設計の対象外（別タスクで proposal が必要）。
