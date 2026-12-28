# ネイティブ LLVM バックエンド再設計・構造整理計画

作業ブランチ: `pre-impl/project-binary-native`  
関連ドキュメント: [`docs/optimization.md`](optimization.md), [`docs/backend-evaluation.md`](backend-evaluation.md)

## 1. 趣旨と背景

`pre-impl/project-binary-native` の初期評価（[`docs/backend-evaluation.md`](backend-evaluation.md)）では、LLVM と Cranelift の両方を共通の下位 IR (`emela-nir`) から駆動する構成を検証し、全コーパスでのパリティ動作を確認した。一方で、設計と性能の両面から以下の 3 つの構造的な課題が明らかになった。

1. **`emela-codegen-native` の共有形式の歪み**
   - Core → `RefCounted` LIR 準備 (`prepare.rs`) が `emela-codegen-c` のパイプラインと二重管理になっており、`emela_runtime.{c,h}` / `emela.h` や `check::unsupported` を `emela-codegen-c` から逆転依存で借用している。
   - 本来 `emela-driver` 側の責務である `cc` リンク処理や、`emela-syntax` / `emela-resolve` / `emela-types` / `tempfile` を通常依存へ引き込む `testkit` がライブラリクレートに混在している。
   - `emela-nir::lower` の内部で最適化パス (`opt::optimize`) が無条件に実行され、`emela-core` / `emela-lir` が持つ「変換と最適化の分離・`Options`/`Stats` による制御・`opt_diff` 検証」の規律から外れている。

2. **`emela-nir` と `emela-lir` の設計乖離と二重 IR のコスト**
   - `emela-lir` の `la_arena` 型付き ID・`Stage`・公開 `opt/` パイプラインと異なり、`emela-nir` は生 `u32` ID、`Stage` のない非 SSA / SSA 兼務型、`em_nrt_*` 外部関数名の文字列マッチでランタイムレイアウトを後段展開する二段階構造になっている。
   - Layer 6 の by-value 表現選択 (`Values`) が `emela-codegen-c/src/layout.rs`、`emela-codegen-wasm/src/emit/values.rs`、`emela-nir/src/values.rs` の 3 箇所に重複している。

3. **LLVM バックエンドの性能ボトルネック**
   - `emela_runtime.h` では `static inline` であるホットパス（`em_nrt_array_load_unchecked`, `em_nrt_array_size`, `em_nrt_array_get_or`, `em_nrt_array_owned_at`, `em_nrt_array_own`, `em_nrt_tag`, `em_nrt_unique`, `em_nrt_closure_fn`, `em_nrt_cons*`, `em_nrt_bytes_get_or`, `em_nrt_const_enter_pair`, `em_nrt_i32_to_i64` 等）が依然として外部関数呼び出しのまま残っている。
   - `Builtin::ArraySet` の lowering で分岐前に `em_array_set` を無条件に呼んでしまう不具合がある。
   - 全グローバルが非 `constant`（`em_desc` の定数畳み込み不可）、全 `Store` が `align 1`、RC の `em_nrt_sel_dummy` への無条件 store、ポインタ比較の不要な `ptrtoint`、`inbounds` / 関数属性（`nounwind`, `noalias`, `noreturn`, `cold` 等）の欠如により、LLVM の最適化（定数畳み込み・LICM・エイリアス解析・自動ベクトル化）が強く阻害されている。
   - Cranelift の ABI 制約に合わせて by-value 集約が 2 リーフまでに制限 (`MAX_AGG_LEAVES = 2`) されており、3 フィールド以上のレコードや配列要素インライン化、文字列の `em_string_append_owned` 最適化も欠落している。

### 方針決定

上記を解決するため、以下の基本方針で構造整理と再設計を行う。

- **ネイティブバイナリバックエンドは LLVM に一本化する**: dev 実行の高速ビルドは LLVM の最適化オフ (`OptLevel::None`) や JS / WASM バックエンドで賄い、必要になれば将来 `emela-lir` 上のインタプリタを独立して追加できる余地を残す。
- **中間 IR `emela-nir` と `emela-codegen-cranelift` / `emela-codegen-native` を本ブランチから撤去する**: `emela-lir` から直接 LLVM IR を生成することで、IR の二重保守と Cranelift 由来の制約を排除する（旧実装は git 履歴および派生ブランチに残す）。
- **C / WASM を含む既存バックエンドも整理し、共通部分を `emela-lir` と `emela-runtime-c` へ集約する**: 本ブランチは `pre-impl` のため、既存バックエンドの構造改善も含めてクリーンな依存関係を作る。
- **固定 C ランタイムは二層で扱う**:
  - `emela_runtime.h` の **ホットパス（`static inline` 群）は LLVM IR として直接出力**し、`emela_native_rt.c` シムを廃止する。
  - OS / libc ABI 依存が大きい **本体ランタイム（`emela_runtime.c`, `emela_unicode*.c`, `emela.h`）は C 資産のまま独立クレート `emela-runtime-c` に切り出し**、C バックエンドと LLVM バックエンドから対等に共有する。

---

## 2. 目標アーキテクチャ

```text
Core IR
  ↓
emela-lir (Stage::Flow → Stage::RefCounted)
  ├─ Core → RefCounted LIR の共通準備パイプライン（モノモルフ化・ルート解決・検証・prune）
  ├─ 共有解析 `analysis::values`（Layer 6 by-value 表現選択：WASM / C / LLVM 共通）
  ├─ 共有 Heap IR 最適化・解析（`String.append` + `Drop` の owned 追記、小関数 inline 判定 等）
  │
  ├──→ emela-codegen-wasm   （LIR → WASM：共有準備・Values 解析を利用）
  ├──→ emela-codegen-c      （LIR → C11：共有準備・Values 解析・emela-runtime-c を利用）
  └──→ emela-codegen-llvm   （LIR → LLVM IR を直接生成）
         ・LIR の型・構造化制御・任意リーフ数 by-value 集約・配列要素インライン化を直接反映
         ・RC / alloc / 配列 / tag / unique / cons / bytes / const 等のホットパスを LLVM IR 直接出力
         ・`constant` グローバル、`align`、`inbounds`、属性群 (`nounwind`/`noalias`/`noreturn`/`cold`) を付与

emela-runtime-c（`emela-codegen-c` から独立させた共有ランタイム資産クレート）
  ・`emela_runtime.c` / `emela_unicode.c` / `emela_unicode_tables.c` / `emela_runtime.h` / `emela.h`
  ・ネイティブ境界チェック (`check::unsupported`) と共通 ABI 定数
  ・`emela-codegen-c` / `emela-codegen-llvm` / `emela-driver` が対等に依存

emela-driver
  ・バックエンド選択・リンク処理（`cc` 呼び出し）・パリティテスト
  ・`CoreNative`（`Target::Native` / CLI 配線、`main.o` / `main.bc`、ThinLTO とオブジェクトフォールバック）
  ・共有プロファイルシンボルと `emela compiler` / `emela doctor` の出力
```

### クレート構成の変更

| クレート | 扱い | 責務 |
|---|---|---|
| `emela-runtime-c` | **新設** | 固定 C ランタイム資産 (`RUNTIME_C`, `RUNTIME_H`, `EMELA_H`, `BUNDLED_DIR`)、ネイティブ境界チェック、ランタイム ABI 定数、`Agg -> Any` view ボックス |
| `emela-lir` | **拡張** | Core → `RefCounted` LIR 共通準備、Layer 6 共有 `Values` 解析、Heap IR 共通最適化・解析、共有プロファイルシンボル |
| `emela-codegen-c` | **整理** | `emela-runtime-c` と `emela-lir` の共通処理へ切替（C11 出力。ネイティブ配線後は C 回帰テスト用に保持） |
| `emela-codegen-wasm` | **整理** | `emela-lir` の共有 `Values` 解析・準備パイプラインへ切替 |
| `emela-codegen-llvm` | **再実装** | `Stage::RefCounted` LIR → LLVM IR 直接 lowering、ホットパス LLVM IR 直出力、メタデータ、ELF オブジェクト・ThinLTO bitcode 生成 |
| `emela-nir` | **削除** | 責務は `emela-lir`（共通解析）と `emela-codegen-llvm`（直接 lowering）へ吸収 |
| `emela-codegen-cranelift` | **削除** | LLVM 一本化に伴い撤去（派生ブランチに履歴保持） |
| `emela-codegen-native` | **削除** | 準備は `emela-lir`、ランタイム資産は `emela-runtime-c`、リンクは `emela-driver`、テスト補助は `dev-dependencies` / テストコードへ分離 |
| `emela-backend-bench` | **更新** | C vs LLVM (`O0`/`O1`/`O2`/`O3`) の実ワークロード計測ハーネスへ刷新 |

---

## 3. 作業内容（3 ステップ）

### Step 1: 土台と既存バックエンドの共通化

既存バックエンド（C / WASM）を壊さずに、共通基盤を正しい層へ集約する。

1. **`crates/emela-runtime-c` の切り出し**
   - `crates/emela-codegen-c/src/` から `emela_runtime.c`, `emela_unicode.c`, `emela_unicode_tables.c`, `emela_runtime.h`, `emela.h` とネイティブ境界チェック (`check.rs`)、ランタイム ABI 定数（ヘッダ・スロットオフセット、記述子 `EM_KIND_*`、`EM_REPR_*`、`EM_HOST_*`、`EM_BIN_MAX` 等）を移動する。
   - `emela-codegen-c` は `emela-runtime-c` に依存し、既存公開定数 (`RUNTIME_C` 等) は互換再エクスポートする。

2. **`emela-lir` への共通準備パイプライン集約**
   - `emela-codegen-c/src/lib.rs`（および `emela-codegen-native/src/prepare.rs`）に重複している「エントリ／export ルート解決 → `emela_core::monomorphize_from` → `verify_monomorphic` → `emela_lir::from_core` → `to_heap_with_options` → `prune_functions`」を `emela-lir` の共通パイプライン API として整理する。
   - `emela-codegen-c`（可能なら `emela-codegen-wasm` も）からこの共通 API を使う形へ移行する。

3. **`emela-lir` への共有 Layer 6 `Values` 解析の引き上げ**
   - `emela-codegen-c/src/layout.rs` と `emela-codegen-wasm/src/emit/values.rs` に重複している by-value レコード／タプル適格性解析を、`emela-lir/src/analysis/values.rs` として一本化する。
   - バックエンド差（パディングの扱い、配列要素インライン化の有無、特定の境界除外ルール等）は設定構造体でパラメータ化し、C / WASM / LLVM の 3 バックエンドが同じ解析ロジックを共有する。

4. **Heap IR 共通最適化・解析の引き上げ（精査の上で実施）**
   - `emela-codegen-c/src/emit/mod.rs` の `owned_append`（`String.append(a, b)` 直後の `Drop(a)` 検出）や `inline_functions`（ループから呼ばれる小関数の判定）など、C 固有でない判定を `emela-lir` 側の共通解析／最適化へ寄せ、C と LLVM の両方で利用できるようにする。

5. **Step 1 検証ゲート**
   - `emela-lir`, `emela-codegen-c`, `emela-codegen-wasm`, `emela-driver` の全テスト通過を確認する（観測動作および既存バックエンドの回帰なし）。

---

### Step 2: LIR → LLVM IR 直接バックエンドの実装と旧クレート撤去

1. **旧クレートの撤去**
   - ワークスペースから `emela-nir`, `emela-codegen-cranelift`, `emela-codegen-native` を削除する。
   - リンクやテスト用の最小ヘルパは `emela-driver` 側および各クレートのテストコード（`dev-dependencies`）へ適切に分離し、ライブラリクレートの依存汚染をなくす。

2. **`emela-codegen-llvm` の LIR 直接 lowering**
   - `emela-lir::Module`（`Stage::RefCounted`）と共有 `Values` 解析を受け取り、直接 LLVM IR を構築して ELF オブジェクトを出力する。
   - 公開 API は `emela-codegen-c` と揃える（`compile` / `compile_with` / `compile_with_lir` / `compile_with_options`、`emit` / `emit_bitcode` / `emit_output`、`EmitOptions`、`LlvmOutput`、および `OptLevel::{None, Less, Default, Aggressive}`）。
   - LIR の構造化制御フロー（`If`, `Switch`, `Loop`/`Recur`, `Block`/`Break`, 失敗・defect エッジ）を直接 LLVM の基本ブロックへ展開する。
   - by-value 集約の 2 リーフ上限を撤廃し、任意リーフ数のスカラレコード／タプルを値渡し・値返し（および必要に応じた配列要素インライン化）できるようにする。
   - 記述子 (`em_desc`)・静的オブジェクト・文字列リテラル・定数セル (`em_const`)・スケジューラ表 (`em_sched`)・状態機械 (`_sm`/`_resume`)・`main`/export/テストランナー・`@external(c, ...)` ラッパーをすべて LLVM モジュール内に直接生成する。

3. **ホットパスの LLVM IR 直接生成（`emela_native_rt.c` 廃止）**
   - 以下のランタイム高速パスをすべて LLVM IR として直接出力し、外部シムへの呼び出しをゼロにする：
     - 参照カウント・割当: `em_dup`, `em_drop`, `em_drop_block`, `em_drop_shared`, `em_unique`, `em_alloc`, `em_alloc_in`, `em_cell_free`, `em_cell_drop`（低速パス `em_alloc_slow` / `em_free` / `em_free_block` のみ外部呼び出し）
     - 配列操作: `em_array_size`, `em_array_load_unchecked`, `em_array_store_unchecked`, `em_array_get_or`, `em_array_owned_at`, `em_array_own`, `em_range_size`、および `ArraySet` の fast/slow 適切な分岐（分岐前呼び出しバグの根絶）
     - オブジェクト・リスト・クロージャ・定数・算術: `em_tag`, `em_is_error`, `em_closure_fn`, `em_cons`, `em_cons_in`, `em_ev_set`, `em_host_get`, `em_bytes_get_or`, `em_const_enter` の `state == 2` 高速パス、`em_suspending`、符号付き除算・剰余 (`idiv`/`irem`/`ldiv`/`lrem`)、符号拡張 (`sext`)、`em_float_floor`
     - 文字列追記: `em_string_append_owned` 対応

4. **LLVM の最適化能力を引き出す IR 生成規律**
   - **不変グローバル**: `em_desc`、静的ヌル値コンストラクタ、静的クロージャ、文字列リテラルに `set_constant(true)` を設定し、`em_alloc` のサイズ・種別判定等をコンパイル時に定数畳み込みできるようにする。
   - **アライメント**: `align 1` 強制を廃止し、ヒープヘッダ・8 バイトスロット・配列要素には `align 8`（文字バイト列等のみ `align 1`）を正確に付与する。
   - **ポインタ・エイリアス**: `inbounds` GEP を使用し、ポインタ比較は不要な `ptrtoint` ではなく `icmp eq ptr` を使う。RC の `em_nrt_sel_dummy` 無条件 store を廃止し、通常の `o != NULL && rc != 0` 分岐と branch weights を出力してエイリアス解析・LICM・自動ベクトル化を阻害しないようにする。
   - **属性と浮動小数点契約**: 定義関数・ランタイム extern へ `nounwind`、`noalias`（アロケータ戻り値）、`noreturn` / `cold`（`em_unreachable`, `em_raise*`, slow path）、`readonly` / `willreturn`（純粋ヘルパ）、`inlinehint` を付与する。仕様のビット一致（`[docs/optimization.md]` の `-ffp-contract=off` 相当）を維持するため、FMA 融合を抑制する設定を確認・適用する。

5. **Step 2 検証ゲート**
   - `crates/emela-codegen-c/tests/programs/*.emel` の全コーパスで C バックエンドとの出力・終了コード一致（`EMELA_LEAK_CHECK=1` 込み）を達成する。
   - 全テストで LLVM の `Module::verify()`（最適化前後）および `OptLevel::None` / `Default` 両方のパリティを通す。

---

### Step 3: 実ワークロードでの性能検証とチューニング

1. **ベンチマークの刷新 (`emela-backend-bench`)**
   - 従来の 1 ms 未満のプログラム（プロセス起動時間が支配的）に加えて、[`docs/optimization.md`](optimization.md) の評価に準じた数十〜数百 ms 級の計算集約ワークロードを追加し、**C (`cc -O2`) vs LLVM (`O0` / `O1` / `O2` / `O3`)** でコンパイル時間・オブジェクトサイズ・実行時間を比較する：
     - 密行列積・配列要素ごとのループ（`array_loops` による SIMD 自動ベクトル化の確認）
     - 大規模 `Array` / `List` パイプラインと fold
     - レコード・タプル（2 リーフおよび 3 リーフ以上）の計算ループ
     - 赤黒木・式木・`Std.Map` 等の Perceus reuse ワークロード
     - ループ内文字列追記（`em_string_append_owned`）
     - 大規模モジュールでの `OptLevel::None` コンパイル時間・実行時間
     - `Array[Body]` の更新・fold による E2 配列要素インライン集約（`body_array`）

2. **生成 IR / アセンブリの分析とチューニング**
   - C バックエンドに劣るケースがあれば、生成 LLVM IR (`EMELA_LLVM_DUMP`) と機械語を確認し、TBAA / `!invariant.load` / ループメタデータ / インライン判定 / 配列要素インライン集約 (E2) 等を段階的に改善する。
   - 実装済み: 型付きビルダーメタデータ（構造的に低温な経路の `!prof`、粗い 5 区画 TBAA、`rt_shims.ll` の不変 descriptor ロードへの `!invariant.load`）、`EmitOptions::alloc_guard` による通常ビルドのガード畳み込み、`emit_bitcode` の ThinLTO モジュールサマリ、Clang 互換コンパイラでの `-flto=thin` リンクとオブジェクトフォールバック、共有プロファイルシンボル。
   - 最終的な計測結果と設計は [`docs/backend-evaluation.md`](backend-evaluation.md) および [`docs/optimization.md`](optimization.md) に反映する（§3 の数値表は後続の最終計測更新を待つ）。

---

## 4. 本作業の対象外（将来課題）

- **追加の CLI・仕様変更**: `CoreNative` の `Target::Native` と CLI への配線は本再設計で完了した。それを超える観測可能な CLI・言語仕様の変更は `emela-lang/spec` の proposal が必要なため、別タスクで扱う。
- **`emela_runtime.c` の Rust 化**: 固定 C ランタイムは C 資産のまま共有し、Clang 互換コンパイラではプログラムの ThinLTO bitcode と一緒に `-flto=thin` でリンクする。非 Clang または ThinLTO リンク失敗時は `main.o` のオブジェクトリンクへフォールバックする。ランタイム自体の Rust 化は将来課題。
- **LIR インタプリタ**: dev 実行の選択肢として将来 `emela-lir` 上に独立追加できる構成を維持するが、本作業では実装しない。
- **DWARF デバッグ情報出力**: プロファイリングビルドは ELF シンボルとフレームポインタで解決する。LLVM 生成関数の DWARF は別ステップで検討する。
