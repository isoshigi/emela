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
- **`emela-lir`**: Core → `RefCounted` LIR の共通準備、Layer 6 `Values` 解析、到達性解析、`OwnedAppends` 解析を共有する。`Values` の LLVM 用境界条件（scheduler・roots・suspends 結果・`can_produce_agg`・呼び出し引数伝播）も `Options::llvm(roots, scheduler)` に統合し、`emela-codegen-llvm/src/nir/values.rs` は共有 `Layout` を専用 `Agg` 表へ変換する薄いアダプタのみとした。
- **`emela-codegen-llvm`**: 旧 `emela-nir` / `emela-codegen-cranelift` / `emela-codegen-native` を撤去し、LIR からモジュール内の専用 SSA 中間表現 (`src/nir/`) を経て LLVM IR を直接生成する。ホットパス（RC・alloc・配列・tag・unique・cons・bytes・const・符号付き除算/剰余・符号拡張・浮動小数点 floor 等）は `src/rt_shims.ll` の LLVM IR として出力し、低速パスのみ `emela_runtime.c` の外部関数を呼ぶ。未使用シムは出力せず、`OptLevel::None` では `globaldce` のみ通して未参照の private シム・内部関数を落とす。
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
| `matmul` | 97.65 | 7823.06 | 233.32 | 107.24 | 108.97 | 1.10x |
| `records3` | 76.80 | 412.06 | 76.92 | 86.13 | 85.63 | 1.12x |
| `string_append` | 94.61 | 101.93 | 94.85 | 95.79 | 94.43 | 1.01x |
| `array_pipeline` | 102.57 | 3899.25 | 59.49 | 55.66 | 54.91 | 0.54x |
| `tree` | 73.59 | 233.13 | 78.51 | 78.46 | 81.90 | 1.07x |
| `bench_loops` | 90.21 | 4974.34 | 62.42 | 32.91 | 32.97 | 0.36x |
| `bench_arrays` | 63.42 | 1388.55 | 48.29 | 50.37 | 48.25 | 0.79x |
| `bench_records` | 135.65 | 531.96 | 125.61 | 123.75 | 124.73 | 0.91x |

### 3.3 計算集約ワークロードのコンパイル時間

C 列は C ソース生成 + `cc -O2 -c`、LLVM 列は同じ準備済み LIR からの `emit`:

| プログラム | C 生成+`cc -O2` (ms) | LLVM O0 (ms) | LLVM O1 (ms) | LLVM O2 (ms) | LLVM O3 (ms) | O2 / C |
|---|---:|---:|---:|---:|---:|---:|
| `matmul` | 127.04 | 6.66 | 36.34 | 51.70 | 51.87 | 0.41x |
| `records3` | 43.80 | 2.42 | 9.06 | 10.91 | 11.00 | 0.25x |
| `string_append` | 38.11 | 1.93 | 6.05 | 6.74 | 6.78 | 0.18x |
| `array_pipeline` | 158.09 | 6.84 | 40.11 | 57.25 | 60.46 | 0.36x |
| `tree` | 63.70 | 3.06 | 12.48 | 13.80 | 14.27 | 0.22x |
| `bench_loops` | 39.02 | 2.20 | 10.92 | 16.57 | 20.66 | 0.42x |
| `bench_arrays` | 169.36 | 7.18 | 43.42 | 62.53 | 65.51 | 0.37x |
| `bench_records` | 41.57 | 2.33 | 8.75 | 10.50 | 10.19 | 0.25x |

全列（コンパイル / リンク / オブジェクトサイズ / 実行時間 / 出力）:

| Program | Backend | LIR→object (ms) | Link (ms) | Object (B) | Exec (ms) | Result |
|---|---|---:|---:|---:|---:|---|
| matmul | LLVM O0 | 6.66 | 32.04 | 26192 | 7823.06 | 720 19828695834.0 |
| matmul | LLVM O1 | 36.34 | 27.38 | 5248 | 233.32 | 720 19828695834.0 |
| matmul | LLVM O2 | 51.70 | 28.10 | 6632 | 107.24 | 720 19828695834.0 |
| matmul | LLVM O3 | 51.87 | 26.20 | 6720 | 108.97 | 720 19828695834.0 |
| matmul | C baseline (gen 1.3 + cc 125.7) | 127.04 | 25.11 | 6880 | 97.65 | 720 19828695834.0 |
| records3 | LLVM O0 | 2.42 | 26.61 | 4504 | 412.06 | 1.4066724797209735 0.0 0.0 0.0 |
| records3 | LLVM O1 | 9.06 | 29.46 | 3840 | 76.92 | 1.4066724797209735 0.0 0.0 0.0 |
| records3 | LLVM O2 | 10.91 | 28.83 | 4000 | 86.13 | 1.4066724797209735 0.0 0.0 0.0 |
| records3 | LLVM O3 | 11.00 | 26.76 | 4040 | 85.63 | 1.4066724797209735 0.0 0.0 0.0 |
| records3 | C baseline (gen 0.4 + cc 43.4) | 43.80 | 26.06 | 4224 | 76.80 | 1.4066724797209735 0.0 0.0 0.0 |
| string_append | LLVM O0 | 1.93 | 26.64 | 2744 | 101.93 | 10000000 |
| string_append | LLVM O1 | 6.05 | 27.30 | 2320 | 94.85 | 10000000 |
| string_append | LLVM O2 | 6.74 | 29.72 | 2384 | 95.79 | 10000000 |
| string_append | LLVM O3 | 6.78 | 26.96 | 2416 | 94.43 | 10000000 |
| string_append | C baseline (gen 0.2 + cc 37.9) | 38.11 | 27.10 | 3232 | 94.61 | 10000000 |
| array_pipeline | LLVM O0 | 6.84 | 30.22 | 31488 | 3899.25 | -1043469427 1000000 |
| array_pipeline | LLVM O1 | 40.11 | 27.72 | 4432 | 59.49 | -1043469427 1000000 |
| array_pipeline | LLVM O2 | 57.25 | 26.32 | 4992 | 55.66 | -1043469427 1000000 |
| array_pipeline | LLVM O3 | 60.46 | 28.05 | 4936 | 54.91 | -1043469427 1000000 |
| array_pipeline | C baseline (gen 1.6 + cc 156.5) | 158.09 | 27.70 | 8544 | 102.57 | -1043469427 1000000 |
| tree | LLVM O0 | 3.06 | 28.66 | 5000 | 233.13 | 589190000 |
| tree | LLVM O1 | 12.48 | 28.82 | 3464 | 78.51 | 589190000 |
| tree | LLVM O2 | 13.80 | 26.40 | 3464 | 78.46 | 589190000 |
| tree | LLVM O3 | 14.27 | 28.88 | 3488 | 81.90 | 589190000 |
| tree | C baseline (gen 0.4 + cc 63.3) | 63.70 | 27.50 | 5656 | 73.59 | 589190000 |
| bench_loops | LLVM O0 | 2.20 | 28.34 | 2232 | 4974.34 | 1361012372 |
| bench_loops | LLVM O1 | 10.92 | 25.33 | 1680 | 62.42 | 1361012372 |
| bench_loops | LLVM O2 | 16.57 | 27.51 | 2392 | 32.91 | 1361012372 |
| bench_loops | LLVM O3 | 20.66 | 25.99 | 2360 | 32.97 | 1361012372 |
| bench_loops | C baseline (gen 0.3 + cc 38.8) | 39.02 | 25.70 | 2592 | 90.21 | 1361012372 |
| bench_arrays | LLVM O0 | 7.18 | 26.36 | 32184 | 1388.55 | 19199751 400000 |
| bench_arrays | LLVM O1 | 43.42 | 30.98 | 4976 | 48.29 | 19199751 400000 |
| bench_arrays | LLVM O2 | 62.53 | 31.31 | 5568 | 50.37 | 19199751 400000 |
| bench_arrays | LLVM O3 | 65.51 | 28.95 | 5576 | 48.25 | 19199751 400000 |
| bench_arrays | C baseline (gen 1.7 + cc 167.6) | 169.36 | 27.11 | 9160 | 63.42 | 19199751 400000 |
| bench_records | LLVM O0 | 2.33 | 27.54 | 4000 | 531.96 | 1059.3214849920394 2.44e-321 |
| bench_records | LLVM O1 | 8.75 | 28.41 | 3328 | 125.61 | 1059.3214849920394 2.44e-321 |
| bench_records | LLVM O2 | 10.50 | 28.72 | 3312 | 123.75 | 1059.3214849920394 2.44e-321 |
| bench_records | LLVM O3 | 10.19 | 28.98 | 3352 | 124.73 | 1059.3214849920394 2.44e-321 |
| bench_records | C baseline (gen 0.3 + cc 41.3) | 41.57 | 27.41 | 3576 | 135.65 | 1059.3214849920394 2.44e-321 |

### 3.4 既定コーパス 5 プログラム

実行時間 (ms):

| プログラム | C (`cc -O2`) | LLVM O0 | LLVM O1 | LLVM O2 | LLVM O3 | O2 / C |
|---|---:|---:|---:|---:|---:|---:|
| `array` | 1.03 | 1.32 | 1.20 | 1.09 | 1.19 | 1.06x |
| `array_compose` | 1.15 | 1.15 | 1.05 | 1.06 | 1.17 | 0.92x |
| `suspend_resume` | 1.08 | 1.20 | 0.94 | 1.02 | 1.07 | 0.94x |
| `core_numeric` | 0.87 | 1.09 | 0.86 | 0.92 | 0.95 | 1.06x |
| `unsigned` | 0.92 | 1.07 | 1.08 | 1.00 | 1.02 | 1.09x |

コンパイル時間 (ms):

| プログラム | C 生成+`cc -O2` (ms) | LLVM O0 | LLVM O1 | LLVM O2 | LLVM O3 | O2 / C |
|---|---:|---:|---:|---:|---:|---:|
| `array` | 1301.42 | 42.10 | 536.55 | 646.58 | 704.74 | 0.50x |
| `array_compose` | 3666.99 | 125.89 | 1773.21 | 2172.87 | 2264.67 | 0.59x |
| `suspend_resume` | 3222.46 | 119.93 | 1558.04 | 1874.14 | 1945.66 | 0.58x |
| `core_numeric` | 44.81 | 8.11 | 7.24 | 7.34 | 7.42 | 0.16x |
| `unsigned` | 665.78 | 19.61 | 233.79 | 299.49 | 307.45 | 0.45x |

全列（コンパイル / リンク / オブジェクトサイズ / 実行時間 / 出力）:

| Program | Backend | LIR→object (ms) | Link (ms) | Object (B) | Exec (ms) | Result |
|---|---|---:|---:|---:|---:|---|
| array | LLVM O0 | 42.10 | 29.37 | 149992 | 1.32 | ok |
| array | LLVM O1 | 536.55 | 29.54 | 144112 | 1.20 | ok |
| array | LLVM O2 | 646.58 | 29.81 | 140008 | 1.09 | ok |
| array | LLVM O3 | 704.74 | 28.79 | 142976 | 1.19 | ok |
| array | C baseline (gen 13.0 + cc 1288.4) | 1301.42 | 29.86 | 109112 | 1.03 | ok |
| array_compose | LLVM O0 | 125.89 | 31.82 | 303248 | 1.15 | ok |
| array_compose | LLVM O1 | 1773.21 | 29.63 | 396456 | 1.05 | ok |
| array_compose | LLVM O2 | 2172.87 | 30.41 | 388288 | 1.06 | ok |
| array_compose | LLVM O3 | 2264.67 | 29.15 | 404328 | 1.17 | ok |
| array_compose | C baseline (gen 43.0 + cc 3624.0) | 3666.99 | 29.84 | 318288 | 1.15 | ok |
| suspend_resume | LLVM O0 | 119.93 | 28.23 | 287136 | 1.20 | ok |
| suspend_resume | LLVM O1 | 1558.04 | 30.58 | 365672 | 0.94 | ok |
| suspend_resume | LLVM O2 | 1874.14 | 27.93 | 358296 | 1.02 | ok |
| suspend_resume | LLVM O3 | 1945.66 | 29.30 | 376096 | 1.07 | ok |
| suspend_resume | C baseline (gen 38.2 + cc 3184.2) | 3222.46 | 29.47 | 306080 | 1.08 | ok |
| core_numeric | LLVM O0 | 8.11 | 28.32 | 25976 | 1.09 | ok |
| core_numeric | LLVM O1 | 7.24 | 26.32 | 976 | 0.86 | ok |
| core_numeric | LLVM O2 | 7.34 | 28.58 | 976 | 0.92 | ok |
| core_numeric | LLVM O3 | 7.42 | 27.60 | 976 | 0.95 | ok |
| core_numeric | C baseline (gen 2.4 + cc 42.4) | 44.81 | 26.64 | 2712 | 0.87 | ok |
| unsigned | LLVM O0 | 19.61 | 28.22 | 61952 | 1.07 | ok |
| unsigned | LLVM O1 | 233.79 | 27.49 | 74424 | 1.08 | ok |
| unsigned | LLVM O2 | 299.49 | 29.47 | 73440 | 1.00 | ok |
| unsigned | LLVM O3 | 307.45 | 27.63 | 75088 | 1.02 | ok |
| unsigned | C baseline (gen 6.5 + cc 659.2) | 665.78 | 28.89 | 68936 | 0.92 | ok |

### 3.5 C 比幾何平均

#### 計算集約ワークロード

| Backend | Compile / C | Exec / C |
|---|---:|---:|
| LLVM O0 | 0.05x | 11.29x |
| LLVM O1 | 0.23x | 0.96x |
| LLVM O2 | 0.29x | 0.81x |
| LLVM O3 | 0.31x | 0.81x |

#### コーパス 5 プログラム（起動時間支配。コンパイル時間・サイズの参考）

| Backend | Compile / C | Exec / C |
|---|---:|---:|
| LLVM O0 | 0.05x | 1.16x |
| LLVM O1 | 0.35x | 1.02x |
| LLVM O2 | 0.42x | 1.01x |
| LLVM O3 | 0.43x | 1.07x |

### 3.6 分析

- **複数の不具合修正後の性能**: `ArraySet` の高速経路修正と共有 `OwnedAppends` により、計算集約 8 ワークロードの C 比実行時間幾何平均は LLVM O2 で **0.81x**（O1 0.96x、O3 0.81x）、コンパイルは **0.29x** となった。`string_append` は C 94.61 ms / LLVM O2 95.79 ms（1.01x）、`matmul` は C 97.65 ms / LLVM O2 107.24 ms（1.10x）と同等。
- **ArraySet の IR 確認**: `array_set_uses_the_owned_fast_path` により、`Array.set` が `emela_rt_array_owned_at` の高速分岐を実際に生成することを検証済み。`matmul` の O2 は C とほぼ同等、`array_pipeline` は 0.54x、`bench_arrays` は 0.79x で C より速い。
- **残差**: `records3` は LLVM O2 86.13 ms / C 76.80 ms（1.12x、O1 は 76.92 ms で C と同等）、`tree` は 78.46 ms / C 73.59 ms（1.07x）。`OptLevel::None` はインライン化が行われないため実行時間が大きく（単純なループでは C の数十倍）、コンパイル最速（C 比 0.05x）との折り合いは O1 以上で取る。O0 は未使用シム削除と `globaldce` により小規模プログラムのオブジェクトサイズを削減している。

## 4. 検証

- `cargo fmt --all --check`: 通過
- `cargo check --workspace`: 通過
- 全ワークスペースクレートのテスト: 通過（tmpfs 容量制限のため、デバッグ情報なし・`--no-fail-fast --test-threads=4` で 2 回に分けて実行。`emela-codegen-llvm` の **376/376** コーパスパリティ（188 プログラム × `OptLevel::None` / `Default`、`EMELA_LEAK_CHECK=1`）、`emela-codegen-c` の 207 + 512 テスト、`emela-lir` の 134 + 300 テスト、`emela-driver` の 386 + 512 + 201 + 97 + 131 テスト等、全件成功）
- 追加テスト: `exported_functions_across_the_c_boundary`、`external_string_with_nul_defects_without_converting_a_result`、`external_host_boundary_types_round_trip`、`array_set_uses_the_owned_fast_path`、`test_runner_protocol_and_entry_tests`、`compile_with_options_honors_the_opt_level`、`rt_shims::tests::shims_ir_matches_the_runtime_abi` がすべて通過
- ベンチマーク 13 プログラム（計算集約 8 + コーパス 5）× 5 バックエンド = 65 構成すべてで出力・終了コードが C 基準と一致（`EMELA_LEAK_CHECK=1`）

## 5. 残る制約と今後の課題

- **内部 SSA 中間表現 (`emela-codegen-llvm/src/nir/`)**: 旧 `emela-nir` クレートを撤去し、LLVM 専用の内部 SSA ビルダー（約 6,000 行、生の `u32` ID エイリアスと `em_nrt_*` 文字列カタログ）として残している。設計書・README・本稿では「内部 SSA 中間表現を経由する」と正確に記述した。ID の newtype 化・ランタイム関数カタログの enum 化は今後の整理課題。
- **配列要素インライン集約 (E2)**: 共有解析 `all_scalar` は存在するが、LLVM / C の配列要素は 1 ワード（`em_word`）のまま。ランタイム記述子・組み込み操作・C バックエンドとの相互契約を同時に変える必要があり、`Options::llvm.inline_array_elements` は `false` としている。
- **生成 IR の `!prof` / TBAA / `!invariant.load`**: `rt_shims.ll` のホットパスには `!prof` があるが、LIR 生成分岐・ストアへの付与は未実施。O2 は `cold` 属性で低速経路を分離しており、現状の差は測定誤差内と判断した。
- **`RuntimeOp::Concat` の一時配列**: 文字列補間ごとに一時配列をヒープ確保・解放している（C バックエンドはスタック配列）。将来的にスタック確保へ置き換える余地がある。
- **`emela_rt_alloc` と計測ガード**: LLVM IR シムは常にビンポップする実装で、`emela_runtime.h` の `EM_ASAN` / `EMELA_ALLOC_STATS` ガードを持たない。将来 ASan や統計計測を LLVM 側で行う場合は注意が必要。
- **固定 C ランタイム**: `emela_runtime.c` は C 資産のまま共有しており、LLVM 単体での ThinLTO / bitcode 化は対象外。
- **デバッグ情報 (DWARF)**: 未実装。
- **CLI `--target` 統合**: 観測可能な仕様変更になるため本再設計の対象外（別タスクで proposal が必要）。
