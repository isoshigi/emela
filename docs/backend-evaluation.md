# ネイティブ LLVM バックエンドの最終評価

対応 Issue: https://github.com/isoshigi/emela/issues/4  
作業ブランチ: `pre-impl/project-binary-native`（段階的再設計: `pre-impl/project-binary-native-step1` / `-step2` / `-step3`）

本稿は [`docs/native-llvm-redesign.md`](native-llvm-redesign.md) の Step 1〜3 を完了した時点の最終アーキテクチャと性能評価を記録する。旧 NIR / Cranelift 構成の途中評価は Step 1 時の版（git 履歴）に残し、ここでは直接 LIR → LLVM IR 構成のみを扱う。仕様・最適化の枠組みは [`docs/optimization.md`](optimization.md) を参照。

## 1. 最終アーキテクチャ（Step 1 + Step 2 + Step 3）

```text
Core IR
  ↓ モノモルフ化・LIR パス群（emela-core / emela-lir）
emela-lir (Stage::Flow → Stage::RefCounted)
  ├─ 共通準備パイプライン `prepare::prepare_with_check`
  ├─ 共有解析 `analysis::values`（Layer 6 by-value 表現選択）
  ├─ 共有解析 `analysis::reach`（到達性・host import）
  ├─ 共有解析 `analysis::owned_append`（String.append + Drop の追記）
  │
  ├──→ emela-codegen-wasm （LIR → WASM）
  ├──→ emela-codegen-c    （LIR → C11、共有解析・`emela-runtime-c` を利用）
  └──→ emela-codegen-llvm （LIR → 専用低レベル IR → LLVM IR → ELF オブジェクト）
         ・任意リーフ数の by-value 集約、構造化制御フローの直接展開
         ・ランタイムホットパスの LLVM IR 直接出力（外部シム廃止）
         ・`OptLevel::{None, Less, Default, Aggressive}`
                                   ↓ cc で固定 C ランタイムとリンク
                                実行ファイル
```

- **`emela-runtime-c`**（Step 1）: `emela_runtime.c` / `emela_unicode*.c` / `emela_runtime.h` / `emela.h`、ネイティブ境界チェック、ABI 定数を独立クレートに集約。`emela-codegen-c` / `emela-codegen-llvm` / `emela-driver` が対等に依存する。
- **`emela-lir`**（Step 1 + Step 3）: Core → `RefCounted` LIR の共通準備、Layer 6 `Values` 解析（`Options::c` / `wasm` / `llvm` でバックエンド差をパラメータ化）、到達性解析、および Step 3 で追加した `OwnedAppends` 解析を共有する。
- **`emela-codegen-llvm`**（Step 2）: 旧 `emela-nir` / `emela-codegen-cranelift` / `emela-codegen-native` を撤去し、LIR からモジュール内専用 IR を経て LLVM IR を直接生成する。`em_nrt_*` ホットパス（RC・alloc・配列・tag・unique・cons・bytes・const・符号付き除算/剰余・符号拡張・浮動小数点丸め等）は `rt_shims.ll` として LLVM IR で出力し、低速パスのみ `emela_runtime.c` の外部関数を呼ぶ。
- **LLVM IR 生成規律**（Step 2）: `em_desc` / 文字列リテラル / 静的オブジェクトは `constant`、ヒープヘッダ・8 バイトスロット・配列要素は `align 8`、GEP は `inbounds`、アロケータ戻り値に `noalias` / `nonnull`、低速・異常経路に `cold` / `noreturn`、`nounwind` を付与。FMA 融合は仕様のビット一致を保つ設定を維持する。`ArraySet` の分岐前 `em_array_set` 呼び出しバグは解消済み。
- **`emela-backend-bench`**（Step 3）: `programs/` に実ワークロードを収録し、`BENCH_PROGRAMS` でプログラム名（またはパス）を選択可能。既定では新規 8 プログラムと既存コーパス 5 プログラムの計 13 件を、**C (`cc -O2`) vs LLVM (`O0` / `O1` / `O2` / `O3`)** で比較する。

## 2. Step 3 の計測とチューニング

### 2.1 計測方法

`cargo run -p emela-backend-bench --release -- real` で、Core → 準備済み `RefCounted` LIR → ELF オブジェクト → 固定ランタイムとのリンク → 実行（`EMELA_LEAK_CHECK=1`）までを実パイプラインで計測する。コンパイル時間は 5 回の最良値、実行時間は 5 プロセスの中央値。全プログラムで C 基準と出力・終了コードが一致することを検証する（`.expected` のない新規ワークロードは C 基準との一致を検査）。

- 環境: Linux 7.3.11-300.fc45.x86_64 / AMD Ryzen 7 5700X（8C16T）/ gcc 16.2.1 / LLVM 23.1.8 / rustc 1.99.0。
- ホスト負荷により絶対値は変動する。Step 3 開始直後の計測は他プロセス負荷が高く、以下「チューニング前」の絶対値は同一計測内の比率の参考値である。最終表は負荷が落ち着いた時点の計測。

### 2.2 共有 `OwnedAppends` 解析（実装したチューニング）

旧 C バックエンドにあった `owned_append`（`String.append(a, b)` の直後に `Drop(a)` がある場合、追記が `a` を消費する）を `emela-lir::analysis::owned_append::OwnedAppends` へ引き上げ、C と LLVM の両方が同じ適格性判定を使うようにした。LLVM 側は `nir::lower` で該当ペアを 1 つの `em_string_append_owned` 呼び出しへ落とし、対になる `Drop` をスキップする。

- 根拠: `emela_runtime.c` の `em_string_append_owned` は `rc == 1` かつ容量が足りない場合に `realloc` で幾何増加するため、ループ内追記が線形時間になる。チューニング前の `string_append.emel` は LLVM O2 7.51 ms / C 1.52 ms（約 4.9 倍差、同一計測）で、LLVM は毎回 `em_string_append` により新規確保 + `em_drop` を行っていた。
- 効果: 同ワークロードの LLVM O2 が **0.95 ms / C 0.96 ms**（`EMELA_LEAK_CHECK=1`）となり差が解消した。
- 安全性: 2 文の間に `a` を観測する命令がないこと、`dst != a`、`b != a`、Perceus reuse 対象でないことを解析が検査する。376/376 のコーパスパリティおよび C / WASM / LIR の全テストで回帰なし。

### 2.3 IR / アセンブリ分析の結果（適用しなかった候補を含む）

`EMELA_LLVM_DUMP` と `objdump -d` で残差の大きかった `matmul` / `array_pipeline` / `records3` / `tree` を C 基準と比較した。

- **`ArraySet` ホットループ**: LLVM O2 は `emela_rt_array_owned_at` をインライン化し、`rc == 1` の高速経路をループアンスイッチ + 自動ベクトル化（`<2 x double>`）へ落とし、`rc != 1` 側のみ `em_array_set` を呼ぶ。C (`gcc -O2`) と同等の機械語構造になっており、追加の TBAA / `!llvm.loop` / `noalias` で有意差は見込めないため変更しなかった。`array_pipeline` と `tree` は O2 で C より速い。
- **3 リーフ by-value レコード (`records3`)**: Cranelift 由来の 2 リーフ上限は撤去済みで、`Vec3(Float, Float, Float)` は値渡し・値返しされる。O2 0.97 ms / C 0.95 ms とほぼ一致。
- **配列要素インライン集約 (E2 `all_scalar`)**: 共有解析 `all_scalar` と `Options::llvm.inline_array_elements` は存在するが、LLVM バックエンドは配列要素を現状すべて 1 ワード（`em_word`）で扱う。E2 を有効にするには C ランタイムの配列記述子・組み込み操作・C バックエンドとの相互契約を同時に変える必要があり、低リスクの範囲を超えるため今回は**未実装のまま**とする。
- **生成 IR の `!prof` 分岐重み**: `rt_shims.ll` のホットパスには付与済みだが、LIR から生成する分岐（defect 検査等）には未付与。LLVM O2 が `cold` 属性によりコールドブロックを既にアウトライン配置しているため、現状の差は測定誤差内と判断し追加しなかった。

### 2.4 チューニング前→後の主要な変化

| プログラム | チューニング前 LLVM O2 / C | チューニング後 LLVM O2 / C | 備考 |
|---|---:|---:|---|
| `string_append` | 7.51 / 1.52 ms（4.94x） | 0.95 / 0.96 ms（0.99x） | `OwnedAppends` により解消 |
| 8 ワークロード exec 幾何平均 | 1.45x | 0.98x | 負荷変動を含むため参考値 |
| 13 プログラム exec 幾何平均 | — | **0.97x** | 下記最終計測 |

旧 NIR バックエンドで報告されていた `matmul` の 4.29 ms（C 1.34 ms）に対し、直接 LLVM O2 では 1.11 ms（C 1.10 ms）へ改善している（負荷の異なる別計測のため絶対値のみ参考）。

## 3. 最終ベンチマーク（新規 8 ワークロード）

既定の実行時間比較（`EMELA_LEAK_CHECK=1`、全件 Result 一致）:

| プログラム | C (`cc -O2`) | LLVM O0 | LLVM O1 | LLVM O2 | LLVM O3 | O2 / C |
|---|---:|---:|---:|---:|---:|---:|
| `matmul` | 1.10 | 17.77 | 1.36 | 1.11 | 1.17 | 1.01x |
| `records3` | 0.95 | 1.58 | 0.96 | 0.97 | 0.95 | 1.02x |
| `string_append` | 0.96 | 0.99 | 0.96 | 0.95 | 0.96 | 0.99x |
| `array_pipeline` | 3.79 | 86.82 | 3.44 | 3.37 | 3.30 | 0.89x |
| `tree` | 2.62 | 5.90 | 2.33 | 2.34 | 2.36 | 0.89x |
| `bench_loops` | 0.82 | 3.37 | 0.83 | 0.80 | 0.76 | 0.98x |
| `bench_arrays` | 1.40 | 10.57 | 1.37 | 1.42 | 1.39 | 1.01x |
| `bench_records` | 0.90 | 1.02 | 0.89 | 0.83 | 0.88 | 0.92x |

コンパイル時間比較（C 列は C ソース生成 + `cc -O2 -c`、LLVM 列は同じ準備済み LIR からの `emit`）:

| プログラム | C 生成+`cc -O2` (ms) | LLVM O0 (ms) | LLVM O1 (ms) | LLVM O2 (ms) | LLVM O3 (ms) | O2 / C |
|---|---:|---:|---:|---:|---:|---:|
| `matmul` | 124.00 | 6.49 | 30.92 | 43.59 | 43.90 | 0.35x |
| `records3` | 40.07 | 3.72 | 8.92 | 10.77 | 10.80 | 0.27x |
| `string_append` | 33.74 | 3.40 | 6.01 | 6.79 | 6.85 | 0.20x |
| `array_pipeline` | 140.87 | 6.80 | 33.06 | 48.70 | 52.48 | 0.35x |
| `tree` | 55.79 | 4.01 | 11.37 | 12.77 | 13.25 | 0.23x |
| `bench_loops` | 38.50 | 3.55 | 9.82 | 14.31 | 18.80 | 0.37x |
| `bench_arrays` | 154.06 | 7.02 | 36.85 | 53.72 | 57.70 | 0.35x |
| `bench_records` | 36.21 | 3.60 | 8.00 | 9.24 | 9.25 | 0.26x |

全列（コンパイル / リンク / オブジェクトサイズ / 実行時間 / 出力）:

| プログラム | バックエンド | LIR→object (ms) | Link (ms) | Object (B) | Exec (ms) | Result |
|---|---|---:|---:|---:|---:|---|
| matmul | LLVM O0 | 6.49 | 25.04 | 27280 | 17.77 | 90 38703257.0 |
| matmul | LLVM O1 | 30.92 | 25.52 | 5264 | 1.36 | 90 38703257.0 |
| matmul | LLVM O2 | 43.59 | 25.43 | 6600 | 1.11 | 90 38703257.0 |
| matmul | LLVM O3 | 43.90 | 24.61 | 6800 | 1.17 | 90 38703257.0 |
| matmul | C baseline (gen 1.4 + cc 122.6) | 124.00 | 24.59 | 6880 | 1.10 | 90 38703257.0 |
| records3 | LLVM O0 | 3.72 | 24.94 | 7304 | 1.58 | 6.573477503918768e+214 7.833956665516609e+212 6.811307440074267e+212 6.74509398352963e+212 |
| records3 | LLVM O1 | 8.92 | 25.20 | 3912 | 0.96 | 6.573477503918768e+214 7.833956665516609e+212 6.811307440074267e+212 6.74509398352963e+212 |
| records3 | LLVM O2 | 10.77 | 25.01 | 4000 | 0.97 | 6.573477503918768e+214 7.833956665516609e+212 6.811307440074267e+212 6.74509398352963e+212 |
| records3 | LLVM O3 | 10.80 | 24.98 | 4040 | 0.95 | 6.573477503918768e+214 7.833956665516609e+212 6.811307440074267e+212 6.74509398352963e+212 |
| records3 | C baseline (gen 0.3 + cc 39.7) | 40.07 | 24.23 | 4208 | 0.95 | 6.573477503918768e+214 7.833956665516609e+212 6.811307440074267e+212 6.74509398352963e+212 |
| string_append | LLVM O0 | 3.40 | 25.11 | 6152 | 0.99 | 20000 |
| string_append | LLVM O1 | 6.01 | 24.07 | 2320 | 0.96 | 20000 |
| string_append | LLVM O2 | 6.79 | 24.64 | 2384 | 0.95 | 20000 |
| string_append | LLVM O3 | 6.85 | 24.42 | 2416 | 0.96 | 20000 |
| string_append | C baseline (gen 0.2 + cc 33.5) | 33.74 | 24.14 | 3232 | 0.96 | 20000 |
| array_pipeline | LLVM O0 | 6.80 | 24.59 | 27584 | 86.82 | -901157215 40000 |
| array_pipeline | LLVM O1 | 33.06 | 24.56 | 4288 | 3.44 | -901157215 40000 |
| array_pipeline | LLVM O2 | 48.70 | 25.39 | 4728 | 3.37 | -901157215 40000 |
| array_pipeline | LLVM O3 | 52.48 | 25.29 | 4824 | 3.30 | -901157215 40000 |
| array_pipeline | C baseline (gen 1.5 + cc 139.3) | 140.87 | 25.05 | 8544 | 3.79 | -901157215 40000 |
| tree | LLVM O0 | 4.01 | 25.31 | 7480 | 5.90 | 13252500 |
| tree | LLVM O1 | 11.37 | 25.28 | 3464 | 2.33 | 13252500 |
| tree | LLVM O2 | 12.77 | 24.67 | 3464 | 2.34 | 13252500 |
| tree | LLVM O3 | 13.25 | 25.00 | 3488 | 2.36 | 13252500 |
| tree | C baseline (gen 0.4 + cc 55.4) | 55.79 | 24.68 | 5656 | 2.62 | 13252500 |
| bench_loops | LLVM O0 | 3.55 | 24.52 | 5680 | 3.37 | 1600339874 |
| bench_loops | LLVM O1 | 9.82 | 24.66 | 1680 | 0.83 | 1600339874 |
| bench_loops | LLVM O2 | 14.31 | 24.46 | 2392 | 0.80 | 1600339874 |
| bench_loops | LLVM O3 | 18.80 | 25.06 | 2360 | 0.76 | 1600339874 |
| bench_loops | C baseline (gen 0.3 + cc 38.2) | 38.50 | 24.89 | 2592 | 0.82 | 1600339874 |
| bench_arrays | LLVM O0 | 7.02 | 25.14 | 27984 | 10.57 | 287436 6000 |
| bench_arrays | LLVM O1 | 36.85 | 25.29 | 4832 | 1.37 | 287436 6000 |
| bench_arrays | LLVM O2 | 53.72 | 25.20 | 5296 | 1.42 | 287436 6000 |
| bench_arrays | LLVM O3 | 57.70 | 25.04 | 5376 | 1.39 | 287436 6000 |
| bench_arrays | C baseline (gen 1.7 + cc 152.4) | 154.06 | 24.34 | 9160 | 1.40 | 287436 6000 |
| bench_records | LLVM O0 | 3.60 | 25.20 | 6776 | 1.02 | 1059.32148499168 4.143436067926266e-13 |
| bench_records | LLVM O1 | 8.00 | 24.61 | 3328 | 0.89 | 1059.32148499168 4.143436067926266e-13 |
| bench_records | LLVM O2 | 9.24 | 25.01 | 3312 | 0.83 | 1059.32148499168 4.143436067926266e-13 |
| bench_records | LLVM O3 | 9.25 | 24.99 | 3352 | 0.88 | 1059.32148499168 4.143436067926266e-13 |
| bench_records | C baseline (gen 0.3 + cc 35.9) | 36.21 | 24.73 | 3576 | 0.90 | 1059.32148499168 4.143436067926266e-13 |

## 4. 既定コーパス 5 プログラムと総合

| プログラム | C (`cc -O2`) | LLVM O0 | LLVM O1 | LLVM O2 | LLVM O3 | O2 / C |
|---|---:|---:|---:|---:|---:|---:|
| `array` | 0.96 | 0.97 | 0.95 | 0.92 | 0.96 | 0.96x |
| `array_compose` | 0.97 | 0.99 | 0.98 | 0.98 | 0.99 | 1.01x |
| `suspend_resume` | 0.85 | 0.94 | 0.83 | 0.85 | 0.85 | 1.00x |
| `core_numeric` | 0.77 | 0.76 | 0.76 | 0.73 | 0.77 | 0.95x |
| `unsigned` | 0.86 | 0.87 | 0.85 | 0.86 | 0.86 | 1.00x |

| プログラム | C 生成+`cc -O2` (ms) | LLVM O0 (ms) | LLVM O1 (ms) | LLVM O2 (ms) | LLVM O3 (ms) | O2 / C |
|---|---:|---:|---:|---:|---:|---:|
| `array` | 1073.77 | 34.27 | 439.95 | 544.02 | 574.45 | 0.51x |
| `array_compose` | 3114.48 | 100.58 | 1409.47 | 1793.80 | 1844.14 | 0.58x |
| `suspend_resume` | 2843.14 | 97.67 | 1259.39 | 1547.90 | 1612.28 | 0.54x |
| `core_numeric` | 38.64 | 8.72 | 6.65 | 6.73 | 6.78 | 0.17x |
| `unsigned` | 574.09 | 17.65 | 208.64 | 262.18 | 264.18 | 0.46x |

| プログラム | バックエンド | LIR→object (ms) | Link (ms) | Object (B) | Exec (ms) | Result |
|---|---|---:|---:|---:|---:|---|
| array | LLVM O0 | 34.27 | 25.08 | 142952 | 0.97 | ok |
| array | LLVM O1 | 439.95 | 25.53 | 143744 | 0.95 | ok |
| array | LLVM O2 | 544.02 | 25.55 | 140040 | 0.92 | ok |
| array | LLVM O3 | 574.45 | 25.11 | 142920 | 0.96 | ok |
| array | C baseline (gen 11.5 + cc 1062.2) | 1073.77 | 24.54 | 109112 | 0.96 | ok |
| array_compose | LLVM O0 | 100.58 | 25.04 | 305288 | 0.99 | ok |
| array_compose | LLVM O1 | 1409.47 | 26.44 | 396456 | 0.98 | ok |
| array_compose | LLVM O2 | 1793.80 | 25.83 | 388288 | 0.98 | ok |
| array_compose | LLVM O3 | 1844.14 | 26.26 | 404328 | 0.99 | ok |
| array_compose | C baseline (gen 36.6 + cc 3077.9) | 3114.48 | 25.92 | 318288 | 0.97 | ok |
| suspend_resume | LLVM O0 | 97.67 | 25.75 | 292088 | 0.94 | ok |
| suspend_resume | LLVM O1 | 1259.39 | 26.23 | 365672 | 0.83 | ok |
| suspend_resume | LLVM O2 | 1547.90 | 26.32 | 358296 | 0.85 | ok |
| suspend_resume | LLVM O3 | 1612.28 | 27.23 | 376096 | 0.85 | ok |
| suspend_resume | C baseline (gen 34.8 + cc 2808.3) | 2843.14 | 25.45 | 306080 | 0.85 | ok |
| core_numeric | LLVM O0 | 8.72 | 24.70 | 28680 | 0.76 | ok |
| core_numeric | LLVM O1 | 6.65 | 24.45 | 976 | 0.76 | ok |
| core_numeric | LLVM O2 | 6.73 | 24.66 | 976 | 0.73 | ok |
| core_numeric | LLVM O3 | 6.78 | 24.67 | 976 | 0.77 | ok |
| core_numeric | C baseline (gen 2.2 + cc 36.4) | 38.64 | 24.31 | 2712 | 0.77 | ok |
| unsigned | LLVM O0 | 17.65 | 25.16 | 63992 | 0.87 | ok |
| unsigned | LLVM O1 | 208.64 | 24.57 | 74424 | 0.85 | ok |
| unsigned | LLVM O2 | 262.18 | 25.39 | 73440 | 0.86 | ok |
| unsigned | LLVM O3 | 264.18 | 25.16 | 75088 | 0.86 | ok |
| unsigned | C baseline (gen 6.0 + cc 568.1) | 574.09 | 24.41 | 68936 | 0.86 | ok |

13 プログラム全体の C 比幾何平均（最終計測）:

| バックエンド | Compile / C | Exec / C |
|---|---:|---:|
| LLVM O0 | 0.06x | 2.33x |
| LLVM O1 | 0.27x | 1.00x |
| LLVM O2 | 0.33x | **0.97x** |
| LLVM O3 | 0.35x | 0.98x |

### `OptLevel::None` のトレードオフ

O0 はコンパイルが最速（C 比 0.06x、大規模コーパス `array_compose` でも 100.58 ms vs 3114.48 ms）だが、`alwaysinline` を含むランタイムホットパスがインライン化されず実行が遅い（13 プログラム exec 幾何平均 2.33x、計算集約の `array_pipeline` で 86.82 ms vs 3.79 ms）。開発時の高速ビルド向けであり、実行性能が必要なら O1 以上を使う。`OptLevel::Less`（O1）はコンパイル C 比 0.27x で exec 幾何平均 1.00x であり、O2 を退行させずに開発・実行の折り合いを取れる。O2 / O3 を O0 のために退行させる変更は行っていない。

## 5. 検証ゲート

- `cargo fmt --all --check` / `cargo check --workspace`: 通過
- `cargo test -p emela-codegen-llvm`（`EMELA_LEAK_CHECK=1`）: 全コーパス **376/376**（188 プログラム × O0 / O2）パリティ、最適化前後の `Module::verify()` 通過
- `cargo test -p emela-lir -p emela-codegen-c -p emela-codegen-wasm -p emela-runtime-c -p emela-driver`: 全通過（LIR 134 + 300 + 1、C 512、WASM 201 + 97、driver 132 等、`owned_append` の新規単体テスト 2 件を含む）
- ベンチマーク 13 プログラム × C / O0 / O1 / O2 / O3 = 65 構成すべてで Result 一致（`ok` または C 出力一致）

## 6. 残る制約と今後の課題

- **配列要素インライン集約 (E2)**: `all_scalar` 解析は共有済みだが LLVM / C の配列要素は 1 ワードのまま。ランタイム記述子を跨ぐ変更が必要。
- **生成 IR の `!prof` / TBAA / `!invariant.load`**: ホットパス `rt_shims.ll` には `!prof` があるが、LIR 生成分岐・ストアへの付与は未実施。現状 O2 が C を上回るため優先度は低い。
- **`OptLevel::None` の実行速度**: ホットパスがインライン化されないため O0 の実行は C 比 2.33x。O0 向けのインライン強制や `alloca` フォールバックは未実施。
- **固定ランタイムの C 実装**: `emela_runtime.c` は C 資産のまま共有しており、LLVM 単体での ThinLTO / bitcode 化は対象外。
- **デバッグ情報 (DWARF)**: 未実装。
- **CLI `--target` 統合**: 観測可能な仕様変更になるため本再設計の対象外（別タスクで proposal が必要）。
