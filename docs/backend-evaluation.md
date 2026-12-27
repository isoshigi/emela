# LLVM / Cranelift NIR バックエンドの実装と評価

対応 Issue: https://github.com/isoshigi/emela/issues/4  
作業ブランチ: `pre-impl/project-binary-native`（LLVM 側 `pre-impl/project-binary-native-llvm`、Cranelift 側 `pre-impl/project-binary-native-cranelift`、段階的再設計 `pre-impl/project-binary-native-nir-{ssa,rc,values}`）

## アーキテクチャ（B: 共有最適化 IR としての NIR）

```text
Core IR
  ↓ モノモルフ化・LIR パス群（emela-core / emela-lir）
emela-lir (Stage::RefCounted)
  ↓ 共有 Lowering（1 回だけ実装・検証）
emela-nir  … IR 定義・verifier・dump・lower・SSA 構築・共有最適化・表現選択
  ├─→ emela-codegen-llvm      … SSA NIR → LLVM IR → ELF オブジェクト
  └─→ emela-codegen-cranelift … SSA NIR → Cranelift IR → ELF オブジェクト
                                   ↓ cc で固定ランタイムとリンク
                                実行ファイル
```

- `emela-lir` は変更していません。ANF・参照カウント（`Dup` / `Drop`）・defect / failure の制御辺・state machine・`Repr` はすべて既存のままです。
- `emela-nir` は **IR とその Lowering・最適化を一括で所有**します（`emela-lir::from_core` / `to_heap` と同じ形）。初期実装は「共有 lowering のみ」で LLVM / Cranelift のoptimizer任せでしたが、計測の結果、**性能の上限を決める表現・RC・SSA を共有層に置く設計（Layer 6 の共有化）へ再設計しました**。
  1. **SSA 化**（`src/ssa.rs`）: ローカルは単一定義の SSA 値、合流は `Op::Phi`。`AddrOfLocal` を廃止し、定数セルは `em_nrt_const_enter_pair` の Pair 返しに変更。`verify` は単一定義・支配関係・phi 完全性を検査します。
  2. **共有最適化パス**（`src/opt.rs`）: C の `emela_runtime.h` にある `static inline` の高速パス（`em_dup` / `em_drop` / `em_alloc` / `em_i*div,rem`）を NIR の通常命令へ展開し、`em_bins[31]`・`em_live`・`rc`/`aux`/`desc` を直接操作します。低速パスのみ `em_alloc_slow` / `em_free` を呼びます。加えて、釣り合う `dup`/`drop` 対の静的相殺を行います。これにより LLVM / Cranelift の両方が **out-of-line RC 呼び出しゼロ**で同じ高速パスを出力します。
  3. **Layer 6 の by-value 表現**（`src/values.rs`, `src/lower/values.rs`）: 全フィールドがスカラまたは入れ子適格レコード／タプルである単一コンストラクタ型を `Ty::Agg(AggId)`（リーフ `Scalar` 列）として保持し、呼び出し引数・戻り値をフラット化します。list head、enum payload、closure capture/env、`Any`、配列要素、entry / export / external / const / error show、suspending 結果、fiber 引数・結果、フレーム保存は C / WASM と同じ契約で box 化します。
- プログラム固有の C グルーは生成しません。記述子・静的オブジェクト・文字列リテラル・定数セル・スケジューラ表・export / テスト / `main` ラッパーはすべて NIR のデータ・関数として各バックエンドが ELF に出力します。C で残しているのは固定ランタイム（`emela_runtime.c` / `emela.h`）と最小シム（`emela_native_rt.c`）だけです。
- `emela-codegen-native` は `prepare`（Core → RefCounted LIR）、固定シム、`link`、`testkit` のみの薄い層です。

## 共有 Lowering の検証と修正した実バグ

`crates/emela-codegen-native/tests/lower.rs` が `crates/emela-codegen-c/tests/programs/*.emel` の**全プログラム**（約 250 件）を `emela_nir::lower` → `emela_nir::verify` に通します。end-to-end パリティは **376/376**（188 プログラム × LLVM / Cranelift、リークチェック込み、`.expected` の exit・stdout・stderr 一致）です。

この検証とバックエンドテストを通して、共有側で以下の実バグを発見・修正しました:

- `FunctionBuilder::block()` が現在ブロックを切り替えていたため、複数ブロック生成後に分岐を誤ったブロックへ書いていた
- 状態機械 `_sm` / 定数 `_init` の本体をプレースホルダのまま残していた／`_sm` の LIR パラメータを重複ローカルとして確保していた
- `resume_dispatch` が `em_in` のビット列をポインタとして読みに行っていた／本体エントリへ接続していなかった
- 定数セルの `ref` フラグと `em_const_enter` の判定が反転していた
- 配列要素ポインタが `slots[0]`（長さ）を指して 1 要素ずれていた
- export ラッパーの引数をグローバルスロットからロードせずアドレスを渡していた
- `em_nrt_suspending` / `em_nrt_i32_to_i64` / `em_nrt_array_own` のシム未定義、extern シグネチャの不整合、`-lm` 未連結
- `Term::Recur` の並列代入がループ変数の旧値を退避せず、後の引数が更新済みの変数を読んでいた（`Array.sort*` 等で RC 不均衡）
- `repr_code` がランタイムの `EM_REPR_*` と食い違い（`Ref` を `F64` として渡していた）、`em_run` が `main` の返却参照を解放していなかった
- `ArrayMapRange` の defect 時に配列長をオブジェクト先頭（rc/aux）へ書き込んでいた（`slots[0]` = オフセット 16 が正しい）
- `UInt8ShiftLeft` の 8 ビットマスク欠落、`UInt64ShiftRight` を算術右シフトに落としていた
- `abi.rs` の `task_kind` が `EM_REPR_*` 番号を使っていた（`EM_HOST_*` が正しい）
- LLVM の浮動小数点 `CmpOp::Ne` を `FloatPredicate::ONE`（NaN で偽）に落としていた（`UNE` が正しい、`Float.is_nan` は `x != x`）

## バックエンド実装

| | `crates/emela-codegen-llvm` | `crates/emela-codegen-cranelift` |
|---|---|---|
| 依存 | `inkwell 0.11` (`llvm23-1`) / LLVM 23.1.8 | `cranelift-* 0.136.3`、`cranelift-object` |
| 公開 API | `emit(&emela_nir::Module, &EmitOptions) -> Result<Vec<u8>, EmitError>`、`OptLevel::{None, Less, Default, Aggressive}` | 同じ形、`OptLevel::{None, Speed, Size}` |
| ローカル | SSA 値を LLVM 値へ直接対応、`Phi` → LLVM `phi`（`alloca` / `mem2reg` 不要） | SSA 値を `ir::Value` へ直接対応、`Phi` → block parameter（stack slot 不要） |
| `Pair` | `{ i64, i64 }`（`rax:rdx`） | 2 つの `I64` 戻り値 |
| by-value 集約 | リーフ単位の SSA 値列、引数フラット化・戻り値 struct | 引数・戻り値ともにフラット化（内部 NIR→NIR ABI 一致） |
| データ | パック構造体グローバル＋`ptrtoint` 定数式で 1 リロケーションずつ出力 | `DataDescription::write_function_addr` / `write_data_addr` |
| 検証 | `Module::verify()`（パス前後） | `verifier::verify_function` |
| テスト | `tests/nir_backend.rs` 全成功、`tests/nir_direct.rs` 相当の直接 NIR テスト | `tests/nir_backend.rs` 全成功、`tests/nir_direct.rs` 全成功、`tests/compile.rs` 11 件成功 |

## 再設計の根拠（診断計測）

初期実装（共有 lowering のみ、全集約ヒープ参照、全ローカル stack slot／`alloca`、RC は opaque extern 呼び出し）と C 基準を比較して、差の原因を分离しました。

| プログラム | C `values=true` | C `values=false` | 初期 LLVM O2 | 初期 Cranelift speed |
|---|---:|---:|---:|---:|
| `bench_loops`（Int） | 0.83 ms | 0.84 ms | 1.18 ms | 8.49 ms |
| `bench_arrays`（Array） | 1.46 ms | 1.43 ms | 2.16 ms | 2.97 ms |
| `bench_records`（レコード集約） | 0.85 ms | 0.98 ms | 1.05 ms | 1.33 ms |

- **by-value 表現の寄与はレコード集約に限定**: Int / Array 主体では C の `values=true` と `values=false` の生成 C が**バイト完全一致**（差 0 ms）。`bench_records` で +0.13 ms、LLVM ギャップの 65%。
- **残りの LLVM ギャップは out-of-line 呼び出し**: `bench_loops` の `em_nrt_irem`、レコードの `em_nrt_alloc` / `em_nrt_drop`。C は `static inline` を gcc が展開。
- **Cranelift の差はローカル表現**: `em_dup` / `em_drop` サイト数は C と 1:1（例 `array`: 96/570 vs 96/573）で高速パスを一切インライン化できず、`array.emel` の合計スタックフレームは 41328 B（LLVM 残 `alloca` 1 個）。

これに基づき **SSA → インライン RC／静的 RC 消去 → by-value 集約値** の順で共有層へ移したのが本設計です。

## 計測

`cargo run -p emela-backend-bench --release`（合成 LIR）および `-- real`（実プログラム opt レベル別、`BENCH_PROGRAMS` で対象指定）で、Core→NIR→object→link→実行（`EMELA_LEAK_CHECK=1`）の実パイプラインを計測しています。固定ランタイムとシムは 1 回だけコンパイルしてアーカイブ化し、Link 列はリンク時間のみ。時間はコンパイル 5 回の最良値／実行 5 プロセスの中央値。

- 環境: Linux 7.3.11-300.fc45.x86_64 / AMD Ryzen 7 5700X（8C16T）/ gcc 16.2.1 / LLVM 23.1.8 / rustc 1.99.0。ホスト負荷により絶対値は変動します（計測ごとに load average 約 15〜47）。

### 合成 LIR（65 関数・326 文、`hot(40000)` × 2000）

再設計前→後（同一環境の対比）:

| Backend | Exec before → after (ms) | Object before → after (B) |
|---|---:|---:|
| LLVM O0 | 495.39 → 202.73 | 17368 → 10944 |
| LLVM O2 | 6.53 → 6.52 | 2328 → 2328 |
| Cranelift none | 515.49 → 180.96 | 15336 → 6416 |
| Cranelift speed | 512.28 → **158.19**（3.2×） | 12616 → **6528** |

C 基準（手書き等価 C, `cc -O2`）は compile 29.49 ms / exec 30.37 ms。合成ワークロードは RC 呼び出しを含まないため step 2 の影響はなく、改善は主に SSA 化によるものです。いずれも結果 `799940001` 一致。

### 実プログラム（計算集約、再設計前 → 後）

| プログラム | Backend | Exec before → after (ms) | Object before → after (B) | C (`values=true`) |
|---|---|---:|---:|---:|
| `bench_loops` | LLVM O2 | 1.13 → **0.81** | 2000 → 2808 | 0.82 ms / 2592 B |
| `bench_loops` | Cranelift speed | 8.40 → **2.96** | 3440 → 3368 | 同上 |
| `bench_arrays` | LLVM O2 | 2.03 → **1.91** | 6504 → 8080 | 1.39 ms / 9144 B |
| `bench_arrays` | Cranelift speed | 2.78 → **2.81** | 15600 → 19000 | 同上 |
| `bench_records` | LLVM O2 | 0.98 → **0.86** | 4776 → **3800** | 0.84〜0.88 ms / 3560〜3576 B |
| `bench_records` | Cranelift speed | 1.14 → **1.06** | 5816 → **4776** | 同上（C `values=false`: 0.95 ms / 5032 B） |

- **LLVM O2**: `bench_loops` で C に並び（0.81 vs 0.82 ms）、`bench_records` も C `values=true` 水準へ到達（0.86 vs 0.84〜0.88 ms）。out-of-line の `em_nrt_dup` / `em_nrt_drop` / `em_nrt_alloc` / `em_nrt_irem` は全て 0 呼び出し。コンパイルは C 基準（生成 C + `cc -O2 -c` で 40〜150 ms）より 3〜5 倍速い。
- **Cranelift speed**: `bench_loops` 8.40 → 2.96 ms（2.8×）、合成ベンチ 512 → 158 ms（3.2×）と大幅改善。コンパイルは 1〜7 ms と最速だが、関数間インライン化が弱いため LLVM O2 / C との差が残る（`bench_arrays` 2.81 vs 1.91 / 1.39 ms）。
- **by-value の効果**: `bench_records` で LLVM O2 0.98 → 0.86 ms、オブジェクト 4776 → 3800 B、コンパイル 13.33 → 9.30 ms。Int / Array 主体では誤差範囲。

### 残る制約
- **by-value のリーフ数 2 まで**: Cranelift x86-64 ABI が 3 つ以上のスカラ戻り値をレジスタで返せないため、3 リーフ以上（例 `Vec3(Float, Float, Float)`）は box のまま。拡張には StructReturn／スタック戻り ABI が必要。
- **除外範囲が C / WASM より広い**: builtin/prim 結果、すべての suspending 関数結果、fiber/runtime 引数部分木、スケジューラ関数などを保守的に box 化。配列要素の inline aggregate（E2）も未実装。
- **LLVM `OptLevel::None` の退行**: SSA 化により `phi` を `mem2reg` なしで出すため、phi の多い `bench_arrays` で 3.30 → 9.79 ms（LLVM O2 は無影響）。O0 向けの phi 除去／`alloca` フォールバックが今後の課題。
- **デバッグ情報**: 両バックエンドとも未実装。LLVM は DWARF 生成のエコシステムが整っています。

## 判断と次のステップ

1. **LLVM `default<O2>`** は実プログラムで C 基準に実行が並び、コンパイルが 3〜5 倍速く、オブジェクトも同等〜小さいため、**実行・コンパイルの総合バランスで最良**。運用コストは LLVM ツールチェーンの導入・追従。
2. **Cranelift `speed`** はコンパイル最速（1〜7 ms）で純 Rust・自己完結。現状は関数間最適化の弱さが残るが、共有 SSA／RC 最適化基盤の上にあるため改善余地が明確。
3. 共有 NIR の RC / ABI 不均衡は解消し、**188 プログラム × 2 バックエンド = 376/376** でリークチェック込みパリティを達成。
4. 次の候補: LLVM O0 の phi 処理、by-value の 3 リーフ以上対応・除外範囲の縮小、配列要素の inline aggregate（E2）、デバッグ情報、CLI / `--target` 統合（仕様上の観測動作になるため proposal が必要）。
