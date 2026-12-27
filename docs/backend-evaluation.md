# LLVM / Cranelift NIR バックエンドの実装と評価

対応 Issue: https://github.com/isoshigi/emela/issues/4  
作業ブランチ: `pre-impl/project-binary-native`（LLVM 側 `pre-impl/project-binary-native-llvm`、Cranelift 側 `pre-impl/project-binary-native-cranelift` を別 worktree で並列実装し、統合）

## アーキテクチャ

```text
Core IR
  ↓ モノモルフ化・LIR パス群（emela-core / emela-lir）
emela-lir (Stage::RefCounted)
  ↓ 共有 Lowering（1 回だけ実装・検証）
emela-nir  … IR 定義・verifier・dump・lower・ABI カタログ・レイアウト
  ├─→ emela-codegen-llvm      … NIR → LLVM IR → ELF オブジェクト
  └─→ emela-codegen-cranelift … NIR → Cranelift IR → ELF オブジェクト
                                   ↓ cc で固定ランタイムとリンク
                                実行ファイル
```

- `emela-lir` は変更していません。ANF・参照カウント（`Dup` / `Drop`）・defect / failure の制御辺・state machine・`Repr` はすべて既存のままです。
- `emela-nir` は **IR とその Lowering を一括で所有**します（`emela-lir::from_core` / `to_heap` と同じ形）。`emela-nir::lower` が全構文を一度だけ落とし、`emela_nir::verify` が型・呼び出し規約・データリロケーションを検査します。
- NIR の ABI 型は `I32` / `I64` / `F64` / `Ptr` / `Void`、および C の `em_bytes` 戻り値用の `Pair`（x86-64 SysV で 2 整数レジスタ）。集約値は常にヒープ参照であり、C バックエンドの by-value 構造体最適化は NIR に持ち込んでいません（C 側の `compile_with_values(..., false)` と同じ表現）。
- プログラム固有の C グルーは生成しません。記述子・静的オブジェクト・文字列リテラル・定数セル・スケジューラ表・export / テスト / `main` ラッパーはすべて NIR のデータ・関数として各バックエンドが ELF オブジェクトに出力します。C で残しているのは固定ランタイム（`emela_runtime.c` / `emela.h`）と、`static inline` ヘルパーを非 inline 公開する最小シム（`emela_native_rt.c`）だけです。
- `emela-codegen-native` は `prepare`（Core → RefCounted LIR）、固定シム、`link`、`testkit` のみの薄い層です。

## 共有 Lowering の検証

`crates/emela-codegen-native/tests/lower.rs` が `crates/emela-codegen-c/tests/programs/*.emel` の**全プログラム**を `emela_nir::lower` に通し、`emela_nir::verify` で検証します。全件成功（約 250 プログラム）。

この検証とバックエンドの end-to-end テストを通して、共有側で以下の実バグを発見・修正しました:

- `FunctionBuilder::block()` が現在ブロックを切り替えていたため、複数ブロック生成後に分岐を誤ったブロックへ書いていた
- 状態機械 `_sm` / 定数 `_init` の本体をプレースホルダのまま残していた
- `_sm` の LIR パラメータを重複ローカルとして確保し、入力引数から初期化していなかった
- `resume_dispatch` が `em_in` のビット列をポインタとして読みに行っていた／本体エントリへ接続していなかった
- 定数セルの `ref` フラグと `em_const_enter` の判定が反転していた
- 配列要素ポインタが `slots[0]`（長さ）を指して 1 要素ずれていた
- export ラッパーの引数をグローバルスロットからロードせずアドレスを渡していた
- `em_nrt_suspending` / `em_nrt_i32_to_i64` / `em_nrt_array_own` のシム未定義、extern シグネチャの不整合、`-lm` 未連結
- `Term::Recur` の並列代入がループ変数の旧値を退避せず、後の引数が更新済みの変数を読んでいた（`Array.sort*` 等で参照カウント不均衡）
- `repr_code` がランタイムの `EM_REPR_*` と食い違い（`Ref` を `F64` として渡していた）、`em_run` が `main` の返却参照を解放していなかった
- `ArrayMapRange` の defect 時に配列長をオブジェクト先頭（rc/aux）へ書き込んでいた（`slots[0]` = オフセット 16 が正しい）
- `UInt8ShiftLeft` の 8 ビットマスク欠落、`UInt64ShiftRight` を算術右シフトに落としていた

## バックエンド実装

| | `crates/emela-codegen-llvm` | `crates/emela-codegen-cranelift` |
|---|---|---|
| 依存 | `inkwell 0.11` (`llvm23-1`) / LLVM 23.1.8 | `cranelift-* 0.136.3`、`cranelift-object` |
| 公開 API | `emit(&emela_nir::Module, &EmitOptions) -> Result<Vec<u8>, EmitError>`、`OptLevel::{None, Less, Default, Aggressive}` | 同じ形、`OptLevel::{None, Speed, Size}` |
| ローカル | エントリブロックの `alloca`（`mem2reg` で昇格） | 全ローカルに 8 バイト stack slot（`AddrOfLocal` 対応） |
| `Pair` | `{ i64, i64 }`（`rax:rdx`） | 2 つの `I64` 戻り値 |
| データ | パック構造体グローバル＋`ptrtoint` 定数式で 1 リロケーションずつ出力 | `DataDescription::write_function_addr` / `write_data_addr` |
| 検証 | `Module::verify()`（パス前後） | `verifier::verify_function` |
| テスト | `tests/nir_backend.rs` 7 件（全成功） | `tests/nir_backend.rs` 9 件（全成功）、`tests/nir_direct.rs` 全成功、`tests/compile.rs` 11 件成功 |

LLVM 側の残り 1 件は、浮動小数点の `CmpOp::Ne`（IEEE の `!=`、NaN に対して真）を `FloatPredicate::ONE`（ordered not equal、NaN に対して偽）に落としていたもので、`UNE` へ修正しました（`Float.is_nan` は `x != x`）。

### End-to-end パリティの現状

`crates/emela-codegen-c/tests/programs/*.expected` を持つ 188 件のうち、共有テストキットがホスト C ファイルを提供できる 178 件を `EMELA_LEAK_CHECK=1` 付きで実行し、終了コード・stdout・stderr すべてが期待値と一致しました（LLVM / Cranelift とも **178/178**）。残り 10 件は `./sleep.c` / `./never.c` / `./unsigned.c` のようなプログラム固有のホスト C ファイルを要するため共有テストキットの対象外ですが、全 188 件は `emela_nir::verify` を通過しています。

これで `array.emel`（`Array.sort*` / `recur` / `repr_code`）と `suspend_resume.emel`（`repr_code`）を含め、**C バックエンドと同じプログラムをリークチェック込みで実行できる段階**に達しました。

## 計測

`cargo run -p emela-backend-bench --release`（`crates/emela-backend-bench`）で、同一の合成 LIR モジュール（65 関数・326 文）を `emela-nir::lower` → 各バックエンド → 固定ランタイムとのリンク → 実行、という実パイプライン全体で計測しました。固定ランタイムとシムは 1 回だけコンパイルしてアーカイブ化し、Link 列にはリンク時間のみを計測しています。実行ワークロードは `hot(40000)` を 2000 回呼び、結果 `799940001` は全経路で一致。時間はコンパイル 5 回の最良値／実行 5 プロセスの中央値。

- 環境: Linux 7.3.11-300.fc45.x86_64 / AMD Ryzen 7 5700X（8C16T）/ gcc 16.2.1 / LLVM 23.1.8 / rustc 1.99.0。計測時に外部プロセスによる負荷があり、load average は約 15（8 物理コア）。絶対値はホスト依存。

| Backend | LIR→NIR (ms) | NIR→object (ms) | Link (ms) | Object (B) | Execution (ms) |
|---|---:|---:|---:|---:|---:|
| LLVM (O0, inkwell 23) | 0.14 | 5.70 | 58.50 | 17368 | 600.72 |
| LLVM (O2, inkwell 23) | 0.14 | 10.01 | 56.98 | 2328 | 8.99 |
| Cranelift (none) | 0.14 | 9.11 | 62.65 | 15336 | 614.57 |
| Cranelift (speed) | 0.14 | 11.69 | 54.73 | 12616 | 541.22 |
| C baseline (`cc -O2`) | - | 29.49 | 52.07 | - | 30.37 |

### コンパイル時間

- 共有の LIR→NIR Lowering は 0.14 ms で、どちらのバックエンドを選んでも共通にかかるコストです。
- NIR→オブジェクトは LLVM O0 が 5.70 ms と最速で、O2 では最適化パスの分 10.01 ms。Cranelift は none 9.11 ms / speed 11.69 ms で、LLVM O2 と同程度です。
- C 基準の `cc -O2` は 29.49 ms（C の解析・最適化・アセンブルを含む）で、NIR 経由より遅い。

### 実行性能

- LLVM O2 が 8.99 ms と突出して速く、C 基準（30.37 ms）を上回ります。関数間インライン化と `mem2reg` が効いています。オブジェクトサイズも 2328 B と最小。
- Cranelift speed は 541.22 ms、none は 614.57 ms。単一関数内の最適化のみで関数境界を跨がないため、ループ内で毎回 `h0` を呼ぶこのワークロードでは LLVM O2 との差が大きく開きました。
- LLVM O0（600.72 ms）も Cranelift と同水準で、Alloc / 呼び出しのコストが残ります。

### 実プログラムの opt レベル別計測

`cargo run -p emela-backend-bench --release -- real` で、実 Emela プログラムを Core→NIR→object→link→実行（いずれも `EMELA_LEAK_CHECK=1`）し、LLVM `{none, less, default<O2>, aggressive<O3>}`、Cranelift `{none, speed, size}`、および **C バックエンド基準（`emela_codegen_c::compile` → `cc -O2 -c`）** を比較できます（`BENCH_PROGRAMS` で対象を指定可能）。C のコンパイル時間は Core→C 生成と `cc -O2 -c` の合計で、括弧内に内訳を添えます。計測時 load average は約 47。

コーパスの小規模プログラム 5 件（`array`, `array_compose`, `suspend_resume`, `core_numeric`, `unsigned`）は全 40 組が期待出力と一致しましたが、実行時間は 1〜3 ms 程度でプロセス起動・ランタイム初期化が支配的でした。一方コンパイル時間の差は明確で、C 基準の `cc -O2 -c` は生成 C が大きいため **1.14〜3.23 s**（例: `array_compose` は生成 37.7 ms + cc 3195.9 ms）かかり、LLVM `default`（0.21〜0.72 s）、Cranelift `speed`（0.06〜0.21 s）より大幅に遅いです。

計算量の大きい 2 プログラム（エントロピーを宿主関数 `half32` から得て定数畳み込みを防いだもの）で opt レベルと C 基準を比較しました。

| プログラム | Backend | LIR→NIR (ms) | NIR→object (ms) | Link (ms) | Object (B) | Exec (ms) |
|---|---|---:|---:|---:|---:|---:|
| ループ中心（`hot(20000)` × 10） | LLVM none | 0.02 | 1.17 | 25.69 | 3848 | 8.34 |
| 同上 | LLVM less | 0.02 | 9.22 | 25.19 | 2488 | 1.15 |
| 同上 | LLVM default (O2) | 0.02 | 8.81 | 25.22 | 2000 | 1.17 |
| 同上 | LLVM aggressive (O3) | 0.02 | 12.90 | 24.88 | 2488 | 1.11 |
| 同上 | Cranelift none | 0.02 | 1.08 | 25.15 | 3664 | 8.40 |
| 同上 | Cranelift speed | 0.02 | 1.40 | 24.99 | 3440 | 8.38 |
| 同上 | Cranelift size | 0.02 | 1.40 | 24.83 | 3440 | 8.42 |
| 同上 | **C baseline (`cc -O2`, gen 0.3 + cc 37.3)** | - | 37.52 | 23.88 | 2592 | **0.84** |
| 配列中心（`Array.map` × 2 + `sort` + `fold`、6000 要素） | LLVM none | 0.10 | 3.38 | 25.49 | 16200 | 3.26 |
| 同上 | LLVM less | 0.10 | 23.16 | 25.56 | 6408 | 2.11 |
| 同上 | LLVM default (O2) | 0.10 | 26.04 | 24.91 | 6424 | 2.08 |
| 同上 | LLVM aggressive (O3) | 0.10 | 26.00 | 25.83 | 6440 | 2.11 |
| 同上 | Cranelift none | 0.10 | 4.26 | 25.29 | 16112 | 3.28 |
| 同上 | Cranelift speed | 0.10 | 5.35 | 25.40 | 14472 | 2.95 |
| 同上 | Cranelift size | 0.10 | 5.37 | 24.51 | 14472 | 2.95 |
| 同上 | **C baseline (`cc -O2`, gen 1.7 + cc 150.3)** | - | 152.00 | 25.31 | 9160 | **1.41** |

- **C 基準**: 実プログラムの実行は最も速い（ループ 0.84 ms、配列 1.41 ms）。C の by-value 構造体最適化と gcc の最適化が効いています。ただしコンパイルは 37.52 / 152.00 ms と LLVM `default`（8.81 / 26.04 ms）の 4〜6 倍、Cranelift `speed`（1.40 / 5.35 ms）の 27〜28 倍遅く、オブジェクトサイズも LLVM `default` より大きいです。合成 LIR ベンチで LLVM O2 が C 基準を上回っていたのは、C 側が手書きの等価 C であり、実プログラムの生成 C とは条件が異なるためです。
- **LLVM**: `none` → `less` で関数間インライン化と `mem2reg` が効き、ループ中心の実行が 8.34 ms → 1.15 ms（約 7.3 倍）、オブジェクトも 3848 B → 2488 B に縮小。`default` / `aggressive` はこれ以上ほぼ伸びず、コンパイル時間のみ増えます。実行は C 基準に近く（1.17 vs 0.84 ms、2.08 vs 1.41 ms）、オブジェクトは C より小さいです。
- **Cranelift**: `none` → `speed` で配列 3.28 ms → 2.95 ms と改善しますが、ループ中心では 8.40 → 8.38 ms とほぼ変わりません（関数境界を跨ぐ呼び出しが残るため）。LLVM `default` より遅い一方、コンパイルは 1〜6 ms と最速です。

### 保守性・運用

- **共有契約**: `emela-nir` が IR 定義・verifier・Lowering を一括で持つため、バックエンド間の意味論の乖離は構造的に防げます。Lowering の重複は無く、両バックエンドは「NIR を対象 IR へ落とす」ことだけに集中します。
- **Lowering の素直さ**: Cranelift は全ローカルを stack slot に置くため `AddrOfLocal` を含む NIR を単純に扱え、データリロケーションも `DataDescription` の API にそのまま対応します（実装は `src/nir.rs` 1 ファイル、約 850 行）。LLVM は `alloca` + `mem2reg` に任せる形で、パイプライン設定と `DataObject` のパック構造体定数式がやや複雑です（`src/lower.rs` 約 1750 行）。
- **依存と環境**: LLVM は `llvm-config` と C ヘッダを要し、バージョンが上がると `inkwell` / `llvm-sys` の追従が必要（今回は LLVM 23.1.8）。Cranelift は純 Rust クレートで導入とバージョン固定が容易（0.136.3 で確認）。
- **デバッグ情報**: 両バックエンドとも未実装。LLVM は DWARF 生成のエコシステムが整っています。

## 判断と次のステップ

1. 既存の C バックエンドは実プログラムの実行が最速だが、生成 C が大きくコンパイルが遅い（1〜3 s）。LLVM `default<O2>` は実行が C に近く、コンパイルが 4〜6 倍速くオブジェクトも小さいため、**実行・コンパイルの総合バランスで最良**。運用コストとして LLVM ツールチェーンの導入・追従が必要。
2. ビルドの自己完結性・依存の軽さ・コンパイル速度を重視するなら Cranelift（`speed` で 1〜6 ms）。ただし関数間最適化が弱く、ループ中心の実プログラムでは LLVM O2 / C より大幅に遅い。
3. 共有 Lowering の RC / ABI 不均衡は解消し、C コーパスの実行可能 178 件すべてでリークチェック込みパリティを達成しました。
4. 次の候補は、デバッグ情報、ホスト C ファイルを伴う残り 10 件の end-to-end 対応、CLI / `--target` 統合（仕様上の観測動作になるため proposal が必要）です。
