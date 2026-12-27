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

## バックエンド実装

| | `crates/emela-codegen-llvm` | `crates/emela-codegen-cranelift` |
|---|---|---|
| 依存 | `inkwell 0.11` (`llvm23-1`) / LLVM 23.1.8 | `cranelift-* 0.136.3`、`cranelift-object` |
| 公開 API | `emit(&emela_nir::Module, &EmitOptions) -> Result<Vec<u8>, EmitError>`、`OptLevel::{None, Less, Default, Aggressive}` | 同じ形、`OptLevel::{None, Speed, Size}` |
| ローカル | エントリブロックの `alloca`（`mem2reg` で昇格） | 全ローカルに 8 バイト stack slot（`AddrOfLocal` 対応） |
| `Pair` | `{ i64, i64 }`（`rax:rdx`） | 2 つの `I64` 戻り値 |
| データ | パック構造体グローバル＋`ptrtoint` 定数式で 1 リロケーションずつ出力 | `DataDescription::write_function_addr` / `write_data_addr` |
| 検証 | `Module::verify()`（パス前後） | `verifier::verify_function` |
| テスト | `tests/nir_backend.rs` 6 件（全成功） | `tests/nir_backend.rs` 8 件中 6 件成功、`tests/nir_direct.rs` 全成功、`tests/compile.rs` 11 件成功 |

### End-to-end パリティの現状

- **成功**: 文字列・`dbg`・整数／ループ／レコード／クロージャ・RC／リスト／配列（`array_map_range` 含む）・defect／escape・export／host 外部関数・直接 NIR の全命令テスト（LLVM / Cranelift とも）。
- **既知の残課題**:
  - `crates/emela-codegen-c/tests/programs/array.emel`: 出力は C バックエンドと完全一致するが、言語ランタイムのリークチェックで 7〜8 個の割り当てが残り、tcache 有効時に use-after-free に至る。LIR パスを off にしても再現するため、共有 Lowering の参照カウント不均衡（特定の `Value::List` / `Array.sort*` 周辺）が原因。`GLIBC_TUNABLES=glibc.malloc.tcache_count=0` を付けるとクラッシュせず全出力が一致する。
  - `crates/emela-codegen-c/tests/programs/suspend_resume.emel`: スケジューラ起動までは進むが、state machine 再開時の参照カウント不均衡により `em_free` で不正ポインタを解放する。

したがって**「C バックエンドと同じプログラムを、リークチェック込みで全件実行できる」段階にはまだ至っていません**。上記 2 点は共有 Lowering 側の RC 問題であり、両バックエンドで同一に再現します。

## 計測

`cargo run -p emela-backend-bench --release`（`crates/emela-backend-bench`）で、同一の合成 LIR モジュール（65 関数・326 文）を `emela-nir::lower` → 各バックエンド → 固定ランタイムとのリンク → 実行、という実パイプライン全体で計測しました。固定ランタイムとシムは 1 回だけコンパイルしてアーカイブ化し、Link 列にはリンク時間のみを計測しています。実行ワークロードは `hot(40000)` を 2000 回呼び、結果 `799940001` は全経路で一致。時間はコンパイル 5 回の最良値／実行 5 プロセスの中央値。

- 環境: Linux 7.3.11-300.fc45.x86_64 / AMD Ryzen 7 5700X（8C16T）/ gcc 16.2.1 / LLVM 23.1.8 / rustc 1.99.0

| Backend | LIR→NIR (ms) | NIR→object (ms) | Link (ms) | Object (B) | Execution (ms) |
|---|---:|---:|---:|---:|---:|
| LLVM (O0, inkwell 23) | 0.15 | 5.28 | 49.98 | 17368 | 549.91 |
| LLVM (O2, inkwell 23) | 0.15 | 9.46 | 51.71 | 2328 | 7.69 |
| Cranelift (none) | 0.15 | 8.11 | 51.56 | 15336 | 559.77 |
| Cranelift (speed) | 0.15 | 10.44 | 51.47 | 12608 | 476.04 |
| C baseline (`cc -O2`) | - | 26.28 | 50.14 | - | 26.63 |

### コンパイル時間

- 共有の LIR→NIR Lowering は 0.15 ms で、どちらのバックエンドを選んでも共通にかかるコストです。
- NIR→オブジェクトは LLVM O0 が 5.28 ms と最速で、O2 では最適化パスの分 9.46 ms。Cranelift は none 8.11 ms / speed 10.44 ms で、LLVM O2 と同程度です。
- C 基準の `cc -O2` は 26.28 ms（C の解析・最適化・アセンブルを含む）で、NIR 経由より遅い。

### 実行性能

- LLVM O2 が 7.69 ms と突出して速く、C 基準（26.63 ms）を上回ります。関数間インライン化と `mem2reg` が効いています。オブジェクトサイズも 2328 B と最小。
- Cranelift speed は 476.04 ms、none は 559.77 ms。単一関数内の最適化のみで関数境界を跨がないため、ループ内で毎回 `h0` を呼ぶこのワークロードでは LLVM O2 との差が大きく開きました。
- LLVM O0（549.91 ms）も Cranelift と同水準で、Alloc / 呼び出しのコストが残ります。

### 保守性・運用

- **共有契約**: `emela-nir` が IR 定義・verifier・Lowering を一括で持つため、バックエンド間の意味論の乖離は構造的に防げます。Lowering の重複は無く、両バックエンドは「NIR を対象 IR へ落とす」ことだけに集中します。
- **Lowering の素直さ**: Cranelift は全ローカルを stack slot に置くため `AddrOfLocal` を含む NIR を単純に扱え、データリロケーションも `DataDescription` の API にそのまま対応します（実装は `src/nir.rs` 1 ファイル、約 850 行）。LLVM は `alloca` + `mem2reg` に任せる形で、パイプライン設定と `DataObject` のパック構造体定数式がやや複雑です（`src/lower.rs` 約 1750 行）。
- **依存と環境**: LLVM は `llvm-config` と C ヘッダを要し、バージョンが上がると `inkwell` / `llvm-sys` の追従が必要（今回は LLVM 23.1.8）。Cranelift は純 Rust クレートで導入とバージョン固定が容易（0.136.3 で確認）。
- **デバッグ情報**: 両バックエンドとも未実装。LLVM は DWARF 生成のエコシステムが整っています。

## 判断と次のステップ

1. 実行性能とコードサイズを重視するなら LLVM（`default<O2>` で C 基準を 3 倍以上上回る）。運用コストとして LLVM ツールチェーンの導入・追従が必要。
2. ビルドの自己完結性・依存の軽さを重視するなら Cranelift。ただし関数間最適化が弱く、実プログラムでは LLVM との差がさらに開く可能性があります。
3. 次の最優先課題は、**共有 Lowering の残り 2 件の参照カウント不均衡**（`array.emel` と `suspend_resume.emel`）の修正と、C コーパス全件のリークチェック込みパリティ達成です。
4. その後にデバッグ情報、最適化レベル別の実プログラム計測、CLI / `--target` 統合（仕様上の観測動作になるため proposal が必要）を判断します。
