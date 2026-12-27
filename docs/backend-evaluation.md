# LLVM / Cranelift バックエンド試作の評価

対応 Issue: https://github.com/isoshigi/emela/issues/4  
作業ブランチ: `pre-impl/project-binary-native`（個別作業は `pre-impl/project-binary-native-llvm` と `pre-impl/project-binary-native-cranelift` を別 worktree で並列実施し、統合）

## 目的と対象

`emela-lir::Module` を入力とする LLVM と Cranelift の最小プロトタイプを作成し、コンパイル時間・実行性能・保守性の観点から比較する。比較基準は、現行の C コード生成 + `cc` 経由の native 出力（[`[target.native]`](../spec/targets/native.md)）。

## 実装した範囲

両クレートは共通の API 形 `compile(&emela_lir::Module) -> Result<Output, Error>` を持ち、`compile_with_opt` / `compile_ir` を公開する。未対応の LIR 構築は `Error::Unsupported` として明示的に拒否する。

| | `crates/emela-codegen-llvm` | `crates/emela-codegen-cranelift` |
|---|---|---|
| 依存 | `inkwell 0.11` (`llvm23-1`) / `llvm-sys 231.0.6` | `cranelift-* 0.136.3`、`object 0.40.0` |
| 生成物 | LLVM IR テキスト + `TargetMachine` による ELF オブジェクト | Cranelift IR ダンプ + ELF オブジェクト |
| 変数の表現 | エントリブロックの `alloca` + `load` / `store`（`OptLevel::Less` 以上で `mem2reg`） | LIR `VarId` ごとに `cranelift_frontend::Variable`、`seal_all_blocks` で SSA 構築 |
| ポインタ (`Repr::Ref`) | `ptr` | `i64`（64 ビット対象を前提） |
| 制御フロー | `Let` / `If` / `Loop` / `Block`、`Return` / `Yield` / `Break` / `Recur` / `Unreachable` | 同等に加え `Switch`（線形 `icmp` チェーン） |
| 演算 | `Const`、`Prim`（`I32` / `Pos` / `I64` / `U8` / `U32` / `U64` / `F64`）、直接 `Call`、恒等 `Coerce` | 同等（`F64::Rem` は未対応） |
| 文字列 | `Const::String` を NUL 終端の private global として出力（Emela の参照カウント文字列ではない） | 未対応 |
| 検証 | `inkwell` の `module.verify()`、生成 IR の再パース検証 | `cranelift_codegen::verifier::verify_function` |
| テスト | 8 件（`cargo test -p emela-codegen-llvm`） | 11 件（`cargo test -p emela-codegen-cranelift`） |

両クレートとも、ELF オブジェクトを `cc` で C の `main` とリンクして実行する end-to-end テストを含む。統合後の `cargo test -p emela-codegen-llvm -p emela-codegen-cranelift` は 19 件すべて成功。

### 共通して未対応の範囲

参照カウント（`Stmt::Dup` / `Drop`）、ヒープレイアウト、`Function::borrowed`、クロージャ、ハンドラ／エビデンス、ファイバ、`RuntimeOp`、defect／unwind、`on_fail` 端、suspend、`Switch`（LLVM 側）、間接呼び出し、デバッグ情報、プロファイリング、`[ext.c-host]` / `[target.native.export]` の C 境界。整数のゼロ除算・符号付きオーバーフローは Emela の defect ではなく trap に落とす。したがって**現行の C バックエンドと同じプログラムを実行できる段階には至っていない**。

## 計測

`cargo run -p emela-backend-bench --release`（`crates/emela-backend-bench`）で同一の合成 LIR モジュール（65 関数・326 文：64 個の小さなヘルパーと、ループで `h0(i)` を足し上げる `hot(n)`）を各バックエンドに入力し、ELF オブジェクトを `cc -O2` でリンクして実行した。C 基準は同じ処理を C に書き下した翻訳単位を `cc -O0` / `-O2` でコンパイルしたもの。いずれも中央値 5 回。

- 環境: Linux 7.3.11-300.fc45.x86_64 / AMD Ryzen 7 5700X（8C16T）/ gcc 16.2.1 / LLVM 23.1.8 / rustc 1.99.0
- 実行ワークロード: `hot(40000)` を 2000 回呼ぶ（結果 `799940001` は全経路で一致）

| Backend | Lowering only (ms) | Full compile + object (ms) | Object size (B) | Execution (ms) |
|---|---:|---:|---:|---:|
| LLVM (O0, inkwell 23) | 1.63 | 4.52 | 11632 | 250.99 |
| LLVM (O2, inkwell 23) | 1.63 | 5.77 | 1264 | 6.50 |
| Cranelift (none) | 0.69 | 3.58 | 5136 | 159.26 |
| Cranelift (speed) | 0.69 | 4.91 | 5128 | 135.74 |
| C baseline (`cc -O0`) | - | 36.54 | - | 23.69 |
| C baseline (`cc -O2`) | - | 22.94 | - | 23.45 |

### コンパイル時間

- LIR → IR の Lowering だけなら Cranelift が約 2.4 倍速い（0.69 ms vs 1.63 ms）。Cranelift は low-level IR へ直接構築し、LLVM は `alloca` 生成と `Context` / `Module` の初期化がある。
- オブジェクト生成まで含めると両者とも 3.6〜5.8 ms で差は小さく、プロセス起動を含む `cc` 呼び出し（23〜37 ms）より速い。ただし `cc` 側は C の解析・最適化・アセンブル・外部プロセス起動をすべて含むため、同一処理の単純比較ではない。
- LLVM は `OptLevel::Default` で new pass manager（`default<O2>`）が走るぶん O0 より 1.25 ms 遅いが、生成コードの質が大きく向上する。

### 実行性能

- LLVM O2 が突出して速い（6.50 ms）。`mem2reg` とループ／ベクトル最適化が効き、ヘルパー呼び出しをインライン化・消失させている。オブジェクトサイズも 1264 B と最小。
- LLVM O0（250.99 ms）と Cranelift（135〜159 ms）は、`alloca` ベースの変数受け渡しまたは関数境界を跨ぐ最適化が無いぶん遅い。特に Cranelift は単一関数内の `opt_level=speed` では関数間インライン化を行わないため、ループ内で毎回 `h0` を呼ぶコストが残る。
- C 基準（`cc -O0` / `-O2`）は 23.5〜23.7 ms でほぼ変わらず、LLVM O2 より遅い。これは合成ワークロードにおいて LLVM の pass pipeline が C コンパイラより aggressive にループを最適化した結果であり、一般的な優位性を示すものではない。

### 保守性・運用

- **Lowering の素直さ**: Cranelift は LIR の `VarId` / 基本ブロックをそのまま `Variable` / `Block` に対応させやすく、コード量は同程度（lower.rs で LLVM 956 行、Cranelift 889 行）ながら筋が良い。LLVM は `alloca` + `load`/`store` に逃がすことで SSA 構築を避けており、構造化制御フローの取り扱いは単純だが、本来の LLVM IR らしさは `mem2reg` に委ねている。
- **依存と環境**: LLVM は `llvm-config` と C ヘッダを要し、バージョンが上がると `inkwell` / `llvm-sys` の追従が必要（今回は LLVM 23.1.8 で確認）。Cranelift は純 Rust クレートでクロスコンパイル対象も `TargetTriple` で選べるため、導入とバージョン固定が容易（キャッシュ済み 0.136.3 でビルド確認）。
- **実機接続の見通し**: どちらも現行の `emela_runtime.c` / `emela.h` とリンクするには、参照カウント、ヒープオブジェクトのレイアウト、defect の unwind、ランタイム呼び出し規約、`[ext.c-host]` / `[target.native.export]` の C 境界を実装する必要がある。この部分はバックエンド固有の optimiser の差よりはるかに大きい共通作業であり、まず C バックエンドの LIR 出力と同じランタイムを共有する経路を設計するのが妥当。
- **デバッグ／プロファイリング**: 両者とも未実装。LLVM は DWARF 生成のエコシステムが整っているが、Cranelift でも `cranelift-codegen` の debug info API で対応可能。プロファイラとの親和性は C 経由が今のところ最も実績がある。

## 判断と次のステップ

1. 実行性能を重視するなら LLVM（`default<O2>` で既に C 基準を上回る合成結果）。ただし LLVM ツールチェーンの導入・バージョン追従が運用コストになる。
2. ビルドの自己完結性・クロスコンパイル・依存の軽さを重視するなら Cranelift。ただし関数間の最適化が弱く、実プログラムでは LLVM との差がさらに開く可能性がある。
3. どちらを採用するにせよ、次に必要なのは **LIR のheap 層（RC / Drop / Dup、ヒープレイアウト、defect、ランタイム接続）の実装** である。両プロトタイプはその前提作業を比較可能な形で切り出したものであり、単独で既存 `native` ターゲットの代替にはならない。
4. 比較の精度を上げるなら、実 Emela プログラムを `emela-codegen-c` のパイプライン（monomorphize → `from_core` → `to_heap_with_options`）から両バックエンドへ流し、同一ベンチマーク群で計測する拡張が必要。
