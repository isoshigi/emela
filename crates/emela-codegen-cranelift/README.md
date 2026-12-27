# emela-codegen-cranelift

Minimal evaluation prototype of a Cranelift native backend for the Emela LIR. It lowers a
`emela_lir::Module` to Cranelift IR and emits a host-native ELF object file that can be linked
with `cc` and executed.

This is **not** a complete backend: only a scalar, heap-free subset of the LIR is implemented,
and every other construct returns `Error::Unsupported { feature, detail }` rather than producing
incorrect code.

## API

```rust
pub struct Output {
    pub object: Vec<u8>,
    pub functions: usize,
    pub stmts: usize,
}

pub enum Error {
    Unsupported { feature: String, detail: String },
    Internal(String),
}

pub enum OptLevel { None, Speed, Size }

pub fn compile(module: &emela_lir::Module) -> Result<Output, Error>;
pub fn compile_with_opt(module: &emela_lir::Module, opt_level: OptLevel) -> Result<Output, Error>;
pub fn compile_ir(module: &emela_lir::Module) -> Result<String, Error>;
```

`compile` defaults to `OptLevel::Speed`. `OptLevel` maps to Cranelift's `opt_level` setting
(`none`, `speed`, `speed_and_size`). `compile_ir` runs the same lowering and Cranelift verifier
but returns a readable IR dump without assembling, for lowering-time measurements and inspection.
The target ISA is selected with `cranelift_native::builder()` and `cranelift_codegen::settings::Flags`;
object emission uses `cranelift_object::{ObjectBuilder, ObjectModule}` and `module.finish().emit()`.

## Supported LIR subset

Input may be at `Stage::Flow` or any later stage; unsupported stage-specific constructs are
rejected individually.

| LIR construct | Support |
|---|---|
| `Repr` | `I32` → `i32`, `I64` → `i64`, `F64` → `f64`, `Ref` → `i64`, `Void` → no value |
| `Function` | Defined functions and `external: Some(..)` / declared-only imports; `exported` → `Linkage::Export`, other definitions → `Linkage::Local` |
| `Value::Const` | `Int`, `Int64`, `Float`, `Bool`, `Unit`; `String` unsupported |
| `Value::Prim` | All 13 `PrimOp`s for `PrimTy::{I32, Pos, I64, U8, U32, U64, F64}`; `PrimTy::String` unsupported |
| `Value::Call` | `Callee::Direct` (module or imported declaration) without `on_fail` or `suspends` |
| `Value::Coerce` | Identity when representations agree; representation-changing (`Any`) unsupported |
| `Stmt` | `Let` (without `on_defect`/`on_suspend`), `If`, `Switch`, `Loop`, `Block` |
| `Term` | `Return`, `Yield`, `Break`, `Recur`, `Unreachable` |

`Stmt::Switch` supports `SwitchOn::Lit` (i32/i64 keys) and `SwitchOn::Tag` for `i32`-represented
enums, lowered as a linear chain of equality tests with shared blocks for equal case bodies.
`Stmt::Protect`, `Stmt::Dup`, `Stmt::Drop`, `Term::Fail`, `Term::Defect`, `Term::Unwind`, builtins,
runtime operations, heap values (`Make`, `Field`, `Tag` on `Ref`, `Tuple`, `List`), closures,
evidence tables, handlers, fibers, indirect and effect-operation calls are all rejected with
`Error::Unsupported`.

Primitive operations follow `crates/emela-lir/src/ir.rs`:

- `I32`, `Pos`, `I64`, `U8`: signed `sdiv`/`srem`/`slt`/…; `U32`, `U64`: unsigned
  `udiv`/`urem`/`ult`/…; `Pos` is allowed to wrap. `Add`/`Sub`/`Mul` on `U8` mask the low 8 bits,
  while its division, remainder and comparisons are signed `i32`.
- `Not` is unary logical not on an `i32` truth value.
- `Neg`, `Add`, `Sub`, `Mul`, `Div` work on `F64`; `Rem` on `F64` is unsupported (Cranelift has no
  `frem`).
- Comparisons yield an `i32` (`0` or `1`) by zero-extending Cranelift's I8 truthy result.

## Design decisions

- `Repr::Ref` is passed as a raw 64-bit integer (`types::I64`) so that pure `ref` passthrough and
  `Callee::Direct` calls with `ref` arguments work under the native System V / platform default
  calling convention (`CallConv::triple_default(&triple)`; `CallConv::SystemV` on x86-64 Linux).
  No heap layout, allocation or reference counting is provided.
- Every LIR `VarId` becomes one `cranelift_frontend::Variable`. Structured `If`, `Loop`, `Switch`
  and `Block` statements create a join `Block` that `Term::Yield` (and `Term::Break` for that
  `Block`'s label) branches to; `def_var` in the arms lets `FunctionBuilder` insert block params
  for merges. Loop headers receive new loop-variable definitions on `Term::Recur`. Blocks are
  sealed at the end of the function with `FunctionBuilder::seal_all_blocks`; eager sealing would
  produce better compile times on large functions.
- When all paths out of a compound statement diverge, its join block is filled with a user trap
  (code 1) and the dead tail of the enclosing sequence is skipped.
- `external` functions use a host symbol from the `native`, `c`, `wasm` or `js` binding
  (`HostRef::Global` or `HostRef::Import::name`), falling back to the LIR function name.
- Every generated function is checked with `cranelift_codegen::verifier::verify_function`; a
  failure is returned as `Error::Internal`.

## Limitations relevant to Cranelift vs LLVM evaluation

- Only scalar arithmetic/control flow and direct calls are benchmarkable. There are no host
  calls to a real Emela runtime, no heap objects, no strings, no exceptions/defects (division by
  zero and `MIN / -1` **trap** via Cranelift's `sdiv`/`udiv` rather than raising an Emela defect),
  no unwinding info, no SIMD, no tail calls and no indirect calls.
- `f64` comparisons use Cranelift's ordered `FloatCC` conditions; `Rem` on `F64` is absent.
- `SwitchOn::Lit` uses a linear comparison chain, not a jump table; Cranelift's `br_table` is not
  used. This skews switch-heavy benchmarks relative to a backend that emits jump tables.
- No LIR optimisation passes are run here; only Cranelift's own `opt_level` varies. Function and
  data sections are not split per function, and no debug info or profile data is emitted.
- Float ABI is the platform default; for `Ref`, passing a pointer as `i64` matches the C ABI on
  64-bit targets only.

## Tests

`cargo test -p emela-codegen-cranelift` builds valid LIR modules with `emela_lir::FnBuilder`,
verifies them with `emela_lir::verify`, checks emitted ELF symbols with `object`, rejects
unsupported constructs, and links exported functions with `cc` (`tests/compile.rs`) to run native
code for arithmetic, `if`/`yield`, loops/`recur`/`break`, `switch`, direct calls and `f64`/`i64`/`ref`
ABI values.
