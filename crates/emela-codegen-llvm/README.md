# `emela-codegen-llvm`

A minimal LLVM IR prototype backend for the Emela low IR (LIR), built with
[`inkwell`](https://crates.io/crates/inkwell) 0.11 (`llvm23-1`, LLVM 23.1.8). It exists to evaluate
LLVM code generation against the other native backend on small, numeric LIR programs. It is **not**
a complete Emela backend and is not wired into `emela-driver`.

## API

```rust
pub struct Output {
    pub ir: String,       // valid LLVM 23 IR (`.ll`)
    pub object: Vec<u8>,  // native ELF object bytes from LLVM's TargetMachine
    pub functions: usize, // number of defined functions emitted
    pub stmts: usize,     // number of LIR statements lowered
}

pub enum Error {
    Unsupported { feature: String, detail: String },
    Internal(String),
}

pub fn compile(module: &emela_lir::Module) -> Result<Output, Error>;
pub fn compile_ir(module: &emela_lir::Module) -> Result<String, Error>;
pub fn compile_with_opt(module: &emela_lir::Module, opt: OptLevel) -> Result<Output, Error>;
```

`compile_with_opt` maps `OptLevel::{None, Less, Default, Aggressive}` to LLVM's
`OptimizationLevel` and runs `default<O1>` / `default<O2>` / `default<O3>` (which includes
`mem2reg`) through the LLVM new pass manager at `Less` and above. Native target initialisation
uses `Target::initialize_native` and `TargetMachine::get_default_triple` with `RelocMode::PIC`;
`module.verify()` runs before object emission.

## Supported LIR subset

Any `emela_lir::Stage` (Flow or later) is accepted, provided every construct used is in the subset:

- **Representations**: `I32` → `i32`, `I64` → `i64`, `F64` → `double`, `Ref` → opaque `ptr`,
  `Void` → no SSA value.
- **Functions**: defined functions and declarations (`body: None`, including `external: Some(..)`).
  `exported` functions get `ExternalLinkage`; other definitions get `InternalLinkage`. For external
  declarations, the symbol comes from the first `c` / `native` / any `@external` binding's host
  name, falling back to the LIR function name. Calls are direct (`Callee::Direct`) only.
- **Values**:
  - `Const`: `Int` (`i32`), `Int64` (`i64`), `Float` (`f64`), `Bool` (`i32` 0/1), and `String`
    (a private constant NUL-terminated `[N x i8]` global, represented as `ptr`). `Unit` has no SSA
    value.
  - `Prim` for `PrimTy::{I32, Pos, I64, U8, U32, U64, F64}` with all 13 `PrimOp` variants where
    defined: `Add`, `Sub`, `Mul`, `Div`, `Rem`, `Neg`, `Not` (unary logical not, `I32` only),
    `Eq`, `Ne`, `Lt`, `Le`, `Gt`, `Ge`. Signed `sdiv`/`srem`/`slt`/… for `I32`/`Pos`/`I64`/`U8`,
    unsigned `udiv`/`urem`/`ult`/… for `U32`/`U64`, ordered `fcmp` for `F64`, and low-8-bit
    masking for `U8` `Add`/`Sub`/`Mul`/`Neg`. Comparisons return an `i32` (0 or 1), not `i1`.
    Integer division/remainder guards a zero divisor (and the signed `INT_MIN / -1` overflow) with
    a call to `llvm.trap` plus `unreachable`, avoiding LLVM poison.
  - `Call` with `suspends: false` and `on_fail: None`.
  - `Coerce` when source and destination representations agree (identity; no boxing/unboxing).
- **Statements**: `Let`, `If`, `Loop`, `Block`.
- **Terminators**: `Return`, `Yield`, `Break`, `Recur`, `Unreachable`.

Everything else returns `Error::Unsupported { feature, detail }`, including `Stmt::Switch`,
`Stmt::Protect`, `Stmt::Dup`, `Stmt::Drop`, `Value::Builtin`, heap allocation (`Make`, `Tuple`,
`List`), closures (`Closure`, `FnRef`, `MakeClosure`, `EnvGet`), handlers/evidence (`EvLookup`,
`EvExtend`, `Handler`, `Callee::Op`), fibers, `Value::Runtime`, `Term::Fail`, `Term::Defect`,
`Term::Unwind`, suspending functions/calls, `on_defect`, `on_suspend`, and `on_fail`.

## Lowering decisions

Every LIR variable gets an `alloca` in the function's entry block; values flow through `load` and
`store` instead of SSA phi nodes. LIR variables are immutable and single-assignment, so each arm
of an `If` stores its yielded value directly into the compound statement's `dst` alloca before
branching to the merge block; `Loop` stores `inits` / `Recur` arguments into the loop variables'
allocas, and `Term::Break` stores its value into the enclosing `Block`'s `dst` alloca. This keeps
the lowering small and verifier-clean for nested structured control flow; `mem2reg` (at `OptLevel`
`Less`+) promotes the allocas to SSA registers.

## Limitations relevant to LLVM vs Cranelift evaluation

- Only scalar numeric control-flow code and direct calls are compiled; no heap/reference counting,
  exceptions/defects, closures, effects, or suspending state machines. Neither backend's real
  runtime layout or ABI is exercised here.
- Strings are raw NUL-terminated private globals, **not** Emela's reference-counted `String`
  objects. They are useful only for passing literals to C declarations in prototype tests.
- `Function::borrowed` and `drop_kinds` / `unpacks` / `reuse` / `rc_local_bases` are ignored.
- Integer division by zero and signed `INT_MIN / -1` trap (abort) instead of propagating an Emela
  defect; floating-point division by zero follows IEEE 754 (`inf` / `NaN`).
- No debug info, no tail-call optimisation, no special calling-convention handling, and no
  integration with `emela-driver` or the Emela runtime.

## Tests

`cargo test -p emela-codegen-llvm` validates constructed LIR modules with `emela_lir::verify`,
lowers them, parses the generated IR back with `inkwell` and runs `Module::verify()`, checks
unsupported constructs, and links an emitted ELF object with `cc` into a native executable whose
results are asserted at run time.
