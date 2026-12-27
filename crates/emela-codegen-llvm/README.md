# `emela-codegen-llvm`

An LLVM backend for Emela's verified native IR (`emela_nir::Module`), built with
[`inkwell`](https://crates.io/crates/inkwell) 0.11 (`llvm23-1`, LLVM 23.1.8). It is not wired into
`emela-driver`.

## API

```rust
pub enum OptLevel { None, Less, Default, Aggressive }  // Default = Default
pub struct EmitOptions { pub opt: OptLevel }            // Default
#[derive(Debug)] pub enum EmitError { Unsupported(String), Internal(String) }

pub fn emit(module: &emela_nir::Module, options: &EmitOptions) -> Result<Vec<u8>, EmitError>
```

`emit` lowers a NIR module to LLVM IR, verifies it with `Module::verify()`, runs LLVM's new pass
manager (`default<O1>`/`default<O2>`/`default<O3>` at `OptLevel::Less` and above), verifies again
and emits an x86-64 Linux ELF object file with `TargetMachine`. Native target initialisation uses
`Target::initialize_native` with `RelocMode::PIC` and `CodeModel::Default`.

## Lowering decisions

- NIR is in SSA form: each local is defined exactly once and dominates all its uses. Each local
  maps directly to an LLVM SSA value (parameters to function parameters), and each `Op::Phi`
  becomes an LLVM `phi` at the start of its block. No `alloca`s are emitted; `mem2reg` remains in
  the pass pipeline at `OptLevel::Less`+ but has nothing to promote.
- `Ty` mapping: `I32` → `i32`, `I64` → `i64`, `F64` → `double`, `Ptr` → opaque `ptr`, `Void` → no
  value, `Pair` → `{ i64, i64 }` (the `em_bytes` C struct returned in `rax:rdx` on x86-64 SysV).
- `Op::Convert` zero-extends or truncates integers and uses `SIToFP` for int-to-double; pointer
  operands use `ptrtoint`. `Op::Bitcast` handles `i64` ↔ `ptr` and `i64` ↔ `double`.
- `Op::PtrAdd`, `Op::Load` and `Op::Store` use `i8` GEPs for byte offsets.
- Shift amounts are masked to `width - 1` before `shl`/`ashr`/`lshr` to avoid LLVM poison.
- Comparisons produce an `i32` (0 or 1); float comparisons use ordered predicates.
- `Op::Call` uses the `Sig` on the instruction for direct, extern and indirect calls.
- `Extern` symbols are classified by use: a called extern becomes an LLVM function declaration;
  an extern whose address is only taken becomes an external `i8` global declaration. Extern names
  matching a defined function or data object resolve to that local definition (for example
  `em_sched`), avoiding duplicate symbols.
- `DataObject` globals use a packed struct of `[k x i8]` byte chunks and `i64` `ptrtoint` slots
  for relocations, giving exact byte layout and one 8-byte symbol relocation per relocation.

## Tests

`cargo test -p emela-codegen-llvm` runs end-to-end tests with
`emela_codegen_native::testkit` (Core → NIR → verified object → linked executable, with
`EMELA_LEAK_CHECK=1`) against corpus `.expected` files and small inline programs, plus direct NIR
tests covering the full instruction set, control flow, data relocations, externs, the pair ABI
and all optimisation levels.
