# `emela-codegen-llvm`

The direct `emela_lir::Module` (`Stage::RefCounted`) → LLVM IR native backend, built with
[`inkwell`](https://crates.io/crates/inkwell) 0.11 (`llvm23-1`, LLVM 23.1.8). It is not wired into
`emela-driver` yet.

## API

```rust
pub use emela_lir::prepare::{Entry, TestEntry, Run, Error, ErrorKind};
pub enum OptLevel { None, Less, Default, Aggressive }  // Default = Default
pub struct EmitOptions { pub opt: OptLevel }            // Default
#[derive(Debug)] pub enum EmitError { Unsupported(String), Internal(String) }
#[derive(Debug, Clone)] pub struct LlvmOutput {
    pub object: Vec<u8>,
    pub bundled: Vec<(String, String)>,
    pub host_files: Vec<String>,
}

pub fn emit(lir: &emela_lir::Module, entry: &Run, scheduler: &[emela_lir::FnId],
            options: &EmitOptions) -> Result<Vec<u8>, EmitError>;
pub fn emit_output(lir: &emela_lir::Module, entry: &Run, scheduler: &[emela_lir::FnId],
                   options: &EmitOptions) -> Result<LlvmOutput, EmitError>;
pub fn compile(core: &emela_core::Module, entry: &Entry) -> Result<LlvmOutput, Vec<Error>>;
pub fn compile_with(core: &emela_core::Module, entry: &Entry, optimize: bool)
    -> Result<LlvmOutput, Vec<Error>>;
pub fn compile_with_lir(core: &emela_core::Module, entry: &Entry, optimize: bool,
                        lir_options: emela_lir::opt::Options) -> Result<LlvmOutput, Vec<Error>>;
pub fn compile_with_options(core: &emela_core::Module, entry: &Entry, optimize: bool,
                            lir_options: emela_lir::opt::Options,
                            options: EmitOptions) -> Result<LlvmOutput, Vec<Error>>;
```

`compile*` runs `emela_lir::prepare::prepare_with_check` with
`emela_runtime_c::check::unsupported`, then `emit`. `emit` lowers the Heap IR to LLVM IR through an
internal SSA intermediate representation (`src/nir/`, formerly the shared `emela-nir` crate) and
the shared `emela_lir::analysis::values::Values` with `Options::llvm(roots, scheduler)` (no
aggregate leaf cap, fixed C-ABI boundaries kept boxed), links the LLVM IR hot paths of the fixed
runtime (`src/rt_shims.ll`), verifies with `Module::verify()`, runs LLVM's new pass manager
(`default<O1>`/`default<O2>`/`default<O3>` at `OptLevel::Less` and above, and `globaldce` alone at
`OptLevel::None` to drop unreferenced private shims), verifies again, and emits an ELF object file
with `TargetMachine` (`initialize_native`, `RelocMode::PIC`, `CodeModel::Default`).
`EMELA_LLVM_DUMP_PRE` and `EMELA_LLVM_DUMP` print the IR before and after the pass pipeline.

## Lowering decisions

- The private low-level IR is SSA with typed newtype IDs (`LocalId`, `BlockId`, `FuncId`,
  `DataId`, `ExternId`, `AggId`) and a typed `RuntimeFn` / `RuntimeGlobal` ABI catalogue: each
  local is defined once and dominates all its uses; `Op::Phi` becomes an LLVM `phi` at the start
  of its block, so locals need no `alloca`s or `mem2reg`. The only stack allocations are `Op::StackSlot`
  slots (used by `RuntimeOp::Concat` for its parts array), emitted in the entry block after the
  phis.
- `Ty` mapping: `I32` → `i32`, `I64` → `i64`, `F64` → `double`, `Ptr` → opaque `ptr`, `Void` → no
  value, `Pair` → `{ i64, i64 }` (the `em_bytes` C struct returned in `rax:rdx` on x86-64 SysV),
  and `Agg` → one scalar SSA value per leaf (flattened call parameters and struct return values).
- `Op::PtrAdd`, `Op::Load` and `Op::Store` use `inbounds i8` GEPs with accurate alignment (`align 8`
  for 64-bit/pointer values, `align 4` for `i32`); pointer comparisons use `icmp` on `ptr`
  directly. Fast-math flags stay off so FP results match the spec's bit-exact contract.
- Shift amounts are masked to `width - 1` before `shl`/`ashr`/`lshr` to avoid LLVM poison.
- The `em_nrt_*` hot paths of `emela_runtime.h` (reference counting, bin allocation, array reads,
  tags, cons cells, signed division, floating-point floor, const enter) are defined inside the
  emitted LLVM module as private `alwaysinline` functions with `nounwind`, `noalias` (only for
  fresh allocations) and branch weights. Unused shims are not linked. Slow paths remain extern
  calls into `emela_runtime.c`; no `em_nrt_*` external calls remain in the object. The allocator
  and cell-free shims read the `emela_rt_alloc_guarded` / `emela_rt_cell_guarded` constants
  exported by the runtime, so a runtime built with `-DEMELA_ALLOC_STATS` or AddressSanitizer takes
  the same slow path as `emela_runtime.h`. `em_raise*` is
  `cold` but **not** `noreturn` (it records a pending defect and returns); only `em_unreachable` is
  `noreturn`. Layout offsets in `rt_shims.ll` are checked against `emela_runtime_c::abi` by a unit
  test.
- Array elements use the shared `emela_lir::ArrayElementForm`: all-scalar records and tuples are
  stored inline as one 8-byte slot per scalar leaf (`value_size = 8 * slots`, `refs[0] = false`),
  with the descriptor contract from `emela_runtime_c::abi` and the runtime's `em_array_*_agg`
  helpers for boxed boundaries. Reads into a by-value `Agg` destination load the leaves directly;
  `Array.set` writes them on the unique in-place fast path. `ArrayMapRange` keeps the defect
  shortening and drop, and releases a temporary element box after copying a boxed result.
- Descriptors, static nullary objects, static closures, string literals and the scheduler function
  table are constant globals; mutable globals (`em_const` cells, export slots, `em_sched`) are not.
- `DataObject` globals use a packed struct of `[k x i8]` byte chunks and `i64` `ptrtoint` slots
  for relocations, giving exact byte layout and one 8-byte symbol relocation per relocation.

## Tests

`cargo test -p emela-codegen-llvm` builds and runs all 188 programs of
`crates/emela-codegen-c/tests/programs/*.emel` against their `.expected` at both `OptLevel::None`
and `OptLevel::Default` (376 runs) with `EMELA_LEAK_CHECK=1`, and verifies the generated IR and
object (constant globals, alignment, `inbounds`, attributes and zero `em_nrt_*` relocations).
Additional tests cover `@export(c, ...)` across all boundary types and NULL failures,
`@external(c, ...)` NUL-byte strings, Bool/Bytes/Handle external round trips, `ArraySet`'s
`emela_rt_array_owned_at` fast path, `RuntimeOp::Concat`'s entry-block stack slot, a
`-DEMELA_ALLOC_STATS` measurement runtime (fast-path and concat allocation counts), `Entry::Tests`
output, `compile_with_options`, the E2 inline array element programs (round trip, record/tuple/
nested/mixed elements, allocation counts, pre-optimisation IR contract, and a boxed element type),
and the `rt_shims.ll` layout constants and allocator guards against `emela_runtime_c::abi` / the
runtime header.
