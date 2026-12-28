# `emela-codegen-llvm`

The direct `emela_lir::Module` (`Stage::RefCounted`) → LLVM IR native backend, built with
[`inkwell`](https://crates.io/crates/inkwell) 0.11 (`llvm23-1`, LLVM 23.1.8). `emela-driver`'s
`CoreNative` uses it for `Target::Native` and the CLI; it emits `main.o` and ThinLTO-ready `main.bc`
and links them with the fixed C runtime and host C files through the selected C compiler. A
Clang-compatible selected compiler links `main.bc` with `-flto=thin`; other compilers, or a failed
ThinLTO link, fall back to `main.o`. `CoreC` remains for the C backend regression tests.

## API

```rust
pub use emela_lir::prepare::{Entry, TestEntry, Run, Error, ErrorKind};
pub enum OptLevel { None, Less, Default, Aggressive }  // Default = Default
pub enum AllocGuard { Normal, Runtime }                // Default = Normal
pub enum MetadataMode { On, Off }                      // Default = On
pub struct EmitOptions {
    pub opt: OptLevel,
    pub alloc_guard: AllocGuard,
    pub profiling: bool,
    pub metadata: MetadataMode,
}                                                      // Default
#[derive(Debug)] pub enum EmitError { Unsupported(String), Internal(String) }
#[derive(Debug, Clone)] pub struct LlvmOutput {
    pub object: Vec<u8>,
    pub bitcode: Vec<u8>,
    pub bundled: Vec<(String, String)>,
    pub host_files: Vec<String>,
    pub symbols: Vec<emela_lir::Symbol>,
}

pub fn emit(lir: &emela_lir::Module, entry: &Run, scheduler: &[emela_lir::FnId],
            options: &EmitOptions) -> Result<Vec<u8>, EmitError>;
pub fn emit_bitcode(lir: &emela_lir::Module, entry: &Run, scheduler: &[emela_lir::FnId],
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
`emela_runtime_c::check::unsupported`, then `emit_output`. `emit` lowers the Heap IR straight to
LLVM IR through the thin `inkwell` builder wrapper in `src/emit/` (there is no private SSA/CFG
intermediate representation and no second SSA construction pass) and the shared
`emela_lir::analysis::values::Values` with `Options::llvm(roots, scheduler)` (no aggregate leaf cap,
fixed C-ABI boundaries kept boxed). The runtime ABI catalogue is `src/abi.rs`, and descriptors,
layout, static objects and entry/export/state-machine functions are emitted directly in
`src/emit/` and `src/layout.rs`. `emit` links the LLVM IR hot paths of the fixed runtime
(`src/rt_shims.ll`) with the allocation guard mode chosen by `EmitOptions::alloc_guard`, verifies
with `Module::verify()`, runs LLVM's new pass manager (`default<O1>`/`default<O2>`/`default<O3>` at
`OptLevel::Less` and above, and `globaldce` alone at `OptLevel::None` to drop unreferenced private
shims and internal functions), verifies again, and emits an ELF object file with `TargetMachine`
(`initialize_native`, `RelocMode::PIC`, `CodeModel::Default`).

`emit_bitcode` runs the same module preparation and pipeline and returns bitcode with the native
target triple, data layout and a ThinLTO module summary index. The summary is built inside LLVM
through `assign-guid` and `embed-bitcode<thinlto;emit-summary>`; no external LLVM CLI is invoked.
`emit_output` runs the object pass first and then the bitcode pass, so the ELF object never contains
the embedded module constant, and returns the object, bitcode, bundled and host C files, and the
profiling symbols. `EMELA_LLVM_DUMP_PRE` and `EMELA_LLVM_DUMP` print the IR before and after the
pass pipeline.

## Lowering decisions

- LIR locals map to LLVM `alloca`s created in a dedicated entry block. Every operation is emitted
  directly through `inkwell`; the builder keeps Rust-side handles (`LocalId`, `BlockId`, `Value`)
  and typed metadata, not an intermediate IR. LLVM's `mem2reg`/SROA recover SSA during
  optimisation, and `OptLevel::None` emits valid stack-resident IR without any optimisation pass.
  Static data, descriptors, string literals, entry thunks, exports, test main and state machines
  are emitted into the module as they are lowered. Runtime calls use the typed `RuntimeFn` /
  `RuntimeGlobal` catalogue in `src/abi.rs`, which also maps hot-path entry points to their
  private `emela_rt_*` shims.
- `Ty` mapping: `I32` → `i32`, `I64` → `i64`, `F64` → `double`, `Ptr` → opaque `ptr`, `Void` → no
  value, `Pair` → `{ i64, i64 }` (the `em_bytes` C struct returned in `rax:rdx` on x86-64 SysV),
  and `Agg` → one scalar leaf per alloca slot with flattened call parameters and struct return
  values. An `Agg -> Any` conversion boxes the value and wraps it in an owning `Any` box
  (`refs = {true}`) recorded in a per-conversion view slot that is released on returns and when a
  later iteration overwrites it; `Any -> Agg` unboxes slot 0, and `Any -> Void` emits no value
  work because reference counting owns the release.
- `PtrAdd`, `Load` and `Store` use `inbounds i8` GEPs with accurate alignment (`align 8` for
  64-bit/pointer values, `align 4` for `i32`); pointer comparisons use `icmp` on `ptr` directly.
  Fast-math flags stay off so FP results match the spec's bit-exact contract.
- Shift amounts are masked to `width - 1` before `shl`/`ashr`/`lshr` to avoid LLVM poison.
- The `em_nrt_*` hot paths of `emela_runtime.h` (reference counting, bin allocation, array reads,
  tags, cons cells, signed division, floating-point floor, const enter) are defined inside the
  emitted LLVM module as private `alwaysinline` functions with `nounwind`, `noalias` (only for
  fresh allocations) and branch weights. Unused shims are not linked. Slow paths remain extern
  calls into `emela_runtime.c`; no `em_nrt_*` external calls remain in the object. At
  `AllocGuard::Normal` the allocator and cell-free guard loads and branches are removed from the
  shim IR before parsing, so normal builds have no guard load or branch at any optimisation level;
  at `AllocGuard::Runtime` the shims read the `emela_rt_alloc_guarded` / `emela_rt_cell_guarded`
  constants exported by the runtime, so a runtime built with `-DEMELA_ALLOC_STATS` or
  AddressSanitizer takes the same guarded path as `emela_runtime.h`. `em_raise*` is `cold` but
  **not** `noreturn` (it records a pending defect and returns); only `em_unreachable` is `noreturn`.
  Layout offsets and guard constants in `rt_shims.ll` are checked against `emela_runtime_c::abi`
  by a unit test.
- Typed builder metadata attaches `!tbaa`, `!prof` and `!invariant.load` conservatively. `!prof`
  branch weights are attached only to structurally cold paths (defect/failure edges, bounds and
  null checks, allocation and copy-on-write slow paths), never to loops or general branches. TBAA
  has five coarse disjoint regions: `Static`, `HeapHeader`, `HeapSlot`, `Stack` and
  `MutableGlobal`; all `em_word` slots, floats, `Int64` values, records, arrays and boxed values
  share `HeapSlot`, so union/type-punned/runtime views stay sound, and closure, string and bytes
  data are left untagged. `!invariant.load` is attached only to immutable descriptor field loads
  in `rt_shims.ll`; heap headers/slots, `em_const` cells, mutable globals, `em_sched` and
  `em_bins` never carry it. `MetadataMode::Off` omits every `!prof`, `!tbaa` and
  `!invariant.load` attachment and metadata node from both the direct lowering and the linked
  shims (while keeping alloc-guard preprocessing). Tests check the pre-optimisation metadata in
  both modes, that loops keep no invented weights, and that an invariant descriptor load is
  folded or hoisted out of a loop.
- Array elements use the shared `emela_lir::ArrayElementForm`: all-scalar records and tuples are
  stored inline as one 8-byte slot per scalar leaf (`value_size = 8 * slots`, `refs[0] = false`),
  with the descriptor contract from `emela_runtime_c::abi` and the runtime's `em_array_*_agg`
  helpers for boxed boundaries. Reads into a by-value `Agg` destination load the leaves directly;
  `Array.set` writes them on the unique in-place fast path (and drops the returned array when the
  destination is `None`); `ArrayFill` has a pointer-typed fallback for its boxed form.
  `ArrayMapRange` keeps the defect shortening and drop, and releases a temporary element box after
  copying a boxed result. `Values` lets `ArrayStoreUnchecked` produce aggregate elements for LLVM.
- Descriptors, static nullary objects, static closures, string literals and the scheduler function
  table are constant globals; mutable globals (`em_const` cells, export slots, `em_sched`) are not.
- `DataObject` globals use a packed struct of `[k x i8]` byte chunks and `i64` `ptrtoint` slots
  for relocations, giving exact byte layout and one 8-byte symbol relocation per relocation.
- With `EmitOptions::profiling`, functions made from Emela functions carry their path as the ELF
  symbol (through the shared `emela_lir::symbols::Symbols` naming and role rules), are marked
  `noinline`, and every defined module function gets `frame-pointer="all"`. The test main emits
  `em_test_start` only in a profiling build. `LlvmOutput::symbols` lists the same symbols, order
  and wrapper flags as the C backend, and the driver writes `symbols.tsv` and feeds the profiler
  from those shared symbols.

## Tests

`cargo test -p emela-codegen-llvm` builds and runs all 188 programs of
`crates/emela-codegen-c/tests/programs/*.emel` against their `.expected` at both `OptLevel::None`
and `OptLevel::Default` (376 runs) with `EMELA_LEAK_CHECK=1`, and verifies the generated IR and
object (constant globals, alignment, `inbounds`, attributes and zero `em_nrt_*` relocations).
Additional tests cover `@export(c, ...)` across all boundary types and NULL failures, release of
a `Handle` argument when a later `String` is NULL and `em_run` receiving `EM_REPR_VOID` with
`suspends = 0`, `@external(c, ...)` NUL-byte strings, Bool/Bytes/Handle external round trips,
`ArraySet`'s `emela_rt_array_owned_at` fast path, `RuntimeOp::Concat`'s entry-block stack slot, a
`-DEMELA_ALLOC_STATS` measurement runtime (fast-path and concat allocation counts),
`Agg <-> Any` round trips without leaks, `AllocGuard::Normal` / `Runtime` IR differences, typed
metadata and branch-weight conservatism, invariant descriptor load folding/hoisting, `Entry::Tests`
output, `em_test_start` only in profiling builds, profiling symbol naming and frame pointers,
`compile_with_options`, bitcode magic/triple/data layout, ThinLTO module summaries, Clang
ThinLTO linking, bitcode alloc-guard modes, the E2 inline array element programs (round trip,
record/tuple/nested/mixed elements, allocation counts, pre-optimisation IR contract, and a boxed
element type), and the `rt_shims.ll` layout constants and allocator guards against
`emela_runtime_c::abi` / the runtime header.
