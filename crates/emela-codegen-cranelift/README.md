# emela-codegen-cranelift

Cranelift backend for the verified Emela NIR (`emela-nir`). It lowers a `emela_nir::Module` to
Cranelift IR and emits a host-native ELF object file carrying all functions, data objects and
external linkage symbols, so a caller can link it with the fixed Emela C runtime and `cc`.

## API

```rust
pub enum OptLevel { None, Speed, Size } // Default: Speed
pub struct EmitOptions { pub opt: OptLevel } // Default
pub enum EmitError { Unsupported { feature, detail }, Internal(String) }

pub fn emit(module: &emela_nir::Module, options: &EmitOptions) -> Result<Vec<u8>, EmitError>;
```

The older LIR prototype API (`compile`, `compile_with_opt`, `compile_ir`, `Output`, `Error`) is
retained for `emela-backend-bench` at the evaluation commit; new callers should use `emit`.

## Lowering decisions

- **Locals.** Every NIR local gets one 8-byte, 8-byte-aligned explicit stack slot. Incoming
  parameters (locals `0..sig.params.len()`) are stored into their slots at entry, every local read
  loads from its slot, every result stores into its destination slot, and `Op::AddrOfLocal` returns
  the slot address. There is one source of truth for each local, even when a runtime helper takes
  its address.
- **Types.** `I32 -> i32`, `I64`/`Ptr -> i64` (64-bit host), `F64 -> f64`, `Void` -> no value,
  `Pair` -> two `i64` results (the x86-64 System V C ABI for `em_bytes` in rax:rdx).
- **Externs.** Externs used through `Op::AddrOfExtern` or data relocations are declared as imported
  data objects; externs used through `Callee::Extern` are declared as imported functions. Unused
  externs are skipped so a symbol defined in this object is not turned into an import.
- **Data.** `DataDescription::define` with alignment and `write_function_addr` / `write_data_addr`
  relocations for all 8-byte pointer slots. Data is writable (constant cells and `em_sched` are
  written at run time, and absolute relocations link cleanly in PIE).
- **Control flow.** NIR basic blocks map one-to-one to Cranelift blocks; `Switch` uses a comparison
  chain (works for i32/i64 and sparse keys), `Unreachable` emits a trap. Every function is checked
  with `cranelift_codegen::verifier::verify_function` before assembly.
- **Target.** `cranelift_native::builder()` for the host, `CallConv::triple_default`, and
  `cranelift_object::{ObjectBuilder, ObjectModule}` for ELF emission. `OptLevel` maps to Cranelift's
  `opt_level` setting (`none`, `speed`, `speed_and_size`). Linking with the fixed C runtime requires
  `-lm` (the runtime calls `fmod` and `round`), as in the C backend's test harness.

## Tests

`tests/nir_direct.rs` builds valid NIR modules directly, verifies them with `emela_nir::verify`,
emits objects, links them with the fixed runtime and executes them (covering arithmetic, control
flow, stack slots, direct/extern/indirect calls, data/function relocations, exported symbols and
`Pair` returns). `tests/nir_backend.rs` uses `emela_codegen_native::testkit` to run Emela source
programs and compare stdout/stderr/exit code with `crates/emela-codegen-c/tests/programs/*.expected`.
