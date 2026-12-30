//! The whole LIR pipeline after [`crate::from_core`]: the LIR optimisation passes ([`crate::opt`])
//! interleaved with the passes from the Flow IR to the Heap IR ([`crate::heap`]).
//!
//! It is apart from both, because it calls into both: the Heap IR passes do not depend on the
//! optimisation passes, and the optimisation passes use the Heap IR's helpers.

use std::sync::OnceLock;

use crate::heap::{convert_closures, explicit_defects, insert_rc, state_machines};
use crate::ir::Module;
use crate::opt;
use crate::opt::borrow_signature::insert_borrow_signature_with;

/// Runs every LIR optimisation and Heap IR pass on a Flow IR module.
pub fn to_heap(m: &mut Module) {
    let _ = to_heap_with(m, true);
}

/// [`to_heap`] with the LIR optimisation passes switched on or off.
///
/// The Flow IR passes run first, on the nested closures and the Flow IR control flow; then closure
/// conversion lifts the closures; then the closure-level passes run, before the state machines make
/// suspension points and frames explicit; then the Heap IR passes make memory and control explicit;
/// then the Heap IR optimisation passes run, with `dup` and `drop` explicit. The returned
/// [`opt::Stats`] is what all of them changed, so a build that turns optimisation off gets an
/// empty one.
///
/// This is [`to_heap_with_options`] with [`opt::Options::default`]: the M3 memory passes that pay
/// for themselves (borrow inference, the `rc` cleanup with the borrow elision and DCE), the switch
/// normalisation, and closure devirtualisation with closure SRA run; drop specialisation and record
/// SRA stay off.
pub fn to_heap_with(m: &mut Module, optimize: bool) -> opt::Stats {
    to_heap_with_options(m, optimize, opt::Options::default())
}

/// [`to_heap_with`] with the LIR pass flags chosen by `options`.
///
/// The sequence is the one of [`to_heap_with`]. When `optimize` is on and
/// [`opt::LirRules::borrow`] is set, borrow inference runs after [`state_machines`] and before
/// [`insert_rc`], so reference counting follows each function's borrowed-parameter signature. With
/// `optimize` off no optimisation runs, borrow inference included; with [`opt::Options::default`]
/// this is exactly [`to_heap_with`].
pub fn to_heap_with_options(m: &mut Module, optimize: bool, options: opt::Options) -> opt::Stats {
    let flow = if optimize {
        opt::run_flow_with(m, options)
    } else {
        opt::run_flow(m, false)
    };
    emit_lir_stats("flow", flow);
    let mut stats = flow;
    convert_closures(m);
    // SRA and closure devirtualisation need lifted closures, and must run before `state_machines`
    // fixes `Suspend::saved` (parent plan §4.3).
    let mid = if optimize {
        opt::run_mid_with(m, options)
    } else {
        opt::run_mid(m, false)
    };
    emit_lir_stats("mid", mid);
    stats.merge(mid);
    explicit_defects(m);
    state_machines(m);
    if optimize && options.rules.borrow {
        stats.merge(insert_borrow_signature_with(m, options.rules.reuse).into_stats());
    }
    insert_rc(m);
    let heap = if optimize {
        opt::run_heap_with(m, options)
    } else {
        opt::run_heap(m, false)
    };
    emit_lir_stats("heap", heap);
    stats.merge(heap);
    stats
}

/// Whether `IRMEASURE_STATS` requests stats output (`1` or `true`,
/// case-insensitive; `0` and other values keep it off). Cached once per process.
fn stats_enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| {
        std::env::var("IRMEASURE_STATS").is_ok_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
    })
}

/// Emits one LIR stage's `Stats` when `IRMEASURE_STATS` is enabled. The `Debug` format is the
/// `IRMEASURE lir-<stage> Stats { field: value, ... }` line read by `aggregate_stats.py`.
fn emit_lir_stats(stage: &str, stats: opt::Stats) {
    if stats_enabled() {
        eprintln!("IRMEASURE lir-{stage} {:?}", stats);
    }
}
