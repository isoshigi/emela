//! Deterministic, env-gated measurement output for the residual-classification harness.
//!
//! Setting `IRMEASURE_STATS` to `1` or `true` (case-insensitive) makes the Core
//! and LIR pipelines print stable `IRMEASURE ...` lines to stderr. Setting
//! `IRMEASURE_DUMP_CORE` writes the final monomorphic Core IR dump to that path.
//! Both are measurement probes: they never change the module, the output or the
//! exit status, and they are silent unless the environment variables are set.

use std::path::Path;
use std::sync::OnceLock;

use crate::ir::Module;

use super::Stats;
use super::fusion::{LawId, laws};

fn stats_flag(value: &str) -> bool {
    value == "1" || value.eq_ignore_ascii_case("true")
}

pub(crate) fn stats_enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var("IRMEASURE_STATS").is_ok_and(|value| stats_flag(&value)))
}

fn dump_path() -> Option<String> {
    std::env::var("IRMEASURE_DUMP_CORE")
        .ok()
        .filter(|value| !value.is_empty())
}

/// One Core rule's counters. The format is the one `aggregate_stats.py` reads.
pub(crate) fn emit_rule(rule: &str, applied: u32, deopt: u32) {
    if stats_enabled() {
        eprintln!("IRMEASURE core {rule} applied={applied} deopt={deopt}");
    }
}

/// The elementwise group's aggregate line, with all of its counters.
pub(crate) fn emit_elementwise(stats: &Stats) {
    if !stats_enabled() {
        return;
    }
    let applied = stats.flatten
        + stats.project
        + stats.copy
        + stats.dead
        + stats.in_range
        + stats.array_compose;
    eprintln!(
        "IRMEASURE core elementwise applied={applied} deopt={} flatten={} project={} copy={} dead={} in_range={} array_compose={}",
        stats.deopt,
        stats.flatten,
        stats.project,
        stats.copy,
        stats.dead,
        stats.in_range,
        stats.array_compose,
    );
}

fn fusion_applied(stats: &Stats, id: LawId) -> u32 {
    match id {
        LawId::OptionOr => stats.option_or,
        LawId::ArrayGetMatch => stats.array_get_match,
        LawId::BytesOptionOr => stats.bytes_option_or,
        LawId::BytesGetMatch => stats.bytes_get_match,
        LawId::MapMap => stats.map_map,
        LawId::FoldMap => stats.fold_map,
        LawId::FilterMap => stats.filter_map,
        LawId::FoldFilter => stats.fold_filter,
        LawId::MapFilter => stats.map_filter,
        LawId::ArrayMapMap => stats.array_map_map,
        LawId::ArrayFoldMap => stats.array_fold_map,
        LawId::ArrayFilter => stats.array_filter,
        LawId::ArrayFold => stats.array_fold,
        LawId::ArrayMap => stats.array_map,
        LawId::RangeFold => stats.range_fold,
        LawId::RangeMapArray => stats.map_range,
        LawId::RangeMap => stats.range_map,
        LawId::StringConcat => stats.string_concat,
        LawId::ArrayCompose => stats.array_compose,
        LawId::ArrayPipeline => 0,
    }
}

fn fusion_counts(stats: &Stats) -> Vec<u32> {
    laws()
        .iter()
        .filter(|law| law.implemented())
        .map(|law| fusion_applied(stats, law.id))
        .collect()
}

/// Emits the final Core/IR summary lines (`fusion-stats`) and writes the Core dump when requested.
///
/// `fusion-stats` lists the applied counters of the implemented fusion laws in registry
/// order (19 values, excluding the reserved `array_pipeline`), matching the format read by
/// `aggregate_stats.py`.
pub(crate) fn finalize(module: &Module, stats: &Stats) {
    if stats_enabled() {
        let counts: Vec<String> = fusion_counts(stats)
            .into_iter()
            .map(|count| count.to_string())
            .collect();
        eprintln!("IRMEASURE core fusion-stats [{}]", counts.join(", "));
    }
    if let Some(path) = dump_path() {
        if let Some(parent) = Path::new(&path).parent()
            && !parent.as_os_str().is_empty()
        {
            let _ = std::fs::create_dir_all(parent);
        }
        let _ = std::fs::write(&path, crate::dump(module));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn range_map_array_uses_its_own_counter() {
        let stats = Stats {
            map_range: 7,
            range_map: 3,
            ..Stats::default()
        };
        assert_eq!(fusion_applied(&stats, LawId::RangeMapArray), 7);
        assert_eq!(fusion_applied(&stats, LawId::RangeMap), 3);
        let implemented: Vec<LawId> = laws()
            .iter()
            .filter(|law| law.implemented())
            .map(|law| law.id)
            .collect();
        let counts = fusion_counts(&stats);
        assert_eq!(implemented.len(), 19);
        let range_map_array = implemented
            .iter()
            .position(|id| *id == LawId::RangeMapArray)
            .expect("RangeMapArray is implemented");
        let range_map = implemented
            .iter()
            .position(|id| *id == LawId::RangeMap)
            .expect("RangeMap is implemented");
        assert_eq!(counts[range_map_array], 7);
        assert_eq!(counts[range_map], 3);
        assert_ne!(counts[range_map_array], counts[range_map]);
    }

    #[test]
    fn stats_flag_accepts_only_1_or_true() {
        assert!(stats_flag("1"));
        assert!(stats_flag("true"));
        assert!(stats_flag("TRUE"));
        assert!(!stats_flag("0"));
        assert!(!stats_flag(""));
        assert!(!stats_flag("yes"));
        assert!(!stats_flag(" false "));
    }
}
