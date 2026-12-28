//! The output stage of each target, through [`crate::Backend`], and `emela test` on it.

pub(crate) mod c;
pub(crate) mod js;
pub(crate) mod llvm;
pub(crate) mod testing;
pub(crate) mod wasm;

/// Whether the C compiler flags request a measurement or AddressSanitizer build, where the fixed
/// runtime reads its allocation and cell guards at run time instead of using the unguarded fast
/// paths. `EMELA_CC_ARGS` and `CoreC::with_cc` both pass flags as separate arguments, so the
/// predicates cover `-DEMELA_ALLOC_STATS[=...]`, `-D EMELA_ALLOC_STATS[=...]`, and
/// `-fsanitize=...,address,...`.
pub(crate) fn args_request_alloc_guard(args: &[String]) -> bool {
    let mut defines_next = false;
    for arg in args {
        if defines_next {
            defines_next = false;
            if arg == "EMELA_ALLOC_STATS" || arg.starts_with("EMELA_ALLOC_STATS=") {
                return true;
            }
        }
        if arg == "-D" {
            defines_next = true;
            continue;
        }
        if let Some(rest) = arg.strip_prefix("-D")
            && (rest == "EMELA_ALLOC_STATS" || rest.starts_with("EMELA_ALLOC_STATS="))
        {
            return true;
        }
        if let Some(list) = arg.strip_prefix("-fsanitize=")
            && list.split(',').any(|s| s == "address")
        {
            return true;
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::args_request_alloc_guard;

    fn args(values: &[&str]) -> Vec<String> {
        values.iter().map(|s| (*s).to_owned()).collect()
    }

    #[test]
    fn alloc_guard_is_requested_by_measurement_or_asan_flags() {
        for flags in [
            &["-DEMELA_ALLOC_STATS"][..],
            &["-DEMELA_ALLOC_STATS=1"],
            &["-D", "EMELA_ALLOC_STATS"],
            &["-D", "EMELA_ALLOC_STATS=1"],
            &["-fsanitize=address"],
            &["-fsanitize=undefined,address"],
            &["-O2", "-fsanitize=address,undefined"],
        ] {
            assert!(args_request_alloc_guard(&args(flags)), "{flags:?}");
        }
        for flags in [
            &[][..],
            &["-DEMELA_LEAK_CHECK"],
            &["-fsanitize=undefined"],
            &["-DEMELA_ALLOC_STATS_OFF"],
            &["-O2", "-pthread"],
        ] {
            assert!(!args_request_alloc_guard(&args(flags)), "{flags:?}");
        }
    }
}
