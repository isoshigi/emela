use emela_codegen_native::{Entry, Options, lower, prepare, testkit};

fn lower_source(src: &str) -> emela_nir::Module {
    let core = testkit::to_core(src);
    let prepared = prepare::prepare(&core, &Entry::Main, Options::default())
        .unwrap_or_else(|e| panic!("prepare: {e:#?}"));
    lower(&prepared)
        .unwrap_or_else(|e| panic!("lower: {e:#?}"))
        .nir
}

#[test]
fn lowers_hello() {
    let src = format!(
        "{}\nfn main() {{\n  print(\"hello\")\n}}\n",
        testkit::PRELUDE
    );
    let m = lower_source(&src);
    emela_nir::verify(&m).unwrap();
    let text = emela_nir::dump(&m);
    assert!(text.contains("external main"));
    assert!(text.contains("em_start"));
}

#[test]
fn lowers_corpus_programs() {
    for name in [
        "array.emel",
        "array_map_range.emel",
        "ascii_case.emel",
        "closure.emel",
        "effect.emel",
        "string.emel",
    ] {
        let path = format!(
            "{}/../emela-codegen-c/tests/programs/{name}",
            env!("CARGO_MANIFEST_DIR")
        );
        let Ok(src) = std::fs::read_to_string(&path) else {
            continue;
        };
        let m = lower_source(&src);
        if let Err(e) = emela_nir::verify(&m) {
            std::fs::write("/tmp/opencode/array.nir.txt", emela_nir::dump(&m)).unwrap();
            panic!("{name}: verify failed");
        }
    }
}

#[test]
fn lowers_one_debug() {
    let name = std::env::var("ONE_PROGRAM").unwrap_or_else(|_| "process_args.emel".into());
    let path = format!(
        "{}/../emela-codegen-c/tests/programs/{name}",
        env!("CARGO_MANIFEST_DIR")
    );
    let src = std::fs::read_to_string(path).unwrap();
    let core = testkit::to_core(&src);
    let prepared = prepare::prepare(&core, &Entry::Main, Options::default()).unwrap();
    lower(&prepared).unwrap_or_else(|e| panic!("{e:#?}"));
}

#[test]
fn lowers_all_corpus_programs() {
    let dir = format!(
        "{}/../emela-codegen-c/tests/programs",
        env!("CARGO_MANIFEST_DIR")
    );
    let mut count = 0;
    let mut failures = Vec::new();
    for entry in std::fs::read_dir(&dir).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().and_then(|s| s.to_str()) != Some("emel") {
            continue;
        }
        let src = std::fs::read_to_string(&path).unwrap();
        let core = testkit::to_core(&src);
        match prepare::prepare(&core, &Entry::Main, Options::default()) {
            Ok(prepared) => match lower(&prepared) {
                Ok(out) => {
                    if let Err(e) = emela_nir::verify(&out.nir) {
                        failures.push(format!("{}: verify: {e:?}", path.display()));
                    }
                    count += 1;
                }
                Err(e) => failures.push(format!("{}: lower: {e:?}", path.display())),
            },
            Err(e) => failures.push(format!("{}: prepare: {e:?}", path.display())),
        }
    }
    assert!(count > 50, "lowered only {count} programs");
    assert!(failures.is_empty(), "failures:\n{}", failures.join("\n"));
}

#[test]
fn lowers_all_scalar_records_by_value() {
    let src = format!(
        "{}\ntype Pair(a: Float, b: Float)\nfn step(p: Pair) -> Pair {{\n  Pair(p.a * 0.5, p.b + p.a)\n}}\nfn main() {{\n  p = step(Pair(1.0, 2.0))\n  print(\"#{{p.a}}\")\n}}\n",
        testkit::PRELUDE
    );
    let m = lower_source(&src);
    emela_nir::verify(&m).unwrap();
    assert!(
        m.aggs
            .iter()
            .any(|a| a.name == "Pair" && a.leaves.len() == 2),
        "the Pair layout is missing from NIR"
    );
    let text = emela_nir::dump(&m);
    assert!(text.contains("agg a0 Pair (f64, f64)"), "{text}");
    assert!(text.contains("= agg_get "), "{text}");
}
