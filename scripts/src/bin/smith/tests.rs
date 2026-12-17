//! Unit tests, `blaze-sim` tape-shrink tests, and `selftest` checks for `BlazeSmith`, the
//! `blaze_zir` 1-hop leaf slicer, upgraded `perses` (Pass 0 + Pass 3c), differential oracle
//! classification, normalized signature deduplication, and `--add-canary` export.

use std::{collections::BTreeMap, fmt::Write as _};

use blaze_own::Alloc;
use blaze_sim::Tape;
use blaze_zir::Extensions;

use super::{
    extract::{
        CanaryMeta, CanaryRung, FailureClusterer, SliceConfig, extract_slices_from_crate,
        extract_slices_from_source, format_canary_test,
    },
    generator::{EditionMode, SmithConfig, generate, generate_from_seed, shrink_tape},
    oracle::{
        ModeOutcome, RunMode, RuntimeDigest, SmithFailKind, classify_outcomes,
        parse_runtime_digest,
    },
    perses::{
        OracleVerdict, ReproHeaderMeta, ShrinkOracle, ShrinkTarget, format_minimized_repro,
        shrink_single_file, zir_is_syntactically_valid, zir_is_syntactically_valid_with,
        zir_top_level_item_count,
    },
};

/// Runs all pure in-process verification checks (invoked by `smith selftest` and `#[test]`).
pub(crate) fn run_all_selftests(alloc: Alloc<'_>) -> Result<usize, String> {
    check_blazesmith_2024_valid(alloc)?;
    check_blazesmith_2040_valid(alloc)?;
    check_tape_shrink_deletes_unused_features(alloc)?;
    check_slicer_leaf_and_1hop(alloc)?;
    check_perses_pass0_1hop_jump(alloc)?;
    check_perses_pass3c_hierarchical_reduction(alloc)?;
    check_differential_classifier_and_clusterer()?;
    check_canary_export_valid(alloc)?;
    Ok(8)
}

fn check_blazesmith_2024_valid(alloc: Alloc<'_>) -> Result<(), String> {
    let cfg = SmithConfig::for_edition(EditionMode::Rust2024);

    // Calm tape must produce a valid minimal program.
    let calm_prog = generate(&Tape::calm(), &cfg);
    if !zir_is_syntactically_valid_with(&calm_prog.source, Extensions::NONE, alloc) {
        return Err("BlazeSmith Rust 2024 calm tape failed ZIR syntax check".to_owned());
    }
    if !calm_prog.source.contains("BLAZESMITH_CHECKSUM=") {
        return Err("BlazeSmith Rust 2024 missing runtime checksum print".to_owned());
    }

    let mut saw_closures = false;
    let mut saw_pin = false;
    let mut saw_generics = false;
    let mut saw_match = false;
    let mut saw_cf = false;

    for seed in 1u64..=32 {
        let (prog, _rec) = generate_from_seed(seed, &cfg);
        if prog.seed != seed || prog.edition != EditionMode::Rust2024 {
            return Err(format!("BlazeSmith Rust 2024 seed={seed} provenance mismatch"));
        }
        if !zir_is_syntactically_valid_with(&prog.source, Extensions::NONE, alloc) {
            return Err(format!("BlazeSmith Rust 2024 seed={seed} failed ZIR syntax check"));
        }
        if prog.source.contains(" as ") {
            return Err(format!("BlazeSmith Rust 2024 seed={seed} unexpectedly emitted `as` cast"));
        }
        saw_closures |= prog.features_emitted.contains(&"closures_upvars");
        saw_pin |= prog.features_emitted.contains(&"pin_super_let");
        saw_generics |= prog.features_emitted.contains(&"generics_traits_mods");
        saw_match |= prog.features_emitted.contains(&"deep_match_patterns");
        saw_cf |= prog.features_emitted.contains(&"control_flow_const");
    }

    if !(saw_closures && saw_pin && saw_generics && saw_match && saw_cf) {
        return Err(format!(
            "BlazeSmith 2024 feature coverage incomplete: closures={saw_closures} pin={saw_pin} generics={saw_generics} match={saw_match} cf={saw_cf}"
        ));
    }
    Ok(())
}

fn check_blazesmith_2040_valid(alloc: Alloc<'_>) -> Result<(), String> {
    let cfg = SmithConfig::for_edition(EditionMode::Blaze202611);
    let mut saw_2040 = false;

    for seed in 1u64..=32 {
        let (prog, _rec) = generate_from_seed(seed, &cfg);
        if prog.seed != seed || prog.edition != EditionMode::Blaze202611 {
            return Err(format!("BlazeSmith Blaze 2026.11 seed={seed} provenance mismatch"));
        }
        if !zir_is_syntactically_valid_with(&prog.source, Extensions::ALL_BLAZE, alloc) {
            return Err(format!("BlazeSmith Blaze 2026.11 seed={seed} failed ZIR syntax check"));
        }
        if prog.source.contains(" as ") {
            return Err(format!("BlazeSmith Blaze 2026.11 seed={seed} emitted forbidden `as` cast"));
        }
        if prog.features_emitted.contains(&"blaze_2040") {
            saw_2040 = true;
            for needle in [".Idle", "ErrA | ErrB", "using ctx: &CapCtx", "u7", "u12", ".{ seed:"] {
                if !prog.source.contains(needle) {
                    return Err(format!(
                        "BlazeSmith Blaze 2026.11 seed={seed} missing expected construct `{needle}`"
                    ));
                }
            }
        }
    }
    if !saw_2040 {
        return Err("BlazeSmith Blaze 2026.11 never emitted blaze_2040 module across 32 seeds".to_owned());
    }
    Ok(())
}

fn check_tape_shrink_deletes_unused_features(alloc: Alloc<'_>) -> Result<(), String> {
    let cfg = SmithConfig::for_edition(EditionMode::Rust2024);
    // Find a seed that emits `closures_upvars` alongside at least 2 other modules.
    let mut chosen = None;
    for seed in 1u64..=64 {
        let (prog, rec) = generate_from_seed(seed, &cfg);
        if prog.features_emitted.contains(&"closures_upvars") && prog.features_emitted.len() >= 3 {
            chosen = Some((seed, prog, rec));
            break;
        }
    }
    let Some((seed, orig_prog, orig_rec)) = chosen else {
        return Err("could not find multi-feature BlazeSmith seed for tape shrink test".to_owned());
    };

    let shrunk = shrink_tape(seed, &orig_rec, &cfg, 128, alloc, |cand| {
        cand.source.contains("run_closures_upvars")
    });
    if !shrunk.program.features_emitted.contains(&"closures_upvars") {
        return Err("tape shrinker lost the failing feature `closures_upvars`".to_owned());
    }
    if shrunk.program.features_emitted.len() >= orig_prog.features_emitted.len() {
        return Err(format!(
            "tape shrinker failed to delete unrelated feature spans ({} -> {})",
            orig_prog.features_emitted.len(),
            shrunk.program.features_emitted.len()
        ));
    }
    if shrunk.shrunk_tape_len >= shrunk.initial_tape_len
        || shrunk.best_tape.len() != shrunk.shrunk_tape_len
        || shrunk.runs == 0
    {
        return Err(format!(
            "tape shrinker did not shorten tape ({} -> {}, runs={})",
            shrunk.initial_tape_len, shrunk.shrunk_tape_len, shrunk.runs
        ));
    }
    Ok(())
}

fn check_slicer_leaf_and_1hop(alloc: Alloc<'_>) -> Result<(), String> {
    let mut files = BTreeMap::new();
    files.insert(
        "src/lib.rs".to_owned(),
        r#"pub struct Point {
    pub x: u64,
    pub y: u64,
}

impl Point {
    pub fn norm(&self) -> u64 {
        self.x.wrapping_mul(self.x).wrapping_add(self.y.wrapping_mul(self.y))
    }
}

pub fn pure_leaf(a: u64, b: u64) -> u64 {
    let s = a.wrapping_add(b);
    let t = s.wrapping_mul(3);
    t ^ a ^ b
}

pub fn one_hop_caller(x: u64, y: u64) -> u64 {
    let p = Point { x, y };
    let h = helper_bias(x);
    p.norm().wrapping_add(h)
}

pub fn external_user(e: ExternalThing) -> ExternalThing {
    let _ = 1 + 2;
    e
}

pub struct UnrelatedNoise {
    pub z: u32,
}
"#
        .to_owned(),
    );
    files.insert(
        "src/helpers.rs".to_owned(),
        "pub fn helper_bias(v: u64) -> u64 {\n    v.wrapping_add(17)\n}\n".to_owned(),
    );

    // 1. Strict leaf mode (`max_depth = 0`) extracts ONLY `pure_leaf`.
    let leaf_cfg = SliceConfig {
        max_depth: 0,
        min_lines: 3,
        max_lines: 100,
        include_stubs: false,
        limit: 0,
        extensions: Extensions::NONE,
        include_tests: false,
    };
    let leaves = extract_slices_from_crate(&files, &leaf_cfg, alloc);
    if !matches!(leaves.as_slice(), [leaf] if leaf.target_fn == "pure_leaf" && leaf.depth == 0) {
        return Err(format!("expected 1 leaf slice `pure_leaf`, got {leaves:?}"));
    }

    // 2. 1-hop mode (`max_depth = 1`, `include_stubs = false`) extracts `pure_leaf` +
    //    `one_hop_caller` (pulling in `Point`, `impl Point`, and cross-file `helper_bias`,
    //    while dropping `UnrelatedNoise` and rejecting `external_user`).
    let hop_cfg = SliceConfig { max_depth: 1, ..leaf_cfg.clone() };
    let hop_slices = extract_slices_from_crate(&files, &hop_cfg, alloc);
    let one_hop = hop_slices
        .iter()
        .find(|s| s.target_fn == "one_hop_caller")
        .ok_or_else(|| "1-hop slicer missed `one_hop_caller`".to_owned())?;
    if !one_hop.source.contains("struct Point")
        || !one_hop.source.contains("impl Point")
        || !one_hop.source.contains("fn helper_bias")
        || one_hop.source.contains("UnrelatedNoise")
    {
        return Err(format!("1-hop slice dependency closure wrong:\n{}", one_hop.source));
    }
    if hop_slices.iter().any(|s| s.target_fn == "external_user") {
        return Err("strict 1-hop mode should not emit slice with unresolved external type".to_owned());
    }
    for s in &hop_slices {
        if !zir_is_syntactically_valid(&s.source, alloc) {
            return Err(format!("extracted slice `{}` failed ZIR syntax check", s.target_fn));
        }
    }

    // 3. With `include_stubs = true`, `external_user` gets a clean `pub struct ExternalThing;` stub.
    let stub_cfg = SliceConfig { include_stubs: true, ..hop_cfg };
    let stub_slices = extract_slices_from_source(
        "src/lib.rs",
        files.get("src/lib.rs").map_or("", String::as_str),
        &stub_cfg,
        alloc,
    );
    let ext = stub_slices
        .iter()
        .find(|s| s.target_fn == "external_user")
        .ok_or_else(|| "include_stubs=true missed `external_user`".to_owned())?;
    if !ext.source.contains("pub struct ExternalThing;") || !zir_is_syntactically_valid(&ext.source, alloc) {
        return Err(format!("stubbed slice invalid:\n{}", ext.source));
    }
    Ok(())
}

struct SubstringBugOracle {
    required: Vec<&'static str>,
    cluster_id: String,
}

impl ShrinkOracle for SubstringBugOracle {
    type FailKind = SmithFailKind;

    fn test_crate(
        &mut self,
        files: &BTreeMap<String, String>,
        _active_deps: &[String],
    ) -> OracleVerdict<SmithFailKind> {
        let src = files.values().next().map_or("", String::as_str);
        let hits = self.required.iter().all(|needle| src.contains(needle));
        OracleVerdict {
            reproduced: hits,
            cluster_id: hits.then(|| self.cluster_id.clone()),
            fail_kind: if hits { SmithFailKind::Ice } else { SmithFailKind::Pass },
            valid_rust: Some(true),
            elapsed_ms: 1,
            fuel_used: 0,
            peak_rss_kb: 0,
        }
    }
}

fn check_perses_pass0_1hop_jump(alloc: Alloc<'_>) -> Result<(), String> {
    let mut big_src = String::new();
    for i in 0..55usize {
        drop(writeln!(big_src, "pub fn noise_{i}(x: u64) -> u64 {{ x + {i} }}\n"));
    }
    big_src.push_str(
        "pub struct TriggerData { pub v: u64 }\n\
         pub fn target_bug() -> u64 {\n    let d = TriggerData { v: 7 };\n    d.v + 1\n}\n",
    );

    let mut oracle = SubstringBugOracle {
        required: vec!["struct TriggerData", "fn target_bug"],
        cluster_id: "ice-pass0".to_owned(),
    };
    let mut target = ShrinkTarget::new("ice-pass0".to_owned(), true);
    target.target_item = Some("target_bug".to_owned());

    let report = shrink_single_file(&big_src, &target, &mut oracle, alloc);
    if !report.reproduced_originally {
        return Err("Pass 0 test failed initial reproduction".to_owned());
    }
    if !report.pass0_sliced {
        return Err("Pass 0 1-hop dependency slice did not fire on 57-item file".to_owned());
    }
    if report.minimized_items > 2 || zir_top_level_item_count(&report.source, alloc) > 2 {
        return Err(format!("expected <= 2 items after Pass 0 + Perses, got {}", report.minimized_items));
    }
    let formatted = format_minimized_repro(
        &report,
        &ReproHeaderMeta {
            original_crate: "selftest-pass0".to_owned(),
            cluster_id: "ice-pass0".to_owned(),
            fail_layer: "l2".to_owned(),
            fail_kind_tag: "ice".to_owned(),
            blast_radius: 1,
            direct_failures: 1,
            transitive_blocked: 0,
        },
    );
    if !formatted.contains("pass0_1hop=true") {
        return Err("format_minimized_repro missing pass0_1hop=true telemetry".to_owned());
    }
    if report.oracle_calls > 40 {
        return Err(format!(
            "Pass 0 should avoid binary-searching 55 noise items, took {} oracle calls",
            report.oracle_calls
        ));
    }
    Ok(())
}

fn check_perses_pass3c_hierarchical_reduction(alloc: Alloc<'_>) -> Result<(), String> {
    let src = r#"pub struct Bag<A, B, C> {
    pub keep_me: u64,
    pub drop_a: u64,
    pub drop_b: u64,
    pub drop_c: u64,
}

pub fn trigger_fn<X, Y>(n: u64) -> u64 {
    let complex_init = 100u64.wrapping_add(200).wrapping_mul(300);
    let out = match n {
        0 => 10,
        1 => 20,
        2 => 30,
        3 => 40,
        99 => 777,
        _ => complex_init,
    };
    out
}
"#;
    let mut oracle = SubstringBugOracle {
        required: vec!["keep_me", "99 => 777", "let complex_init ="],
        cluster_id: "ice-pass3c".to_owned(),
    };
    let target = ShrinkTarget::new("ice-pass3c".to_owned(), true);
    let report = shrink_single_file(src, &target, &mut oracle, alloc);
    if !report.reproduced_originally {
        return Err("Pass 3c test failed initial reproduction".to_owned());
    }
    if report.pass3c_reductions == 0 {
        return Err(format!("Pass 3c made 0 reductions:\n{}", report.source));
    }
    if !zir_is_syntactically_valid(&report.source, alloc) {
        return Err(format!("Pass 3c produced invalid ZIR syntax:\n{}", report.source));
    }
    if report.source.contains("drop_a")
        || report.source.contains("1 => 20")
        || report.source.contains("wrapping_mul(300)")
        || report.source.contains("<A, B, C>")
    {
        return Err(format!(
            "Pass 3c failed to prune unused arms/expr/fields/generics:\n{}",
            report.source
        ));
    }
    Ok(())
}

fn check_differential_classifier_and_clusterer() -> Result<(), String> {
    let parsed = parse_runtime_digest("noise\nBLAZESMITH_CHECKSUM=0123456789abcdef DROPS=42\n");
    if parsed != Some(RuntimeDigest { checksum_hex: 0x0123_4567_89ab_cdef, drops: 42 }) {
        return Err(format!("parse_runtime_digest mismatch: {parsed:?}"));
    }

    let ok_jit = ModeOutcome {
        mode: RunMode::Jit,
        status: 0,
        timed_out: false,
        wall_ms: 12,
        stdout: "BLAZESMITH_CHECKSUM=aaaaaaaaaaaaaaaa DROPS=10\n".to_owned(),
        stderr: String::new(),
        digest: Some(RuntimeDigest { checksum_hex: 0xaaaa_aaaa_aaaa_aaaa, drops: 10 }),
    };
    let diff_aot = ModeOutcome {
        mode: RunMode::Aot,
        status: 0,
        timed_out: false,
        wall_ms: 45,
        stdout: "BLAZESMITH_CHECKSUM=bbbbbbbbbbbbbbbb DROPS=9\n".to_owned(),
        stderr: String::new(),
        digest: Some(RuntimeDigest { checksum_hex: 0xbbbb_bbbb_bbbb_bbbb, drops: 9 }),
    };
    let diff_verdict = classify_outcomes(&[ok_jit.clone(), diff_aot.clone()]);
    if diff_verdict.kind != SmithFailKind::ChecksumDivergence {
        return Err(format!("expected ChecksumDivergence, got {:?}", diff_verdict.kind));
    }
    let diff_aot_2 = ModeOutcome {
        digest: Some(RuntimeDigest { checksum_hex: 0xcccc_cccc_cccc_cccc, drops: 3 }),
        ..diff_aot
    };
    let diff_verdict_2 = classify_outcomes(&[ok_jit.clone(), diff_aot_2]);
    if diff_verdict.cluster_id != diff_verdict_2.cluster_id {
        return Err(format!(
            "ChecksumDivergence cluster_id changed across shrink steps: {:?} vs {:?}",
            diff_verdict.cluster_id, diff_verdict_2.cluster_id
        ));
    }

    let same_aot = ModeOutcome { mode: RunMode::Aot, ..ok_jit.clone() };
    let pass_verdict = classify_outcomes(&[ok_jit, same_aot]);
    if pass_verdict.kind != SmithFailKind::Pass {
        return Err(format!("expected Pass, got {:?}", pass_verdict.kind));
    }

    // Verify 90 noisy error outputs collapse cleanly into exactly 3 distinct root bug clusters!
    let mut clusterer = FailureClusterer::new();
    for i in 0..30usize {
        clusterer.record(
            "ice",
            &format!("thread 'main' panicked at /tmp/blaze-smith-{i}/crates/foo.rs:{i}:12: index out of bounds at 0x{i:08x}"),
            &format!("slice_{i}"),
            "fn a() {}",
        );
        clusterer.record(
            "compile_err",
            &format!("error[E0308]: mismatched types in /Volumes/Projects/blaze/src/x.rs:{i}:4"),
            &format!("slice_b_{i}"),
            "fn b() {}",
        );
        clusterer.record(
            "timeout",
            &format!("timeout in mode=jit after {}ms", 5000 + i),
            &format!("slice_c_{i}"),
            "fn c() {}",
        );
    }
    if clusterer.distinct_count() != 3 {
        return Err(format!(
            "expected 3 deduplicated root clusters from 90 noisy failures, got {}",
            clusterer.distinct_count()
        ));
    }
    Ok(())
}

fn check_canary_export_valid(alloc: Alloc<'_>) -> Result<(), String> {
    let std_snippet = format_canary_test(
        "fn main() { let s = r#\"hi\"#; let _ = s; }\n",
        &CanaryMeta {
            test_name: "smith-ice-deadbeef".to_owned(),
            origin: "blazesmith seed=7".to_owned(),
            signature: "ice-deadbeef: panic".to_owned(),
            rung: CanaryRung::Std,
            expected_exit: 0,
        },
    );
    if !std_snippet.contains("assert_std_pass")
        || !std_snippet.contains("r##\"")
        || !zir_is_syntactically_valid(&std_snippet, alloc)
    {
        return Err(format!("invalid Std canary export:\n{std_snippet}"));
    }

    let b2040_snippet = format_canary_test(
        "#![blaze::edition = \"2026.11\"]\nenum E { A }\nfn main() { let _ = E::A; }\n",
        &CanaryMeta {
            test_name: "union_bug".to_owned(),
            origin: "blazesmith seed=9".to_owned(),
            signature: "mode_divergence-1234".to_owned(),
            rung: CanaryRung::Blaze2040,
            expected_exit: 0,
        },
    );
    if !b2040_snippet.contains("run_no_core(\"blaze-2026.11\"")
        || b2040_snippet.contains("#![blaze::edition")
        || !zir_is_syntactically_valid(&b2040_snippet, alloc)
    {
        return Err(format!("invalid Blaze2040 canary export:\n{b2040_snippet}"));
    }
    Ok(())
}

#[cfg(test)]
#[track_caller]
fn must_ok<T, E: std::fmt::Debug>(result: Result<T, E>, context: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{context}: {error:?}"),
    }
}

#[cfg(test)]
#[test]
fn smith_full_selftest_suite() {
    let alloc = blaze_own::testing::heap().alloc();
    must_ok(run_all_selftests(alloc), "smith selftest suite");
}

#[test]
fn source_budget_skips_generated_files_and_rejects_archive_only_mirrors() {
    let tmp = must_ok(blaze_script::TempDir::new("smith-inputs-"), "temporary source tree");
    let root = tmp.path();
    must_ok(std::fs::create_dir(root.join("target")), "target");
    must_ok(std::fs::write(root.join("target/generated.rs"), "generated"), "generated");
    must_ok(std::fs::write(root.join("mirror.crate"), "archive"), "mirror");
    assert!(super::sources::read(root, 1).is_err());
    must_ok(std::fs::write(root.join("z.rs"), "last"), "z.rs");
    must_ok(std::fs::write(root.join("a.rs"), "first"), "a.rs");
    #[cfg(unix)]
    must_ok(std::os::unix::fs::symlink(root, root.join("0-loop")), "loop");
    let files = must_ok(super::sources::read(root, 1), "bounded read");
    assert_eq!(files.len(), 1);
    assert_eq!(files.get("a.rs").map(String::as_str), Some("first"));
}

#[test]
fn canary_export_is_idempotent() {
    let tmp = must_ok(blaze_script::TempDir::new("smith-canary-"), "temporary canary");
    let path = tmp.path().join("canary.rs");
    let snippet = "#[test]\nfn unique_canary() {\n}\n";
    assert!(must_ok(super::append_canary_to_file(&path, snippet), "publish"));
    assert!(!must_ok(super::append_canary_to_file(&path, snippet), "repeat"));
    assert_eq!(must_ok(std::fs::read_to_string(path), "read"), format!("\n{snippet}\n"));
}
