//! Unit tests, Parquet round-trip verification, `blaze-tab` parsing checks, and `blaze-sim`
//! deterministic simulation tests with typed planted-bug controls.

use core::fmt;

use blaze_int::Int;
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, FixedString, LinearGuard, planted::Planted};
use blaze_sim::{Broken, Config, NoPlant, Tape, controls};

use crate::{
    CAUSAL_SCHEMA, CausalGraph, CausalMeta, CausalParquetError, CausalPlant, CauseKind, StageKind,
    TaskInput, attribute_causal_forest, attribute_causal_forest_planted, read_causal_parquet,
    render_path_tab, render_summary_tab, render_top_roots_tab, render_wasted_tab,
    write_causal_parquet,
};

#[cfg(test)]
#[track_caller]
fn must_ok<#[blaze::linear] T, E: fmt::Debug>(result: Result<T, E>, context: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{context}: {error:?}"),
    }
}

#[cfg(test)]
#[track_caller]
fn must_some<T>(value: Option<T>, context: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{context}: got None"),
    }
}

#[cfg(test)]
#[track_caller]
fn must_err<T: fmt::Debug, E>(result: Result<T, E>, context: &str) -> E {
    match result {
        Err(error) => error,
        Ok(value) => panic!("{context}: got Ok({value:?})"),
    }
}

fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn assert_cone(graph: &CausalGraph<Alloc<'_>>, task_idx: u32, expected: &[u32]) {
    let alloc = heap();
    let cone = with alloc = alloc { must_ok(graph.impact_cone(task_idx), "compute impact cone") };
    let cone = LinearGuard::new(cone, |v| v.drop_with(alloc));
    assert_eq!(cone.as_slice(), expected);
}

fn task<'a>(
    task_id: u64,
    label: &'a str,
    crate_name: &'a str,
    stage: StageKind,
    cause_kind: CauseKind,
    parent_idx: i32,
) -> TaskInput<'a> {
    TaskInput {
        task_id,
        label,
        crate_name,
        stage,
        wave: 0,
        cause_kind,
        parent_idx,
        definer_label: "",
        cell_kind: "",
        was_digest: 0,
        now_digest: task_id.wrapping_mul(0x9e37_79b9_7f4a_7c15),
        identical: false,
        cells_moved: 1,
        start_ns: 0,
        dur_ns: 100,
        worker_id: 0,
        failed: false,
    }
}

#[test]
fn query_buffers_release_every_partial_allocation() {
    let root = task(1, "root", "x", StageKind::Units, CauseKind::New, -1);
    let mut child = task(2, "child", "x", StageKind::Names, CauseKind::ReadMoved, 0);
    child.identical = true;
    child.definer_label = "root";
    child.cell_kind = "unit_graph";
    let graph = attribute_causal_forest(&[root, child], heap());
    let events = must_ok(blaze_own::testing::every_failure(&heap(), |provider| {
        let arena = blaze_own::Erased::new(provider);
        with alloc = arena.handle() {
            let roots = graph.top_roots(1)?;
            roots.free();
            let cells = graph.overbroad_cells(1)?;
            cells.free();
            let cone = graph.impact_cone(0)?;
            cone.free();
        }
        Ok::<_, blaze_own::AllocFailure>(())
    }), "exercise every query allocation failure");
    assert!(events > 0);
}

#[test]
fn linear_chain_attribution_path_and_impact_cone() {
    let alloc = heap();
    let mut t0 = task(10, "Units(app)", "app", StageKind::Units, CauseKind::New, -1);
    t0.dur_ns = 100;
    t0.start_ns = 10;
    t0.was_digest = 0;
    t0.now_digest = 0x1111;

    let mut t1 = task(20, "Names(app)", "app", StageKind::Names, CauseKind::ReadMoved, 0);
    t1.definer_label = "Units(app)";
    t1.cell_kind = "unit_graph";
    t1.dur_ns = 250;
    t1.start_ns = 110;
    t1.was_digest = 0x2000;
    t1.now_digest = 0x2222;
    t1.wave = 1;

    let mut t2 = task(30, "Bodies(app::main)", "app", StageKind::Bodies, CauseKind::KeyMoved, 1);
    t2.definer_label = "Names(app)";
    t2.cell_kind = "item_ns";
    t2.dur_ns = 400;
    t2.start_ns = 360;
    t2.was_digest = 0x3333;
    t2.now_digest = 0x3333;
    t2.identical = true;
    t2.cells_moved = 0;
    t2.wave = 2;

    let graph = attribute_causal_forest(&[t0, t1, t2], alloc);
    assert_eq!(graph.len(), 3);

    let r0 = must_some(graph.row(0), "causal row");
    let r1 = must_some(graph.row(1), "causal row");
    let r2 = must_some(graph.row(2), "causal row");

    assert_eq!((r0.root_idx, r0.depth, r0.fanout_direct, r0.fanout_total, r0.wasted_descendants, r0.subtree_dur_ns), (0, 0, 1, 2, 1, 750));
    assert_eq!((r1.root_idx, r1.depth, r1.fanout_direct, r1.fanout_total, r1.wasted_descendants, r1.subtree_dur_ns), (0, 1, 1, 1, 1, 650));
    assert_eq!((r2.root_idx, r2.depth, r2.fanout_direct, r2.fanout_total, r2.wasted_descendants, r2.subtree_dur_ns), (0, 2, 0, 0, 0, 400));
    assert_eq!(r0.root_label.as_str(), "Units(app)");
    assert_eq!(r1.root_label.as_str(), "Units(app)");
    assert_eq!(r2.root_label.as_str(), "Units(app)");

    let path = graph.shortest_path_to(2);
    assert_eq!(path.len(), 3);
    assert_eq!(path[0].task_idx, 0);
    assert_eq!(path[1].task_idx, 1);
    assert_eq!(path[2].task_idx, 2);
    assert_eq!(path[1].cell_kind.as_str(), "unit_graph");
    assert_eq!(path[1].was_digest, 0x2000);
    assert_eq!(path[1].now_digest, 0x2222);
    assert_eq!(path[2].cell_kind.as_str(), "item_ns");
    assert_eq!(path[2].dur_ns, 400);
    assert!(path[2].identical);
    assert!(graph.shortest_path_to(99).is_empty());

    assert_cone(&graph, 0, &[1, 2]);
    assert_cone(&graph, 1, &[2]);
    assert_cone(&graph, 2, &[]);
    assert_cone(&graph, 99, &[]);
}

#[test]
fn forest_top_roots_tie_breaking_and_stage_cutoffs() {
    let alloc = heap();

    // Root 0: subtree_dur = 500, fanout_total = 1 (child 1)
    let mut r0 = task(1, "RootA", "a", StageKind::Units, CauseKind::KeyMoved, -1);
    r0.dur_ns = 200;
    let mut c1 = task(2, "BodyA", "a", StageKind::Bodies, CauseKind::ReadMoved, 0);
    c1.dur_ns = 300;
    c1.identical = true;

    // Root 2: subtree_dur = 500, fanout_total = 2 (children 3, 4) -> beats Root 0 on fanout_total!
    let mut r2 = task(3, "RootB", "b", StageKind::Units, CauseKind::KeyMoved, -1);
    r2.dur_ns = 100;
    let mut c3 = task(4, "BodyB1", "b", StageKind::Bodies, CauseKind::ReadMoved, 2);
    c3.dur_ns = 200;
    c3.identical = false;
    let mut c4 = task(5, "BodyB2", "b", StageKind::Bodies, CauseKind::ReadMoved, 2);
    c4.dur_ns = 200;
    c4.identical = true;

    // Root 5: subtree_dur = 500, fanout_total = 1 (child 6) -> ties Root 0, loses on root_idx ASC!
    let mut r5 = task(6, "RootC", "c", StageKind::Units, CauseKind::KeyMoved, -1);
    r5.dur_ns = 250;
    let mut c6 = task(7, "CodegenC", "c", StageKind::Codegen, CauseKind::Owed, 5);
    c6.dur_ns = 250;
    c6.identical = false;

    // Root 7: subtree_dur = 900, fanout_total = 0 -> #1 overall!
    let mut r7 = task(8, "RootHeavy", "d", StageKind::Scripts, CauseKind::New, -1);
    r7.dur_ns = 900;

    let graph = attribute_causal_forest(&[r0, c1, r2, c3, c4, r5, c6, r7], alloc);

    let top_all = with alloc = alloc {
        LinearGuard::new(must_ok(graph.top_roots(10), "rank roots"), |v| v.drop_with(alloc))
    };
    assert_eq!(top_all.len(), 4);
    assert_eq!(top_all[0].root_idx, 7);
    assert_eq!(top_all[1].root_idx, 2);
    assert_eq!(top_all[2].root_idx, 0);
    assert_eq!(top_all[3].root_idx, 5);

    let top2 = with alloc = alloc {
        LinearGuard::new(must_ok(graph.top_roots(2), "rank roots"), |v| v.drop_with(alloc))
    };
    assert_eq!(top2.len(), 2);
    assert_eq!((top2[0].root_idx, top2[1].root_idx), (7, 2));
    let empty = with alloc = alloc {
        LinearGuard::new(must_ok(graph.top_roots(0), "rank roots"), |v| v.drop_with(alloc))
    };
    assert!(empty.is_empty());

    let cutoffs = graph.stage_cutoffs();
    let bodies = cutoffs[StageKind::Bodies.index()];
    assert_eq!(bodies.stage, StageKind::Bodies);
    assert_eq!(bodies.entered, 3);
    assert_eq!(bodies.identical, 2);
    assert_eq!(bodies.wasted_dur_ns, 500);
    assert_eq!(bodies.total_dur_ns, 700);
    assert!((bodies.cutoff_pct - (200.0 / 3.0)).abs() < 1e-9);

    let units = cutoffs[StageKind::Units.index()];
    assert_eq!(units.entered, 3);
    assert_eq!(units.identical, 0);
    assert_eq!(units.wasted_dur_ns, 0);
    assert_eq!(units.total_dur_ns, 550);
    assert_eq!(units.cutoff_pct, 0.0);

    let lints = cutoffs[StageKind::Lints.index()];
    assert_eq!(lints.entered, 0);
    assert_eq!(lints.cutoff_pct, 0.0);
}

#[test]
fn cycle_and_invalid_parent_resilience() {
    let alloc = heap();

    // 0: self-loop
    let t0 = task(100, "SelfLoop", "x", StageKind::Units, CauseKind::KeyMoved, 0);
    // 1: out-of-range positive parent
    let t1 = task(101, "OutOfRange", "x", StageKind::Names, CauseKind::ReadMoved, 500);
    // 2: arbitrary negative parent
    let t2 = task(102, "NegParent", "x", StageKind::Heads, CauseKind::New, -42);
    // 3 <-> 4: 2-cycle
    let t3 = task(103, "Cycle2A", "x", StageKind::Bodies, CauseKind::ReadMoved, 4);
    let t4 = task(104, "Cycle2B", "x", StageKind::Bodies, CauseKind::ReadMoved, 3);
    // 5 -> 6 -> 7 -> 8 -> 6: tail feeding into a 3-cycle
    let t5 = task(105, "Tail", "x", StageKind::Codegen, CauseKind::Owed, 6);
    let t6 = task(106, "Cycle3A", "x", StageKind::Bodies, CauseKind::ReadMoved, 7);
    let t7 = task(107, "Cycle3B", "x", StageKind::Bodies, CauseKind::ReadMoved, 8);
    let t8 = task(108, "Cycle3C", "x", StageKind::Bodies, CauseKind::ReadMoved, 6);

    let graph = attribute_causal_forest(&[t0, t1, t2, t3, t4, t5, t6, t7, t8], alloc);
    assert!(!graph.is_valid());
    assert_eq!(graph.len(), 9);

    // Self-loop, out-of-range, and negative parents are normalized to clean roots.
    for idx in 0..3u32 {
        let row = must_some(graph.row(idx), "causal row");
        assert_eq!(row.parent_idx, -1);
        assert_eq!(row.root_idx, idx);
        assert_eq!(row.depth, 0);
    }

    // Every node in the forest must reach a real root cleanly in `depth + 1` hops without cycling.
    for idx in 0..9u32 {
        let row = must_some(graph.row(idx), "causal row");
        let root_row = must_some(graph.row(row.root_idx), "causal row");
        assert_eq!(root_row.parent_idx, -1);
        assert_eq!(row.root_label.as_str(), root_row.label.as_str());

        let path = graph.shortest_path_to(idx);
        assert_eq!(path.len(), row.depth.widen_to::<usize>() + 1);
        assert_eq!(path[0].task_idx, row.root_idx);
        assert_eq!(path[path.len() - 1].task_idx, idx);
    }

    // The first dense walk cuts only the closing edge of each cycle.
    assert_eq!(must_some(graph.row(4), "causal row").parent_idx, -1);
    assert_cone(&graph, 4, &[3]);
    let tail_root = must_some(graph.row(5), "causal row").root_idx;
    assert_eq!(tail_root, 8);
    assert_cone(&graph, tail_root, &[7, 6, 5]);
    let tail_root_row = must_some(graph.row(tail_root), "causal row");
    assert_eq!(tail_root_row.fanout_total, 3);
    assert_eq!(tail_root_row.subtree_dur_ns, 400);
}

#[test]
fn imported_root_labels_must_agree_along_the_entire_path() {
    let alloc = heap();
    let root = task(1, "root", "x", StageKind::Units, CauseKind::New, -1);
    let child = task(2, "child", "x", StageKind::Names, CauseKind::ReadMoved, 0);
    let graph = attribute_causal_forest(&[root, child], alloc);
    for forge_root in [false, true] {
        let mut rows = with alloc = alloc { Vec::from_slice(graph.rows()) };
        rows[1].root_label = blaze_own::String::from_str_in("other", alloc);
        if forge_root {
            rows[0].root_label = blaze_own::String::from_str_in("other", alloc);
        }
        let imported = with alloc = alloc { CausalGraph::from_rows(rows) };
        assert!(!imported.is_valid());
        assert_eq!(imported.shortest_path_to(0).is_empty(), forge_root);
        assert!(imported.shortest_path_to(1).is_empty());
        assert_cone(&imported, 0, &[]);
    }
}

#[test]
fn imported_cycles_and_invalid_indices_cannot_fabricate_paths() {
    let alloc = heap();
    let base = task(9, "task", "x", StageKind::Bodies, CauseKind::Owed, -1);
    let graph = attribute_causal_forest(&[base; 8], alloc);
    let mut rows = with alloc = alloc { Vec::from_slice(graph.rows()) };
    for (a, b) in [(0usize, 1usize), (2, 3)] {
        rows[a].parent_idx = b.narrow_or_stop::<i32>();
        rows[b].parent_idx = a.narrow_or_stop::<i32>();
        rows[b].root_idx = rows[a].task_idx;
        rows[b].depth = 1;
    }
    rows[4].task_idx = 5;
    rows[6].task_idx = u32::MAX;
    rows[7].parent_idx = 5;
    rows[7].depth = u32::MAX;
    let imported = with alloc = alloc { CausalGraph::from_rows(rows) };
    assert!(!imported.is_valid());
    assert!(imported.row(4).is_none());
    assert!(imported.row(6).is_none());
    assert!(imported.shortest_path_to(0).is_empty());
    assert!(imported.shortest_path_to(7).is_empty());
    assert_cone(&imported, 0, &[]);
    assert_cone(&imported, 5, &[]);
    let roots = with alloc = alloc {
        LinearGuard::new(must_ok(imported.top_roots(8), "rank roots"), |v| v.drop_with(alloc))
    };
    assert_eq!(roots.len(), 1);
    assert_eq!(roots[0].root_idx, 5);
    let meta = CausalMeta::new(0, 0, 8, true);
    let tab = must_ok(render_summary_tab(&imported, &meta, alloc), "render summary tab");
    let summary = must_ok(blaze_tab::read(tab.as_bytes(), blaze_tab::Limits::SHIPPED, alloc), "parse tab");
    let report = must_some(summary.as_map(), "expected map");
    assert_eq!(must_some(report.get("error"), "error field").as_str(), Some("invalid causal forest"));
    assert_eq!(must_some(report.get("certified"), "certified field").as_bool(), Some(false));
    assert!(report.get("roots").is_none());
}

#[test]
fn cone_orders_forward_edges_by_depth_then_index_despite_repeated_task_ids() {
    let mut inputs = [task(9, "t", "x", StageKind::Bodies, CauseKind::Owed, -1); 6];
    inputs[0].parent_idx = 4;
    inputs[1].parent_idx = 5;
    inputs[2].parent_idx = 1;
    inputs[3].parent_idx = 4;
    inputs[4].parent_idx = 5;
    inputs[4].dur_ns = u64::MAX;
    inputs[4].identical = true;
    inputs[0].identical = true;
    let graph = attribute_causal_forest(&inputs, heap());
    assert!(!graph.is_valid());
    assert_cone(&graph, 5, &[1, 4, 0, 2, 3]);
    assert_cone(&graph, 4, &[0, 3]);
    let root = must_some(graph.row(5), "causal row");
    assert_eq!((root.subtree_dur_ns, root.wasted_descendants), (u64::MAX, 2));
    let stage = graph.stage_cutoffs()[StageKind::Bodies.index()];
    assert_eq!((stage.total_dur_ns, stage.wasted_dur_ns), (u64::MAX, u64::MAX));
}

// Every generated label fits inline, including the longest decimal index.
fn label(args: fmt::Arguments<'_>) -> FixedString<32> {
    let mut text = FixedString::new();
    must_ok(fmt::write(&mut text, args), "test label fits in 32 bytes");
    text
}

#[test]
fn overbroad_cells_ranks_script_rg_hashing_235_files_first() {
    with alloc = heap() { check_overbroad_cells() }
}

fn check_overbroad_cells() using alloc: Alloc<'_> {
    let mut labels = LinearGuard::new(Vec::with_capacity(255), |v| v.drop_with(alloc));
    labels.push(label(format_args!("Script(rg)")));
    for i in 0..235u32 {
        labels.push(label(format_args!("Bodies(rg::file_{i})")));
    }
    labels.push(label(format_args!("Units(core)")));
    for i in 0..5u32 {
        labels.push(label(format_args!("Outlines(core::m_{i})")));
    }
    labels.push(label(format_args!("Heads(api)")));
    for i in 0..10u32 {
        labels.push(label(format_args!("Bodies(api::fn_{i})")));
    }

    let mut inputs = LinearGuard::new(Vec::with_capacity(labels.len()), |v| v.drop_with(alloc));

    // Task 0: Script(rg) root
    let mut script_rg = task(1, labels[0].as_str(), "rg", StageKind::Scripts, CauseKind::ReadMoved, -1);
    script_rg.dur_ns = 5_000_000;
    inputs.push(script_rg);

    // Tasks 1..=235: 235 files rebuilt due to Script(rg) but all early-cutoff (`identical = true`).
    for i in 0..235u32 {
        let mut child = task(
            u64::from(100 + i),
            labels[1 + i.widen_to::<usize>()].as_str(),
            "rg",
            StageKind::Bodies,
            CauseKind::ReadMoved,
            0,
        );
        child.definer_label = "Script(rg)";
        child.cell_kind = "script_out";
        child.identical = true;
        child.cells_moved = 0;
        child.dur_ns = 1_000_000;
        inputs.push(child);
    }

    // Secondary overbroad cell: Units(core) triggering 5 identical outlines.
    let core_root_idx = inputs.len().narrow_or_stop::<i32>();
    let mut core_root = task(1000, labels[236].as_str(), "core", StageKind::Units, CauseKind::KeyMoved, -1);
    core_root.dur_ns = 200_000;
    inputs.push(core_root);
    for i in 0..5u32 {
        let mut child = task(
            u64::from(1001 + i),
            labels[237 + i.widen_to::<usize>()].as_str(),
            "core",
            StageKind::Outlines,
            CauseKind::ReadMoved,
            core_root_idx,
        );
        child.definer_label = "Units(core)";
        child.cell_kind = "cfg_env";
        child.identical = true;
        child.dur_ns = 500_000;
        inputs.push(child);
    }

    // Productive cell: Heads(api) triggering 10 non-identical bodies (0 wasted).
    let api_root_idx = inputs.len().narrow_or_stop::<i32>();
    let mut api_root = task(2000, labels[242].as_str(), "api", StageKind::Heads, CauseKind::KeyMoved, -1);
    api_root.dur_ns = 300_000;
    inputs.push(api_root);
    for i in 0..10u32 {
        let mut child = task(
            u64::from(2001 + i),
            labels[243 + i.widen_to::<usize>()].as_str(),
            "api",
            StageKind::Bodies,
            CauseKind::ReadMoved,
            api_root_idx,
        );
        child.definer_label = "Heads(api)";
        child.cell_kind = "item_sig";
        child.identical = false;
        child.dur_ns = 2_000_000;
        inputs.push(child);
    }

    let graph = attribute_causal_forest(inputs.as_slice(), alloc);
    let rg_row = must_some(graph.row(0), "causal row");
    assert_eq!(rg_row.fanout_direct, 235);
    assert_eq!(rg_row.fanout_total, 235);
    assert_eq!(rg_row.wasted_descendants, 235);
    assert_eq!(rg_row.subtree_dur_ns, 240_000_000);

    let cells = LinearGuard::new(must_ok(graph.overbroad_cells(10), "query overbroad cells"), |v| v.drop_with(alloc));
    assert_eq!(cells.len(), 2);
    assert_eq!(cells[0].definer_label.as_str(), "Script(rg)");
    assert_eq!(cells[0].cell_kind.as_str(), "script_out");
    assert_eq!(cells[0].identical_triggers, 235);
    assert_eq!(cells[0].triggered_total, 235);
    assert_eq!(cells[0].wasted_dur_ns, 235_000_000);
    assert_eq!(cells[0].waste_pct, 100.0);

    assert_eq!(cells[1].definer_label.as_str(), "Units(core)");
    assert_eq!(cells[1].cell_kind.as_str(), "cfg_env");
    assert_eq!(cells[1].identical_triggers, 5);
    assert_eq!(cells[1].wasted_dur_ns, 2_500_000);
}

#[test]
fn blaze_tab_formatters_emit_compact_parseable_tables() {
    let alloc = heap();
    let mut t0 = task(1, "Script(rg)", "rg", StageKind::Scripts, CauseKind::KeyMoved, -1);
    t0.dur_ns = 1_500;
    t0.was_digest = 0x0102_0304_0506_0708;
    t0.now_digest = 0x1112_1314_1516_1718;

    let mut t1 = task(2, "Bodies(rg::cli)", "rg", StageKind::Bodies, CauseKind::ReadMoved, 0);
    t1.definer_label = "Script(rg)";
    t1.cell_kind = "script_out";
    t1.dur_ns = 3_000;
    t1.identical = true;
    t1.was_digest = 0xaaaa_bbbb_cccc_dddd;
    t1.now_digest = 0xaaaa_bbbb_cccc_dddd;

    let graph = attribute_causal_forest(&[t0, t1], alloc);
    let meta = CausalMeta::new(42, 4_500, 2, true);

    let top_tab = must_ok(render_top_roots_tab(&graph, 5, alloc), "render top roots tab");
    assert!(top_tab.as_str().contains("[[root_idx label crate stage cause"));
    let top_val = must_ok(blaze_tab::read(top_tab.as_bytes(), blaze_tab::Limits::SHIPPED, alloc), "parse tab");
    assert_eq!(must_some(top_val.as_list(), "expected list").len(), 1);

    let wasted_tab = must_ok(render_wasted_tab(&graph, 5, alloc), "render wasted tab");
    assert!(wasted_tab.as_str().contains("overbroad_cells"));
    let wasted_val = must_ok(blaze_tab::read(wasted_tab.as_bytes(), blaze_tab::Limits::SHIPPED, alloc), "parse tab");
    let wasted_map = must_some(wasted_val.as_map(), "expected map");
    let overbroad = must_some(wasted_map.get("overbroad_cells"), "overbroad_cells field");
    assert_eq!(must_some(overbroad.as_list(), "overbroad_cells list").len(), 1);

    let path_tab = must_ok(render_path_tab(&graph, 1, alloc), "render path tab");
    assert!(path_tab.as_str().contains("0x[0102030405060708]"));
    let path_val = must_ok(blaze_tab::read(path_tab.as_bytes(), blaze_tab::Limits::SHIPPED, alloc), "parse tab");
    assert_eq!(must_some(path_val.as_list(), "expected list").len(), 2);

    let summary_tab = must_ok(render_summary_tab(&graph, &meta, alloc), "render summary tab");
    let summary_val = must_ok(blaze_tab::read(summary_tab.as_bytes(), blaze_tab::Limits::SHIPPED, alloc), "parse tab");
    let smap = must_some(summary_val.as_map(), "expected map");
    assert_eq!(must_some(smap.get("schema"), "schema field").as_str(), Some(CAUSAL_SCHEMA));
    assert_eq!(must_some(smap.get("request_gen"), "request_gen field").as_u64(), Some(42));
    assert_eq!(must_some(smap.get("certified"), "certified field").as_bool(), Some(true));
    assert_eq!(must_some(smap.get("identical_tasks"), "identical_tasks field").as_u64(), Some(1));

    // Empty graph renders valid blaze-tab too.
    let empty_graph = attribute_causal_forest(&[], alloc);
    let empty_meta = CausalMeta::new(0, 0, 0, true);
    let empty_summary = must_ok(render_summary_tab(&empty_graph, &empty_meta, alloc), "render summary tab");
    assert!(blaze_tab::read(empty_summary.as_bytes(), blaze_tab::Limits::SHIPPED, alloc).is_ok());
}

#[test]
fn tab_preserves_control_characters_and_literal_looking_text() {
    let alloc = heap();
    let label = "a\tb\nc\r\"\\\0\u{1f}λ";
    let mut input = task(1, label, "true", StageKind::Bodies, CauseKind::Owed, -1);
    input.dur_ns = u64::MAX;
    let graph = attribute_causal_forest(&[input], alloc);
    let tab = must_ok(render_path_tab(&graph, 0, alloc), "render path tab");
    let value = must_ok(blaze_tab::read(tab.as_bytes(), blaze_tab::Limits::SHIPPED, alloc), "parse tab");
    let first = must_some(value.as_list().and_then(|list| list.first()), "first path entry");
    let hop = must_some(first.as_map(), "path hop map");
    assert_eq!(must_some(hop.get("label"), "label field").as_str(), Some(label));
    assert_eq!(must_some(hop.get("crate"), "crate field").as_str(), Some("true"));
    assert_eq!(must_some(hop.get("dur_ns"), "dur_ns field").as_u64(), Some(u64::MAX));
}

#[test]
fn parquet_round_trip_preserves_all_25_columns_and_metadata() {
    with alloc = heap() { check_parquet_round_trip() }
}

fn check_parquet_round_trip() using alloc: Alloc<'_> {
    use crate::parquet::encode_causal_parquet;
    let defaults = blaze_parquet::Options::DEFAULT;
    let mut inputs = LinearGuard::new(Vec::with_capacity(9), |v| v.drop_with(alloc));
    let stages = StageKind::ALL;
    let causes = CauseKind::ALL;

    for (i, &stage) in stages.iter().enumerate() {
        let parent_idx = if i == 0 || i == 4 { -1 } else { (i - 1).narrow_or_stop::<i32>() };
        let cause = causes[i % causes.len()];
        let mut t = task(
            10_000 + i.widen_to::<u64>(),
            stage.as_str(),
            if i < 4 { "blaze-core" } else { "blaze-cli" },
            stage,
            cause,
            parent_idx,
        );
        t.wave = (i / 2).narrow_or_stop::<u32>();
        t.definer_label = if parent_idx < 0 { "" } else { "upstream::cell" };
        t.cell_kind = if parent_idx < 0 { "" } else { "item_sig" };
        t.was_digest = if i == 0 { 0 } else { u64::MAX - i.widen_to::<u64>() };
        t.now_digest = 0xdead_beef_0000_0000u64 ^ i.widen_to::<u64>();
        t.identical = i % 3 == 0;
        t.cells_moved = (i * 2).narrow_or_stop::<u32>();
        t.start_ns = i.widen_to::<u64>() * 1_000;
        t.dur_ns = (i.widen_to::<u64>() + 1) * 777;
        t.worker_id = (i % 4).narrow_or_stop::<u32>();
        t.failed = i == 8;
        inputs.push(t);
    }

    let graph = attribute_causal_forest(inputs.as_slice(), alloc);
    let meta = CausalMeta::new(99, 123_456_789, graph.len().narrow_or_stop::<u32>(), false);

    let bytes_a = must_ok(write_causal_parquet(&graph, &meta, alloc), "write causal parquet");
    let bytes_b = must_ok(write_causal_parquet(&graph, &meta, alloc), "write causal parquet");
    assert_eq!(bytes_a.as_slice(), bytes_b.as_slice(), "Parquet output must be deterministic");

    let (read_meta, read_graph) = must_ok(read_causal_parquet(bytes_a.as_slice(), alloc), "read causal parquet");
    assert_eq!(read_meta, meta);
    assert_eq!(read_graph, graph);

    let options = blaze_parquet::Options {
        row_group_rows: 2,
        page_rows: 1,
        ..blaze_parquet::Options::DEFAULT
    };
    let grouped = must_ok(crate::write_causal_parquet_with_options(&graph, &meta, options), "write causal parquet");
    let grouped = LinearGuard::new(grouped, |v| v.drop_with(alloc));
    let (group_meta, group_graph) = must_ok(read_causal_parquet(grouped.as_slice(), alloc), "read causal parquet");
    assert_eq!(group_meta, meta);
    assert_eq!(group_graph, graph);

    assert!(read_causal_parquet(&bytes_a.as_slice()[..bytes_a.len() - 1], alloc).is_err());
    let mut missing = bytes_a.clone();
    let key = b"blaze.table";
    let at = must_some(missing.as_slice().windows(key.len()).rposition(|s| s == key), "metadata key");
    missing[at] = b'x';
    assert!(matches!(
        read_causal_parquet(missing.as_slice(), alloc),
        Err(CausalParquetError::MissingMeta { key: "blaze.table" })
    ));
    let inconsistent = CausalMeta::new(0, 0, 0, false);
    assert!(matches!(
        write_causal_parquet(&graph, &inconsistent, alloc),
        Err(CausalParquetError::InvalidMeta { key: "blaze.causal.total_tasks" })
    ));
    // Encode malformed fixtures directly to exercise the independent reader checks.
    let bytes = must_ok(encode_causal_parquet(&graph, &inconsistent, defaults), "encode causal parquet");
    assert!(matches!(
        read_causal_parquet(bytes.as_slice(), alloc),
        Err(CausalParquetError::InvalidMeta { key: "blaze.causal.total_tasks" })
    ));

    // Reject each independently forged forest field before encoding.
    for column in ["task_idx", "parent_idx", "root_idx", "fanout_total", "subtree_dur_ns"] {
        let mut rows = Vec::from_slice(graph.rows());
        match column {
            "task_idx" => rows[1].task_idx = 0,
            "parent_idx" => rows[1].parent_idx = 1,
            "root_idx" => rows[1].root_idx = 4,
            "fanout_total" => rows[0].fanout_total = u32::MAX,
            "subtree_dur_ns" => rows[0].subtree_dur_ns = 0,
            _ => unreachable!(),
        }
        let imported = CausalGraph::from_rows(rows);
        assert!(matches!(
            write_causal_parquet(&imported, &meta, alloc),
            Err(CausalParquetError::Parquet(blaze_parquet::ParquetError::Corrupt { .. }))
        ), "{column}");
        let bytes = must_ok(encode_causal_parquet(&imported, &meta, defaults), "encode causal parquet");
        assert!(matches!(
            read_causal_parquet(bytes.as_slice(), alloc),
            Err(CausalParquetError::Parquet(blaze_parquet::ParquetError::Corrupt { .. }))
        ), "{column}");
    }

    // Empty 0-row graph round-trips cleanly.
    let empty_graph = attribute_causal_forest(&[], alloc);
    // Exercise both full-width decimal metadata buffers.
    let empty_meta = CausalMeta::new(u64::MAX, u64::MAX, 0, true);
    let empty_bytes = must_ok(write_causal_parquet(&empty_graph, &empty_meta, alloc), "write causal parquet");
    let (read_empty_meta, read_empty_graph) =
        must_ok(read_causal_parquet(empty_bytes.as_slice(), alloc), "read causal parquet");
    assert_eq!(read_empty_meta, empty_meta);
    assert_eq!(read_empty_graph, empty_graph);

    // Corrupt bytes and unsupported schema are refused with typed errors.
    assert!(matches!(read_causal_parquet(b"not a parquet", alloc), Err(CausalParquetError::Parquet(_))));

    let bad_meta = CausalMeta {
        schema: "causal.v999",
        request_gen: 1,
        wall_ns: 1,
        total_tasks: 0,
        certified: true,
    };
    assert!(matches!(
        write_causal_parquet(&empty_graph, &bad_meta, alloc),
        Err(CausalParquetError::UnsupportedSchema)
    ));
    let bytes = must_ok(encode_causal_parquet(&empty_graph, &bad_meta, defaults), "encode causal parquet");
    assert_eq!(
        must_err(read_causal_parquet(bytes.as_slice(), alloc), "reject unsupported schema"),
        CausalParquetError::UnsupportedSchema
    );
}

/// Invariant violations detected by the causal-forest DST oracle.
#[derive(Clone, PartialEq, Eq, Debug)]
enum CausalBroken {
    InvalidParent { task_idx: u32, parent_idx: i32 },
    CycleOrDepth { task_idx: u32, got_depth: u32, want_depth: u32 },
    RootMismatch { task_idx: u32, got_root: u32, want_root: u32 },
    ShortestPathBroken { task_idx: u32 },
    SubtreeDurMismatch { task_idx: u32, got: u64, want: u64 },
    FanoutDirectMismatch { task_idx: u32, got: u32, want: u32 },
    FanoutTotalMismatch { task_idx: u32, got: u32, want: u32 },
    WastedDescendantsMismatch { task_idx: u32, got: u32, want: u32 },
    ImpactConeMismatch { task_idx: u32, got_len: usize, want_len: usize },
    TopRootsOrderBroken { at: usize },
}

impl fmt::Display for CausalBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CausalBroken::InvalidParent { task_idx, parent_idx } => {
                write!(f, "task {task_idx} has invalid normalized parent {parent_idx}")
            }
            CausalBroken::CycleOrDepth { task_idx, got_depth, want_depth } => {
                write!(f, "task {task_idx} depth {got_depth} != expected {want_depth}")
            }
            CausalBroken::RootMismatch { task_idx, got_root, want_root } => {
                write!(f, "task {task_idx} root {got_root} != expected {want_root}")
            }
            CausalBroken::ShortestPathBroken { task_idx } => {
                write!(f, "shortest_path_to({task_idx}) does not match [root..task]")
            }
            CausalBroken::SubtreeDurMismatch { task_idx, got, want } => {
                write!(f, "task {task_idx} subtree_dur_ns {got} != oracle {want}")
            }
            CausalBroken::FanoutDirectMismatch { task_idx, got, want } => {
                write!(f, "task {task_idx} fanout_direct {got} != oracle {want}")
            }
            CausalBroken::FanoutTotalMismatch { task_idx, got, want } => {
                write!(f, "task {task_idx} fanout_total {got} != oracle {want}")
            }
            CausalBroken::WastedDescendantsMismatch { task_idx, got, want } => {
                write!(f, "task {task_idx} wasted_descendants {got} != oracle {want}")
            }
            CausalBroken::ImpactConeMismatch { task_idx, got_len, want_len } => {
                write!(f, "task {task_idx} impact_cone len {got_len} != fanout_total {want_len}")
            }
            CausalBroken::TopRootsOrderBroken { at } => {
                write!(f, "top_roots order violated at index {at}")
            }
        }
    }
}

blaze_sim::plants! {
    impl CausalPlant breaks CausalBroken {
        None,
        SkipParentAccumulation => CausalBroken::SubtreeDurMismatch { .. } | CausalBroken::FanoutTotalMismatch { .. },
        IgnoreIdentical => CausalBroken::WastedDescendantsMismatch { .. },
        ReverseSort => CausalBroken::TopRootsOrderBroken { .. },
    }
}

/// Generates a randomized causal forest of `0..=64` tasks from `tape` and checks every invariant
/// against an independent `O(E^2)` brute-force ancestor oracle.
fn check_causal_forest(
    tape: &Tape,
    plant: impl Planted<CausalPlant>,
) -> Result<(), Broken<CausalBroken>> using alloc: Alloc<'_> {
    let n = tape.range(0..65, "task_count").narrow_or_stop::<usize>();

    let mut labels = LinearGuard::new(Vec::with_capacity(n), |v| v.drop_with(alloc));
    for i in 0..n {
        labels.push(label(format_args!("t{i}")));
    }

    let mut inputs = LinearGuard::new(Vec::with_capacity(n), |v| v.drop_with(alloc));
    for i in 0..n {
        let is_root = i == 0 || tape.one_in(4, "is_root");
        let parent_idx = if is_root {
            -1
        } else if tape.one_in(16, "adversarial_parent") {
            // Occasionally inject out-of-range or forward/cyclic parent pointers.
            tape.below((n + 4).widen_to::<u64>(), "raw_parent").narrow_or_stop::<i32>()
        } else {
            tape.index(i, "parent").narrow_or_stop::<i32>()
        };
        let stage = *must_some(tape.pick(&StageKind::ALL, "stage"), "nonempty stage choices");
        let cause = *must_some(tape.pick(&CauseKind::ALL, "cause"), "nonempty cause choices");
        let dur_ns = tape.range(0..10_000, "dur_ns");
        let identical = tape.coin("identical");
        let failed = tape.one_in(12, "failed");

        let mut t = task(
            i.widen_to::<u64>() + 1,
            labels[i].as_str(),
            "sim",
            stage,
            cause,
            parent_idx,
        );
        t.dur_ns = dur_ns;
        t.identical = identical;
        t.failed = failed;
        t.definer_label = if parent_idx < 0 { "" } else { "sim::definer" };
        t.cell_kind = if parent_idx < 0 { "" } else { "sim_cell" };
        inputs.push(t);
    }

    let graph: CausalGraph<Alloc<'_>> = attribute_causal_forest_planted(inputs.as_slice(), alloc, plant);
    let rows = graph.rows();

    // 1. Validate normalized parent pointers, acyclicity, root_idx, depth, and shortest_path_to.
    for u in 0..n {
        let row = &rows[u];
        let mut cur = u;
        let mut steps = 0u32;
        loop {
            let p = rows[cur].parent_idx;
            let Ok(pu) = p.narrow::<usize>() else {
                break;
            };
            if pu >= n || pu == cur {
                return Err(Broken::Oracle(CausalBroken::InvalidParent {
                    task_idx: row.task_idx,
                    parent_idx: p,
                }));
            }
            cur = pu;
            steps = steps.saturating_add(1);
            if steps.widen_to::<usize>() >= n {
                return Err(Broken::Oracle(CausalBroken::CycleOrDepth {
                    task_idx: row.task_idx,
                    got_depth: row.depth,
                    want_depth: steps,
                }));
            }
        }
        let want_root = cur.narrow_or_stop::<u32>();
        if row.root_idx != want_root {
            return Err(Broken::Oracle(CausalBroken::RootMismatch {
                task_idx: row.task_idx,
                got_root: row.root_idx,
                want_root,
            }));
        }
        if row.depth != steps {
            return Err(Broken::Oracle(CausalBroken::CycleOrDepth {
                task_idx: row.task_idx,
                got_depth: row.depth,
                want_depth: steps,
            }));
        }

        let path = graph.shortest_path_to(row.task_idx);
        if path.len() != steps.widen_to::<usize>() + 1
            || path[0].task_idx != row.root_idx
            || path[path.len() - 1].task_idx != row.task_idx
        {
            return Err(Broken::Oracle(CausalBroken::ShortestPathBroken { task_idx: row.task_idx }));
        }
    }

    // 2. Independent O(E^2) brute-force ancestor oracle for subtree_dur_ns, fanout, wasted, cone.
    for u in 0..n {
        let row = &rows[u];
        let mut want_subtree_dur = 0u64;
        let mut want_fanout_direct = 0u32;
        let mut want_fanout_total = 0u32;
        let mut want_wasted = 0u32;

        for v in 0..n {
            if rows[v].parent_idx.narrow::<usize>() == Ok(u) {
                want_fanout_direct = want_fanout_direct.saturating_add(1);
            }
            // Walk up from `v` to check if `u` is an ancestor of `v` (including `u == v`).
            let mut cur = v;
            let mut is_in_subtree = false;
            for _ in 0..=n {
                if cur == u {
                    is_in_subtree = true;
                    break;
                }
                let Ok(parent) = rows[cur].parent_idx.narrow::<usize>() else {
                    break;
                };
                cur = parent;
            }
            if is_in_subtree {
                want_subtree_dur = want_subtree_dur.saturating_add(rows[v].dur_ns);
                if v != u {
                    want_fanout_total = want_fanout_total.saturating_add(1);
                    if rows[v].identical {
                        want_wasted = want_wasted.saturating_add(1);
                    }
                }
            }
        }

        if row.subtree_dur_ns != want_subtree_dur {
            return Err(Broken::Oracle(CausalBroken::SubtreeDurMismatch {
                task_idx: row.task_idx,
                got: row.subtree_dur_ns,
                want: want_subtree_dur,
            }));
        }
        if row.fanout_direct != want_fanout_direct {
            return Err(Broken::Oracle(CausalBroken::FanoutDirectMismatch {
                task_idx: row.task_idx,
                got: row.fanout_direct,
                want: want_fanout_direct,
            }));
        }
        if row.fanout_total != want_fanout_total {
            return Err(Broken::Oracle(CausalBroken::FanoutTotalMismatch {
                task_idx: row.task_idx,
                got: row.fanout_total,
                want: want_fanout_total,
            }));
        }
        if row.wasted_descendants != want_wasted {
            return Err(Broken::Oracle(CausalBroken::WastedDescendantsMismatch {
                task_idx: row.task_idx,
                got: row.wasted_descendants,
                want: want_wasted,
            }));
        }
        if row.parent_idx < 0 {
            let cone = must_ok(graph.impact_cone(row.task_idx), "compute impact cone");
            let got_len = cone.len();
            cone.drop_with(alloc);
            if got_len != want_fanout_total.widen_to::<usize>() {
                return Err(Broken::Oracle(CausalBroken::ImpactConeMismatch {
                    task_idx: row.task_idx,
                    got_len,
                    want_len: want_fanout_total.widen_to::<usize>(),
                }));
            }
        }
    }

    // 3. Verify `top_roots` deterministic ordering.
    let top = must_ok(graph.top_roots_planted(n, plant), "rank roots");
    for at in 1..top.len() {
        let prev = &top[at - 1];
        let curr = &top[at];
        let ordered = prev.subtree_dur_ns > curr.subtree_dur_ns
            || (prev.subtree_dur_ns == curr.subtree_dur_ns
                && (prev.fanout_total > curr.fanout_total
                    || (prev.fanout_total == curr.fanout_total && prev.root_idx < curr.root_idx)));
        if !ordered {
            top.drop_with(alloc);
            return Err(Broken::Oracle(CausalBroken::TopRootsOrderBroken { at }));
        }
    }
    top.drop_with(alloc);

    Ok(())
}

#[test]
fn dst_causal_forest_agrees_with_oracle() {
    blaze_sim::check(Config::cases(256), |tape| with alloc = heap() { check_causal_forest(tape, NoPlant) });
}

#[test]
fn dst_every_causal_plant_is_caught_by_its_invariant() {
    controls(Config::cases(256), |tape, plant: CausalPlant| with alloc = heap() { check_causal_forest(tape, plant) });
}
