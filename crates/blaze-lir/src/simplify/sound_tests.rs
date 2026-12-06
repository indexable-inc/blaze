//! Every simplify pass, judged by one harness ([`pass_is_sound`]) on the crate's one generator of
//! pass inputs ([`crate::random::pass_input`]). Until 2026-11-25 a pass whose output failed
//! `verify` was dropped without a word; with that fallback gone a pass bug stops a build, so
//! every pass is held to two properties on generated functions:
//!
//! 1. **LIR out.** The output passes `verify`.
//! 2. **Same meaning.** On every argument vector of [`random::pass_args`] (zero, one, a loop
//!    bound's edge, sign and width boundaries, the largest values) and one drawn vector, the
//!    evaluator gives the output the input's outcome. The input mixes its memory image and the
//!    impure callee's trace into what it returns, so an effect changed is a result changed. A
//!    run whose input is undefined or out of fuel says nothing of the output and is passed over
//!    (counted); an output using an operation the evaluator does not model is unjudged (counted).
//!    A trapped run compares the trap only, not the memory at the trap.
//!
//! A pass's `Err` is a failure too: "does not apply" is `Ok` with its stats at zero
//! (`SimplifyError`'s docs). A failure prints the pass, the LIR before and after and (blaze-sim)
//! the shrunk tape; `BLAZE_SIM_TAPE` replays it.
//!
//! Controls: the harness catches a swapped `br` (property 2) and a dropped edge argument
//! (property 1) planted into an unchanged function (`the_harness_catches_its_plants`), the
//! generator's functions verify and the verifier catches the dropped edge argument in them
//! (`every_pass_input_verifies`), and propagation's planted wrong fold is caught
//! (`propagation_catches_a_sub_folded_as_an_add`).

use core::cell::{Cell, RefCell};
use core::fmt;

use blaze_own::{Vec as OwnVec, testing::TestHeap};
use blaze_sim::{Broken, Config, Point, PointId, Tape, check, controls};

use super::{
    AllocRole, AmacOpts, BceHoistOpts, GemmOpts, IndirectTarget, MachEGraphOpts, ModuloSchedOpts, Plant,
    PortCostModel, RegBudget, SimdIdiomOpts, SimplifyError, SuperoptCache, SuperoptOpts, aegraph_optimize,
    apply_semantic_proofs, auto_vectorize_loops, auto_vectorize_loops_with_width, coalesce_cfg, co_optimize_regions,
    compact_dead_slots, dead, dead_strip_assumes, eliminate_redundant_checks, fuse_adjacent_loops,
    hoist_loop_bounds_checks, hoist_loop_invariants, if_convert, insert_software_prefetch,
    interchange_and_tile_loops, interleave_amac_loops, lower_byte_lut_loops, lower_crc32_table_loops,
    lower_dotprod_loops, lower_simd_idioms, lower_sorting_networks, materialize_strength_reduction,
    optimize_gemm_loops, optimize_mach_egraph, optimize_memory, optimize_memssa, partition_cold_blocks,
    promote_heap_to_stack, propagate, propagate_planted, reorder_blocks_rpo, rotate_loops, scalar_replace,
    schedule_dag, simplify, slp_vectorize, opt_optimize_fixpoint, speculative_devirt, superopt_a64,
    swing_modulo_schedule, tail_duplicate_dispatch, thread_jumps, unroll_scalar_loops, unswitch_loops,
    vectorize_iv_div_loops, vectorize_memchr_loops,
};
use crate::{
    Block, BlockKind, Builder, Flags, Full, IntCond, Ty, VerifyError, View,
    body::Bodies,
    builder::{Param, Variadic},
    eval::{self, EvalError, Outcome, Val},
    func::{Conv, Func, RefKind, SigId},
    inline::{InlinePolicy, NoWeights, TRIVIAL},
    lto::{ModuleBody, lto_optimize_module},
    op::Op,
    pre::{PreOpts, eliminate_partial_redundancies, eliminate_partial_redundancies_with_opts},
    print,
    random::{self, Callees, LOG_REF, PURE_REF},
    verify,
};

/// Generated functions per pass and parameter.
const CASES: u32 = 256;
/// Cases for a control, which has to find each plant.
const CONTROL_CASES: u32 = 512;
/// Far past what an input takes (every loop runs at most `random::MOST_TRIPS` times, nested
/// three deep); the output gets four times as much, for a pass that adds work.
const BEFORE_FUEL: u64 = 2_000_000;
const AFTER_FUEL: u64 = 8_000_000;

blaze_sim::points! {
    /// What a pass's case did.
    enum SoundPoint {
        /// The output is not the input.
        Changed,
        /// A changed output's run was compared with the input's.
        Compared,
    }
}

/// The reach a pass that always meets its shape here has to show: some case changed the
/// function and was compared. Passes that may legitimately find nothing in these inputs take
/// [`RUNS`] and print their tally (the coordinator reads "changed 0" as an uncovered pass).
const FIRES: &[PointId] = &[SoundPoint::Changed.id(), SoundPoint::Compared.id()];
const RUNS: &[PointId] = &[];

/// Why a pass is unsound on one generated function.
enum Unsound {
    /// The pass returned an error.
    Errored { pass: &'static str, error: SimplifyError, before: String },
    /// Property 1: the output is not LIR.
    NotLir { pass: &'static str, error: VerifyError, before: String, after: String },
    /// Property 2: the output's outcome differs from the input's.
    Differs { pass: &'static str, args: [Val; 3], before_run: String, after_run: String, before: String, after: String },
    /// The evaluator refused the output for a reason other than an unmodelled operation.
    Unrunnable { pass: &'static str, args: [Val; 3], error: EvalError, before: String, after: String },
}

impl fmt::Display for Unsound {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Unsound::Errored { pass, error, before } => {
                write!(f, "pass `{pass}` failed: {error}\n--- before\n{before}")
            }
            Unsound::NotLir { pass, error, before, after } => {
                write!(f, "pass `{pass}` made a function that is not LIR: {error}\n--- before\n{before}\n--- after\n{after}")
            }
            Unsound::Differs { pass, args, before_run, after_run, before, after } => write!(
                f,
                "pass `{pass}` changed the meaning at {args:?}: {after_run} against {before_run}\n--- before\n{before}\n--- after\n{after}"
            ),
            Unsound::Unrunnable { pass, args, error, before, after } => write!(
                f,
                "pass `{pass}`'s output does not run at {args:?}: {error}\n--- before\n{before}\n--- after\n{after}"
            ),
        }
    }
}

blaze_sim::plants! {
    /// Bugs planted into an unchanged function, for the harness's own control.
    enum HarnessPlant breaks Unsound {
        None,
        /// Every `br` whose two edges pass nothing gets its targets swapped.
        SwapBrArms => Unsound::Differs { .. },
        /// The first `jump` passing an argument passes one fewer.
        DropEdgeArg => Unsound::NotLir { .. },
    }
}

blaze_sim::plants! {
    /// The generator's control: the verifier catches a dropped edge argument in its functions.
    enum InputPlant breaks VerifyError {
        None,
        DropEdgeArg => _,
    }
}

blaze_sim::plants! {
    /// Propagation's planted wrong fold, caught by the harness.
    enum FoldPlant breaks Unsound {
        None,
        FoldSubAsAdd => Unsound::Differs { .. },
    }
}

/// Swaps the targets of every `br` whose edges pass nothing: extra `[cond, b1, 0, b2, 0]`.
fn swap_br_arms(func: &mut Func<TestHeap>) {
    for inst in 0..func.ops.len() {
        if func.view().op(inst) != Op::Br {
            continue;
        }
        let s = func.data[inst] as usize;
        if func.extra[s + 2] == 0 && func.extra[s + 4] == 0 {
            func.extra.swap(s + 1, s + 3);
        }
    }
}

/// Drops the last argument of the first `jump` passing one: extra `[block, n, args..]`.
fn drop_edge_arg(func: &mut Func<TestHeap>) {
    for inst in 0..func.ops.len() {
        if func.view().op(inst) != Op::Jump {
            continue;
        }
        let s = func.data[inst] as usize;
        if func.extra[s + 1] > 0 {
            func.extra[s + 1] -= 1;
            return;
        }
    }
}

/// What a pass's cases did, printed after its check.
#[derive(Default)]
struct Tally {
    inputs: Cell<u64>,
    changed: Cell<u64>,
    compared: Cell<u64>,
    skipped: Cell<u64>,
    unjudged: Cell<u64>,
}

impl Tally {
    fn bump(cell: &Cell<u64>) {
        cell.set(cell.get() + 1);
    }

    fn say(&self, pass: &str) {
        eprintln!(
            "{pass}: {} inputs, {} changed, {} runs compared, {} runs passed over (input undefined or out of fuel), {} unjudged (an operation the evaluator does not model)",
            self.inputs.get(),
            self.changed.get(),
            self.compared.get(),
            self.skipped.get(),
            self.unjudged.get(),
        );
    }
}

fn not_built(why: impl fmt::Display) -> Broken<Unsound> {
    Broken::Harness(format!("a generated pass input does not build: {why}"))
}

/// Property 1 on `after` (all of a module's outputs, for LTO).
fn is_lir(pass: &'static str, before: View<'_>, after: View<'_>) -> Result<(), Broken<Unsound>> {
    verify(after)
        .map(|_| ())
        .map_err(|error| Broken::Oracle(Unsound::NotLir { pass, error, before: print(before), after: print(after) }))
}

/// Property 2: `after` (its calls into `after_bodies`) gives `before`'s (calls into
/// `before_bodies`) outcome on every argument vector; nothing to run when nothing `changed`.
fn same_meaning(
    pass: &'static str,
    tape: &Tape,
    tally: &Tally,
    changed: bool,
    before: (View<'_>, &dyn Bodies),
    after: (View<'_>, &dyn Bodies),
) -> Result<(), Broken<Unsound>> {
    Tally::bump(&tally.inputs);
    if !changed {
        return Ok(());
    }
    Tally::bump(&tally.changed);
    tape.reach(SoundPoint::Changed);
    let drawn = [
        Val::Int(u128::from(tape.below(32, "drawn n"))),
        Val::Int(u128::from(tape.next_u64("drawn x"))),
        Val::Int(u128::from(tape.next_u64("drawn y") & 0xffff_ffff)),
    ];
    for args in random::pass_args().into_iter().chain([drawn]) {
        let a = match eval::run_calls_in(before.0, random::ROOT, &args, BEFORE_FUEL, before.1, TestHeap) {
            Ok(Outcome::Undefined { .. } | Outcome::OutOfFuel) => {
                Tally::bump(&tally.skipped);
                continue;
            }
            Ok(a) => a,
            Err(why) => {
                return Err(Broken::Harness(format!(
                    "the evaluator refused a generated pass input at {args:?}: {why}\n{}",
                    print(before.0)
                )));
            }
        };
        let b = match eval::run_calls_in(after.0, random::ROOT, &args, AFTER_FUEL, after.1, TestHeap) {
            Ok(b) => b,
            Err(EvalError::Unsupported { .. }) => {
                Tally::bump(&tally.unjudged);
                continue;
            }
            Err(error) => {
                return Err(Broken::Oracle(Unsound::Unrunnable {
                    pass,
                    args,
                    error,
                    before: print(before.0),
                    after: print(after.0),
                }));
            }
        };
        Tally::bump(&tally.compared);
        tape.reach(SoundPoint::Compared);
        if a != b {
            return Err(Broken::Oracle(Unsound::Differs {
                pass,
                args,
                before_run: format!("{a:?}"),
                after_run: format!("{b:?}"),
                before: print(before.0),
                after: print(after.0),
            }));
        }
    }
    Ok(())
}

/// One case: `pass` on a generated function, `plant` put into its output, both properties.
fn judge(
    pass_name: &'static str,
    tape: &Tape,
    tally: &Tally,
    plant: HarnessPlant,
    pass: &dyn Fn(View<'_>, &Callees<'_>) -> Result<Func<TestHeap>, SimplifyError>,
) -> Result<(), Broken<Unsound>> {
    let input = random::pass_input(tape, TestHeap).map_err(not_built)?;
    let callees = input.callees();
    let before = input.func.view();
    let mut after = pass(before, &callees)
        .map_err(|error| Broken::Oracle(Unsound::Errored { pass: pass_name, error, before: print(before) }))?;
    match plant {
        HarnessPlant::None => {}
        HarnessPlant::SwapBrArms => swap_br_arms(&mut after),
        HarnessPlant::DropEdgeArg => drop_edge_arg(&mut after),
    }
    is_lir(pass_name, before, after.view())?;
    let changed = before != after.view();
    same_meaning(pass_name, tape, tally, changed, (before, &callees), (after.view(), &callees))
}

/// The harness: `pass` keeps LIR LIR and keeps its meaning on [`CASES`] generated functions,
/// and some case reaches each of `reach`.
fn pass_is_sound(
    name: &'static str,
    reach: &'static [PointId],
    pass: impl Fn(View<'_>, &Callees<'_>) -> Result<Func<TestHeap>, SimplifyError>,
) {
    let tally = Tally::default();
    check(Config { must_reach_points: reach, ..Config::cases(CASES) }, |tape| {
        judge(name, tape, &tally, HarnessPlant::None, &pass)
    });
    tally.say(name);
}

/// The input as it was, for a pass that reports "nothing to do" with `None`.
fn unchanged(view: View<'_>) -> Func<TestHeap> {
    view.to_func_in(TestHeap)
}

// --- The controls.

/// Each plant in an unchanged function is caught by the property it breaks.
/// Expected: `test simplify::sound_tests::the_harness_catches_its_plants ... ok`.
#[test]
fn the_harness_catches_its_plants() {
    let tally = Tally::default();
    controls(Config::cases(CONTROL_CASES), |tape, plant: HarnessPlant| {
        judge("identity", tape, &tally, plant, &|view, _| Ok(unchanged(view)))
    });
}

/// Every generated function verifies, every shape is reached, and the verifier catches a
/// dropped edge argument in them.
/// Expected: `test simplify::sound_tests::every_pass_input_verifies ... ok`.
#[test]
fn every_pass_input_verifies() {
    let config = Config { must_reach_points: <random::Shape as Point>::IDS, ..Config::cases(CONTROL_CASES) };
    controls(config, |tape, plant: InputPlant| {
        let mut input = random::pass_input(tape, TestHeap)
            .map_err(|why| Broken::Harness(format!("a generated pass input does not build: {why}")))?;
        if plant == InputPlant::DropEdgeArg {
            drop_edge_arg(&mut input.func);
        }
        for func in [&input.func, &input.pure, &input.log] {
            verify(func.view()).map_err(Broken::Oracle)?;
        }
        Ok(())
    });
}

/// The harness catches propagation's planted wrong fold (`sub` of two known integers folded
/// as their sum) on the generated functions.
/// Expected: `test simplify::sound_tests::propagation_catches_a_sub_folded_as_an_add ... ok`.
#[test]
fn propagation_catches_a_sub_folded_as_an_add() {
    let tally = Tally::default();
    controls(Config::cases(CONTROL_CASES), |tape, plant: FoldPlant| {
        let plant = match plant {
            FoldPlant::None => Plant::None,
            FoldPlant::FoldSubAsAdd => Plant::FoldSubAsAdd,
        };
        judge("propagate_planted", tape, &tally, HarnessPlant::None, &|view, _| {
            propagate_planted(view, plant, TestHeap)
        })
    });
}

// --- The passes, one test each, sweeping each parameter a pass takes.

#[test]
fn propagate_is_sound() {
    pass_is_sound("propagate", FIRES, |v, _| propagate(v, TestHeap));
}

#[test]
fn dead_is_sound() {
    pass_is_sound("dead", RUNS, |v, _| dead(v, TestHeap));
}

#[test]
fn dead_strip_assumes_is_sound() {
    pass_is_sound("dead_strip_assumes", RUNS, |v, _| dead_strip_assumes(v, TestHeap));
}

#[test]
fn coalesce_cfg_is_sound() {
    pass_is_sound("coalesce_cfg", FIRES, |v, _| coalesce_cfg(v, TestHeap));
}

#[test]
fn thread_jumps_is_sound() {
    pass_is_sound("thread_jumps", RUNS, |v, _| thread_jumps(v, TestHeap));
}

#[test]
fn scalar_replace_is_sound() {
    pass_is_sound("scalar_replace", RUNS, |v, _| scalar_replace(v, TestHeap));
}

/// The whole stage, the trivial inliner first, calling into the generated callees.
#[test]
fn the_simplify_stage_is_sound() {
    pass_is_sound("simplify (TRIVIAL)", FIRES, |v, callees| {
        simplify(v, random::ROOT, callees, TRIVIAL, TestHeap).map(|(func, _read)| func)
    });
}

#[test]
fn rotate_loops_is_sound() {
    pass_is_sound("rotate_loops", FIRES, |v, _| rotate_loops(v, TestHeap).map(|out| out.func));
}

/// On rotated loops too, the form `unroll_scalar_loops` meets after the loop stage's rotation.
#[test]
fn unroll_scalar_loops_is_sound() {
    pass_is_sound("unroll_scalar_loops", RUNS, |v, _| unroll_scalar_loops(v, TestHeap).map(|out| out.func));
    pass_is_sound("rotate_loops + unroll_scalar_loops", RUNS, |v, _| {
        let rotated = rotate_loops(v, TestHeap)?.func;
        unroll_scalar_loops(rotated.view(), TestHeap).map(|out| out.func)
    });
}

#[test]
fn swing_modulo_schedule_is_sound() {
    pass_is_sound("swing_modulo_schedule(apple_m5)", RUNS, |v, _| {
        swing_modulo_schedule(v, ModuloSchedOpts::apple_m5(), TestHeap).map(|out| out.func)
    });
    pass_is_sound("swing_modulo_schedule(default)", RUNS, |v, _| {
        swing_modulo_schedule(v, ModuloSchedOpts::default(), TestHeap).map(|out| out.func)
    });
}

#[test]
fn auto_vectorize_loops_is_sound() {
    pass_is_sound("auto_vectorize_loops", RUNS, |v, _| auto_vectorize_loops(v, TestHeap).map(|out| out.func));
    pass_is_sound("auto_vectorize_loops_with_width(16)", RUNS, |v, _| {
        auto_vectorize_loops_with_width(v, 16, TestHeap).map(|out| out.func)
    });
    pass_is_sound("auto_vectorize_loops_with_width(32)", RUNS, |v, _| {
        auto_vectorize_loops_with_width(v, 32, TestHeap).map(|out| out.func)
    });
}

#[test]
fn vectorize_iv_div_loops_is_sound() {
    pass_is_sound("vectorize_iv_div_loops", RUNS, |v, _| vectorize_iv_div_loops(v, TestHeap).map(|out| out.func));
}

#[test]
fn unswitch_loops_is_sound() {
    pass_is_sound("unswitch_loops(1)", RUNS, |v, _| unswitch_loops(v, 1, TestHeap).map(|out| out.func));
    pass_is_sound("unswitch_loops(4)", RUNS, |v, _| unswitch_loops(v, 4, TestHeap).map(|out| out.func));
}

#[test]
fn hoist_loop_bounds_checks_is_sound() {
    pass_is_sound("hoist_loop_bounds_checks(default_opt)", RUNS, |v, _| {
        hoist_loop_bounds_checks(v, BceHoistOpts::default_opt(), TestHeap).map(|out| out.func)
    });
    pass_is_sound("hoist_loop_bounds_checks(default)", RUNS, |v, _| {
        hoist_loop_bounds_checks(v, BceHoistOpts::default(), TestHeap).map(|out| out.func)
    });
}

#[test]
fn eliminate_redundant_checks_is_sound() {
    pass_is_sound("eliminate_redundant_checks", RUNS, |v, _| {
        eliminate_redundant_checks(v, TestHeap).map(|out| out.func)
    });
}

#[test]
fn interleave_amac_loops_is_sound() {
    for (name, opts) in [
        ("interleave_amac_loops(arm64)", AmacOpts::arm64()),
        ("interleave_amac_loops(apple_silicon)", AmacOpts::apple_silicon()),
        ("interleave_amac_loops(wide_8)", AmacOpts::wide_8()),
    ] {
        pass_is_sound(name, RUNS, move |v, _| interleave_amac_loops(v, opts, TestHeap).map(|out| out.func));
    }
}

#[test]
fn lower_simd_idioms_is_sound() {
    for (name, opts) in [
        ("lower_simd_idioms(apple_silicon)", SimdIdiomOpts::apple_silicon()),
        ("lower_simd_idioms(default)", SimdIdiomOpts::default()),
    ] {
        pass_is_sound(name, RUNS, move |v, _| lower_simd_idioms(v, opts, TestHeap).map(|out| out.func));
    }
    pass_is_sound("lower_byte_lut_loops", RUNS, |v, _| lower_byte_lut_loops(v, TestHeap).map(|out| out.func));
    pass_is_sound("lower_crc32_table_loops", RUNS, |v, _| lower_crc32_table_loops(v, TestHeap).map(|out| out.func));
    pass_is_sound("lower_dotprod_loops", RUNS, |v, _| lower_dotprod_loops(v, TestHeap).map(|out| out.func));
    pass_is_sound("lower_sorting_networks", RUNS, |v, _| lower_sorting_networks(v, TestHeap).map(|out| out.func));
}

#[test]
fn if_convert_is_sound() {
    pass_is_sound("if_convert(1)", RUNS, |v, _| if_convert(v, 1, TestHeap).map(|out| out.func));
    pass_is_sound("if_convert(4)", FIRES, |v, _| if_convert(v, 4, TestHeap).map(|out| out.func));
}

#[test]
fn loop_nest_passes_are_sound() {
    pass_is_sound("fuse_adjacent_loops", RUNS, |v, _| fuse_adjacent_loops(v, TestHeap).map(|out| out.func));
    for (name, tile) in [
        ("interchange_and_tile_loops(2)", 2),
        ("interchange_and_tile_loops(8)", 8),
        ("interchange_and_tile_loops(32)", 32),
    ] {
        pass_is_sound(name, RUNS, move |v, _| interchange_and_tile_loops(v, tile, TestHeap).map(|out| out.func));
    }
}

#[test]
fn insert_software_prefetch_is_sound() {
    for (name, lookahead) in [
        ("insert_software_prefetch(1)", 1),
        ("insert_software_prefetch(8)", 8),
        ("insert_software_prefetch(64)", 64),
    ] {
        pass_is_sound(name, RUNS, move |v, _| insert_software_prefetch(v, lookahead, TestHeap).map(|out| out.func));
    }
}

#[test]
fn optimize_gemm_loops_is_sound() {
    for (name, opts) in [
        ("optimize_gemm_loops(neon)", GemmOpts::neon()),
        ("optimize_gemm_loops(sme2)", GemmOpts::sme2()),
        ("optimize_gemm_loops(default)", GemmOpts::default()),
    ] {
        pass_is_sound(name, RUNS, move |v, _| optimize_gemm_loops(v, opts, TestHeap).map(|out| out.func));
    }
}

#[test]
fn opt_optimize_fixpoint_is_sound() {
    for (name, budget, rounds) in [
        ("opt_optimize_fixpoint(AARCH64, 1)", RegBudget::AARCH64, 1),
        ("opt_optimize_fixpoint(AARCH64, 4)", RegBudget::AARCH64, 4),
        ("opt_optimize_fixpoint(X86_64, 1)", RegBudget::X86_64, 1),
        ("opt_optimize_fixpoint(X86_64, 4)", RegBudget::X86_64, 4),
    ] {
        pass_is_sound(name, FIRES, move |v, _| {
            opt_optimize_fixpoint(v, budget, rounds, |_| 1, TestHeap).map(|out| out.func)
        });
    }
}

#[test]
fn aegraph_passes_are_sound() {
    pass_is_sound("aegraph_optimize", FIRES, |v, _| aegraph_optimize(v, TestHeap).map(|out| out.func));
    pass_is_sound("hoist_loop_invariants", RUNS, |v, _| hoist_loop_invariants(v, TestHeap).map(|(func, _)| func));
    pass_is_sound("materialize_strength_reduction", FIRES, |v, _| {
        materialize_strength_reduction(v, TestHeap).map(|(func, _)| func)
    });
}

#[test]
fn eliminate_partial_redundancies_is_sound() {
    pass_is_sound("eliminate_partial_redundancies", FIRES, |v, _| {
        eliminate_partial_redundancies(v, TestHeap).map(|(func, _)| func)
    });
    pass_is_sound("eliminate_partial_redundancies(verify_output=false)", RUNS, |v, _| {
        eliminate_partial_redundancies_with_opts(
            v,
            PreOpts { verify_output: false, ..PreOpts::default() },
            TestHeap,
        )
        .map(|(func, _)| func)
    });
}

#[test]
fn memory_passes_are_sound() {
    pass_is_sound("optimize_memory", RUNS, |v, _| optimize_memory(v, TestHeap).map(|out| out.func));
    pass_is_sound("optimize_memssa", RUNS, |v, _| optimize_memssa(v, TestHeap).map(|out| out.func));
    pass_is_sound("compact_dead_slots", RUNS, |v, _| {
        compact_dead_slots(v, TestHeap).map(|out| out.map_or_else(|| unchanged(v), |(func, _)| func))
    });
    // Two passes of one name (memopt's and memssa's), both judged until one home is chosen.
    pass_is_sound("memopt::scalarize_small_memops", RUNS, |v, _| {
        super::memopt::scalarize_small_memops(v, TestHeap).map(|out| out.unwrap_or_else(|| unchanged(v)))
    });
    pass_is_sound("memssa::scalarize_small_memops", RUNS, |v, _| {
        super::memssa::scalarize_small_memops(v, TestHeap).map(|out| out.unwrap_or_else(|| unchanged(v)))
    });
    pass_is_sound("promote_heap_to_stack", RUNS, |v, _| {
        let classify = |r: u32| match r == PURE_REF.0 {
            true => AllocRole::NonEscapingCall,
            false => AllocRole::EscapingCall,
        };
        promote_heap_to_stack(v, classify, TestHeap).map(|out| out.func)
    });
}

/// Block placement, with no cold callee and with the impure callee cold (its call sites'
/// blocks move out of line).
#[test]
fn block_placement_is_sound() {
    pass_is_sound("partition_cold_blocks(none cold)", RUNS, |v, _| {
        partition_cold_blocks(v, |_| false, TestHeap).map(|out| out.func)
    });
    pass_is_sound("partition_cold_blocks(log cold)", RUNS, |v, _| {
        partition_cold_blocks(v, |r| r == LOG_REF.0, TestHeap).map(|out| out.func)
    });
    pass_is_sound("reorder_blocks_rpo", FIRES, |v, _| {
        reorder_blocks_rpo(v, TestHeap).map(|out| out.map_or_else(|| unchanged(v), |out| out.func))
    });
    pass_is_sound("tail_duplicate_dispatch", RUNS, |v, _| tail_duplicate_dispatch(v, TestHeap).map(|out| out.func));
}

#[test]
fn slp_passes_are_sound() {
    pass_is_sound("slp_vectorize", RUNS, |v, _| slp_vectorize(v, TestHeap).map(|out| out.func));
    pass_is_sound("vectorize_memchr_loops", RUNS, |v, _| vectorize_memchr_loops(v, TestHeap).map(|out| out.func));
}

/// The region co-optimizer under both port models.
#[test]
fn co_optimize_regions_is_sound() {
    for (name, model) in [
        ("co_optimize_regions(apple_silicon)", PortCostModel::apple_silicon()),
        ("co_optimize_regions(x86_64_zen5)", PortCostModel::x86_64_zen5()),
    ] {
        pass_is_sound(name, RUNS, move |v, _| co_optimize_regions(v, model, TestHeap).map(|out| out.func));
    }
}

/// With no indirect-call profile, and with a monomorphic profile targeting [`PURE_REF`] at every
/// `Op::CallIndirect` site (exercising guarded direct devirtualization under non-RPO layouts too).
#[test]
fn speculative_devirt_is_sound() {
    pass_is_sound("speculative_devirt(no targets)", RUNS, |v, _| {
        speculative_devirt(v, &[], 50, TestHeap).map(|out| out.func)
    });
    pass_is_sound("speculative_devirt(monomorphic)", FIRES, |v, _| {
        let mut targets: OwnVec<IndirectTarget, TestHeap> = OwnVec::new_in(TestHeap);
        for inst in 0..v.len() {
            if v.op(inst) == Op::CallIndirect {
                let at = v.data[inst] as usize;
                let sig = SigId(v.extra[at + 1]);
                targets.push(IndirectTarget::monomorphic(inst as u32, PURE_REF, sig, 90));
            }
        }
        speculative_devirt(v, &targets, 50, TestHeap).map(|out| out.func)
    });
}

/// No parameter proofs (none holds over `pass_args`: `n` reaches `u64::MAX`), the pure callee
/// declared pure.
#[test]
fn apply_semantic_proofs_is_sound() {
    pass_is_sound("apply_semantic_proofs(no proofs, pure callee)", RUNS, |v, _| {
        apply_semantic_proofs(v, &[], |r| r == PURE_REF.0, TestHeap).map(|out| out.func)
    });
}

// The "machine-level" passes are LIR to LIR, so they get the whole harness.

#[test]
fn schedule_dag_is_sound() {
    pass_is_sound("schedule_dag", FIRES, |v, _| schedule_dag(v, TestHeap).map(|out| out.func));
}

/// Without a cache, and with one cache shared by every case (a rewrite cached from one
/// function applied to another).
#[test]
fn optimize_mach_egraph_is_sound() {
    let opts = MachEGraphOpts::apple_m5();
    pass_is_sound("optimize_mach_egraph(no cache)", RUNS, |v, _| {
        optimize_mach_egraph(v, opts, None, TestHeap).map(|out| out.func)
    });
    let cache = RefCell::new(SuperoptCache::new_in(TestHeap));
    pass_is_sound("optimize_mach_egraph(shared cache)", RUNS, |v, _| {
        optimize_mach_egraph(v, opts, Some(&mut *cache.borrow_mut()), TestHeap).map(|out| out.func)
    });
}

#[test]
fn superopt_a64_is_sound() {
    for (name, opts, hot) in [
        ("superopt_a64(apple_silicon, cold)", SuperoptOpts::apple_silicon(), false),
        ("superopt_a64(apple_silicon, hot)", SuperoptOpts::apple_silicon(), true),
        ("superopt_a64(neoverse_v2, cold)", SuperoptOpts::neoverse_v2(), false),
        ("superopt_a64(neoverse_v2, hot)", SuperoptOpts::neoverse_v2(), true),
        ("superopt_a64(x86_64_zen5, cold)", SuperoptOpts::x86_64_zen5(), false),
        ("superopt_a64(x86_64_zen5, hot)", SuperoptOpts::x86_64_zen5(), true),
    ] {
        pass_is_sound(name, RUNS, move |v, _| superopt_a64(v, opts, |_| hot, TestHeap).map(|out| out.func));
    }
}

/// LTO's nearest equivalent: the module `[root, pure, log]` optimized together (the callees may
/// be inlined into the root), every output verified, and the optimized root, calling the
/// optimized callees, run against the input root calling the input callees.
/// Expected: `test simplify::sound_tests::lto_optimize_module_is_sound ... ok`.
#[test]
fn lto_optimize_module_is_sound() {
    const PASS: &str = "lto_optimize_module";
    let tally = Tally::default();
    check(Config { must_reach_points: FIRES, ..Config::cases(CASES) }, |tape| {
        let input = random::pass_input(tape, TestHeap).map_err(not_built)?;
        let callees = input.callees();
        let before = input.func.view();
        let mut module = OwnVec::with_capacity_in(3, TestHeap);
        for (id, func) in [(random::ROOT, &input.func), (random::PURE, &input.pure), (random::LOG, &input.log)] {
            module.push(ModuleBody { id, func: unchanged(func.view()) });
        }
        let out = lto_optimize_module(module, &callees, &NoWeights, InlinePolicy::default(), TestHeap)
            .map_err(|error| Broken::Oracle(Unsound::Errored { pass: PASS, error, before: print(before) }))?;
        let [root, pure, log] = &out.bodies[..] else {
            return Err(Broken::Harness(format!("LTO gave {} bodies for a module of 3", out.bodies.len())));
        };
        let mut changed = false;
        for (body, was) in [(root, before), (pure, input.pure.view()), (log, input.log.view())] {
            is_lir(PASS, was, body.func.view())?;
            changed |= was != body.func.view();
        }
        let optimized = Callees { pure: pure.func.view(), log: log.func.view() };
        same_meaning(PASS, tape, &tally, changed, (before, &callees), (root.func.view(), &optimized))
    });
    tally.say(PASS);
}

// --- Targeted regressions for Class B (`Ty::I1` strength reduction) and Class A (non-RPO layout).

/// Regression: `add(x: i1, x: i1)` must evaluate to `0` for both `x = 0` and `x = 1`.
/// Rewriting `add(x, x)` to `shl(x, 1)` on `Ty::I1` miscompiled `x = 1` to `1 << (1 & 0) = 1`.
#[test]
fn egraph_strength_reduction_preserves_i1_self_add() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I1)], &[Param::of(Ty::I1)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I1);
    let sum = b.binary(Op::Add, Flags::NONE, x, x);
    b.ret(&[sum]);
    let func = b.finish_checked().expect("valid i1 self-add function");

    let (sr_func, _) = materialize_strength_reduction(func.view(), TestHeap).expect("strength reduction");
    let ae_func = aegraph_optimize(func.view(), TestHeap).expect("aegraph_optimize").func;
    let opt_func =
        opt_optimize_fixpoint(func.view(), RegBudget::AARCH64, 2, |_| 1, TestHeap).expect("opt_optimize").func;

    for (name, after) in [
        ("original", func.view()),
        ("materialize_strength_reduction", sr_func.view()),
        ("aegraph_optimize", ae_func.view()),
        ("opt_optimize_fixpoint", opt_func.view()),
    ] {
        verify(after).unwrap_or_else(|e| panic!("{name} failed verify: {e}\n{}", print(after)));
        for bit in [0u128, 1u128] {
            let out = eval::run_in(after, &[Val::Int(bit)], BEFORE_FUEL, TestHeap)
                .unwrap_or_else(|e| panic!("{name} failed eval on {bit}: {e}"));
            match out {
                Outcome::Returned(vals) => {
                    assert_eq!(
                        vals.as_slice(),
                        &[Val::Int(0)],
                        "{name} miscompiled add(i1({bit}), i1({bit})):\n{}",
                        print(after),
                    );
                }
                other => panic!("{name} returned unexpected outcome {other:?} on {bit}"),
            }
        }
    }
}

/// Regression: a multi-block function whose dominating setup block sits at the LAST block index
/// (full-reverse non-RPO layout) with a counted loop, diamond, narrow switch, and indirect call
/// must verify and preserve exact semantics through every Class A pass and the full optimizer pipeline.
#[test]
fn non_rpo_layout_survives_full_opt_pipeline() {
    // Build a pure callee `pure(a: i64, b: i64) -> i64 = (a ^ b) + 1`.
    let mut pb = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let pure_sig_c = pb.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    pb.set_signature(pure_sig_c);
    let pe = pb.create_block(BlockKind::Normal);
    pb.begin(pe);
    let (pa, p_b) = (pb.param(Ty::I64), pb.param(Ty::I64));
    let px = pb.binary(Op::Xor, Flags::NONE, pa, p_b);
    let p1 = pb.iconst(Ty::I64, 1);
    let pr = pb.binary(Op::Add, Flags::NONE, px, p1);
    pb.ret(&[pr]);
    let pure_fn = pb.finish_checked().expect("pure callee");

    // Build `f(n: i64, x: i64, y: i32) -> i64` with setup values in `Block(1)` so full reverse
    // places `setup` at `Block(blocks - 1)` — strictly dominating every earlier non-entry block.
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let pure_ref = b.reference(RefKind::Func, 0);
    let pure_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I32)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);

    let entry = b.create_block(BlockKind::Normal);
    let setup = b.create_block(BlockKind::Normal);
    let header = b.create_block(BlockKind::Normal);
    let body = b.create_block(BlockKind::Normal);
    let arm0 = b.create_block(BlockKind::Normal);
    let arm1 = b.create_block(BlockKind::Normal);
    let arm_def = b.create_block(BlockKind::Normal);
    let sw_join = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let (n, x, y) = (b.param(Ty::I64), b.param(Ty::I64), b.param(Ty::I32));
    b.jump((setup, &[]));

    b.begin(setup);
    let cap = b.iconst(Ty::I64, 6);
    let bound = b.binary(Op::Umin, Flags::NONE, n, cap);
    let k7 = b.iconst(Ty::I64, 7);
    let x_plus = b.binary(Op::Add, Flags::NONE, x, k7);
    let y64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, y);
    let fp = b.func_addr(pure_ref);
    let b1 = b.convert(Op::Trunc, Flags::NONE, Ty::I1, x);
    let i1_self = b.binary(Op::Add, Flags::NONE, b1, b1);
    let i1_wide = b.convert(Op::Zext, Flags::NONE, Ty::I64, i1_self);
    let init_acc = b.binary(Op::Xor, Flags::NONE, x_plus, i1_wide);
    let zero = b.iconst(Ty::I64, 0);
    b.jump((header, &[zero, init_acc]));

    b.begin(header);
    let i = b.param(Ty::I64);
    let acc = b.param(Ty::I64);
    let keep = b.icmp(IntCond::Ult, i, bound);
    b.br(Flags::NONE, keep, (body, &[]), (exit, &[acc]));

    b.begin(body);
    let tag8 = b.convert(Op::Trunc, Flags::NONE, Ty::I8, i);
    let mask3 = b.iconst(Ty::I8, 3);
    let sel = b.binary(Op::And, Flags::NONE, tag8, mask3);
    b.switch(sel, (arm_def, &[]), &[(0, (arm0, &[])), (1, (arm1, &[]))]);

    b.begin(arm0);
    let a0 = b.binary(Op::Add, Flags::NONE, acc, x_plus);
    b.jump((sw_join, &[a0]));

    b.begin(arm1);
    let a1 = b.binary(Op::Xor, Flags::NONE, acc, y64);
    b.jump((sw_join, &[a1]));

    b.begin(arm_def);
    let ad = b.binary(Op::Sub, Flags::NONE, acc, x_plus);
    b.jump((sw_join, &[ad]));

    b.begin(sw_join);
    let joined = b.param(Ty::I64);
    let called = b.call_indirect(Flags::NONE, fp, pure_sig, &[joined, x_plus]);
    let one = b.iconst(Ty::I64, 1);
    let i_next = b.binary(Op::Add, Flags::NONE, i, one);
    b.jump((header, &[i_next, called]));

    b.begin(exit);
    let out_v = b.param(Ty::I64);
    let fin = b.binary(Op::Xor, Flags::NONE, out_v, x_plus);
    b.ret(&[fin]);

    let rpo_func = b.finish_checked().expect("valid RPO fixture");

    // Reverse non-entry blocks `1..blocks` so `setup` is at `Block(blocks - 1)`.
    let view = rpo_func.view();
    let nb = view.blocks();
    let mut order: OwnVec<u32, TestHeap> = OwnVec::with_capacity_in(nb, TestHeap);
    for blk in 0..nb {
        order.push(blk as u32);
    }
    order[1..nb].reverse();
    let mut blk_map = super::dce::filled(nb, 0u32, &TestHeap);
    for (new_b, &old_b) in order.iter().enumerate() {
        blk_map[old_b as usize] = new_b as u32;
    }
    let mut non_rpo = view.to_func_in(TestHeap);
    non_rpo.ops.clear();
    non_rpo.flags.clear();
    non_rpo.tys.clear();
    non_rpo.data.clear();
    non_rpo.extra.clear();
    non_rpo.attrs.clear();
    non_rpo.locs.clear();
    non_rpo.block_starts.clear();
    non_rpo.block_kinds.clear();
    let mut val_map = super::dce::filled(view.len(), super::dce::NONE, &TestHeap);
    let mut fixups: OwnVec<super::dce::ValFixup, TestHeap> = OwnVec::new_in(TestHeap);
    for &old_b in &order {
        non_rpo.block_starts.push(non_rpo.ops.len() as u32);
        non_rpo.block_kinds.push(view.block_kinds[old_b as usize]);
        for inst in view.block(Block(old_b)) {
            let m = super::dce::copy_remapped_with_fixups(
                &view,
                inst,
                &val_map,
                Some(&blk_map),
                &mut non_rpo,
                &mut fixups,
            );
            val_map[inst] = m;
        }
    }
    super::dce::apply_val_fixups(&mut non_rpo, &val_map, &fixups, "non_rpo_fixture").expect("fixups");
    verify(non_rpo.view()).expect("non-RPO fixture must verify");

    let callees = Callees { pure: pure_fn.view(), log: pure_fn.view() };
    let v = non_rpo.view();
    let mut devirt_targets: OwnVec<IndirectTarget, TestHeap> = OwnVec::new_in(TestHeap);
    for inst in 0..v.len() {
        if v.op(inst) == Op::CallIndirect {
            let at = v.data[inst] as usize;
            devirt_targets.push(IndirectTarget::monomorphic(inst as u32, pure_ref, SigId(v.extra[at + 1]), 95));
        }
    }

    let outputs: [(&str, Func<TestHeap>); 17] = [
        ("opt_optimize_fixpoint", opt_optimize_fixpoint(v, RegBudget::AARCH64, 2, |_| 1, TestHeap).expect("opt").func),
        ("eliminate_partial_redundancies", eliminate_partial_redundancies(v, TestHeap).expect("pre").0),
        ("schedule_dag", schedule_dag(v, TestHeap).expect("schedule_dag").func),
        ("optimize_mach_egraph", optimize_mach_egraph(v, MachEGraphOpts::apple_m5(), None, TestHeap).expect("mach_egraph").func),
        ("superopt_a64", superopt_a64(v, SuperoptOpts::apple_silicon(), |_| true, TestHeap).expect("superopt_a64").func),
        ("if_convert", if_convert(v, 4, TestHeap).expect("if_convert").func),
        ("tail_duplicate_dispatch", tail_duplicate_dispatch(v, TestHeap).expect("taildup").func),
        ("speculative_devirt", speculative_devirt(v, &devirt_targets, 50, TestHeap).expect("devirt").func),
        ("rotate_loops", rotate_loops(v, TestHeap).expect("rotate_loops").func),
        ("unroll_scalar_loops", unroll_scalar_loops(v, TestHeap).expect("unroll").func),
        ("swing_modulo_schedule", swing_modulo_schedule(v, ModuloSchedOpts::apple_m5(), TestHeap).expect("modulo_sched").func),
        ("auto_vectorize_loops", auto_vectorize_loops(v, TestHeap).expect("vectorize").func),
        ("unswitch_loops", unswitch_loops(v, 4, TestHeap).expect("unswitch").func),
        ("insert_software_prefetch", insert_software_prefetch(v, 8, TestHeap).expect("prefetch").func),
        ("lower_simd_idioms", lower_simd_idioms(v, SimdIdiomOpts::apple_silicon(), TestHeap).expect("simd_idioms").func),
        ("interleave_amac_loops", interleave_amac_loops(v, AmacOpts::apple_silicon(), TestHeap).expect("amac").func),
        ("fuse_and_tile", {
            let f1 = fuse_adjacent_loops(v, TestHeap).expect("fuse").func;
            interchange_and_tile_loops(f1.view(), 8, TestHeap).expect("tile").func
        }),
    ];

    for (name, out) in &outputs {
        verify(out.view()).unwrap_or_else(|e| panic!("{name} broke non-RPO fixture: {e}\n{}", print(out.view())));
        for args in [
            [Val::Int(0), Val::Int(0), Val::Int(0)],
            [Val::Int(1), Val::Int(1), Val::Int(42)],
            [Val::Int(3), Val::Int(0x1234), Val::Int(7)],
            [Val::Int(6), Val::Int(u64::MAX as u128), Val::Int(0x8000_0000)],
        ] {
            let want = eval::run_calls_in(v, random::ROOT, &args, BEFORE_FUEL, &callees, TestHeap)
                .unwrap_or_else(|e| panic!("fixture failed eval at {args:?}: {e}"));
            let got = eval::run_calls_in(out.view(), random::ROOT, &args, AFTER_FUEL, &callees, TestHeap)
                .unwrap_or_else(|e| panic!("{name} failed eval at {args:?}: {e}\n{}", print(out.view())));
            assert_eq!(got, want, "{name} changed semantics on non-RPO fixture at {args:?}");
        }
    }
}
