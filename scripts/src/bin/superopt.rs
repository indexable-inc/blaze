//! superopt: 2040 SOTA Closed-Loop Corpus-to-E-Graph Superoptimizer.
//!
//! Combines:
//! 1. `extract`: Souper-style hot-slice harvesting from unpacked Rust sources + `.blzpgo`,
//! 2. `cost`: Pluggable microarch & Stockfish-style quantized `i16` NNUE cost model,
//! 3. `synth`: Hybrid Ruler observational-equivalence enumeration + STOKE MCMC + UCT-MCTS +
//!    anti-unification (strictly deterministic via `--fuel` & `--seed`, zero wall-clock cutoffs),
//! 4. `verify`: Multi-stage Alive2 soundness gate (128-vector UB/poison filter -> exhaustive `i4`/`i8`
//!    -> pure-Rust CDCL bit-blaster + deterministic SMT `QF_BV` `:rlimit` filter -> Lean 4 `v4.35.0`
//!    `BlazeLir.Semantics` zero-TCB `bv_decide` + `∀ w, BitVec w` certifier),
//! 5. `admit`: Bounded E-Graph redundancy pruner, deterministic `rules.blzrules` writer, Lean 4
//!    proof-obligation emitter, and `StructuralPassProposal` JSON/Markdown brief generator.
//!
//!     blaze run -q -p scripts --bin superopt -- run --seed-bank --target aarch64 --fuel 2000 --seed 42
//!     blaze run -q -p scripts --bin superopt -- verify-table
//!     blaze run -q -p scripts --bin superopt -- train-cost --target aarch64 --epochs 20 --seed 42
//!     blaze run -q -p scripts --bin superopt -- report --seed-bank --fuel 1500 --seed 42
//!     blaze run -q -p scripts --bin superopt -- '{"command": "run", "seed_bank": true, "fuel": 2000, "seed": 42}'
//!     blaze run -q -p scripts --bin superopt -- selftest

#![feature(register_tool)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

const DOC: &str = r#"superopt: closed-loop deterministic corpus-to-E-Graph superoptimizer.

    superopt '<json>'
    superopt run [--corpus <path>] [--pgo <path>] [--seed-bank] [--target aarch64|x86_64|riscv64]
                 [--fuel <N>] [--seed <u64>] [--sat-conflicts <N>] [--sat-props <N>]
                 [--smt-cmd <z3|bitwuzla>] [--smt-rlimit <N>] [--max-heartbeats <N>]
                 [--rules-path <path>] [--lean-out <path>] [--report-out <path>]
                 [--json-out <path>] [--write-rules] [--use-nnue] [--nnue-weights <path>]
    superopt verify-table [--rules-path <path>] [--lean-path <path>] [--sat-conflicts <N>]
                          [--sat-props <N>] [--smt-cmd <z3|bitwuzla>] [--smt-rlimit <N>]
    superopt train-cost [--corpus <path>] [--seed-bank] [--target aarch64|x86_64]
                        [--epochs <N>] [--seed <u64>] [--out <path>]
    superopt report [--corpus <path>] [--seed-bank] [--target aarch64|x86_64]
                    [--fuel <N>] [--seed <u64>] [--report-out <path>] [--json-out <path>]
    superopt selftest

Use --corpus with unpacked .rs sources (including Smith slices), not a .crate archive mirror.
Without --corpus, run, report and train-cost use the built-in seed bank.
All search, SAT, SMT, and Lean limits are strictly deterministic resource budgets (zero wall-clock).
"#;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use blaze_script::{
    Put, Value, exit, fail,
    input::{self, Fields, Input, InputError},
    json,
};

#[path = "thirdparty/atomic.rs"]
mod atomic;
#[path = "thirdparty/sources.rs"]
mod sources;
#[path = "superopt/admit.rs"]
mod admit;
#[path = "superopt/cost.rs"]
mod cost;
#[path = "superopt/extract.rs"]
mod extract;
#[path = "superopt/ir.rs"]
mod ir;
#[path = "superopt/synth.rs"]
mod synth;
#[path = "superopt/verify.rs"]
mod verify;

const SCRIPT: &str = "superopt";
const DEFAULT_RULES_PATH: &str = "crates/blaze-lir/src/simplify/rules/rules.blzrules";
const DEFAULT_LEAN_PATH: &str = "tools/lean/BlazeLir/BlazeAirRules.lean";
const DEFAULT_FUEL: u32 = 2_000;
const DEFAULT_SEED: u64 = 0xB1A2_E000_0000_0042;
const DEFAULT_SAT_CONFLICTS: u32 = 4_096;
const DEFAULT_SAT_PROPS: u32 = 250_000;
const DEFAULT_SMT_RLIMIT: u32 = 500_000;
const DEFAULT_MAX_HEARTBEATS: u32 = 200_000;
const DEFAULT_MAX_FILES: u16 = 256;

// Formatting into a String only fails if a formatter reports an error.
// Never emit partial rules or proof obligations in that case.
fn check_format(result: std::fmt::Result) {
    if let Err(error) = result {
        fail(SCRIPT, &format!("rendering superopt output failed: {error}"));
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Command {
    Run,
    VerifyTable,
    TrainCost,
    Report,
}

impl Command {
    fn parse(s: &str) -> Option<Self> {
        match s {
            "run" => Some(Self::Run),
            "verify-table" | "verify_table" => Some(Self::VerifyTable),
            "train-cost" | "train_cost" => Some(Self::TrainCost),
            "report" => Some(Self::Report),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
struct Args {
    command: Command,
    corpus: Option<PathBuf>,
    pgo: Option<PathBuf>,
    seed_bank: bool,
    target: ir::TargetIsa,
    fuel: u64,
    seed: u64,
    sat_conflicts: u64,
    sat_props: u64,
    smt_cmd: Option<String>,
    smt_rlimit: u64,
    max_heartbeats: u64,
    rules_path: PathBuf,
    lean_path: PathBuf,
    lean_out: Option<PathBuf>,
    report_out: Option<PathBuf>,
    json_out: Option<PathBuf>,
    write_rules: bool,
    use_nnue: bool,
    nnue_weights: Option<PathBuf>,
    epochs: usize,
    out: Option<PathBuf>,
    max_files: usize,
}

impl Default for Args {
    fn default() -> Self {
        Self {
            command: Command::Run,
            corpus: None,
            pgo: None,
            seed_bank: false,
            target: ir::TargetIsa::Aarch64,
            fuel: u64::from(DEFAULT_FUEL),
            seed: DEFAULT_SEED,
            sat_conflicts: u64::from(DEFAULT_SAT_CONFLICTS),
            sat_props: u64::from(DEFAULT_SAT_PROPS),
            smt_cmd: None,
            smt_rlimit: u64::from(DEFAULT_SMT_RLIMIT),
            max_heartbeats: u64::from(DEFAULT_MAX_HEARTBEATS),
            rules_path: PathBuf::from(DEFAULT_RULES_PATH),
            lean_path: PathBuf::from(DEFAULT_LEAN_PATH),
            lean_out: None,
            report_out: None,
            json_out: None,
            write_rules: false,
            use_nnue: false,
            nnue_weights: None,
            epochs: 25,
            out: None,
            max_files: usize::from(DEFAULT_MAX_FILES),
        }
    }
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &[
        "command",
        "corpus",
        "pgo",
        "seed_bank",
        "target",
        "fuel",
        "seed",
        "sat_conflicts",
        "sat_props",
        "smt_cmd",
        "smt_rlimit",
        "max_heartbeats",
        "rules_path",
        "lean_path",
        "lean_out",
        "report_out",
        "json_out",
        "write_rules",
        "use_nnue",
        "nnue_weights",
        "epochs",
        "out",
        "max_files",
    ];

    fn parse(f: &Fields<'_>) -> Result<Self, InputError> {
        let cmd_str = f.one_of(
            "command",
            &["run", "verify-table", "verify_table", "train-cost", "train_cost", "report"],
            Some("run"),
        )?;
        let command = Command::parse(&cmd_str)
            .ok_or_else(|| InputError(format!("unknown command `{cmd_str}`")))?;
        let target_str = f.one_of("target", &["aarch64", "x86_64", "riscv64", "any"], Some("aarch64"))?;
        let target = ir::TargetIsa::parse(&target_str)
            .ok_or_else(|| InputError(format!("unknown target `{target_str}`")))?;
        let fuel = u64::try_from(f.int("fuel", Some(i64::from(DEFAULT_FUEL)))?)
            .map_err(|e| InputError(format!("fuel must be non-negative: {e}")))?;
        let seed = match f.get("seed") {
            Some(value) => value.as_u64().ok_or_else(|| InputError("seed must be a u64".to_owned()))?,
            None => DEFAULT_SEED,
        };
        let sat_conflicts = u64::try_from(f.int("sat_conflicts", Some(i64::from(DEFAULT_SAT_CONFLICTS)))?)
            .map_err(|e| InputError(format!("sat_conflicts must be non-negative: {e}")))?;
        let sat_props = u64::try_from(f.int("sat_props", Some(i64::from(DEFAULT_SAT_PROPS)))?)
            .map_err(|e| InputError(format!("sat_props must be non-negative: {e}")))?;
        let smt_rlimit = u64::try_from(f.int("smt_rlimit", Some(i64::from(DEFAULT_SMT_RLIMIT)))?)
            .map_err(|e| InputError(format!("smt_rlimit must be non-negative: {e}")))?;
        let max_heartbeats = u64::try_from(f.int("max_heartbeats", Some(i64::from(DEFAULT_MAX_HEARTBEATS)))?)
            .map_err(|e| InputError(format!("max_heartbeats must be non-negative: {e}")))?;
        let epochs = usize::try_from(f.int("epochs", Some(25))?)
            .map_err(|e| InputError(format!("epochs must fit usize: {e}")))?;
        let max_files = usize::try_from(f.int("max_files", Some(i64::from(DEFAULT_MAX_FILES)))?)
            .map_err(|e| InputError(format!("max_files must fit usize: {e}")))?;

        Ok(Self {
            command,
            corpus: f.str_or_null("corpus")?.map(PathBuf::from),
            pgo: f.str_or_null("pgo")?.map(PathBuf::from),
            seed_bank: f.bool("seed_bank", Some(false))?,
            target,
            fuel,
            seed,
            sat_conflicts,
            sat_props,
            smt_cmd: f.str_or_null("smt_cmd")?,
            smt_rlimit,
            max_heartbeats,
            rules_path: PathBuf::from(f.str("rules_path", Some(DEFAULT_RULES_PATH))?),
            lean_path: PathBuf::from(f.str("lean_path", Some(DEFAULT_LEAN_PATH))?),
            lean_out: f.str_or_null("lean_out")?.map(PathBuf::from),
            report_out: f.str_or_null("report_out")?.map(PathBuf::from),
            json_out: f.str_or_null("json_out")?.map(PathBuf::from),
            write_rules: f.bool("write_rules", Some(false))?,
            use_nnue: f.bool("use_nnue", Some(false))?,
            nnue_weights: f.str_or_null("nnue_weights")?.map(PathBuf::from),
            epochs,
            out: f.str_or_null("out")?.map(PathBuf::from),
            max_files,
        })
    }
}

fn parse_cli_args(raw: &[String]) -> Result<Args, String> {
    let first = raw.first().ok_or_else(|| DOC.to_owned())?;
    if raw.len() == 1 && (first.trim_start().starts_with('{') || first == "-") {
        return Ok(input::parse::<Args>(first, SCRIPT));
    }
    let mut args = Args::default();
    let mut i = 0usize;
    if let Some(cmd) = Command::parse(first) {
        args.command = cmd;
        i = 1;
    }
    while let Some(arg) = raw.get(i) {
        let flag = arg.as_str();
        let next_val = |idx: &mut usize, name: &str| -> Result<String, String> {
            *idx += 1;
            raw.get(*idx)
                .cloned()
                .ok_or_else(|| format!("missing value for {name}"))
        };
        match flag {
            "--help" | "-h" => return Err(DOC.to_owned()),
            "--corpus" => args.corpus = Some(PathBuf::from(next_val(&mut i, flag)?)),
            "--pgo" => args.pgo = Some(PathBuf::from(next_val(&mut i, flag)?)),
            "--seed-bank" => args.seed_bank = true,
            "--target" => {
                let s = next_val(&mut i, flag)?;
                args.target = ir::TargetIsa::parse(&s)
                    .ok_or_else(|| format!("invalid --target `{s}` (expected aarch64|x86_64|riscv64|any)"))?;
            }
            "--fuel" => {
                let s = next_val(&mut i, flag)?;
                args.fuel = s.parse::<u64>().map_err(|e| format!("invalid --fuel `{s}`: {e}"))?;
            }
            "--seed" => {
                let s = next_val(&mut i, flag)?;
                args.seed = s.parse::<u64>().map_err(|e| format!("invalid --seed `{s}`: {e}"))?;
            }
            "--sat-conflicts" => {
                let s = next_val(&mut i, flag)?;
                args.sat_conflicts = s.parse::<u64>().map_err(|e| format!("invalid --sat-conflicts `{s}`: {e}"))?;
            }
            "--sat-props" => {
                let s = next_val(&mut i, flag)?;
                args.sat_props = s.parse::<u64>().map_err(|e| format!("invalid --sat-props `{s}`: {e}"))?;
            }
            "--smt-cmd" => args.smt_cmd = Some(next_val(&mut i, flag)?),
            "--smt-rlimit" => {
                let s = next_val(&mut i, flag)?;
                args.smt_rlimit = s.parse::<u64>().map_err(|e| format!("invalid --smt-rlimit `{s}`: {e}"))?;
            }
            "--max-heartbeats" => {
                let s = next_val(&mut i, flag)?;
                args.max_heartbeats = s
                    .parse::<u64>()
                    .map_err(|e| format!("invalid --max-heartbeats `{s}`: {e}"))?;
            }
            "--rules-path" => args.rules_path = PathBuf::from(next_val(&mut i, flag)?),
            "--lean-path" => args.lean_path = PathBuf::from(next_val(&mut i, flag)?),
            "--lean-out" => args.lean_out = Some(PathBuf::from(next_val(&mut i, flag)?)),
            "--report-out" => args.report_out = Some(PathBuf::from(next_val(&mut i, flag)?)),
            "--json-out" => args.json_out = Some(PathBuf::from(next_val(&mut i, flag)?)),
            "--write-rules" => args.write_rules = true,
            "--use-nnue" => args.use_nnue = true,
            "--nnue-weights" => args.nnue_weights = Some(PathBuf::from(next_val(&mut i, flag)?)),
            "--epochs" => {
                let s = next_val(&mut i, flag)?;
                args.epochs = s.parse::<usize>().map_err(|e| format!("invalid --epochs `{s}`: {e}"))?;
            }
            "--out" => args.out = Some(PathBuf::from(next_val(&mut i, flag)?)),
            "--max-files" => {
                let s = next_val(&mut i, flag)?;
                args.max_files = s.parse::<usize>().map_err(|e| format!("invalid --max-files `{s}`: {e}"))?;
            }
            other => return Err(format!("unknown flag `{other}`\n\n{DOC}")),
        }
        i += 1;
    }
    Ok(args)
}

/// Complete deterministic closed-loop output (suitable for testing & byte-identical assertions).
struct ClosedLoopOutput {
    harvested_unique_slices: usize,
    synthesized_count: usize,
    admission: admit::AdmissionReport,
    proposals: Vec<admit::StructuralPassProposal>,
    blzrules_text: String,
    markdown_report: String,
    json_report: String,
}

fn run_closed_loop<C: cost::CostModel>(
    args: &Args,
    existing_rules: &[ir::RuleEntry],
    cost_model: &C,
) -> Result<ClosedLoopOutput, String> {
    let pgo_weights = match &args.pgo {
        Some(p) => extract::load_pgo_weights(p)?,
        None => BTreeMap::new(),
    };
    let harvest = extract::harvest_corpus(
        args.corpus.as_deref(),
        &pgo_weights,
        args.seed_bank || args.corpus.is_none(),
        args.max_files,
    )?;

    let verify_budget = verify::VerifyBudget {
        sat_conflict_limit: args.sat_conflicts,
        sat_propagation_fuel: args.sat_props,
        smt_rlimit: args.smt_rlimit,
        lean_max_heartbeats: args.max_heartbeats,
        seed: args.seed,
    };

    let mut verified_candidates: Vec<(ir::RuleEntry, bool, String)> = Vec::new();
    let mut rejected = Vec::new();
    let mut unproven = Vec::new();
    let mut synthesized_count = 0usize;
    let work_dir = std::env::current_dir().map_err(|e| format!("resolve verification directory: {e}"))?;

    for (idx, slice) in (0u64..).zip(&harvest.slices) {
        let slice_seed = args.seed ^ idx.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let sbudget = synth::SynthBudget::from_total_fuel(args.fuel, slice_seed);
        let Some(cand) = synth::synthesize_for_slice(slice, args.target, cost_model, sbudget) else {
            continue;
        };
        synthesized_count += 1;
        let candidate_rule = ir::RuleEntry {
            name: cand.name.clone(),
            lhs: cand.lhs_pat.clone(),
            rhs: cand.rhs_pat.clone(),
            conds: cand.conds.clone(),
            cost_delta_milli: cand.cost_delta_milli,
            corpus_hits: slice.corpus_hits,
            proof: ir::ProofTag::DifferentialFuzz { cases: 64 },
        };

        match verify::verify_rule(
            &candidate_rule,
            verify_budget,
            args.smt_cmd.as_deref(),
            Some(work_dir.as_path()),
        ) {
            verify::VerifyOutcome::Verified {
                proof,
                zero_tcb_ready,
                lean_obligation,
                ..
            } => {
                let mut verified_rule = candidate_rule;
                verified_rule.proof = proof;
                verified_candidates.push((verified_rule, zero_tcb_ready, lean_obligation));
            }
            verify::VerifyOutcome::Rejected { stage, reason, .. } => {
                rejected.push((candidate_rule.name, format!("{stage}: {reason}")));
            }
            verify::VerifyOutcome::UnprovenCandidate { reason, .. } => {
                unproven.push((candidate_rule.name, reason));
            }
        }
    }

    let admission = admit::admit_candidates(
        existing_rules,
        &verified_candidates,
        rejected,
        unproven,
        args.max_heartbeats,
    );
    let proposals = admit::build_structural_proposals(&harvest.structural);
    let blzrules_text = admit::render_blzrules_file(&admission);
    let markdown_report = admit::render_markdown_report(
        &admission,
        &proposals,
        args.target.as_str(),
        args.fuel,
        args.seed,
    );

    let mut root = json::map();
    root.put("target", json::text(args.target.as_str()));
    root.put("cost_model", json::text(cost_model.name()));
    root.put("fuel", json::of(&args.fuel));
    root.put("seed", json::of(&args.seed));
    root.put("harvested_unique_slices", json::of(&harvest.slices.len()));
    root.put("synthesized_candidates", json::of(&synthesized_count));
    root.put("shipped_zero_tcb_rules", json::of(&admission.merged_rules.len()));
    root.put("newly_admitted_zero_tcb", json::of(&admission.newly_admitted_zero_tcb.len()));
    root.put(
        "pending_lean_certification",
        json::of(&admission.pending_lean_certification.len()),
    );
    root.put("pruned_redundant", json::of(&admission.pruned_redundant.len()));
    root.put("rejected_unsound", json::of(&admission.rejected_unsound.len()));
    root.put("unproven_candidates", json::of(&admission.unproven_candidates.len()));
    root.put("structural_pass_proposals", admit::proposals_to_json(&proposals));
    let json_report = json::to_string_pretty(&Value::Map(root));

    Ok(ClosedLoopOutput {
        harvested_unique_slices: harvest.slices.len(),
        synthesized_count,
        admission,
        proposals,
        blzrules_text,
        markdown_report,
        json_report,
    })
}

fn load_existing_rules(path: &Path) -> Result<Vec<ir::RuleEntry>, String> {
    let src = std::fs::read_to_string(path)
        .map_err(|e| format!("read rules {}: {e}", path.display()))?;
    ir::parse_blzrules(&src).map_err(|e| format!("parse rules {}: {e}", path.display()))
}

fn cmd_verify_table(args: &Args) -> Result<(), String> {
    let rules = load_existing_rules(&args.rules_path)?;
    if rules.is_empty() {
        return Err(format!("no rules found in {}", args.rules_path.display()));
    }
    let budget = verify::VerifyBudget {
        sat_conflict_limit: args.sat_conflicts,
        sat_propagation_fuel: args.sat_props,
        smt_rlimit: args.smt_rlimit,
        lean_max_heartbeats: args.max_heartbeats,
        seed: args.seed,
    };
    let work_dir = std::env::current_dir().map_err(|e| format!("resolve verification directory: {e}"))?;
    let mut verified_count = 0usize;
    for rule in &rules {
        if !rule.proof.is_zero_tcb_certified() {
            return Err(format!(
                "rule `{}` lacks zero-TCB Lean 4 / ExhaustiveWidth(<=8) certification: `{}`",
                rule.name,
                rule.proof.format()
            ));
        }
        match verify::verify_rule(rule, budget, args.smt_cmd.as_deref(), Some(work_dir.as_path())) {
            verify::VerifyOutcome::Verified { proof, .. } => {
                // A search-time SAT result cannot certify a declared exhaustive proof.
                if matches!(&rule.proof, ir::ProofTag::ExhaustiveWidth(_)) && proof != rule.proof {
                    return Err(format!(
                        "rule `{}` claims `{}`, but verification produced `{}`",
                        rule.name, rule.proof.format(), proof.format()
                    ));
                }
                verified_count += 1;
            }
            verify::VerifyOutcome::Rejected { stage, reason, .. } => {
                return Err(format!("rule `{}` REJECTED at {stage}: {reason}", rule.name));
            }
            verify::VerifyOutcome::UnprovenCandidate { reason, .. } => {
                return Err(format!("rule `{}` UNPROVEN: {reason}", rule.name));
            }
        }
    }

    let lean_checked = if rules.iter().any(|rule| matches!(&rule.proof, ir::ProofTag::LeanVerified { .. })) {
        let lean_src = std::fs::read_to_string(&args.lean_path)
            .map_err(|e| format!("read lean file {}: {e}", args.lean_path.display()))?;
        admit::verify_lean_theorems_present(&rules, &lean_src)
            .map_err(|errs| errs.join("\n"))?
    } else {
        0
    };

    let mut obj = json::map();
    obj.put("status", json::text("ok"));
    obj.put("rules_verified", json::of(&verified_count));
    obj.put("lean_theorems_checked", json::of(&lean_checked));
    obj.put("rules_path", json::text(&args.rules_path.to_string_lossy()));
    println!("{}", json::to_string_pretty(&Value::Map(obj)));
    Ok(())
}

fn cmd_train_cost(args: &Args) -> Result<(), String> {
    let harvest = extract::harvest_corpus(
        args.corpus.as_deref(),
        &BTreeMap::new(),
        args.seed_bank || args.corpus.is_none(),
        args.max_files,
    )?;
    let hook = cost::SimulatedBenchHook::default();
    let mut samples = Vec::new();
    for slice in &harvest.slices {
        if let Some(cyc) = cost::HardwareBenchHook::measure_slice_cycles(&hook, slice, args.target) {
            samples.push(cost::CycleCalibrationSample {
                slice: slice.clone(),
                isa: args.target,
                measured_milli_cycles: cyc,
            });
        }
    }
    let mut nnue = cost::TinyNnueCost::new_deterministic(args.seed);
    let report = cost::train_nnue_deterministic(&mut nnue, &samples, args.epochs, args.seed);
    if let Some(out_path) = &args.out {
        atomic::write(out_path, &nnue.to_bytes())
            .map_err(|e| format!("write NNUE weights {}: {e}", out_path.display()))?;
    }
    let mut obj = json::map();
    obj.put("status", json::text("ok"));
    obj.put("target", json::text(args.target.as_str()));
    obj.put("samples_used", json::of(&report.samples_used));
    obj.put("epochs", json::of(&report.epochs));
    obj.put("initial_mae_milli", json::of(&report.initial_mae_milli));
    obj.put("final_mae_milli", json::of(&report.final_mae_milli));
    obj.put("weight_blake3", json::text(&report.weight_hash_hex));
    println!("{}", json::to_string_pretty(&Value::Map(obj)));
    Ok(())
}

fn cmd_run_or_report(args: &Args) -> Result<(), String> {
    let existing = load_existing_rules(&args.rules_path)?;
    let out = if args.use_nnue {
        let nnue = if let Some(wp) = &args.nnue_weights {
            let bytes = std::fs::read(wp)
                .map_err(|e| format!("read NNUE weights {}: {e}", wp.display()))?;
            cost::TinyNnueCost::from_bytes(&bytes)?
        } else {
            cost::TinyNnueCost::new_deterministic(args.seed)
        };
        run_closed_loop(args, &existing, &nnue)?
    } else {
        run_closed_loop(args, &existing, &cost::StaticSiliconCost)?
    };

    if args.write_rules && args.command == Command::Run {
        atomic::write(&args.rules_path, out.blzrules_text.as_bytes())
            .map_err(|e| format!("write rules {}: {e}", args.rules_path.display()))?;
    }
    if let Some(lean_out) = &args.lean_out {
        atomic::write(lean_out, out.admission.generated_lean_module.as_bytes())
            .map_err(|e| format!("write lean obligations {}: {e}", lean_out.display()))?;
    }
    if let Some(md_out) = &args.report_out {
        atomic::write(md_out, out.markdown_report.as_bytes())
            .map_err(|e| format!("write markdown report {}: {e}", md_out.display()))?;
    }
    if let Some(js_out) = &args.json_out {
        atomic::write(js_out, out.json_report.as_bytes())
            .map_err(|e| format!("write json report {}: {e}", js_out.display()))?;
    }

    if args.command == Command::Report {
        println!("{}", out.markdown_report);
    } else {
        println!("{}", out.json_report);
    }
    Ok(())
}

fn run_selftest() -> Result<(), String> {
    let budget = verify::VerifyBudget::default();

    // 1. Discover, verify, and generalize classic superopt identities!
    let cases: &[(&str, &str)] = &[
        ("(x & y) + (x ^ y)", "(or ?0 ?1)"),
        ("(x - y) + y", "?0"),
        ("(x + 5) + 7", "(add ?0 (@add #0 #1))"),
        ("(x | y) ^ (x & y)", "(xor ?0 ?1)"),
    ];
    for &(expr, expected_rhs) in cases {
        let slice = extract::parse_straight_line_expr(expr, 64, "selftest")
            .ok_or_else(|| format!("parse slice `{expr}` failed"))?;
        let sbudget = synth::SynthBudget::from_total_fuel(2_000, 42);
        let cand = synth::synthesize_for_slice(&slice, ir::TargetIsa::Aarch64, &cost::StaticSiliconCost, sbudget)
            .ok_or_else(|| format!("synthesizer did not optimize `{expr}`"))?;
        let got_rhs = cand.rhs_pat.format_sexpr();
        if got_rhs != expected_rhs {
            return Err(format!("expected `{expr}` => `{expected_rhs}`, got `{got_rhs}`"));
        }
        let rule = ir::RuleEntry {
            name: cand.name.clone(),
            lhs: cand.lhs_pat.clone(),
            rhs: cand.rhs_pat.clone(),
            conds: cand.conds.clone(),
            cost_delta_milli: cand.cost_delta_milli,
            corpus_hits: 10,
            proof: ir::ProofTag::DifferentialFuzz { cases: 64 },
        };
        match verify::verify_rule(&rule, budget, None, None) {
            verify::VerifyOutcome::Verified { lean_obligation, .. } => {
                if !lean_obligation.contains("set_option maxHeartbeats")
                    || !lean_obligation.contains("bv_decide")
                    || !lean_obligation.contains("BlazeLir.Refines")
                {
                    return Err(format!("Lean 4 obligation malformed for `{expr}`"));
                }
            }
            other @ (verify::VerifyOutcome::Rejected { .. } | verify::VerifyOutcome::UnprovenCandidate { .. }) => {
                return Err(format!("valid identity `{expr}` failed verification: {other:?}"));
            }
        }
    }

    // 2. Planted unsound rule test: `sdiv(x, 2) => ashr(x, 1)` MUST be rejected on signed negatives!
    let unsound = ir::RuleEntry {
        name: "planted_unsound_sdiv2_ashr1".to_owned(),
        lhs: ir::parse_pat_expr("(sdiv ?0 2)")?,
        rhs: ir::parse_pat_expr("(ashr ?0 1)")?,
        conds: Vec::new(),
        cost_delta_milli: 9000,
        corpus_hits: 999,
        proof: ir::ProofTag::DifferentialFuzz { cases: 0 },
    };
    match verify::verify_rule(&unsound, budget, None, None) {
        verify::VerifyOutcome::Rejected { counterexample: Some(_), .. } => {}
        other @ (verify::VerifyOutcome::Verified { .. }
            | verify::VerifyOutcome::UnprovenCandidate { .. }
            | verify::VerifyOutcome::Rejected { counterexample: None, .. }) => {
            return Err(format!(
                "soundness gate MUST reject planted unsound `sdiv(x, 2) => ashr(x, 1)`, got {other:?}"
            ));
        }
    }

    // 3. E-Graph redundancy pruner test: `((x + #0) + #1) => (x + (@add #0 #1))` is ALREADY in
    //    Blaze's built-in LIR rules, whereas `(x | y) ^ (x & y) => x ^ y` is novel!
    let built_in_dup_lhs = ir::parse_pat_expr("(add (add ?0 #0) #1)")?;
    let built_in_dup_rhs = ir::parse_pat_expr("(add ?0 (@add #0 #1))")?;
    if !admit::is_redundant_under_egraph(&built_in_dup_lhs, &built_in_dup_rhs, &[]) {
        return Err("expected built-in constant reassociation to be pruned as redundant".to_owned());
    }
    let novel_lhs = ir::parse_pat_expr("(xor (or ?0 ?1) (and ?0 ?1))")?;
    let novel_rhs = ir::parse_pat_expr("(xor ?0 ?1)")?;
    if admit::is_redundant_under_egraph(&novel_lhs, &novel_rhs, &[]) {
        return Err("novel identity `(x | y) ^ (x & y) => x ^ y` should not be pruned against empty table".to_owned());
    }

    // 4. Determinism assertion: two full closed-loop runs with identical (seed, fuel) produce
    //    BYTE-IDENTICAL rules, Lean 4 obligations, JSON report, and Markdown report!
    let mut det_args = Args::default();
    det_args.seed_bank = true;
    det_args.fuel = 1_500;
    det_args.seed = 0xDEAD_BEEF;
    let run_a = run_closed_loop(&det_args, &[], &cost::StaticSiliconCost)?;
    let run_b = run_closed_loop(&det_args, &[], &cost::StaticSiliconCost)?;
    if run_a.blzrules_text != run_b.blzrules_text
        || run_a.admission.generated_lean_module != run_b.admission.generated_lean_module
        || run_a.json_report != run_b.json_report
        || run_a.markdown_report != run_b.markdown_report
    {
        return Err("determinism violation: identical (seed, fuel) produced differing outputs".to_owned());
    }

    // 5. NNUE deterministic training + BLAKE3 serialization round-trip test.
    let hook = cost::SimulatedBenchHook::default();
    let samples: Vec<cost::CycleCalibrationSample> = extract::builtin_seed_bank()
        .into_iter()
        .map(|s| {
            let cyc = cost::HardwareBenchHook::measure_slice_cycles(&hook, &s, ir::TargetIsa::Aarch64)
                .unwrap_or(1000);
            cost::CycleCalibrationSample {
                slice: s,
                isa: ir::TargetIsa::Aarch64,
                measured_milli_cycles: cyc,
            }
        })
        .collect();
    let mut nnue = cost::TinyNnueCost::new_deterministic(42);
    let rep = cost::train_nnue_deterministic(&mut nnue, &samples, 15, 42);
    if rep.final_mae_milli > rep.initial_mae_milli {
        return Err(format!(
            "NNUE MAE worsened: {} -> {}",
            rep.initial_mae_milli, rep.final_mae_milli
        ));
    }
    let bytes = nnue.to_bytes();
    let decoded = cost::TinyNnueCost::from_bytes(&bytes)?;
    if decoded != nnue {
        return Err("NNUE round-trip serialization mismatch".to_owned());
    }
    let mut corrupted = bytes;
    *corrupted.get_mut(10).ok_or("NNUE encoding too short to corrupt")? ^= 0xFF;
    if cost::TinyNnueCost::from_bytes(&corrupted).is_ok() {
        return Err("corrupted NNUE checksum was not rejected".to_owned());
    }

    println!("superopt: selftest ok (discovery, anti-unification, soundness-gate, pruning, determinism, nnue)");
    Ok(())
}

fn main() {
    let mut raw = Vec::new();
    for arg in std::env::args_os().skip(1) {
        let Ok(value) = arg.into_string() else {
            fail(SCRIPT, "argument is not valid UTF-8");
        };
        raw.push(value);
    }
    if matches!(raw.as_slice(), [arg] if matches!(arg.as_str(), "--help" | "-h")) {
        print!("{DOC}");
        exit(0);
    }
    if matches!(raw.as_slice(), [arg] if arg == "selftest") {
        if let Err(e) = run_selftest() {
            fail(SCRIPT, &e);
        }
        exit(0);
    }
    let args = match parse_cli_args(&raw) {
        Ok(a) => a,
        Err(msg) => {
            eprintln!("{msg}");
            exit(1);
        }
    };
    let res = match args.command {
        Command::VerifyTable => cmd_verify_table(&args),
        Command::TrainCost => cmd_train_cost(&args),
        Command::Run | Command::Report => cmd_run_or_report(&args),
    };
    if let Err(e) = res {
        fail(SCRIPT, &e);
    }
    exit(0);
}

#[cfg(test)]
mod tests {
    use super::{
        Args, DEFAULT_LEAN_PATH, DEFAULT_RULES_PATH, admit, cost, ir, load_existing_rules,
        parse_cli_args, run_closed_loop, run_selftest, synth, verify,
    };

    #[track_caller]
    fn must_ok<T, E: std::fmt::Debug>(result: Result<T, E>, context: &str) -> T {
        match result {
            Ok(value) => value,
            Err(error) => panic!("{context}: {error:?}"),
        }
    }

    #[test]
    fn synthesis_never_rounds_up_the_requested_budget() {
        for fuel in [0, 1, 63, 64, u64::MAX] {
            let b = synth::SynthBudget::from_total_fuel(fuel, 42);
            assert_eq!(b.enum_fuel + b.stoke_fuel + b.mcts_fuel, fuel);
        }
    }

    #[test]
    fn json_and_cli_use_the_same_unsigned_seed() {
        let args = must_ok(parse_cli_args(&["{}".to_owned()]), "defaults");
        assert_eq!(args.seed, Args::default().seed);
        let explicit = must_ok(parse_cli_args(&[format!("{{\"seed\":{}}}", u64::MAX)]), "full seed");
        assert_eq!(explicit.seed, u64::MAX);
    }

    #[test]
    fn selftest_end_to_end() {
        must_ok(run_selftest(), "superopt selftest");
    }

    #[test]
    fn planted_unsound_sdiv2_ashr1_rejected_on_negative_inputs() {
        let rule = ir::RuleEntry {
            name: "bad_sdiv2".to_owned(),
            lhs: must_ok(ir::parse_pat_expr("(sdiv ?0 2)"), "parse sdiv"),
            rhs: must_ok(ir::parse_pat_expr("(ashr ?0 1)"), "parse ashr"),
            conds: Vec::new(),
            cost_delta_milli: 9000,
            corpus_hits: 500,
            proof: ir::ProofTag::DifferentialFuzz { cases: 0 },
        };
        match verify::verify_rule(&rule, verify::VerifyBudget::default(), None, None) {
            verify::VerifyOutcome::Rejected { counterexample: Some(ce), .. } => {
                // On -1: sdiv(-1, 2) = 0, ashr(-1, 1) = -1.
                assert_ne!(ce.lhs, ce.rhs);
            }
            other @ (verify::VerifyOutcome::Rejected { counterexample: None, .. }
            | verify::VerifyOutcome::UnprovenCandidate { .. }
            | verify::VerifyOutcome::Verified { .. }) => {
                panic!("expected Rejected with counterexample, got {other:?}")
            }
        }
    }

    #[test]
    fn branchless_select_and_umin_absorb_discovered_and_verified() {
        let sel = ir::AirSlice::from_nodes(
            vec![
                ir::SliceNode::Var(0),
                ir::SliceNode::Var(1),
                ir::SliceNode::Op { op: ir::SliceOp::Select, args: vec![0, 1, 1], flags: 0 },
            ],
            2,
            64,
            "test::select_same",
        );
        let Some(cand) = synth::synthesize_for_slice(
            &sel,
            ir::TargetIsa::Aarch64,
            &cost::StaticSiliconCost,
            synth::SynthBudget::from_total_fuel(1_000, 7),
        ) else {
            panic!("discover select(c, x, x) => x");
        };
        assert_eq!(cand.rhs_pat.format_sexpr(), "?1");

        let umin_abs = ir::AirSlice::from_nodes(
            vec![
                ir::SliceNode::Var(0),
                ir::SliceNode::Var(1),
                ir::SliceNode::Op { op: ir::SliceOp::Umin, args: vec![0, 1], flags: 0 },
                ir::SliceNode::Op { op: ir::SliceOp::Umin, args: vec![0, 2], flags: 0 },
            ],
            3,
            64,
            "test::umin_absorb",
        );
        let Some(cand2) = synth::synthesize_for_slice(
            &umin_abs,
            ir::TargetIsa::Aarch64,
            &cost::StaticSiliconCost,
            synth::SynthBudget::from_total_fuel(1_500, 7),
        ) else {
            panic!("discover umin(x, umin(x, y)) => umin(x, y)");
        };
        assert_eq!(cand2.rhs_pat.format_sexpr(), "(umin ?0 ?1)");
    }

    #[test]
    fn identical_seed_and_fuel_produce_byte_identical_outputs() {
        let mut args = Args::default();
        args.seed_bank = true;
        args.fuel = 1_500;
        args.seed = 1337;
        let a = must_ok(run_closed_loop(&args, &[], &cost::StaticSiliconCost), "run A");
        let b = must_ok(run_closed_loop(&args, &[], &cost::StaticSiliconCost), "run B");
        assert!(a.harvested_unique_slices >= 15);
        assert!(a.synthesized_count >= 10);
        assert_eq!(a.blzrules_text, b.blzrules_text);
        assert_eq!(a.admission.generated_lean_module, b.admission.generated_lean_module);
        assert_eq!(a.json_report, b.json_report);
        assert_eq!(a.markdown_report, b.markdown_report);
        assert!(!a.proposals.is_empty());
    }

    #[test]
    fn rule_table_rejects_non_operation_roots() {
        for lhs in ["?0", "#0", "0", "-1", "(@ctz #0)"] {
            let src = format!("version 1\nrule bad | {lhs} => 0 | cond=none | delta=1 | hits=1 | proof=exhaustive:8\n");
            let Err(err) = ir::parse_blzrules(&src) else {
                panic!("accepted non-operation root `{lhs}`");
            };
            assert_eq!(err, "line 2: LHS must be rooted at an operation");
        }
    }

    #[test]
    fn folded_ctz_counts_only_the_operand_width() {
        for width in [8, 16, 32, 64, 128] {
            assert_eq!(ir::ConstFoldOp::Ctz.eval(0, 0, width), u128::from(width));
        }
        assert_eq!(ir::ConstFoldOp::Ctz.eval(1 << 12, 0, 8), 8);
    }

    #[test]
    fn shipped_rules_blzrules_all_verify_and_match_lean_leaf() {
        let root = blaze_script::repo_root();
        let rules_path = root.join(DEFAULT_RULES_PATH);
        let lean_path = root.join(DEFAULT_LEAN_PATH);
        let rules = must_ok(load_existing_rules(&rules_path), "load shipped rules.blzrules");
        assert_eq!(rules.len(), 24);
        let shipped = must_ok(std::fs::read_to_string(&rules_path), "read shipped rules.blzrules");
        assert_eq!(ir::format_blzrules(&rules), shipped.replace("\r\n", "\n"));
        let lean_src = must_ok(std::fs::read_to_string(&lean_path), "read BlazeAirRules.lean");
        let checked = must_ok(
            admit::verify_lean_theorems_present(&rules, &lean_src),
            "all shipped rules must have matching Lean theorems",
        );
        assert_eq!(checked, 24);

        let budget = verify::VerifyBudget::default();
        for rule in &rules {
            assert!(rule.proof.is_zero_tcb_certified());
            match verify::verify_rule(rule, budget, None, None) {
                verify::VerifyOutcome::Verified { .. } => {}
                other @ (verify::VerifyOutcome::Rejected { .. }
                | verify::VerifyOutcome::UnprovenCandidate { .. }) => {
                    panic!("shipped rule `{}` failed verify_rule: {other:?}", rule.name)
                }
            }
        }
    }
}
