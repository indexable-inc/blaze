//! Deterministic ladder fixtures. Each function edit changes one statement in place.
//! The Blaze edition supplies bstd as `std`, including `bstd::memo`.

#![forbid(unsafe_code)]

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    fs,
    path::Path,
};

use blaze_script::toml;

use super::{
    check_format,
    stats::SelftestCase,
    stressors::{EditSpec, GeneratedWorkspace},
};

const MAIN: &str = "src/main.rs";
const EDIT: &str = "    let generation: u32 = ";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum FnRung {
    F0,
    F1,
    F2,
    F3,
    F4,
    F5,
    F6,
}

impl FnRung {
    pub(super) const ALL: [Self; 7] =
        [Self::F0, Self::F1, Self::F2, Self::F3, Self::F4, Self::F5, Self::F6];

    pub(super) fn id(self) -> &'static str {
        match self {
            Self::F0 => "F0",
            Self::F1 => "F1",
            Self::F2 => "F2",
            Self::F3 => "F3",
            Self::F4 => "F4",
            Self::F5 => "F5",
            Self::F6 => "F6",
        }
    }

    pub(super) fn description(self) -> &'static str {
        match self {
            Self::F0 => "Empty pure call",
            Self::F1 => "Unrolled bounded integer sum",
            Self::F2 => "Allocator capability, SoA and const validation",
            Self::F3 => "Generic and dynamic dispatch with monoid proofs",
            Self::F4 => "Suspending request, machine and error union",
            Self::F5 => "Signed and unsigned SIMD conversions",
            Self::F6 => "Computed type and incremental memo graph",
        }
    }

    pub(super) fn generate(self) -> GeneratedWorkspace {
        let (name, source) = match self {
            Self::F0 => ("fn_f0_empty_pure", EMPTY),
            Self::F1 => ("fn_f1_int_pat_bounded", BOUNDED),
            Self::F2 => ("fn_f2_using_alloc_soa_const_try", COLUMNS),
            Self::F3 => ("fn_f3_generics_traits_proof", MONOID),
            Self::F4 => ("fn_f4_suspend_do_machine_union", SUSPEND),
            Self::F5 => ("fn_f5_simd_int_to_fp", LANES),
            Self::F6 => ("fn_f6_comptime_type_memo_dag", MEMO),
        };
        function_workspace(name, source)
    }
}

fn function_workspace(name: &str, source: &str) -> GeneratedWorkspace {
    let manifest = format!(
        "[workspace]\n[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"blaze-2026.11\"\n"
    );
    GeneratedWorkspace {
        name: name.to_owned(),
        files: vec![
            ("Cargo.toml".to_owned(), manifest),
            (MAIN.to_owned(), format!("#![forbid(unsafe_code)]\n{source}")),
        ],
        scoped_package: None,
        requires_seed_warmup: false,
        edit_spec: EditSpec { rel_path: MAIN.to_owned(), needle_prefix: EDIT.to_owned() },
    }
}

pub(super) const SCALING_SIZES: [usize; 4] = [16, 32, 64, 128];

/// Hold the workload fixed and vary only the number of independent, reachable pure functions.
pub(super) fn scaling_workspace(n: usize) -> GeneratedWorkspace {
    let mut source = String::new();
    for i in 0..n {
        check_format(writeln!(
            source,
            "#[inline(never)] fn mix_{i}(x: u32) -> u32 / {{}} {{ x.rotate_left(7) ^ {} }}",
            i + 1
        ));
    }
    source.push_str("fn main() {\n    let generation: u32 = 1;\n    let seed = core::hint::black_box(generation);\n");
    for i in 0..n {
        check_format(writeln!(source, "    core::hint::black_box(mix_{i}(seed));"));
    }
    source.push_str("}\n");
    function_workspace("fn_scaling", &source)
}

// Keep the floor call empty even when its pure caller is edited.
const EMPTY: &str = r"fn target() / {} {}

fn caller() -> u32 / {} {
    let generation: u32 = 1;
    target();
    generation
}

fn main() {
    let edit_tag = caller();
    core::hint::black_box(edit_tag);
}
";

// Inline iteration expands tuple fields at compile time. A runtime range adds diverge.
const BOUNDED: &str = r"fn bounded_sum(limit: u32 is 0..=100) -> u32 / {} {
    let generation: u32 = 1;
    let mut total = generation;
    let mid: u32 is 0..=100 = 50;
    let low: u32 is 0..=100 = 1;
    inline for i in (low, mid, limit) {
        total = total.wrapping_add(i.wrapping_mul(i));
    }
    total
}

fn main() {
    core::hint::black_box(bounded_sum(100));
}
";

// cap::Soa takes a tuple of columns. Each Row occupies two u64 lanes.
// Both containers leave scope with the same allocator available for DropWith.
const COLUMNS: &str = r"use std::cap::{Alloc, AllocFailure, Soa, Vec};

#[repr(soa)]
struct Row { key: u64, value: u64 }

fn checked_width(x: u64) -> Result<u64, ()> {
    x.checked_mul(2).ok_or(())
}

const WIDTH: u64 = checked_width(8)?;

fn target() -> Result<u64, AllocFailure> using alloc: Alloc<'_> {
    let generation: u32 = 1;
    let mut keys = Vec::<u64>::new();
    let mut columns = Soa::<(u64, u64)>::new();
    let row = Row { key: u64::from(generation), value: WIDTH };
    keys.try_push(row.key).map_err(|r| r.why)?;
    columns.try_push((row.key, row.value)).map_err(|r| r.why)?;
    core::hint::black_box((&keys, &columns));
    Ok(row.key.wrapping_add(row.value))
}

fn main() using (alloc) {
    match target() {
        Ok(value) => { core::hint::black_box(value); }
        Err(error) => { core::hint::black_box(error); }
    }
}
";

const MONOID: &str = r"trait Monoid: Copy + PartialEq {
    fn combine(self, rhs: Self) -> Self;
    fn identity() -> Self;
    proof fn assoc(a: Self, b: Self, c: Self)
        ensures(a.combine(b).combine(c) == a.combine(b.combine(c)));
    proof fn unit(a: Self)
        ensures(a.combine(Self::identity()) == a && Self::identity().combine(a) == a);
}

impl Monoid for u32 {
    fn combine(self, rhs: Self) -> Self { self ^ rhs }
    fn identity() -> Self { 0 }
    proof fn assoc(a: Self, b: Self, c: Self) {}
    proof fn unit(a: Self) {}
}

trait Mix { fn mix(&self, value: u32) -> u32; }
impl Mix for u32 {
    fn mix(&self, value: u32) -> u32 { self.combine(value) }
}

fn combine<T: Monoid>(pair: (T, T)) -> T { pair.0.combine(pair.1) }

fn target(op: &dyn Mix) -> (u32, u32) {
    let generation: u32 = 1;
    (op.mix(generation), combine((generation, 3_u32)))
}

fn main() {
    core::hint::black_box(target(&7_u32));
}
";

const SUSPEND: &str = r"machine Transfer {
    #[entry]
    state Idle {
        #[open(0)] on Open => Active,
        on Abort => CancelledState,
    }
    state Active {
        #[close(0)] on Finish => Completed,
        #[close(0)] #[cancel] on Cancel => CancelledState,
    }
    state Completed;
    state CancelledState;
}

pub struct Closed;
pub struct Cancelled;
enum Start { Open, Abort }
enum Outcome { Finish(u32), Cancel(Closed | Cancelled) }

use std::machine::Request;
#[blaze::linear]
struct Read(u32);
impl Request for Read { type Answer<'s> = Result<u32, Closed | Cancelled>; }

fn step_transfer(start: Start, answer: Result<u32, Closed | Cancelled>) -> Result<u32, Closed | Cancelled> {
    let outcome = match start {
        Start::Open => match answer {
            Ok(value) => Outcome::Finish(value),
            Err(error) => Outcome::Cancel(error),
        },
        Start::Abort => return Err(Closed),
    };
    match outcome {
        Outcome::Finish(answer) => Ok(answer),
        Outcome::Cancel(error) => Err(error),
    }
}

#[inline(never)]
pub fn run_transfer(tag: u32) -> Result<u32, Closed | Cancelled> / {suspend} {
    let request = Read(tag);
    core::hint::black_box(request.0);
    match request.do {
        Ok(value) => step_transfer(Start::Open, Ok(value)),
        Err(error) => step_transfer(Start::Open, Err(error)),
    }
}

fn main() {
    let generation: u32 = 1;
    let workflow: fn(u32) -> Result<u32, Closed | Cancelled> / {suspend} = run_transfer;
    core::hint::black_box(workflow);
    match step_transfer(Start::Abort, Err(Closed)) {
        Ok(v) => { core::hint::black_box(v); }
        Err(e) => { core::hint::black_box(e); }
    }
    match step_transfer(Start::Open, Err(Cancelled)) {
        Ok(v) => { core::hint::black_box(v); }
        Err(e) => { core::hint::black_box(e); }
    }
    match step_transfer(Start::Open, Ok(generation)) {
        Ok(v) => { core::hint::black_box(v); }
        Err(e) => { core::hint::black_box(e); }
    }
}
";

const LANES: &str = r"#![feature(portable_simd)]
use core::simd::{Simd, num::{SimdInt, SimdUint}};

fn target(seed: u32) -> (Simd<f64, 4>, Simd<f32, 4>, Simd<f64, 4>) {
    let generation: u32 = 1;
    let unsigned: Simd<u32, 4> = Simd::from_array([seed, generation, seed ^ generation, 0x8000_0001]);
    let signed: Simd<i32, 4> = unsigned.cast();
    (signed.cast::<f64>(), unsigned.cast::<f32>(), unsigned.cast::<f64>())
}

fn main() {
    core::hint::black_box(target(core::hint::black_box(u32::MAX)));
}
";

const MEMO: &str = r"use std::cap::Alloc;
use std::memo::{Fingerprint, MemoError, MemoGraph, PureCompute, fingerprint};

comptime fn cell(t: type) -> type { t }
type Word = cell(u32);

fn mix(input: &Word) -> Word / {} { input.rotate_left(7) }
fn combine(inputs: &[&Word]) -> Word / {} {
    inputs.iter().fold(0_u32, |acc, n| acc.wrapping_add(**n))
}

fn target() -> Result<(Fingerprint, Fingerprint), MemoError> using alloc: Alloc<'_> {
    let generation: u32 = 1;
    let compute: PureCompute<Word, Word> = mix;
    let mut graph = MemoGraph::<u8, Word>::new();
    graph.set_input(0, compute(&generation))?;
    graph.define_derived(1, &[0], combine)?;
    graph.define_derived(2, &[0, 1], combine)?;
    let before = fingerprint(graph.eval(&2)?);
    graph.set_input(0, compute(&generation.wrapping_add(1)))?;
    let after = fingerprint(graph.eval(&2)?);
    Ok((before, after))
}

fn main() using (alloc) {
    match target() {
        Ok(fingerprints) => { core::hint::black_box(fingerprints); }
        Err(error) => { core::hint::black_box(error); }
    }
}
";

/// Append module declarations so existing item offsets and inner attributes stay intact.
pub(super) fn with_unrelated_padding(
    mut ws: GeneratedWorkspace,
    count: usize,
) -> GeneratedWorkspace {
    let mut declarations = String::new();
    for (module, start) in (0..count).step_by(10).enumerate() {
        check_format(writeln!(declarations, "pub mod unrelated_{module};"));
        let mut body = String::new();
        for k in start..count.min(start.saturating_add(10)) {
            check_format(writeln!(
                body,
                "pub fn unrelated_{k}(x: u64) -> u64 {{ x.wrapping_add({k}) }}"
            ));
        }
        ws.files.push((format!("src/unrelated_{module}.rs"), body));
    }
    if let Some((_, main)) = ws.files.iter_mut().find(|(path, _)| path == MAIN) {
        main.push_str(&declarations);
    }
    ws
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CrateRung {
    C0,
    C1,
    C2,
    C3,
    C4,
    C5,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct WorkspaceTarget {
    pub(super) workspace_rel: &'static str,
    pub(super) packages: &'static [&'static str],
}

#[derive(Clone, Copy, Debug)]
pub(super) struct CrateSpec {
    pub(super) id: &'static str,
    pub(super) description: &'static str,
    pub(super) targets: &'static [WorkspaceTarget],
    pub(super) primary: &'static str,
    pub(super) primary_workspace_rel: &'static str,
    pub(super) cold_goal_ms: Option<(u32, u32)>,
    pub(super) edit_goal_max_ms: Option<u32>,
}

impl CrateRung {
    pub(super) const ALL: [Self; 6] = [Self::C0, Self::C1, Self::C2, Self::C3, Self::C4, Self::C5];

    pub(super) fn library_only(self) -> bool {
        match self {
            Self::C0 | Self::C1 | Self::C2 | Self::C3 => true,
            Self::C4 | Self::C5 => false,
        }
    }

    pub(super) fn spec(self) -> CrateSpec {
        let (id, description, targets, primary): (_, _, &'static [WorkspaceTarget], _) = match self
        {
            Self::C0 => (
                "C0",
                "Tiny no_std leaves",
                &[WorkspaceTarget { workspace_rel: "", packages: &["edition", "blaze-int"] }],
                "edition",
            ),
            Self::C1 => (
                "C1",
                "Sans-IO compiler crates",
                &[
                    WorkspaceTarget { workspace_rel: "", packages: &["blaze-ty", "blaze-effects"] },
                    WorkspaceTarget { workspace_rel: "apps", packages: &["blaze-fmt"] },
                ],
                "blaze-ty",
            ),
            Self::C2 => (
                "C2",
                "Standard library",
                &[WorkspaceTarget { workspace_rel: "", packages: &["blaze-std", "blaze-own"] }],
                "blaze-own",
            ),
            Self::C3 => (
                "C3",
                "Code generation",
                &[WorkspaceTarget { workspace_rel: "", packages: &["blaze-lir", "blaze-emit"] }],
                "blaze-lir",
            ),
            Self::C4 => (
                "C4",
                "Stage-1 closure",
                &[WorkspaceTarget { workspace_rel: "", packages: &["blaze-bootstrap"] }],
                "blaze-bootstrap",
            ),
            Self::C5 => (
                "C5",
                "Full self-host",
                &[WorkspaceTarget { workspace_rel: "", packages: &["blaze-cli"] }],
                "blaze-cli",
            ),
        };
        CrateSpec {
            id,
            description,
            targets,
            primary,
            primary_workspace_rel: "",
            cold_goal_ms: (self == Self::C5).then_some((10_000, 60_000)),
            edit_goal_max_ms: (self == Self::C5).then_some(100),
        }
    }
}

impl CrateSpec {
    fn cold_goal_double_ns(self) -> Option<(u128, u128)> {
        self.cold_goal_ms.map(|(lo, hi)| (u128::from(lo) * 2_000_000, u128::from(hi) * 2_000_000))
    }

    fn edit_goal_max_double_ns(self) -> Option<u128> {
        self.edit_goal_max_ms.map(|max| u128::from(max) * 2_000_000)
    }

    pub(super) fn cold_goal_ok(self, ms: f64, double_ns: Option<u128>) -> Option<bool> {
        if let Some(ns) = double_ns {
            let (lo, hi) = self.cold_goal_double_ns()?;
            return Some((lo..=hi).contains(&ns));
        }
        self.cold_goal_ms.map(|(lo, hi)| (f64::from(lo)..=f64::from(hi)).contains(&ms))
    }

    pub(super) fn edit_goal_ok(self, ms: f64, double_ns: Option<u128>) -> Option<bool> {
        if let Some(ns) = double_ns {
            return Some(ns < self.edit_goal_max_double_ns()?);
        }
        self.edit_goal_max_ms.map(|max| ms < f64::from(max))
    }
}

/// Declared normal and build edges across both workspaces' crates. Count local packages
/// once, including optional and target-specific declarations, excluding dev-only edges.
pub(super) struct DependencyGraph(BTreeMap<String, Vec<String>>);

impl DependencyGraph {
    pub(super) fn load(root: &Path) -> Result<Self, String> {
        let crates = root.join("crates");
        if !fs::symlink_metadata(&crates)
            .map_err(|e| format!("inspect {}: {e}", crates.display()))?
            .is_dir()
        {
            return Err(format!("expected a real crates directory: {}", crates.display()));
        }
        let mut graph = BTreeMap::new();
        for entry in fs::read_dir(&crates).map_err(|e| format!("read {}: {e}", crates.display()))? {
            let entry = entry.map_err(|e| format!("read entry in {}: {e}", crates.display()))?;
            let dir = entry.path();
            if !entry.file_type().map_err(|e| format!("inspect {}: {e}", dir.display()))?.is_dir() {
                continue;
            }
            let path = dir.join("Cargo.toml");
            let shown = path.display();
            match fs::symlink_metadata(&path) {
                Ok(meta) if meta.is_file() => {}
                Ok(_) => return Err(format!("expected a regular manifest: {shown}")),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                Err(e) => return Err(format!("inspect {shown}: {e}")),
            }
            let text = fs::read_to_string(&path).map_err(|e| format!("read {shown}: {e}"))?;
            let doc = toml::parse(&text).map_err(|e| format!("{shown}: {}", e.display(&text)))?;
            let name = doc
                .get("package")
                .and_then(|p| p.get("name"))
                .and_then(toml::Value::as_str)
                .ok_or_else(|| format!("{shown}: missing package.name"))?;
            let mut holders = vec![&doc];
            if let Some(targets) = doc.get("target") {
                let targets =
                    targets.as_map().ok_or_else(|| format!("{shown}: expected target table"))?;
                for (key, target) in targets.iter() {
                    holders.push(
                        target
                            .as_map()
                            .ok_or_else(|| format!("{shown}: expected target.{key} table"))?,
                    );
                }
            }
            let mut edges = Vec::new();
            for holder in holders {
                for kind in ["dependencies", "build-dependencies"] {
                    let Some(deps) = holder.get(kind) else { continue };
                    let deps =
                        deps.as_map().ok_or_else(|| format!("{shown}: expected {kind} table"))?;
                    for (key, dep) in deps.iter() {
                        let package =
                            dep.get("package").and_then(toml::Value::as_str).unwrap_or(key);
                        edges.push(package.to_owned());
                    }
                }
            }
            if graph.insert(name.to_owned(), edges).is_some() {
                return Err(format!("{shown}: duplicate local package {name}"));
            }
        }
        Ok(Self(graph))
    }

    pub(super) fn closure_crates(&self, spec: CrateSpec) -> Result<usize, String> {
        let mut pending: Vec<&str> =
            spec.targets.iter().flat_map(|t| t.packages.iter().copied()).collect();
        let mut seen = BTreeSet::new();
        while let Some(name) = pending.pop() {
            if seen.insert(name) {
                let edges = self
                    .0
                    .get(name)
                    .ok_or_else(|| format!("{}: missing workspace package {name}", spec.id))?;
                pending.extend(
                    edges.iter().map(String::as_str).filter(|dep| self.0.contains_key(*dep)),
                );
            }
        }
        Ok(seen.len())
    }
}

fn valid_transfer(source: &str) -> bool {
    let Some((declarations, rest)) = source.split_once("#[inline(never)]\npub fn run_transfer(")
    else {
        return false;
    };
    let Some((workflow, main)) = rest.split_once("fn main() {") else {
        return false;
    };
    [
        "machine Transfer {\n    #[entry]\n    state Idle {",
        "#[open(0)] on Open => Active,",
        "on Abort => CancelledState,",
        "state Active {",
        "#[close(0)] on Finish => Completed,",
        "#[close(0)] #[cancel] on Cancel => CancelledState,",
        "state Completed;",
        "state CancelledState;",
        "enum Start { Open, Abort }",
        "enum Outcome { Finish(u32), Cancel(Closed | Cancelled) }",
        "#[blaze::linear]\nstruct Read(u32);",
        "fn step_transfer(start: Start, answer: Result<u32, Closed | Cancelled>) -> Result<u32, Closed | Cancelled> {",
        "let outcome = match start {",
        "Start::Open => match answer {",
        "Start::Abort => return Err(Closed)",
        "Ok(value) => Outcome::Finish(value)",
        "Err(error) => Outcome::Cancel(error)",
        "match outcome {",
        "Outcome::Finish(answer) => Ok(answer)",
        "Outcome::Cancel(error) => Err(error)",
    ]
    .iter()
    .all(|s| declarations.contains(*s))
        && [
            "tag: u32) -> Result<u32, Closed | Cancelled> / {suspend} {",
            "let request = Read(tag);",
            "core::hint::black_box(request.0);\n    match request.do {",
            "Ok(value) => step_transfer(Start::Open, Ok(value))",
            "Err(error) => step_transfer(Start::Open, Err(error))",
        ]
        .iter()
        .all(|s| workflow.contains(*s))
        && main.matches("run_transfer").count() == 1
        && main.matches("workflow").count() == 2
        && !main.contains(".do")
        && [
            "let workflow: fn(u32) -> Result<u32, Closed | Cancelled> / {suspend} = run_transfer;",
            "core::hint::black_box(workflow);",
            "match step_transfer(Start::Abort, Err(Closed)) {",
            "match step_transfer(Start::Open, Err(Cancelled)) {",
            "match step_transfer(Start::Open, Ok(generation)) {",
        ]
        .iter()
        .all(|s| main.contains(*s))
        && main.matches("Ok(v) => { core::hint::black_box(v); }").count() == 3
        && main.matches("Err(e) => { core::hint::black_box(e); }").count() == 3
}

fn valid_fixture(rung: FnRung) -> bool {
    let ws = rung.generate();
    let required: &[&str] = match rung {
        FnRung::F0 => {
            &["fn target() / {} {}", "target();", "\n    core::hint::black_box(edit_tag);"]
        }
        FnRung::F1 => &[
            "fn bounded_sum(limit: u32 is 0..=100) -> u32 / {}",
            "inline for i in (low, mid, limit)",
            "total.wrapping_add(i.wrapping_mul(i))",
            "\n    core::hint::black_box(bounded_sum(100));",
        ],
        FnRung::F2 => &[
            "use std::cap::{Alloc, AllocFailure, Soa, Vec};",
            "fn target() -> Result<u64, AllocFailure> using alloc: Alloc<'_>",
            "Vec::<",
            "Soa::<",
            "#[repr(soa)]",
            "const WIDTH: u64 = checked_width(8)?;",
            "keys.try_push(row.key).map_err(|r| r.why)?;",
            "columns.try_push((row.key, row.value)).map_err(|r| r.why)?;",
            "core::hint::black_box((&keys, &columns));",
            "match target() {",
            "Ok(value) => { core::hint::black_box(value); }",
            "Err(error) => { core::hint::black_box(error); }",
        ],
        FnRung::F3 => &[
            "<T: Monoid>",
            "&dyn Mix",
            "proof fn assoc",
            "proof fn unit",
            "\n    core::hint::black_box(target(&7_u32));",
        ],
        FnRung::F4 => {
            &["use std::machine::Request;", "impl Request for Read", "Closed | Cancelled"]
        }
        FnRung::F5 => &[
            "let unsigned: Simd<u32, 4> = Simd::from_array(",
            "let signed: Simd<i32, 4> = unsigned.cast();",
            "(signed.cast::<f64>(), unsigned.cast::<f32>(), unsigned.cast::<f64>())",
            "\n    core::hint::black_box(target(core::hint::black_box(u32::MAX)));",
        ],
        FnRung::F6 => &[
            "comptime fn cell",
            "PureCompute",
            "define_derived",
            "fingerprint(graph.eval(&2)?)",
            "Ok((before, after))",
            "Ok(fingerprints) => { core::hint::black_box(fingerprints); }",
            "Err(error) => { core::hint::black_box(error); }",
        ],
    };
    let padded = with_unrelated_padding(ws.clone(), 50);
    let Some((_, source)) = ws.files.iter().find(|(p, _)| p == &ws.edit_spec.rel_path) else {
        return false;
    };
    let Some((_, main)) = padded.files.iter().find(|(p, _)| p == &padded.edit_spec.rel_path) else {
        return false;
    };
    let Some((before, after)) = source.split_once(&ws.edit_spec.needle_prefix) else {
        return false;
    };
    ws.files.iter().any(|(p, manifest)| {
        p == "Cargo.toml"
            && manifest.contains("edition = \"blaze-2026.11\"")
            && manifest.contains(&format!("name = \"{}\"", ws.name))
    }) && required.iter().all(|s| source.contains(*s))
        && (rung != FnRung::F4 || valid_transfer(source))
        && before.ends_with("{\n")
        && after.starts_with("1;\n")
        && source.matches(EDIT).count() == 1
        && main.starts_with(source)
        && main.matches(EDIT).count() == 1
        && padded.edit_spec.needle_prefix == ws.edit_spec.needle_prefix
        && padded.files.len() == ws.files.len() + 5
        && (0..5).all(|i| {
            main.contains(&format!("pub mod unrelated_{i};"))
                && padded.files.iter().any(|(path, body)| {
                    path == &format!("src/unrelated_{i}.rs")
                        && body.matches("pub fn unrelated_").count() == 10
                })
        })
}

pub(super) fn fixture_cases() -> Vec<SelftestCase> {
    let crates = CrateRung::ALL.map(CrateRung::spec);
    let full = CrateRung::C5.spec();
    vec![
        SelftestCase {
            name: "fn_curriculum_body_edit_and_padding",
            passed: SCALING_SIZES.into_iter().all(|n| {
                scaling_workspace(n).files.iter().any(|(path, source)| {
                    path == MAIN
                        && source.matches("fn mix_").count() == n
                        && source.matches("\n    core::hint::black_box(mix_").count() == n
                })
            }) && FnRung::ALL.into_iter().all(valid_fixture),
            detail: format!("scaling sizes={SCALING_SIZES:?}, 5 modules x 10 functions per rung"),
        },
        SelftestCase {
            name: "crate_curriculum_targets_and_goals",
            passed: crates.iter().all(|spec| {
                spec.targets.iter().any(|target| {
                    target.workspace_rel == spec.primary_workspace_rel
                        && target.packages.contains(&spec.primary)
                })
            }) && full.cold_goal_ok(9_999.0, None) == Some(false)
                && full.cold_goal_ok(10_000.0, None) == Some(true)
                && full.cold_goal_ok(60_000.0, None) == Some(true)
                && full.cold_goal_ok(60_001.0, None) == Some(false)
                && full.edit_goal_ok(99.99, None) == Some(true)
                && full.edit_goal_ok(100.0, None) == Some(false),
            detail: format!("cold={:?}, edit < {:?} ms", full.cold_goal_ms, full.edit_goal_max_ms),
        },
    ]
}

#[cfg(test)]
mod tests {
    use super::{
        CrateRung, DependencyGraph, FnRung, SUSPEND, valid_transfer, with_unrelated_padding,
    };

    #[test]
    fn non_diverging_bodies_have_no_runtime_loops() {
        for (rung, source) in
            [(FnRung::F1, super::BOUNDED), (FnRung::F4, SUSPEND), (FnRung::F5, super::LANES)]
        {
            let body = source
                .replace("inline for i in (low, mid, limit)", "")
                .replace("impl Request for Read", "");
            assert!(
                !body
                    .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                    .any(|word| matches!(word, "for" | "loop" | "while")),
                "{rung:?}"
            );
        }
    }

    #[test]
    fn transfer_separates_suspend_workflow_from_synchronous_driver() {
        assert!(valid_transfer(SUSPEND));
        let missing_close = SUSPEND.replace("#[close(0)] #[cancel]", "#[cancel]");
        assert!(!valid_transfer(&missing_close));
        let direct_call = SUSPEND.replace("fn main() {", "fn main() { run_transfer(1);");
        assert!(!valid_transfer(&direct_call));
        let indirect_call =
            SUSPEND.replace("black_box(workflow);", "black_box(workflow); workflow(1);");
        assert!(!valid_transfer(&indirect_call));
        for fragment in [
            "#[open(0)]",
            "#[cancel]",
            "#[blaze::linear]",
            "#[inline(never)]",
            "Start::Open => match answer",
            "Outcome::Finish(answer) => Ok(answer)",
            "Err(error) => Outcome::Cancel(error)",
            "step_transfer(Start::Open, Err(error))",
            "core::hint::black_box(request.0);",
            "match request.do",
            ": fn(u32) -> Result<u32, Closed | Cancelled> / {suspend}",
            "black_box(workflow)",
            "Ok(v) => { core::hint::black_box(v); }",
            "Err(e) => { core::hint::black_box(e); }",
            "step_transfer(Start::Abort, Err(Closed))",
            "step_transfer(Start::Open, Err(Cancelled))",
            "step_transfer(Start::Open, Ok(generation))",
        ] {
            assert!(!valid_transfer(&SUSPEND.replace(fragment, "")), "{fragment}");
        }
    }

    #[test]
    fn closure_unifies_workspace_targets_and_shared_build_dependencies() -> Result<(), String> {
        let temp = blaze_script::TempDir::new("perfladder-graph-").map_err(|e| e.to_string())?;
        for (name, dependencies) in [
            ("blaze-ty", "[dependencies]\nshared.workspace = true\nexternal = '1'"),
            ("blaze-effects", "[dependencies]\nshared = { path = '../shared' }"),
            (
                "blaze-fmt",
                "[dependencies]\nalias = { package = 'formatter', path = '../formatter' }",
            ),
            ("formatter", "[dependencies]\nshared.workspace = true"),
            ("shared", "[build-dependencies]\nbuilder.workspace = true"),
            ("builder", "[dev-dependencies]\ntest-only.workspace = true"),
            ("test-only", ""),
        ] {
            let dir = temp.path().join("crates").join(name);
            std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
            std::fs::write(
                dir.join("Cargo.toml"),
                format!("[package]\nname = '{name}'\n{dependencies}\n"),
            )
            .map_err(|e| e.to_string())?;
        }
        let graph = DependencyGraph::load(temp.path())?;
        let spec = CrateRung::C1.spec();
        let [root, apps] = spec.targets else {
            return Err("C1 requires two workspaces".to_owned());
        };
        assert_eq!(root.workspace_rel, "");
        assert_eq!(root.packages, &["blaze-ty", "blaze-effects"]);
        assert_eq!(apps.workspace_rel, "apps");
        assert_eq!(apps.packages, &["blaze-fmt"]);
        assert_eq!(graph.closure_crates(spec)?, 6);
        assert!(graph.closure_crates(CrateRung::C0.spec()).is_err());
        Ok(())
    }

    fn assert_lexes(rung: FnRung, path: &str, source: &str) {
        use blaze_lex::{
            Cpu, FrontmatterAllowed, LiteralKind as L, TokenKind as T, scan_brackets_checked,
            tokenize,
        };

        for token in tokenize(source, FrontmatterAllowed::No, Cpu::BASELINE) {
            let malformed = matches!(
                token.kind,
                T::Unknown
                    | T::InvalidIdent
                    | T::UnknownPrefix
                    | T::UnknownPrefixLifetime
                    | T::GuardedStrPrefix
                    | T::Lifetime { starts_with_number: true }
                    | T::BlockComment { terminated: false, .. }
                    | T::Literal {
                        kind: L::Int { empty_int: true, .. }
                            | L::Float { empty_exponent: true, .. }
                            | L::Char { terminated: false }
                            | L::Byte { terminated: false }
                            | L::Str { terminated: false }
                            | L::ByteStr { terminated: false }
                            | L::CStr { terminated: false }
                            | L::RawStr { n_hashes: None }
                            | L::RawByteStr { n_hashes: None }
                            | L::RawCStr { n_hashes: None },
                        ..
                    }
            );
            assert!(!malformed, "{rung:?}/{path}: {token:?}");
        }
        let scan = scan_brackets_checked(Cpu::BASELINE, source);
        assert!(scan.error.is_none() && scan.result.balanced, "{rung:?}/{path}: {scan:?}");
    }

    #[test]
    fn lex_original_edited_and_padded_fixtures_offline() -> Result<(), String> {
        use crate::stressors::{apply_one_line_edit, materialize_workspace};

        let temp = blaze_script::TempDir::new("perfladder-edit-").map_err(|e| e.to_string())?;
        for rung in FnRung::ALL {
            assert!(super::valid_fixture(rung), "{rung:?}");
            for padding in [0, 50] {
                let ws = with_unrelated_padding(rung.generate(), padding);
                for (path, source) in &ws.files {
                    assert_lexes(rung, path, source);
                }
                let root = temp.path().join(format!("{}-{padding}", rung.id()));
                materialize_workspace(&root, &ws)?;
                for generation in [2, 1234] {
                    apply_one_line_edit(&root, &ws.edit_spec, generation)?;
                    for (path, original) in &ws.files {
                        let edited =
                            std::fs::read_to_string(root.join(path)).map_err(|e| e.to_string())?;
                        assert_lexes(rung, path, &edited);
                        if path == &ws.edit_spec.rel_path {
                            let prefix = &ws.edit_spec.needle_prefix;
                            assert_eq!(
                                edited,
                                original.replace(
                                    &format!("{prefix}1;"),
                                    &format!("{prefix}{generation};")
                                )
                            );
                        } else {
                            assert_eq!(&edited, original);
                        }
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn generation_is_repeatable_including_partial_padding_files() {
        for rung in FnRung::ALL {
            let first = with_unrelated_padding(rung.generate(), 11);
            let second = with_unrelated_padding(rung.generate(), 11);
            assert_eq!(first.files, second.files);
            assert_eq!(first.files.len(), 4);
            assert!(first.files.last().is_some_and(|(_, body)| {
                body.lines().count() == 1 && body.contains("unrelated_10(")
            }));
        }
    }

    #[test]
    fn only_the_self_host_has_latency_budgets() {
        for rung in CrateRung::ALL {
            let spec = rung.spec();
            assert_eq!(spec.cold_goal_ok(20_000.0, None).is_some(), rung == CrateRung::C5);
            assert_eq!(spec.edit_goal_ok(50.0, None).is_some(), rung == CrateRung::C5);
        }
    }
}
