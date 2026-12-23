//! Compiler pass that lowers imperative / blocking / async Rust functions into explicit
//! `#![blaze::sans_io]` state machines with exact forward-availability + backward-liveness
//! dataflow analysis, mutability tracking, intra-file return-type inference, and cycle-safe
//! control-flow lowering (`if`/`else`, `if let`, `match`, `loop`/`while`/`for`, `?`, nested
//! effect hoisting), plus an implicit-state struct splitter and a custom proc-macro ->
//! `comptime` / `const` reflection scaffold generator.

mod cfg;
mod effects;
mod emit;
mod ir;
mod liveness;
mod lower;
mod scaffold;

use alloc::{
    borrow::ToOwned,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap::Vec};
use syntax::{AstNode, Edition, SourceFile, ast::{self, HasGenericParams, HasName}};

use crate::{analyze::LineIndex, catalog::EffectKind};
use cfg::{emission_plan, open_block_reached};
use effects::{contains_effect, supported_effects};
use emit::{emit_runtime_driver, emit_sans_io_machine, emit_sim_test};
use lower::lower_fn_to_cfg;

pub use ir::{BasicBlock, BlockId, EffectCall, PureStmt, SmCfg, Terminator, UnwrapMode};
pub use liveness::{LivenessInfo, compute_liveness};
pub use scaffold::{
    compile_struct_sm, generate_blaze_c_toml_section, generate_c_interop_scaffold,
    generate_comptime_scaffold, write_newtypes_scaffold,
};

/// Output of compiling one Rust function into an explicit sans-IO state machine.
#[derive(Debug, Clone)]
pub struct CompiledStateMachine {
    pub fn_name: String,
    pub machine_name: String,
    pub state_count: usize,
    pub effect_kinds: BTreeSet<EffectKind>,
    pub liveness: LivenessInfo,
    pub sans_io_code: String,
    pub runtime_driver_code: String,
    pub sim_test_code: String,
}

/// Which allocator representation the emitted sans-IO state machine uses.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SmAllocMode {
    /// True `runtime`-native explicit allocator: `Machine<'a>` carries `alloc: blaze_own::Alloc<'a>`,
    /// strings are `blaze_own::String<blaze_own::Alloc<'a>>`, vectors are
    /// `blaze_own::cap::Vec<T>`, and formatting uses `blaze_own::format_in!`.
    ExplicitAlloc,
    /// Plain `String` / `Vec<T>` (zero `blaze_own` dependency; useful for standalone verification or
    /// incremental pass-1 migration before allocator threading).
    PlainAlloc,
}

/// A function the converter will not lift, by name: lifting it would change what it does.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SmRefusal {
    pub fn_name: String,
    pub kind: SmRefusalKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SmRefusalKind {
    Unsupported { return_type: String },
    Allocation(AllocFailure),
    /// A path reaches the end of `block` with no value, for a function that returns
    /// `return_type` (not `()`): the machine would have to invent one (it emitted `Ok(())`).
    /// Either the converter lost the body's tail (an effectful `if`/`match` tail whose arm values
    /// it does not carry) or a jump it does not lower (`break` outside a loop).
    NoReturn { block: usize, return_type: String },
}

impl SmRefusal {
    fn unsupported(fn_name: String, return_type: String) -> Self {
        Self { fn_name, kind: SmRefusalKind::Unsupported { return_type } }
    }

    pub fn is_unsupported(&self) -> bool {
        matches!(self.kind, SmRefusalKind::Unsupported { .. })
    }
}

impl core::fmt::Display for SmRefusal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match &self.kind {
            SmRefusalKind::Unsupported { .. } => {
                write!(f, "`{}` is not lifted: no faithful state machine for this source", self.fn_name)
            }
            SmRefusalKind::Allocation(cause) => write!(f, "cannot store machine for `{}`: {cause}", self.fn_name),
            SmRefusalKind::NoReturn { block, return_type } => write!(
                f,
                "`{}` is not lifted: a path reaches the end of block {block} with no `{return_type}` to return",
                self.fn_name
            ),
        }
    }
}

impl core::error::Error for SmRefusal {}

/// Compile every effectful / async / IO function in `source` (or one named `only_fn`). A
/// function the converter cannot lift faithfully refuses the file ([`SmRefusal`]).
pub fn compile_file_functions<'a>(
    source: &str,
    only_fn: Option<&str>,
) -> Result<LinearGuard<Vec<CompiledStateMachine>, impl FnOnce(Vec<CompiledStateMachine>) + 'a>, SmRefusal>
using alloc: Alloc<'a> {
    compile_file_functions_opts(source, only_fn, None, SmAllocMode::PlainAlloc)
}

/// Compile functions with explicit prefix disambiguation and allocator mode (`blaze_own::Alloc<'a>`
/// or plain `alloc`).
pub fn compile_file_functions_opts<'a>(
    source: &str,
    only_fn: Option<&str>,
    name_prefix: Option<&str>,
    alloc_mode: SmAllocMode,
) -> Result<LinearGuard<Vec<CompiledStateMachine>, impl FnOnce(Vec<CompiledStateMachine>) + 'a>, SmRefusal>
using alloc: Alloc<'a> {
    if crate::rust_source_issue(source).is_some() || name_prefix.is_some_and(|prefix| !crate::source_fits(prefix)) {
        return Err(SmRefusal::unsupported("<file>".to_owned(), String::new()));
    }
    let parse = SourceFile::parse(source, Edition::CURRENT);
    if !parse.errors_with_bodies().is_empty() {
        return Err(SmRefusal::unsupported(only_fn.unwrap_or("<file>").to_owned(), String::new()));
    }
    let lines = LineIndex::new(source);
    let mut names = BTreeSet::new();
    let root = SourceFile::cast(parse.syntax_node())
        .ok_or_else(|| SmRefusal::unsupported(only_fn.unwrap_or("<file>").to_owned(), String::new()))?;

    // Pre-scan every function signature in the file so local return types (`let deps = deps_of(...)`)
    // are inferred accurately without needing a separate type checker pass!
    let fn_sigs = collect_file_fn_signatures(&root);

    // A shared prefix or repeated signatures can amplify a small input file.
    let mut remaining = crate::MAX_SOURCE_BYTES;
    let mut out = LinearGuard::new(Vec::new(), move |v: Vec<CompiledStateMachine>| v.drop_with(alloc));
    for node in root.syntax().descendants() {
        if let Some(func) = ast::Fn::cast(node) {
            let Some(name) = func.name().map(|n| n.text().to_string()) else {
                continue;
            };
            if let Some(target) = only_fn {
                if name != target {
                    continue;
                }
            }
            if let Some(compiled) = compile_fn_with_context(&lines, &func, &fn_sigs, name_prefix, alloc_mode)? {
                if !names.insert(compiled.machine_name.clone()) {
                    return Err(SmRefusal::unsupported(name, func.ret_type().and_then(|t| t.ty())
                        .map(|t| t.syntax().text().to_string()).unwrap_or_else(|| "()".to_owned())));
                }
                for code in [&compiled.sans_io_code, &compiled.runtime_driver_code, &compiled.sim_test_code] {
                    remaining = remaining.checked_sub(code.len())
                        .ok_or_else(|| SmRefusal::unsupported(name.clone(), String::new()))?;
                }
                out.try_push(compiled).map_err(|failure| SmRefusal {
                    fn_name: name,
                    kind: SmRefusalKind::Allocation(failure.why),
                })?;
            }
        }
    }
    Ok(out)
}

/// Compile a single [`ast::Fn`] into an explicit sans-IO state machine if it performs any effects.
/// `Ok(None)` for a function with no effect to lift.
pub fn compile_fn(source: &str, func: &ast::Fn) -> Result<Option<CompiledStateMachine>, SmRefusal> {
    if crate::rust_source_issue(source).is_some() {
        return Err(SmRefusal::unsupported("<file>".to_owned(), String::new()));
    }
    let parse = SourceFile::parse(source, Edition::CURRENT);
    let range = func.syntax().text_range();
    if !parse.errors_with_bodies().is_empty() ||
        source.get(usize::from(range.start())..usize::from(range.end())) != Some(func.syntax().text().to_string().as_str())
    {
        return Err(SmRefusal::unsupported(func.name().map(|n| n.text().to_string()).unwrap_or_default(), String::new()));
    }
    let root = SourceFile::cast(parse.syntax_node())
        .ok_or_else(|| SmRefusal::unsupported("<file>".to_owned(), String::new()))?;
    // A caller can supply a node built from a different parse. Only lower a
    // matching function in the validated tree.
    let validated = root.syntax().descendants().filter_map(ast::Fn::cast)
        .find(|candidate| candidate.syntax().text_range() == range)
        .ok_or_else(|| SmRefusal::unsupported("<file>".to_owned(), String::new()))?;
    let fn_sigs = collect_file_fn_signatures(&root);
    compile_fn_with_context(&LineIndex::new(source), &validated, &fn_sigs, None, SmAllocMode::PlainAlloc)
}

fn compile_fn_with_context(
    source: &LineIndex,
    func: &ast::Fn,
    fn_sigs: &BTreeMap<String, ast::Type>,
    name_prefix: Option<&str>,
    alloc_mode: SmAllocMode,
) -> Result<Option<CompiledStateMachine>, SmRefusal> {
    let Some(body) = func.body() else { return Ok(None) };
    if !contains_effect(body.syntax()) {
        return Ok(None);
    }

    // Bound recursive lowering before descending, including malformed or
    // extremely deep expression trees.
    let unsupported = || SmRefusal::unsupported(
        func.name().map(|n| n.text().to_string()).unwrap_or_default(),
        func.ret_type().and_then(|t| t.ty()).map(|t| t.syntax().text().to_string()).unwrap_or_else(|| "()".to_owned()),
    );
    if body.syntax().descendants().any(|node| node.ancestors().nth(128).is_some()) {
        return Err(unsupported());
    }
    let cfg = lower_fn_to_cfg(source, func, &body, fn_sigs, name_prefix).ok_or_else(unsupported)?;
    let unsupported_params = func.param_list().is_some_and(|p| {
        p.self_param().is_some() || p.params().count() != cfg.params.len()
    });
    // The generated items declare only the allocator lifetime. A source
    // generic would be unbound, and a local named alloc would shadow the grant.
    let shadows_generated = func.syntax().descendants().filter_map(ast::IdentPat::cast)
        .any(|pat| pat.name().is_some_and(|name| {
            let text = name.text();
            let ident = text.trim_start_matches("r#");
            (alloc_mode == SmAllocMode::ExplicitAlloc && ident == "alloc")
                || matches!(ident, "__res" | "__effect")
                || ident.starts_with("__for_item_")
                || ident.starts_with("__for_items_")
        }));
    if unsupported_params || func.generic_param_list().is_some() || shadows_generated || !supported_effects(&body, &cfg) {
        return Err(SmRefusal::unsupported(cfg.fn_name, cfg.return_type));
    }
    if let Some(open) = open_block_reached(&cfg) {
        return Err(SmRefusal {
            fn_name: cfg.fn_name.clone(),
            kind: SmRefusalKind::NoReturn { block: open.0, return_type: cfg.return_type.clone() },
        });
    }

    let Some(loops) = emission_plan(&cfg) else {
        return Err(SmRefusal::unsupported(cfg.fn_name, cfg.return_type));
    };
    let liveness = liveness::try_compute_liveness(&cfg).ok_or_else(unsupported)?;
    if liveness.saved_at_suspend.values().flatten().any(|name| !cfg.local_types.contains_key(name)) {
        return Err(SmRefusal::unsupported(cfg.fn_name, cfg.return_type));
    }
    let mut effect_kinds = BTreeSet::new();
    for bb in &cfg.blocks {
        if let Terminator::Suspend { effect, .. } = &bb.term {
            effect_kinds.insert(effect.kind);
        }
    }

    let sans_io_code = emit_sans_io_machine(&cfg, &liveness, &effect_kinds, alloc_mode, &loops)
        .ok_or_else(unsupported)?;
    let runtime_driver_code = emit_runtime_driver(&cfg, &effect_kinds, alloc_mode).ok_or_else(unsupported)?;
    let sim_test_code = emit_sim_test(&cfg, &effect_kinds, alloc_mode);
    for code in [&sans_io_code, &runtime_driver_code, &sim_test_code] {
        if !emit::portable_machine(code, alloc_mode) {
            return Err(unsupported());
        }
    }

    Ok(Some(CompiledStateMachine {
        fn_name: cfg.fn_name.clone(),
        machine_name: format!("{}Machine", cfg.pascal_name),
        state_count: cfg.suspend_count.checked_add(2).ok_or_else(unsupported)?,
        effect_kinds,
        liveness,
        sans_io_code,
        runtime_driver_code,
        sim_test_code,
    }))
}

fn collect_file_fn_signatures(root: &SourceFile) -> BTreeMap<String, ast::Type> {
    let mut map = BTreeMap::new();
    for node in root.syntax().descendants() {
        if let Some(f) = ast::Fn::cast(node) {
            if let Some(name) = f.name().map(|n| n.text().to_string()) {
                if let Some(ret) = f.ret_type().and_then(|r| r.ty()) {
                    map.insert(name, ret);
                }
            }
        }
    }
    map
}

pub fn to_pascal_case(s: &str) -> String {
    let mut out = String::with_capacity(s.len().min(crate::MAX_INITIAL_CAPACITY));
    let mut cap_next = true;
    for c in s.chars() {
        if c == '_' || c == '-' || !c.is_ascii_alphanumeric() {
            cap_next = true;
        } else if cap_next {
            out.push(c.to_ascii_uppercase());
            cap_next = false;
        } else {
            out.push(c);
        }
    }
    if out.starts_with(|c: char| c.is_ascii_digit()) {
        out.insert_str(0, "N");
    }
    if out.is_empty() {
        "Machine".to_owned()
    } else {
        out
    }
}

#[cfg(test)]
mod tests {
    use super::compile_file_functions;

    #[test]
    fn save_format_captures_but_leave_literal_write_data_alone() {
        let source = r###"
fn log(live: &str, dead: &str) {
    println!("start");
    println!(r#"{live} {}"#, "{dead}");
    let _ = std::fs::write("out", r##"{dead} /* std:: */ "Vec::new()" "##);
}
"###;
        let machines = with alloc = blaze_own::testing::heap().alloc() {
            compile_file_functions(source, None)
        }.expect("lift log");
        let machine = machines.iter().next().expect("log");
        let saved = &machine.liveness.saved_at_suspend;
        assert_eq!(saved.get(&0).expect("before format"), &vec!["live".to_owned()]);
        assert!(saved.get(&1).expect("before write").is_empty());
        assert!(machine.sans_io_code.contains(r###"r##"{dead} /* std:: */ "Vec::new()" "##"###));
    }
}
