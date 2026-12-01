use blaze_own::{Box, String, Vec};

use crate::{
    EvalContext, EvalError, QueryExpr, QueryResult, SourceFile, TestFilter, TestKind,
    WorkspaceGraph, evaluate, format_json_into, format_names_into, format_text_into, glob_match,
    parse_cargo_toml_pkg, parse_query, parse_workspace_excludes, parse_workspace_members,
};
use crate::eval::required_packages_in;

fn sample_graph() -> WorkspaceGraph<blaze_own::Alloc<'static>> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut g = WorkspaceGraph::new_in(alloc);
    assert!(g.add_cargo_toml(
        "crates/core",
        r#"
[package]
name = "crate_core"
version = "0.1.0"
"#,
        alloc,
    ));
    assert!(g.add_cargo_toml(
        "crates/crate_a",
        r#"
[package]
name = "crate_a"
version = "0.1.0"

[dependencies]
crate_core = { path = "../core" }
"#,
        alloc,
    ));
    assert!(g.add_cargo_toml(
        "crates/crate_b",
        r#"
[package]
name = "crate_b"
version = "0.1.0"

[dependencies]
crate_core.workspace = true
renamed = { package = "crate_a", path = "../crate_a" }
"#,
        alloc,
    ));
    assert!(g.add_cargo_toml(
        "crates/app",
        r#"
[package]
name = "app_bin"
version = "0.1.0"

[dependencies]
crate_b = { path = "../crate_b" }
"#,
        alloc,
    ));
    g
}

#[test]
fn parser_precedence_and_parentheses() {
    let alloc = blaze_own::testing::heap().alloc();

    // `&` binds tighter than `|`: `a | b & c` == `a | (b & c)`
    let expr = parse_query("pkg(a) | pkg(b) & pkg(c)", alloc).expect("parse union+intersect");
    assert_eq!(
        expr,
        QueryExpr::Union(
            Box::new_in(QueryExpr::Pkg(String::from_str_in("a", alloc)), alloc),
            Box::new_in(
                QueryExpr::Intersect(
                    Box::new_in(QueryExpr::Pkg(String::from_str_in("b", alloc)), alloc),
                    Box::new_in(QueryExpr::Pkg(String::from_str_in("c", alloc)), alloc),
                ),
                alloc,
            ),
        )
    );

    // `|` and `-` are left-associative: `a | b - c` == `(a | b) - c`
    let expr2 = parse_query("pkg(a) | pkg(b) - pkg(c)", alloc).expect("parse union+diff");
    assert_eq!(
        expr2,
        QueryExpr::Diff(
            Box::new_in(
                QueryExpr::Union(
                    Box::new_in(QueryExpr::Pkg(String::from_str_in("a", alloc)), alloc),
                    Box::new_in(QueryExpr::Pkg(String::from_str_in("b", alloc)), alloc),
                ),
                alloc,
            ),
            Box::new_in(QueryExpr::Pkg(String::from_str_in("c", alloc)), alloc),
        )
    );

    // Parentheses override precedence: `(a | b) & c`
    let expr3 = parse_query("(pkg(a) | pkg(b)) & pkg(c)", alloc).expect("parse parens");
    assert_eq!(
        expr3,
        QueryExpr::Intersect(
            Box::new_in(
                QueryExpr::Union(
                    Box::new_in(QueryExpr::Pkg(String::from_str_in("a", alloc)), alloc),
                    Box::new_in(QueryExpr::Pkg(String::from_str_in("b", alloc)), alloc),
                ),
                alloc,
            ),
            Box::new_in(QueryExpr::Pkg(String::from_str_in("c", alloc)), alloc),
        )
    );

    // Quoted args, tests variants, changed(), and needs_sources().
    assert!(!parse_query("deps(pkg('crate_*')) - changed()", alloc).expect("deps").needs_sources());
    assert!(parse_query("sigs(Dir) & pkg(blaze-std)", alloc).expect("sigs").needs_sources());
    assert_eq!(parse_query("tests()", alloc).expect("tests()"), QueryExpr::Tests(TestFilter::All));
    assert_eq!(parse_query("tests(all)", alloc).expect("all"), QueryExpr::Tests(TestFilter::All));
    assert_eq!(parse_query("tests(pure)", alloc).expect("pure"), QueryExpr::Tests(TestFilter::Pure));
    assert_eq!(parse_query("tests(sim)", alloc).expect("sim"), QueryExpr::Tests(TestFilter::DetSim));
    assert_eq!(parse_query("tests(nondet)", alloc).expect("nondet"), QueryExpr::Tests(TestFilter::NonDet));
    assert_eq!(
        parse_query("item(\"Foo::bar\")", alloc).expect("quoted item"),
        QueryExpr::Item(String::from_str_in("Foo::bar", alloc))
    );

    // Typed parse errors carry exact byte offsets.
    let err = parse_query("pkg(a) & bogus(x)", alloc).expect_err("unknown fn");
    assert_eq!(err.offset, 9);
    let err2 = parse_query("tests(invalid)", alloc).expect_err("bad tests filter");
    assert_eq!(err2.offset, 6);
    assert!(parse_query("", alloc).is_err());
    assert!(parse_query("pkg()", alloc).is_err());
}

#[test]
fn bare_package_shorthand_is_plain_and_uses_changed() {
    use crate::parser::is_plain_package_name;

    let alloc = blaze_own::testing::heap().alloc();

    // Bare package and glob shorthands desugar to `QueryExpr::Pkg(...)`.
    assert_eq!(
        parse_query("deps(blaze-ws-query)", alloc).expect("deps bare"),
        QueryExpr::Deps(Box::new_in(
            QueryExpr::Pkg(String::from_str_in("blaze-ws-query", alloc)),
            alloc,
        )),
    );
    assert_eq!(
        parse_query("rdeps(blaze-*)", alloc).expect("rdeps glob"),
        QueryExpr::Rdeps(Box::new_in(
            QueryExpr::Pkg(String::from_str_in("blaze-*", alloc)),
            alloc,
        )),
    );
    assert_eq!(
        parse_query("deps(blaze-cli) - blaze-gui", alloc).expect("deps diff bare"),
        QueryExpr::Diff(
            Box::new_in(
                QueryExpr::Deps(Box::new_in(
                    QueryExpr::Pkg(String::from_str_in("blaze-cli", alloc)),
                    alloc,
                )),
                alloc,
            ),
            Box::new_in(QueryExpr::Pkg(String::from_str_in("blaze-gui", alloc)), alloc),
        ),
    );
    assert_eq!(
        parse_query("blaze-* - blaze-gui", alloc).expect("glob diff bare"),
        QueryExpr::Diff(
            Box::new_in(QueryExpr::Pkg(String::from_str_in("blaze-*", alloc)), alloc),
            Box::new_in(QueryExpr::Pkg(String::from_str_in("blaze-gui", alloc)), alloc),
        ),
    );
    assert_eq!(
        parse_query("*", alloc).expect("wildcard"),
        QueryExpr::Pkg(String::from_str_in("*", alloc)),
    );
    assert_eq!(
        parse_query("crate_a | crate_b", alloc).expect("bare union"),
        QueryExpr::Union(
            Box::new_in(QueryExpr::Pkg(String::from_str_in("crate_a", alloc)), alloc),
            Box::new_in(QueryExpr::Pkg(String::from_str_in("crate_b", alloc)), alloc),
        ),
    );
    // Trailing `-` or leading `-` remains a syntax error.
    assert!(parse_query("blaze-cli -", alloc).is_err());
    assert!(parse_query("-blaze-cli", alloc).is_err());

    // `is_plain_package_name` fast-path predicate.
    assert!(is_plain_package_name("blaze-cli"));
    assert!(is_plain_package_name("blaze_ws_query"));
    assert!(is_plain_package_name("foo123"));
    assert!(!is_plain_package_name(""));
    assert!(!is_plain_package_name("blaze-*"));
    assert!(!is_plain_package_name("blaze-?"));
    assert!(!is_plain_package_name("deps(blaze-cli)"));
    assert!(!is_plain_package_name("changed()"));
    assert!(!is_plain_package_name("blaze-cli - blaze-gui"));
    assert!(!is_plain_package_name("a|b"));
    assert!(!is_plain_package_name("a&b"));
    assert!(!is_plain_package_name("-blaze"));
    assert!(!is_plain_package_name("blaze-"));

    // `QueryExpr::uses_changed` predicate.
    assert!(parse_query("changed()", alloc).expect("c").uses_changed());
    assert!(parse_query("rdeps(changed()) - blaze-gui", alloc).expect("rc").uses_changed());
    assert!(!parse_query("deps(blaze-cli) - blaze-gui", alloc).expect("nc").uses_changed());
    assert!(!parse_query("blaze-*", alloc).expect("glob").uses_changed());
    assert!(!parse_query("sigs(Dir) & blaze-std", alloc).expect("sigs").uses_changed());

    // Evaluate bare shorthand against sample workspace graph.
    let graph = sample_graph();
    let ctx = EvalContext { graph: &graph, files: &[], changed_files: &[] };
    let expr = parse_query("deps(app_bin) - crate_core", alloc).expect("eval bare");
    let QueryResult::Packages(pkgs) = evaluate(&expr, &ctx, alloc).expect("eval") else {
        panic!("expected Packages");
    };
    let mut names = Vec::new_in(alloc);
    for p in pkgs.as_slice() {
        names.push(p.name.as_str());
    }
    assert_eq!(names.as_slice(), &["crate_a", "crate_b"]);
}

#[test]
fn workspace_graph_globs_deps_rdeps_and_changed() {
    let alloc = blaze_own::testing::heap().alloc();
    let graph = sample_graph();

    assert!(glob_match("crate_*", "crate_a"));
    assert!(glob_match("crate_?", "crate_b"));
    assert!(!glob_match("crate_?", "crate_core"));

    let ctx = EvalContext {
        graph: &graph,
        files: &[],
        changed_files: &["crates/crate_a/src/lib.rs"],
    };

    // pkg(crate_?) -> crate_a, crate_b
    let expr = parse_query("pkg(crate_?)", alloc).expect("parse");
    let QueryResult::Packages(pkgs) = evaluate(&expr, &ctx, alloc).expect("eval") else {
        panic!("expected Packages");
    };
    let mut names = Vec::new_in(alloc);
    for p in pkgs.as_slice() {
        names.push(p.name.as_str());
    }
    assert_eq!(names.as_slice(), &["crate_a", "crate_b"]);

    // deps(pkg(app_bin)) -> crate_a, crate_b, crate_core (transitive, includes renamed dep!)
    let expr = parse_query("deps(pkg(app_bin))", alloc).expect("parse");
    let QueryResult::Packages(deps) = evaluate(&expr, &ctx, alloc).expect("eval") else {
        panic!("expected Packages");
    };
    let mut dep_names = Vec::new_in(alloc);
    for p in deps.as_slice() {
        dep_names.push(p.name.as_str());
    }
    assert_eq!(dep_names.as_slice(), &["crate_a", "crate_b", "crate_core"]);

    // rdeps(pkg(crate_core)) -> app_bin, crate_a, crate_b
    let expr = parse_query("rdeps(pkg(crate_core))", alloc).expect("parse");
    let QueryResult::Packages(rdeps) = evaluate(&expr, &ctx, alloc).expect("eval") else {
        panic!("expected Packages");
    };
    let mut rdep_names = Vec::new_in(alloc);
    for p in rdeps.as_slice() {
        rdep_names.push(p.name.as_str());
    }
    assert_eq!(rdep_names.as_slice(), &["app_bin", "crate_a", "crate_b"]);

    // changed() | rdeps(changed()) -> app_bin, crate_a, crate_b
    let expr = parse_query("changed() | rdeps(changed())", alloc).expect("parse");
    let QueryResult::Packages(affected) = evaluate(&expr, &ctx, alloc).expect("eval") else {
        panic!("expected Packages");
    };
    let mut affected_names = Vec::new_in(alloc);
    for p in affected.as_slice() {
        affected_names.push(p.name.as_str());
    }
    assert_eq!(affected_names.as_slice(), &["app_bin", "crate_a", "crate_b"]);

    // Workspace members & excludes helper
    let root_toml = r#"
[workspace]
members = ["crates/*", "scripts"]
exclude = ["crates/harness", "vendor/rustls"]
"#;
    let members = parse_workspace_members(root_toml, alloc);
    assert_eq!(members.len(), 2);
    assert_eq!(members.as_slice()[0].as_str(), "crates/*");
    let excludes = parse_workspace_excludes(root_toml, alloc);
    assert_eq!(excludes.len(), 2);
    assert_eq!(excludes.as_slice()[1].as_str(), "vendor/rustls");
    assert!(parse_cargo_toml_pkg("", root_toml, alloc).is_none());
}

#[test]
fn sigs_fields_item_and_callers() {
    let alloc = blaze_own::testing::heap().alloc();
    let graph = sample_graph();

    let src_fs = r#"
/// Directory capability handle.
pub struct Dir<P> {
    /// Root descriptor.
    pub fd: i32,
    marker: core::marker::PhantomData<P>,
}

impl<P> Dir<P> {
    /// Reads all bytes from `path`.
    pub fn read_all(
        &self,
        path: &str,
    ) -> Result<usize, i32> {
        helper(self.fd)
    }

    pub const fn fd(&self) -> i32 {
        self.fd
    }
}

pub enum Machine {
    /// Idle state.
    Idle,
    Running(u64, bool),
    Failed { code: u16, msg: &'static str },
}

pub struct Foo;

impl Foo {
    /// Computes bar.
    pub fn bar(&self, x: u32) -> u32 {
        // helper(999) inside a comment must be ignored!
        let _s = "helper(888) inside a string must be ignored!";
        helper(x as i32) as u32
    }
}

fn helper(v: i32) -> i32 {
    v + 1
}

pub const LIMIT: usize = 64;
"#;

    let files = [SourceFile { krate: "crate_a", path: "crates/crate_a/src/fs.rs", text: src_fs }];
    let ctx = EvalContext { graph: &graph, files: &files, changed_files: &[] };

    // sigs(Dir)
    let expr = parse_query("sigs(Dir)", alloc).expect("parse sigs");
    let QueryResult::Sigs(sigs) = evaluate(&expr, &ctx, alloc).expect("eval sigs") else {
        panic!("expected Sigs");
    };
    assert_eq!(sigs.len(), 2);
    assert_eq!(sigs.as_slice()[0].name.as_str(), "read_all");
    assert_eq!(
        sigs.as_slice()[0].signature.as_str(),
        "pub fn read_all( &self, path: &str, ) -> Result<usize, i32>"
    );
    assert_eq!(sigs.as_slice()[0].doc.as_str(), "Reads all bytes from `path`.");
    assert_eq!(sigs.as_slice()[1].name.as_str(), "fd");
    assert_eq!(sigs.as_slice()[1].signature.as_str(), "pub const fn fd(&self) -> i32");

    // fields(Dir) (struct)
    let expr = parse_query("fields(Dir)", alloc).expect("parse fields Dir");
    let QueryResult::Fields(dir_fields) = evaluate(&expr, &ctx, alloc).expect("eval fields Dir") else {
        panic!("expected Fields");
    };
    assert_eq!(dir_fields.len(), 2);
    assert_eq!(dir_fields.as_slice()[0].name.as_str(), "fd");
    assert_eq!(dir_fields.as_slice()[0].ty.as_str(), "i32");
    assert_eq!(dir_fields.as_slice()[0].vis.as_str(), "pub");
    assert_eq!(dir_fields.as_slice()[0].doc.as_str(), "Root descriptor.");
    assert_eq!(dir_fields.as_slice()[1].name.as_str(), "marker");
    assert_eq!(dir_fields.as_slice()[1].ty.as_str(), "core::marker::PhantomData<P>");

    // fields(Machine) (enum variants)
    let expr = parse_query("fields(Machine)", alloc).expect("parse fields Machine");
    let QueryResult::Fields(variants) = evaluate(&expr, &ctx, alloc).expect("eval fields Machine") else {
        panic!("expected Fields");
    };
    assert_eq!(variants.len(), 3);
    assert_eq!(variants.as_slice()[0].name.as_str(), "Idle");
    assert_eq!(variants.as_slice()[0].ty.as_str(), "");
    assert_eq!(variants.as_slice()[0].doc.as_str(), "Idle state.");
    assert_eq!(variants.as_slice()[1].name.as_str(), "Running");
    assert_eq!(variants.as_slice()[1].ty.as_str(), "(u64, bool)");
    assert_eq!(variants.as_slice()[2].name.as_str(), "Failed");
    assert_eq!(variants.as_slice()[2].ty.as_str(), "{ code: u16, msg: &'static str }");

    // item(Foo::bar)
    let expr = parse_query("item(Foo::bar)", alloc).expect("parse item");
    let QueryResult::Items(items) = evaluate(&expr, &ctx, alloc).expect("eval item") else {
        panic!("expected Items");
    };
    assert_eq!(items.len(), 1);
    assert_eq!(items.as_slice()[0].owner.as_str(), "Foo");
    assert_eq!(items.as_slice()[0].name.as_str(), "bar");
    assert!(items.as_slice()[0].source.as_str().contains("pub fn bar(&self, x: u32) -> u32"));
    assert!(items.as_slice()[0].source.as_str().contains("/// Computes bar."));

    // item(fs.rs::LIMIT)
    let expr = parse_query("item(fs.rs::LIMIT)", alloc).expect("parse file item");
    let QueryResult::Items(consts) = evaluate(&expr, &ctx, alloc).expect("eval const item") else {
        panic!("expected Items");
    };
    assert_eq!(consts.len(), 1);
    assert_eq!(consts.as_slice()[0].kind, "const");
    assert_eq!(consts.as_slice()[0].source.as_str(), "pub const LIMIT: usize = 64;");

    // callers(helper) — skips fn definition, comments, and strings!
    let expr = parse_query("callers(helper)", alloc).expect("parse callers");
    let QueryResult::Callers(callers) = evaluate(&expr, &ctx, alloc).expect("eval callers") else {
        panic!("expected Callers");
    };
    assert_eq!(callers.len(), 2);
    assert_eq!(callers.as_slice()[0].enclosing.as_str(), "Dir::read_all");
    assert_eq!(callers.as_slice()[0].snippet.as_str(), "helper(self.fd)");
    assert_eq!(callers.as_slice()[1].enclosing.as_str(), "Foo::bar");
    assert_eq!(callers.as_slice()[1].snippet.as_str(), "helper(x as i32) as u32");
}

#[test]
fn tests_determinism_classification_and_cross_kind_scoping() {
    let alloc = blaze_own::testing::heap().alloc();
    let graph = sample_graph();

    let src_a = r#"
pub struct Foo;
impl Foo {
    pub fn alpha(&self) {}
}

#[cfg(test)]
mod tests {
    #[test]
    fn pure_math() {
        // std::fs::read("x") in comment does not make this nondet
        let s = "std::process::Command::new";
        assert_eq!(s.len(), 26);
    }

    #[bstd::test]
    fn bstd_simulated_fs() {
        assert_eq!(2 + 2, 4);
    }

    #[test]
    fn uses_sim_disk() {
        let _d = SimDisk::new();
    }

    #[test]
    fn reads_host_fs() {
        let _ = std::fs::read_to_string("/etc/hosts");
    }

    #[test]
    fn spawns_command() {
        let _ = std::process::Command::new("echo");
    }
}
"#;

    let src_b = r#"
pub struct Foo;
impl Foo {
    pub fn beta(&self) {}
}

#[test]
fn uses_tempdir() {
    let _t = TempDir::new();
}

#[test]
fn uses_system_time() {
    let _now = std::time::SystemTime::now();
}
"#;

    let files = [
        SourceFile { krate: "crate_a", path: "crates/crate_a/src/lib.rs", text: src_a },
        SourceFile { krate: "crate_b", path: "crates/crate_b/src/lib.rs", text: src_b },
    ];
    let ctx = EvalContext { graph: &graph, files: &files, changed_files: &[] };

    // tests(pure)
    let QueryResult::Tests(pure) =
        evaluate(&parse_query("tests(pure)", alloc).expect("p"), &ctx, alloc).expect("e")
    else {
        panic!("expected Tests");
    };
    assert_eq!(pure.len(), 1);
    assert_eq!(pure.as_slice()[0].name.as_str(), "pure_math");
    assert_eq!(pure.as_slice()[0].kind, TestKind::Pure);
    assert_eq!(pure.as_slice()[0].reason.as_str(), "");

    // tests(sim)
    let QueryResult::Tests(sim) =
        evaluate(&parse_query("tests(sim)", alloc).expect("p"), &ctx, alloc).expect("e")
    else {
        panic!("expected Tests");
    };
    assert_eq!(sim.len(), 2);
    assert_eq!(sim.as_slice()[0].name.as_str(), "bstd_simulated_fs");
    assert_eq!(sim.as_slice()[0].reason.as_str(), "#[bstd::test]");
    assert_eq!(sim.as_slice()[1].name.as_str(), "uses_sim_disk");
    assert_eq!(sim.as_slice()[1].reason.as_str(), "SimDisk");

    // tests(nondet)
    let QueryResult::Tests(nondet) =
        evaluate(&parse_query("tests(nondet)", alloc).expect("p"), &ctx, alloc).expect("e")
    else {
        panic!("expected Tests");
    };
    assert_eq!(nondet.len(), 4);
    assert_eq!(nondet.as_slice()[0].reason.as_str(), "std::fs");
    assert_eq!(nondet.as_slice()[1].reason.as_str(), "std::process::Command");
    assert_eq!(nondet.as_slice()[2].reason.as_str(), "TempDir");
    assert_eq!(nondet.as_slice()[3].reason.as_str(), "std::time::SystemTime");

    // Cross-kind package scoping: `sigs(Foo) & pkg(crate_a)`
    let scoped_expr = parse_query("sigs(Foo) & pkg(crate_a)", alloc).expect("parse scoped");
    let req = required_packages_in(&scoped_expr, &graph, &[], alloc).expect("scoped req");
    assert_eq!(req.len(), 1);
    assert_eq!(req.as_slice()[0].as_str(), "crate_a");

    let QueryResult::Sigs(scoped_sigs) = evaluate(&scoped_expr, &ctx, alloc).expect("eval scoped") else {
        panic!("expected Sigs");
    };
    assert_eq!(scoped_sigs.len(), 1);
    assert_eq!(scoped_sigs.as_slice()[0].name.as_str(), "alpha");
    assert_eq!(scoped_sigs.as_slice()[0].krate.as_str(), "crate_a");

    // Cross-kind package exclusion: `tests(nondet) - pkg(crate_a)`
    let diff_expr = parse_query("tests(nondet) - pkg(crate_a)", alloc).expect("parse diff");
    let QueryResult::Tests(only_b) = evaluate(&diff_expr, &ctx, alloc).expect("eval diff") else {
        panic!("expected Tests");
    };
    assert_eq!(only_b.len(), 2);
    assert!(only_b.as_slice().iter().all(|t| t.krate.as_str() == "crate_b"));

    // Incompatible set op produces typed EvalError (Rule 3)
    let bad = parse_query("sigs(Foo) | fields(Foo)", alloc).expect("parse bad");
    assert_eq!(
        evaluate(&bad, &ctx, alloc),
        Err(EvalError::IncompatibleSetOp { op: "|", left: "sigs", right: "fields" })
    );
}

#[test]
fn text_json_and_names_formatters() {
    let alloc = blaze_own::testing::heap().alloc();
    let graph = sample_graph();
    let src = r#"
/// Handles "quoted" \paths.
pub fn demo() {}

#[test]
fn host_net() {
    let _ = std::net::TcpListener::bind("127.0.0.1:0");
}
"#;
    let files = [SourceFile { krate: "crate_a", path: "crates/crate_a/src/lib.rs", text: src }];
    let ctx = EvalContext { graph: &graph, files: &files, changed_files: &[] };

    // Text + JSON + Names for sigs
    let sig_res = evaluate(&parse_query("sigs(lib.rs)", alloc).expect("p"), &ctx, alloc).expect("e");
    let mut text = String::new_in(alloc);
    format_text_into(&sig_res, None, &mut text).expect("fmt text");
    assert!(text.as_str().contains("crates/crate_a/src/lib.rs:3  pub fn demo()  // Handles \"quoted\" \\paths."));

    let mut json = String::new_in(alloc);
    format_json_into(&sig_res, None, &mut json).expect("fmt json");
    assert!(json.as_str().starts_with("{\"kind\":\"sigs\",\"total\":2,\"shown\":2,\"results\":["));
    assert!(json.as_str().contains("\"doc\":\"Handles \\\"quoted\\\" \\\\paths.\""));

    let mut limited = String::new_in(alloc);
    format_text_into(&sig_res, Some(1), &mut limited).expect("fmt limited");
    assert!(limited.as_str().contains("... (1/2 shown; pass --limit 2 for all)"));

    // Names for packages
    let pkg_res = evaluate(&parse_query("pkg(crate_*)", alloc).expect("p"), &ctx, alloc).expect("e");
    let mut names = String::new_in(alloc);
    format_names_into(&pkg_res, None, &mut names).expect("fmt names");
    assert_eq!(names.as_str(), "crate_a\ncrate_b\ncrate_core\n");
}
