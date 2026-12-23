//! The sans-IO layout reader over each workspace of `tests/fixtures` that cargo read, against
//! what cargo 1.99 printed for it (`expected.json`): the members in cargo's order, each one's
//! edition, library and binary targets with their root files, and its dependencies with their
//! sources, requirements and features. The files are read here, outside the reader, as a
//! driver would.

#![cfg(unix)]

use std::collections::BTreeSet;
use std::io;
use std::path::Path;

use blaze_data::Value;
use blaze_manifest::layout::{DepKind, Entry, GitRef, Layout, LayoutError, Member, Need, Pass, Source, Units};
use blaze_own::Alloc;

type Json = Value<Alloc<'static>>;
type TestResult<T> = Result<T, Box<dyn std::error::Error>>;

fn fixtures() -> &'static Path {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures"))
}

/// The layout of the workspace whose start is `start`, under the anchor `anchor`.
fn read(anchor: &Path, start: &str) -> TestResult<Units<'static>> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut layout = Layout::new(start, alloc)?;
    for _ in 0..64 {
        match layout.pass()? {
            Pass::Done(units) => return Ok(units),
            Pass::Need(needs) => {
                for need in needs.iter() {
                    match need {
                        Need::Manifest(path) => {
                            let text = optional(std::fs::read_to_string(anchor.join(path.as_str())))?;
                            layout.manifest(path, text.as_deref())?;
                        }
                        Need::Listing(dir) => {
                            let mut names = Vec::new();
                            if let Some(entries) = optional(std::fs::read_dir(anchor.join(dir.as_str())))? {
                                for entry in entries {
                                    let entry = entry?;
                                    let name = entry.file_name().into_string().map_err(|name| format!("non-UTF-8 entry {name:?}"))?;
                                    names.push((name, entry.file_type()?.is_dir()));
                                }
                            } else {
                                layout.listing(dir, None);
                                continue;
                            }
                            let entries: Vec<Entry<'_>> = names.iter().map(|(name, is_dir)| Entry { name, is_dir: *is_dir }).collect();
                            layout.listing(dir, Some(&entries));
                        }
                    }
                }
            }
        }
    }
    Err("the reader did not finish in 64 passes".into())
}

fn optional<T>(result: io::Result<T>) -> io::Result<Option<T>> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error),
    }
}

fn strings(value: &Json) -> TestResult<Vec<String>> {
    let list = value.as_list().ok_or("expected an array")?;
    list.iter().map(|v| v.as_str().map(str::to_owned).ok_or_else(|| "expected a string".into())).collect()
}

/// A target as `(kind, name, root)`, kind `lib`, `proc-macro` or `bin`.
type TargetRow = (String, String, String);
/// A dependency as cargo prints it: package, rename, kind, target, req, optional, default
/// features, features, source, path.
type DepRow = (String, Option<String>, Option<String>, Option<String>, String, bool, bool, Vec<String>, Option<String>, Option<String>);

fn expected_targets(package: &Json) -> TestResult<BTreeSet<TargetRow>> {
    let mut out = BTreeSet::new();
    for target in package.get("targets").and_then(Json::as_list).ok_or("missing targets array")? {
        let kinds = target.get("kind").and_then(Json::as_list).ok_or("missing target kinds")?;
        let kinds: Vec<&str> = kinds.iter().map(Json::as_str).collect::<Option<_>>().ok_or("non-string target kind")?;
        let kind = match kinds.as_slice() {
            ["bin"] => "bin",
            ["proc-macro"] => "proc-macro",
            kinds if kinds.iter().any(|k| ["lib", "rlib", "dylib", "cdylib", "staticlib"].contains(k)) => "lib",
            ["example" | "test" | "bench" | "custom-build"] => continue,
            other => return Err(format!("unknown target kinds {other:?}").into()),
        };
        let name = target.get("name").and_then(Json::as_str).ok_or("missing target name")?;
        let path = target.get("src_path").and_then(Json::as_str).ok_or("missing target path")?;
        out.insert((kind.to_owned(), name.to_owned(), path.to_owned()));
    }
    Ok(out)
}

fn expected_deps(package: &Json) -> TestResult<BTreeSet<DepRow>> {
    let mut out = BTreeSet::new();
    for dep in package.get("dependencies").and_then(Json::as_list).ok_or("missing dependencies array")? {
        let field = |key| dep.get(key).ok_or_else(|| format!("missing dependency field {key}"));
        let mut features = strings(field("features")?)?;
        features.sort();
        out.insert((
            field("name")?.as_str().ok_or("invalid dependency name")?.to_owned(),
            field("rename")?.as_str().map(str::to_owned),
            field("kind")?.as_str().map(str::to_owned),
            field("target")?.as_str().map(str::to_owned),
            field("req")?.as_str().ok_or("invalid dependency requirement")?.to_owned(),
            field("optional")?.as_bool().ok_or("invalid optional flag")?,
            field("uses_default_features")?.as_bool().ok_or("invalid default features flag")?,
            features,
            field("source")?.as_str().map(str::to_owned),
            dep.get("path").and_then(Json::as_str).map(str::to_owned),
        ));
    }
    Ok(out)
}

/// cargo's printed requirement: none is `*`; a bare version is a caret one.
fn req(written: Option<&str>) -> String {
    match written {
        None => "*".to_owned(),
        Some(req) if req.starts_with(|c: char| c.is_ascii_digit()) => format!("^{req}"),
        Some(req) => req.to_owned(),
    }
}

fn rooted(dir: &str) -> String {
    match dir.is_empty() {
        true => "$ROOT".to_owned(),
        false => format!("$ROOT/{dir}"),
    }
}

fn actual_deps(units: &Units<'_>, member: &Member<'_>) -> TestResult<BTreeSet<DepRow>> {
    let mut out = BTreeSet::new();
    for dep in member.dependencies.iter() {
        let (req_text, source, path) = match &dep.source {
            Source::Member(i) => (req(None), None, Some(rooted(&units.members.get(*i).ok_or("invalid member index")?.dir))),
            Source::Path(dir) => (req(None), None, Some(rooted(dir))),
            Source::Registry { req: written, registry } => {
                assert!(registry.is_none(), "no fixture names a registry");
                (req(written.as_deref()), Some("registry+https://github.com/rust-lang/crates.io-index".to_owned()), None)
            }
            Source::Outside(path) => return Err(format!("unexpected dependency outside fixture: {}", path.as_str()).into()),
            Source::Git { url, reference } => {
                let query = match reference {
                    GitRef::DefaultBranch => String::new(),
                    GitRef::Branch(b) => format!("?branch={}", b.as_str()),
                    GitRef::Tag(t) => format!("?tag={}", t.as_str()),
                    GitRef::Rev(r) => format!("?rev={}", r.as_str()),
                };
                (req(None), Some(format!("git+{}{query}", url.as_str())), None)
            }
        };
        let kind = match dep.kind {
            DepKind::Normal => None,
            DepKind::Dev => Some("dev".to_owned()),
            DepKind::Build => Some("build".to_owned()),
        };
        let rename = (dep.name != dep.package).then(|| dep.name.as_str().to_owned());
        let mut features: Vec<String> = dep.features.iter().map(|f| f.as_str().to_owned()).collect();
        features.sort();
        out.insert((
            dep.package.as_str().to_owned(),
            rename,
            kind,
            dep.target.as_ref().map(|t| t.as_str().to_owned()),
            req_text,
            dep.optional,
            dep.default_features,
            features,
            source,
            path,
        ));
    }
    Ok(out)
}

fn check(fixture: &str, start: &str) -> TestResult<()> {
    let root = fixtures().join(fixture);
    let expected_text = std::fs::read(root.join("expected.json"))?;
    let expected: Json = blaze_json::read_in(&expected_text, blaze_json::Limits::DEFAULT, blaze_own::testing::heap().alloc())?;
    let units = read(&root, start)?;

    let packages = expected.get("packages").and_then(Json::as_list).ok_or("missing packages array")?;
    let ids = expected.get("workspace_members").and_then(Json::as_list).ok_or("missing workspace members")?;
    assert_eq!(units.members.len(), ids.len(), "{fixture}: member count");
    for (member, id) in units.members.iter().zip(ids) {
        let id = id.as_str().ok_or("invalid workspace member id")?;
        let package = packages.iter().find(|p| p.get("id").and_then(Json::as_str) == Some(id)).ok_or_else(|| format!("unknown id {id}"))?;
        assert_eq!(package.get("name").and_then(Json::as_str), Some(member.name.as_str()), "{fixture}: member {id}");
        assert_eq!(
            package.get("manifest_path").and_then(Json::as_str).ok_or("missing manifest path")?,
            format!("{}/Cargo.toml", rooted(&member.dir)),
            "{fixture}: {} manifest",
            member.name.as_str()
        );
        assert_eq!(
            package.get("edition").and_then(Json::as_str).ok_or("missing edition")?,
            member.edition.syntax.to_string(),
            "{fixture}: {} edition",
            member.name.as_str()
        );
        let mut targets = BTreeSet::new();
        if let Some(lib) = &member.lib {
            let kind = if lib.proc_macro { "proc-macro" } else { "lib" };
            targets.insert((kind.to_owned(), lib.name.as_str().to_owned(), rooted(&lib.root)));
        }
        for bin in member.bins.iter() {
            targets.insert(("bin".to_owned(), bin.name.as_str().to_owned(), rooted(&bin.root)));
        }
        assert_eq!(targets, expected_targets(package)?, "{fixture}: {} targets", member.name.as_str());
        assert_eq!(actual_deps(&units, member)?, expected_deps(package)?, "{fixture}: {} dependencies", member.name.as_str());

        let features: BTreeSet<(String, Vec<String>)> = member
            .features
            .iter()
            .map(|f| (f.name.as_str().to_owned(), f.enables.iter().map(|e| e.as_str().to_owned()).collect()))
            .collect();
        let mut expected_features = BTreeSet::new();
        for (name, enables) in package.get("features").and_then(Json::as_map).ok_or("missing features map")?.iter() {
            expected_features.insert((name.to_owned(), strings(enables)?));
        }
        assert_eq!(features, expected_features, "{fixture}: {} features", member.name.as_str());
    }
    Ok(())
}

#[test]
fn discovery() -> TestResult<()> {
    check("discovery", "crates/app")
}

#[test]
fn inherit() -> TestResult<()> {
    check("inherit", "")
}

#[test]
fn single() -> TestResult<()> {
    check("single", "")
}

#[test]
fn not_a_member() -> TestResult<()> {
    let root = fixtures().join("not-a-member");
    let Err(error) = read(&root, "stray") else {
        return Err("cargo refuses a package its root does not list".into());
    };
    assert!(matches!(error.downcast_ref::<LayoutError<'static>>(), Some(LayoutError::NotAMember { .. })), "{error}");
    Ok(())
}
