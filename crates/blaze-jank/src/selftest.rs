//! End-to-end checks use the same filesystem, JSON and model paths as the CLI.
use std::{collections::BTreeSet, env, fs, path::Path, process::Stdio, time::Duration};

use crate::{
    execute, features as f,
    json::{self, Value, list, object, of, text},
    model::Model,
    proc, store, syntax,
    types::{Index, Slice, SliceKind},
};

const TX: &str = r#"pub struct Store { in_tx: bool }
impl Store {
    fn begin_tx(&mut self) { self.in_tx = true; }
    fn put_row(&mut self) -> Result<(), Error> {
        if !self.in_tx { return Err(Error::Closed); }
        self.in_tx = true;
        persist()?;
        Ok(())
    }
    fn abort_tx(&mut self) { self.in_tx = false; }
}
"#;

const LEFT: &str = concat!(
    r##"
const MAGIC: [u8; 8] = *b"BZFMT01\0";
pub fn encode_header() -> [u8; 8] { MAGIC }
fn quadratic(xs: &[usize]) {
    for x in xs { for y in xs { if xs.contains(y) { visit(x); } } }
}
fn swallow() {
    let _ = save().ok();
    match state() { Mode::Ready => run(), "##,
    "_",
    r##" => stop() }
}
unsafe fn offset(p: usize) -> u8 {
    unsafe { *((p - 16) as *const u8) }
}
#[cfg(test)]
mod internal { fn hidden() { save().unwrap(); } }
#[test] fn also_hidden() {}
mod tests { fn hidden_again() {} }
trait Demo {
    fn default_fn<'a>(&self, x: &'a str) -> char {
        /* } /* nested */ fn ghost() {} */
        let strings = (r#"} fn fake() {"#, br#"{"#, c"}", b"}");
        '}'
    }
}
"##
);

const RIGHT: &str = r#"
const HEADER: [u8; 8] = *b"BZFMT01\0";
pub fn decode_header(bytes: &[u8]) -> bool { bytes.starts_with(&HEADER) }
"#;

fn check(ok: bool, why: &str) -> Result<(), String> {
    if ok {
        Ok(())
    } else {
        Err(format!("selftest failed: {why}"))
    }
}

fn named<'a>(index: &'a Index, name: &str) -> Result<&'a Slice, String> {
    index
        .slices
        .iter()
        .find(|s| s.name == name && s.kind == SliceKind::Fn)
        .ok_or_else(|| format!("missing function {name}"))
}

fn parser_checks() -> Result<(), String> {
    for input in [
        r#"{"x":0,"\u0078":1}"#,
        "[1,]",
        r#"{"k":true,}"#,
        r#""\x00""#,
        r#""\uD800""#,
        "\"\n\"",
        "01",
        "true false",
    ] {
        check(json::parse(input).is_err(), "malformed JSON accepted")?;
    }
    for command in [
        "index",
        "bootstrap-git",
        "clusters",
        "next",
        "siblings",
        "rate",
        "export-dataset",
        "partition",
        "origins",
        "chokepoints",
        "sheaf-check",
        "cover",
        "selftest",
    ] {
        let input = object([("command", text(command)), ("extra", Value::Null)]);
        check(
            crate::decode_request(&input).is_err_and(|e| e.starts_with("unknown field(s): extra")),
            "unknown field accepted",
        )?;
    }
    let value = json::parse(r#"{"a":[-1,2.5,true,null,"\uD83E\uDD80"]}"#)?;
    check(
        json::parse(&json::to_string_pretty(&value))? == value,
        "JSON round trip",
    )?;
    let parsed = syntax::parse("a", "src/lib.rs", TX);
    let row = parsed
        .functions
        .iter()
        .find(|s| s.name == "put_row")
        .ok_or("missing put_row")?;
    check(
        row.line_start == 4
            && row.line_end == 9
            && TX.get(row.start..row.end) == Some(row.code.as_str())
            && row.reads.contains("in_tx")
            && row.writes.contains("in_tx"),
        "method span or flag access",
    )?;
    check(
        parsed
            .structs
            .get("Store")
            .is_some_and(|s| s.bools.contains("in_tx")),
        "bool field",
    )?;
    let resources = syntax::parse(
        "a",
        "src/wire.bl",
        r#"
        enum Phase { Open, Closed }
        trait Reader { fn status(&self) -> Phase; }
        struct Wire { guard: Mutex<u8>, bump: Arena }
        impl Reader for Wire {
            pub async fn parse_frame(&self, frame: &Frame) using region {
                let guard = self.guard.lock();
                for part in frame.parts() {
                    let buf = Vec::new_in(self.bump);
                    decode(part, buf).ok()?;
                }
                match phase() { Phase::Open => resume(), Phase::Closed => finish() }
            }
        }
    "#,
    );
    let method = resources
        .functions
        .iter()
        .find(|s| s.name == "parse_frame")
        .ok_or("missing Blaze method")?;
    check(
        method.public
            && method.is_async
            && method.trait_name.as_deref() == Some("Reader")
            && method.impl_target.as_deref() == Some("Wire")
            && method.matches.contains("Phase")
            && method.allocs.contains("frame")
            && resources
                .enums
                .get("Phase")
                .is_some_and(|variants| variants.len() == 2)
            && [
                f::LOCK_TRY,
                f::LOCK_CALL,
                f::LOCK_LOOP,
                f::ALLOC_PARSE,
                f::ALLOC_LOOP,
                f::OK_TRY,
            ]
            .iter()
            .all(|&i| method.counts[i] > 0),
        "Blaze signature, enum match or resource lifetime",
    )
}

fn request<'a>(
    dir: &Path,
    command: &str,
    fields: impl IntoIterator<Item = (&'a str, Value)>,
) -> Result<Value, String> {
    let common = [
        ("command", text(command)),
        ("state_dir", text(dir.to_str().ok_or("non-UTF8 temp path")?)),
        ("pretty", of(&true)),
    ];
    let input = object(common.into_iter().chain(fields));
    let (value, pretty) = execute(&json::parse(&json::to_string(&input))?)?;
    check(pretty, "pretty ignored")?;
    Ok(json::parse(&json::to_string_pretty(&value))?)
}

fn fixture(root: &Path, dir: &Path) -> Result<Index, String> {
    let mut parsed = Vec::new();
    let batch = TX
        .replace("Store", "Buffer")
        .replace("in_tx", "in_batch")
        .replace("put_row", "append_entry")
        .replace("begin_tx", "begin_batch")
        .replace("abort_tx", "abort_batch");
    for (name, source) in [
        ("a", format!("{TX}{LEFT}")),
        ("b", format!("{batch}{RIGHT}")),
    ] {
        let path = root.join("crates").join(name);
        proc::save_atomic_str(
            &path.join("Cargo.toml"),
            &format!("[package]\nname = \"{name}\"\n"),
        )?;
        proc::save_atomic_str(&path.join("src/lib.rs"), &source)?;
        parsed.push(syntax::parse(
            name,
            &format!("crates/{name}/src/lib.rs"),
            &source,
        ));
    }
    let build = |jobs: usize| {
        request(
            dir,
            "index",
            [
                ("root", text(&root.to_string_lossy())),
                ("paths", list([text("./crates")])),
                ("jobs", of(&jobs)),
            ],
        )
    };
    build(2)?;
    let audit = crate::audit_crate(root)?;
    let snapshot = crate::audit_sources(&[
        ("crates/b/src/lib.rs", &format!("{batch}{RIGHT}")),
        ("crates/b/Cargo.toml", "[package]\nname = 'b'"),
        ("crates/a/src/lib.rs", &format!("{TX}{LEFT}")),
        ("crates/a/Cargo.toml", "[package]\nname = 'a'"),
    ])?;
    check(
        snapshot.origins == audit.origins
            && snapshot.chokepoints == audit.chokepoints
            && snapshot.fas_cycle_breakers == audit.fas_cycle_breakers
            && snapshot.to_refine_worklist_json()? == audit.to_refine_worklist_json()?
            && snapshot.telemetry()?.format_blaze_tab() == audit.telemetry()?.format_blaze_tab(),
        "snapshot audit disagrees with filesystem audit",
    )?;
    let origins = request(dir, "origins", [])?;
    let points = request(dir, "chokepoints", [])?;
    check(
        audit.origins.contains("crates/")
            && origins.get("origins") == Some(&json::parse(&audit.origins)?)
            && points.get("chokepoints") == Some(&json::parse(&audit.chokepoints)?)
            && points.get("fas_cycle_breakers") == Some(&json::parse(&audit.fas_cycle_breakers)?),
        "in-process audit disagrees with indexed CLI results",
    )?;
    let index = store::load_index(dir)?;
    let (expected, blob) = crate::graph::build(parsed)?;
    check(
        !index.dir_edges.is_empty()
            && !index.sheaf_domains.is_empty()
            && index.dir_edges == expected.dir_edges
            && index.sheaf_domains == expected.sheaf_domains,
        "directed edges or invariant domains lost during index round trip",
    )?;
    let path = dir.join("index.bin");
    let mut bytes = fs::read(&path).map_err(|e| e.to_string())?;
    check(bytes.starts_with(b"BZJK0003"), "unexpected index version")?;
    let code_path = dir.join("code.bin");
    let code = fs::read(&code_path).map_err(|e| e.to_string())?;
    check(
        code.starts_with(b"BZCD0001")
            && code.get(8..16) == Some(index.code_digest.to_le_bytes().as_slice())
            && code.get(16..) == Some(blob.as_slice())
            && index.code_digest == proc::fnv1a_64(&blob)
            && Some(index.code_bytes_len) == u64::try_from(blob.len()).ok(),
        "unexpected code sidecar",
    )?;
    build(1)?;
    check(
        fs::read(&path).map_err(|e| e.to_string())? == bytes
            && fs::read(&code_path).map_err(|e| e.to_string())? == code,
        "worker order changed index or sidecar",
    )?;
    let mut reader = store::CodeReader::open(dir, &index)?;
    for s in index.slices.iter().rev() {
        let source = reader.read(s)?;
        let start = usize::try_from(s.code_offset).map_err(|_| "offset overflow")?;
        check(
            usize::try_from(s.code_len).ok() == Some(source.len())
                && usize::try_from(s.code_lines).ok() == Some(source.lines().count())
                && blob.get(start..).and_then(|tail| tail.get(..source.len())) == Some(source.as_bytes()),
            "wrong source or line count after reverse seek",
        )?;
    }
    let row = reader.read(named(&index, "put_row")?)?;
    check(
        row.starts_with("fn put_row(") && TX.contains(&row),
        "wrong method source",
    )?;
    drop(reader);
    for i in [0, 8] {
        let mut corrupt = code.clone();
        corrupt[i] ^= 1;
        proc::save_atomic_bytes(&code_path, &corrupt)?;
        check(
            store::CodeReader::open(dir, &index).is_err(),
            "bad code header accepted",
        )?;
    }
    proc::save_atomic_bytes(&code_path, &code[..code.len() - 1])?;
    check(
        store::CodeReader::open(dir, &index).is_err(),
        "truncated code accepted",
    )?;
    let mut invalid = code;
    invalid.push(0);
    proc::save_atomic_bytes(&code_path, &invalid)?;
    check(
        store::CodeReader::open(dir, &index).is_err(),
        "trailing code bytes accepted",
    )?;
    invalid.pop();
    let offset = usize::try_from(named(&index, "put_row")?.code_offset).map_err(|_| "offset overflow")?;
    *invalid.get_mut(16..).and_then(|body| body.get_mut(offset)).ok_or("bad test offset")? = 0xff;
    proc::save_atomic_bytes(&code_path, &invalid)?;
    let mut reader = store::CodeReader::open(dir, &index)?;
    reader.read(named(&index, "quadratic")?)?;
    check(
        reader.read(named(&index, "put_row")?).is_err(),
        "invalid UTF-8 accepted",
    )?;
    drop(reader);
    fs::remove_file(&path).map_err(|e| e.to_string())?;
    check(store::load_index(dir).is_err(), "missing index accepted")?;
    bytes[7] = b'2';
    proc::save_atomic_bytes(&path, &bytes)?;
    check(store::load_index(dir).is_err(), "old index magic accepted")?;
    bytes[7] = b'3';
    let last = bytes.last_mut().ok_or("empty index")?;
    *last ^= 1;
    proc::save_atomic_bytes(&path, &bytes)?;
    check(store::load_index(dir).is_err(), "corrupt checksum accepted")?;
    proc::save_atomic_bytes(&path, &bytes[..8])?;
    check(store::load_index(dir).is_err(), "truncated index accepted")?;
    store::save_index(dir, &index, &blob)?;
    Ok(index)
}

fn structural(index: &Index, dir: &Path) -> Result<(), String> {
    let (drift, _) = crate::graph::build(vec![syntax::parse(
        "a",
        "src/lib.rs",
        r#"
        struct State { pending: bool }
        impl State {
            fn begin(&mut self) { self.pending = true; }
            fn check(&self) -> bool { self.pending }
        }
        fn left(x: i32) -> i32 { x + 1 + 2 }
        fn right(y: i32) -> i32 { y - 1 + 2 }
    "#,
    )])?;
    check(
        named(&drift, "left")?.counts[f::NEAR_CLONE] > 0
            && drift
                .slices
                .iter()
                .any(|s| s.members.len() == 2 && s.counts[f::ASYMMETRY] > 0),
        "clone drift or asymmetric two-method bundle",
    )?;
    let checks: [(&str, &[usize]); 4] = [
        ("put_row", &[f::FLAG_TRY, f::CLONE]),
        ("quadratic", &[f::NESTED, f::LINEAR, f::QUADRATIC]),
        ("swallow", &[f::WILDCARD, f::OK, f::IGNORED]),
        (
            "offset",
            &[f::UNSAFE_FN, f::UNSAFE, f::RAW_CAST, f::MAGIC_SUB],
        ),
    ];
    for (name, motifs) in checks {
        let s = named(index, name)?;
        for &m in motifs {
            check(
                s.counts[m] > 0,
                &format!("{name} lacks {}", f::MOTIF_NAMES[m]),
            )?;
        }
    }
    named(index, "default_fn")?;
    for bad in ["hidden", "also_hidden", "hidden_again", "ghost", "fake"] {
        check(named(index, bad).is_err(), "test or literal indexed")?;
    }
    let seed = named(index, "put_row")?;
    check(
        index.slices.iter().any(|s| {
            s.kind == SliceKind::CoupledBundle
                && s.members.len() == 3
                && s.members.contains(&seed.id)
                && s.counts[f::COUPLED_BOOL] > 0
                && s.counts[f::FLAG_TRY] > 0
        }),
        "missing coupled state",
    )?;
    for s in &index.slices {
        let norm: f32 = s.vector.iter().map(|x| x * x).sum();
        check((norm - 1.0).abs() < 0.0001, "nonunit embedding")?;
    }
    let model = Model::new(&[]);
    let mut zero = seed.clone();
    zero.vector.fill(0.0);
    check(
        model.score(&zero).is_finite()
            && f::embed(&[0; f::MOTIF_DIM], &[0.0; f::SKETCH_DIM])
                .iter()
                .all(|v| v.is_finite()),
        "nonfinite zero-vector result",
    )?;
    let location = format!("{}:{}", seed.path, seed.line_start);
    for (key, query) in [("id", &seed.id), ("location", &location)] {
        let hits = request(
            dir,
            "siblings",
            [(key, text(query)), ("limit", of(&1usize))],
        )?;
        check(
            hits.get("slices")
                .and_then(Value::as_list)
                .and_then(|rows| rows.first())
                .and_then(|row| row.get("name"))
                .and_then(Value::as_str)
                == Some("append_entry"),
            "renamed sibling did not rank first",
        )?;
    }
    check(
        request(dir, "siblings", [("id", text(&location))]).is_err()
            && request(dir, "siblings", [("location", text(&seed.id))]).is_err(),
        "siblings accepted the wrong selector",
    )?;
    for (command, key, fields) in [
        (
            "clusters",
            "clusters",
            vec![("threshold", of(&0.78)), ("max_clusters", of(&3usize))],
        ),
        (
            "next",
            "slices",
            vec![("limit", of(&2usize)), ("top_m", of(&4usize))],
        ),
        (
            "partition",
            "bundles",
            vec![("max_bundle_loc", of(&2usize))],
        ),
    ] {
        let query = || request(dir, command, fields.iter().cloned());
        let first = query()?;
        check(
            first
                .get(key)
                .and_then(Value::as_list)
                .is_some_and(|v| !v.is_empty())
                && query()? == first,
            "missing or nondeterministic query results",
        )?;
    }
    let clusters = model.clusters(index, 0.78, 3);
    check(
        (1..=3).contains(&clusters.len())
            && clusters.iter().map(|c| c.size).sum::<usize>() == index.slices.len(),
        "cluster cap or membership",
    )?;
    let mut twin = seed.clone();
    twin.id.push_str("-twin");
    let pool = Index {
        slices: vec![seed.clone(), twin, named(index, "quadratic")?.clone()],
        ..Index::default()
    };
    let picked = model.next(&pool, 2, 3);
    check(
        model.next(&pool, 0, 3).is_empty() && model.next(&pool, 4, 2).len() == 2,
        "DPP bounds",
    )?;
    check(
        picked.len() == 2 && picked.iter().any(|&(i, _)| i == 2) && picked[0].0 != picked[1].0,
        "DPP selected duplicates",
    )?;
    let bundles = model.partition(index, 40);
    let small = model.partition(index, 2);
    let mut covered = vec![0; index.slices.len()];
    for bundle in small.iter().filter(|b| !b.seam) {
        for &i in &bundle.members {
            if let Some(lines) = &bundle.range {
                check(
                    lines.start == covered[i] && !lines.is_empty(),
                    "fragment gap or overlap",
                )?;
                covered[i] = lines.end;
            } else {
                check(covered[i] == 0, "repeated whole slice")?;
                covered[i] = usize::try_from(index.slices[i].code_lines).map_err(|_| "line count overflow")?;
            }
        }
    }
    check(
        covered
            .iter()
            .zip(&index.slices)
            .all(|(&n, s)| Some(n) == usize::try_from(s.code_lines).ok()),
        "incomplete partition",
    )?;
    check(
        small.iter().filter(|b| !b.seam).all(|b| b.loc <= 2)
            && small.iter().any(|b| b.range.is_some()),
        "oversized local excerpt",
    )?;
    let local: Vec<_> = bundles
        .iter()
        .filter(|b| !b.seam)
        .flat_map(|b| b.members.iter().copied())
        .collect();
    check(
        local.len() == index.slices.len()
            && local.into_iter().collect::<BTreeSet<_>>() == (0..index.slices.len()).collect(),
        "partition omitted or repeated a slice",
    )?;
    check(
        bundles.iter().any(|b| {
            b.seam
                && ["encode_header", "decode_header"]
                    .iter()
                    .all(|&name| b.members.iter().any(|&i| index.slices[i].name == name))
        }),
        "missing format seam",
    )
}

fn feedback(index: &Index, dir: &Path) -> Result<(), String> {
    let code = dir.join("code.bin");
    let hidden = dir.join("code.hidden");
    fs::rename(&code, &hidden).map_err(|e| e.to_string())?;
    check(
        store::CodeReader::open(dir, index).is_err(),
        "missing code accepted",
    )?;
    request(dir, "clusters", [])?;
    let cold = Model::new(&[]);
    let unseen = named(index, "append_entry")?;
    let quiet = named(index, "swallow")?;
    for (s, verdict) in [(named(index, "put_row")?, "bug"), (quiet, "not_bug")] {
        request(
            dir,
            "rate",
            [
                ("id", text(&s.id)),
                ("verdict", text(verdict)),
                ("class", text("state")),
                ("reason", text("line\t1\n2\r\\n")),
            ],
        )?;
    }
    let ledger = store::ledger(dir)?;
    check(
        ledger.len() == 2
            && ledger
                .iter()
                .all(|r| r.class == "state" && r.note == "line\t1\n2\r\\n"),
        "ledger escape",
    )?;
    let learned = Model::new(&ledger);
    for (command, field, value) in [
        ("origins", "alpha", of(&0.0)),
        ("origins", "alpha", of(&1.01)),
        ("origins", "iters", of(&0usize)),
        ("origins", "iters", of(&1.5)),
        ("chokepoints", "limit", text("2")),
        ("sheaf-check", "limit", of(&4097usize)),
        ("cover", "max_workers", of(&0usize)),
        ("cover", "max_workers", of(&true)),
        ("cover", "budget", of(&0usize)),
        ("cover", "budget", of(&1_000_001usize)),
    ] {
        check(
            request(dir, command, [(field, value)]).is_err(),
            &format!("{command} accepted invalid {field}"),
        )?;
    }
    check(
        learned.score(unseen) > cold.score(unseen) && learned.score(quiet) < cold.score(quiet),
        "feedback moved scores in wrong direction",
    )?;
    for (command, key, fields) in [
        (
            "origins",
            "origins",
            vec![
                ("alpha", of(&0.25)),
                ("iters", of(&30usize)),
                ("limit", of(&3usize)),
            ],
        ),
        ("chokepoints", "chokepoints", vec![("limit", of(&3usize))]),
        ("sheaf-check", "domains", vec![("limit", of(&3usize))]),
        (
            "cover",
            "bundles",
            vec![("budget", of(&8usize)), ("max_workers", of(&2usize))],
        ),
    ] {
        let query = || request(dir, command, fields.iter().cloned());
        let first = query()?;
        check(
            first.get(key).and_then(Value::as_list).is_some() && first == query()?,
            &format!("missing or nondeterministic {command} output"),
        )?;
    }
    check(
        dir.join("evidence.bin").is_file(),
        "evidence cache was not written",
    )?;
    check(
        request(dir, "export-dataset", []).is_err(),
        "export succeeded without source",
    )?;
    fs::rename(&hidden, &code).map_err(|e| e.to_string())?;
    let export = request(dir, "export-dataset", [])?;
    check(
        export.get("written").and_then(Value::as_i64) == Some(2),
        "dataset export count",
    )?;
    check(
        request(dir, "export-dataset", [])?
            .get("written")
            .and_then(Value::as_i64)
            == Some(0),
        "repeat export duplicated ratings",
    )?;
    let data = fs::read_to_string(dir.join("dataset.jsonl")).map_err(|e| e.to_string())?;
    check(
        data.contains("fn put_row(") && data.contains("fn swallow("),
        "missing exported code",
    )?;
    check(data.lines().count() == 2, "dataset length")?;
    for line in data.lines() {
        let value = json::parse(line)?;
        let messages = value
            .get("messages")
            .and_then(Value::as_list)
            .ok_or("missing messages")?;
        check(
            messages
                .last()
                .and_then(|m| m.get("role"))
                .and_then(Value::as_str)
                == Some("assistant")
                && value.get("metadata").is_some()
                && value.get("chosen").is_some()
                && value.get("rejected").is_some(),
            "missing training fields",
        )?;
    }
    Ok(())
}

fn git_fixture(root: &Path, dir: &Path, index: &Index) -> Result<(), String> {
    // Import a deterministic two-revision fixture without touching a worktree
    // or invoking commit hooks. Isolate it from any parent Git environment.
    let mut stream = String::new();
    for (subject, body) in [
        ("initial", "save().unwrap();"),
        ("fix panic in save", "recover();"),
    ] {
        let source = format!("fn broken() {{ {body} }}\nfn untouched() -> bool {{ true }}\n");
        stream.push_str(&format!(
            "commit refs/heads/main\ncommitter Jank <jank@example.invalid> 1700000000 +0000\n\
             data {}\n{subject}\nM 100644 inline file.rs\ndata {}\n{source}\n\n",
            subject.len(),
            source.len(),
        ));
    }
    let input = root.join("fixture.fi");
    proc::save_atomic_str(&input, &stream)?;
    let git = |argv: &[&str], stdin: Stdio| -> Result<(), String> {
        let run = proc::run_with_input(argv, root, Duration::from_secs(15), stdin)?
            .ok_or("git fixture timeout")?;
        check(run.status == 0, &format!("{argv:?}: {}", run.err()))
    };
    git(&["git", "init", "-q", "-b", "main"], Stdio::null())?;
    git(
        &[
            "git",
            "-c",
            "core.hooksPath=/dev/null",
            "fast-import",
            "--quiet",
        ],
        fs::File::open(input).map_err(|e| e.to_string())?.into(),
    )?;
    let bootstrap = || {
        request(
            dir,
            "bootstrap-git",
            [
                ("root", text(&root.to_string_lossy())),
                ("max_commits", of(&5usize)),
            ],
        )
    };
    check(
        bootstrap()?.get("written").and_then(Value::as_i64) == Some(2)
            && bootstrap()?.get("written").and_then(Value::as_i64) == Some(0),
        "git hunk labels or deduplication",
    )?;
    let ratings = store::ledger(dir)?;
    let bug = ratings.iter().find(|r| r.bug).ok_or("missing git bug")?;
    check(
        ratings.iter().any(|r| !r.bug)
            && bug.vector[f::UNWRAP] > 0.0
            && !Model::new(&ratings).siblings(index, &bug.id, 1)?.is_empty(),
        "historical embedding",
    )
}

fn vendor_exclusion_checks(root: &Path, dir: &Path) -> Result<(), String> {
    let repo = root.join("vendor_repo");
    proc::save_atomic_str(&repo.join("crates/app/src/lib.rs"), "pub fn app_fn() {}\n")?;
    proc::save_atomic_str(
        &repo.join("library/core/src/lib.rs"),
        "pub fn std_fn() {}\n",
    )?;
    proc::save_atomic_str(&repo.join("vendor/dep/src/lib.rs"), "pub fn dep_fn() {}\n")?;
    let repo_str = repo.to_string_lossy().into_owned();
    let default_res = request(dir, "index", [("root", text(&repo_str))])?;
    check(
        default_res.get("files").and_then(Value::as_i64) == Some(1),
        "default index did not skip library/ and vendor/",
    )?;
    let with_vendor = request(
        dir,
        "index",
        [("root", text(&repo_str)), ("include_vendor", of(&true))],
    )?;
    check(
        with_vendor.get("files").and_then(Value::as_i64) == Some(3),
        "include_vendor did not include library/ and vendor/",
    )?;
    let custom_excl = request(
        dir,
        "index",
        [
            ("root", text(&repo_str)),
            ("exclude_prefixes", list([text("vendor/")])),
        ],
    )?;
    check(
        custom_excl.get("files").and_then(Value::as_i64) == Some(2),
        "custom exclude_prefixes did not filter properly",
    )?;
    let explicit_lib = request(
        dir,
        "index",
        [
            ("root", text(&repo_str)),
            ("paths", list([text("library/core")])),
        ],
    )?;
    check(
        explicit_lib.get("files").and_then(Value::as_i64) == Some(1),
        "explicit path under library/ was unexpectedly excluded",
    )
}

pub fn run() -> Result<(), String> {
    parser_checks()?;
    let mut attempt = 0usize;
    let root = loop {
        let path =
            env::temp_dir().join(format!("blaze-jank-selftest-{}-{attempt}", std::process::id()));
        match fs::create_dir(&path) {
            Ok(()) => break path,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => attempt += 1,
            Err(e) => return Err(format!("{}: {e}", path.display())),
        }
    };
    let result = (|| -> Result<(), String> {
        let dir = root.join("state");
        let index = fixture(&root, &dir)?;
        structural(&index, &dir)?;
        feedback(&index, &dir)?;
        vendor_exclusion_checks(&root, &root.join("vendor_state"))?;
        git_fixture(&root, &root.join("history"), &index)
    })();
    let cleanup = fs::remove_dir_all(&root).map_err(|e| e.to_string());
    result.and(cleanup)
}

#[cfg(test)]
mod origin_tests {
    use super::{BTreeSet, Index, Model, Slice, SliceKind, TX, Value, f, of, syntax, text};
    use crate::{
        graph, origin,
        types::{
            DirEdge, DirEdgeKind, InvariantSig, Rating, SheafDomain, SheafDomainKind, SheafMember,
        },
    };

    fn rows<'a>(value: &'a Value, key: &str) -> &'a [Value] {
        let Some(items) = value.get(key).and_then(Value::as_list) else {
            panic!("missing array {key}")
        };
        items
    }

    fn number(value: &Value, key: &str) -> f64 {
        let Some(n) = value.get(key).and_then(Value::as_f64) else {
            panic!("missing number {key}")
        };
        n
    }

    fn call(src: usize, dst: usize) -> DirEdge {
        DirEdge {
            src,
            dst,
            kind: DirEdgeKind::Call,
            weight: 1.0,
        }
    }

    fn bug(slice: &Slice) -> Rating {
        Rating {
            id: slice.id.clone(),
            bug: true,
            class: "state".into(),
            note: String::new(),
            source: "manual".into(),
            time: String::new(),
            vector: slice.vector,
        }
    }

    // Isolate the graph algorithms from inferred edges and model similarity.
    fn chain() -> (Index, Vec<Rating>) {
        let slices = [
            "root_origin",
            "mid_helper",
            "leaf_symptom_a",
            "leaf_symptom_b",
        ]
        .into_iter()
        .map(|name| Slice {
            id: name.into(),
            kind: SliceKind::Fn,
            krate: "test".into(),
            path: format!("{name}.rs"),
            module: String::new(),
            name: name.into(),
            line_start: 1,
            line_end: 1,
            code_offset: 0,
            code_len: 0,
            code_lines: 0,
            members: Vec::new(),
            counts: [0; f::MOTIF_DIM],
            vector: [0.0; f::EMBED_DIM],
        })
        .collect::<Vec<_>>();
        let ledger = slices[2..].iter().map(bug).collect();
        let index = Index {
            slices,
            dir_edges: vec![call(0, 1), call(1, 2), call(1, 3)],
            ..Index::default()
        };
        (index, ledger)
    }

    #[test]
    fn empty_and_unseeded_queries() {
        let empty = Index::default();
        let model = Model::new(&[]);
        assert!(
            rows(
                &origin::origins(&empty, &model, &[], 0.25, 30, 4),
                "origins"
            )
            .is_empty()
        );
        let (mut index, _) = chain();
        index.dir_edges.clear();
        let result = origin::origins(&index, &model, &[], 0.25, 30, 4);
        assert_eq!(rows(&result, "origins").len(), 4);
        for row in rows(&result, "origins") {
            assert_eq!(number(row, "ppr_score"), 0.25);
        }
        for graph in [&empty, &index] {
            let result = origin::chokepoints(graph, &model, &[], 10);
            assert!(rows(&result, "chokepoints").is_empty());
            assert!(rows(&result, "fas_cycle_breakers").is_empty());
            let plan = origin::cover(graph, &model, &[], usize::MAX, usize::MAX);
            assert!(rows(&plan, "bundles").is_empty());
            assert_eq!(number(&plan, "total_coverage_ratio"), 0.0);
        }
    }

    #[test]
    fn restart_extremes_and_dangling_redistribution() -> Result<(), String> {
        let (mut index, ledger) = chain();
        index.dir_edges = vec![call(0, 2), call(2, 2)];
        let model = Model::new(&ledger);
        // Half the initial mass is dangling and returns to both seeds.
        for (alpha, expected) in [(0.0, [0.25, 0.0, 0.5, 0.25]), (1.0, [0.0, 0.0, 0.5, 0.5])] {
            let result = origin::origins(&index, &model, &ledger, alpha, 1, 4);
            for (slice, score) in index.slices.iter().zip(expected) {
                let row = rows(&result, "origins")
                    .iter()
                    .find(|r| r.get("id") == Some(&text(&slice.id)))
                    .ok_or("ranked slice")?;
                assert_eq!(number(row, "ppr_score"), score);
            }
        }
        let result = origin::chokepoints(&index, &model, &ledger, 10);
        let arcs = rows(&result, "fas_cycle_breakers");
        assert_eq!(arcs.len(), 1);
        assert_eq!(arcs[0].get("src"), Some(&text("leaf_symptom_a")));
        assert_eq!(arcs[0].get("src"), arcs[0].get("dst"));
        Ok(())
    }

    #[test]
    fn independent_entries_and_single_symptom() {
        let (mut index, _) = chain();
        index.dir_edges = vec![call(0, 2), call(1, 2), call(2, 3)];
        let ledger: Vec<_> = index.slices[..2].iter().map(bug).collect();
        let result = origin::chokepoints(&index, &Model::new(&ledger), &ledger, 10);
        let cluster = &rows(&result, "chokepoints")[0];
        assert_eq!(cluster.get("lcd"), Some(&Value::Null));
        assert_eq!(rows(cluster, "targets").len(), 2);
        assert_eq!(rows(cluster, "dominator_frontier").len(), 1);
        let single = &ledger[..1];
        let result = origin::chokepoints(&index, &Model::new(single), single, 10);
        let cluster = &rows(&result, "chokepoints")[0];
        assert_eq!(
            cluster.get("lcd").and_then(|v| v.get("name")),
            Some(&text("root_origin"))
        );
    }

    #[test]
    fn weighted_cycle_and_parallel_condensation_edges() -> Result<(), String> {
        let (mut index, ledger) = chain();
        index.dir_edges = vec![
            call(0, 1),
            call(1, 2),
            DirEdge {
                weight: 0.25,
                ..call(2, 0)
            },
            call(1, 3),
            call(2, 3),
        ];
        let result = origin::chokepoints(&index, &Model::new(&ledger), &ledger, 10);
        let arcs = rows(&result, "fas_cycle_breakers");
        assert_eq!(arcs.len(), 1);
        assert_eq!(number(&arcs[0], "weight"), 0.25);
        let cluster = &rows(&result, "chokepoints")[0];
        assert_eq!(
            rows(cluster.get("lcd").ok_or("real LCD")?, "scc_members").len(),
            3
        );
        assert!(rows(cluster, "dominator_frontier").is_empty());
        Ok(())
    }

    #[test]
    fn backward_walk_reaches_shared_origin() -> Result<(), String> {
        let (index, ledger) = chain();
        let result = origin::origins(&index, &Model::new(&ledger), &ledger, 0.25, 30, 4);
        let ranked = rows(&result, "origins");
        let position = |name: &str| {
            ranked
                .iter()
                .position(|r| r.get("name") == Some(&text(name)))
                .ok_or("ranked slice")
        };
        let root = position("root_origin")?;
        assert!(number(&ranked[root], "counterfactual_delta") > 0.0);
        for leaf in ["leaf_symptom_a", "leaf_symptom_b"] {
            let symptom = position(leaf)?;
            assert!(root < symptom);
            assert!(number(&ranked[root], "ppr_score") > number(&ranked[symptom], "ppr_score"));
        }
        let mass: f64 = ranked.iter().map(|r| number(r, "ppr_score")).sum();
        assert!((mass - 1.0).abs() < 1e-6);
        Ok(())
    }

    #[test]
    fn deepest_common_dominator_and_feedback_arc() {
        let (mut index, ledger) = chain();
        let model = Model::new(&ledger);
        let result = origin::chokepoints(&index, &model, &ledger, 10);
        assert!(rows(&result, "chokepoints").iter().any(|r| {
            r.get("lcd").and_then(|lcd| lcd.get("name")) == Some(&text("mid_helper"))
                && rows(r, "dominator_frontier").is_empty()
        }));
        assert!(rows(&result, "fas_cycle_breakers").is_empty());

        index.dir_edges.push(DirEdge {
            weight: 0.5,
            ..call(1, 0)
        });
        let cyclic = origin::chokepoints(&index, &model, &ledger, 10);
        let arcs = rows(&cyclic, "fas_cycle_breakers");
        assert_eq!(arcs.len(), 1);
        let src = arcs[0].get("src").and_then(Value::as_str);
        let dst = arcs[0].get("dst").and_then(Value::as_str);
        assert_eq!((src, dst), (Some("mid_helper"), Some("root_origin")));
    }

    #[test]
    fn enum_drift_survives_without_a_causal_chain() -> Result<(), String> {
        let (mut index, _) = graph::build(vec![syntax::parse(
            "db",
            "src/lib.rs",
            r#"
            enum Mode { Ready, Closed }
            fn first(m: Mode) { match m { Mode::Ready => run(), Mode::Closed => stop() } }
            fn second(m: Mode, code: u8) { match m { Mode::Ready => run(), Mode::Closed => match code { 0 => run(), _ => stop() } } }
            "#,
        )])?;
        let edge = index
            .dir_edges
            .iter()
            .find(|e| e.kind == DirEdgeKind::MatchesEnum)
            .ok_or("shared enum edge")?
            .clone();
        let check = origin::sheaf_check(&index, 10);
        let domain = rows(&check, "domains")
            .iter()
            .find(|d| d.get("kind") == Some(&text("Enum")))
            .ok_or("enum domain")?;
        assert_eq!(number(domain, "energy"), 1.0);
        assert_eq!(rows(domain, "sections").len(), 2);

        let ledger: Vec<_> = index.slices.iter().map(bug).collect();
        let model = Model::new(&ledger);
        // The real one-way edge must not dominate. A reverse edge must not
        // create an SCC or a feedback arc either.
        for reciprocal in [false, true] {
            if reciprocal {
                index.dir_edges.push(DirEdge {
                    src: edge.dst,
                    dst: edge.src,
                    ..edge
                });
            }
            let result = origin::chokepoints(&index, &model, &ledger, 10);
            assert!(rows(&result, "fas_cycle_breakers").is_empty());
            let clusters = rows(&result, "chokepoints");
            assert_eq!(clusters.len(), 2);
            for cluster in clusters {
                let lcd = cluster.get("lcd").ok_or("individual dominator")?;
                assert_eq!(rows(lcd, "scc_members"), rows(cluster, "symptoms"));
                assert_eq!(rows(cluster, "symptoms").len(), 1);
            }
        }
        Ok(())
    }

    #[test]
    fn transaction_error_path_prevents_gluing() -> Result<(), String> {
        for (source, split) in [
            (TX.to_owned(), true),
            (
                TX.replace("persist()?;", "persist();")
                    .replace("if !self.in_tx { return Err(Error::Closed); }", ""),
                false,
            ),
        ] {
            let (index, _) = graph::build(vec![syntax::parse("db", "src/lib.rs", &source)])?;
            let result = origin::sheaf_check(&index, 100);
            let domain = rows(&result, "domains")
                .iter()
                .find(|r| {
                    r.get("label")
                        .and_then(Value::as_str)
                        .is_some_and(|s| s.contains("in_tx"))
                })
                .ok_or("shared in_tx domain")?;
            let size: usize = rows(domain, "sections")
                .iter()
                .map(|s| rows(s, "members").len())
                .sum();
            assert_eq!(domain.get("h1_nonzero"), Some(&of(&(size >= 3))));
            if split {
                assert!(number(domain, "energy") > 0.0);
                assert!(matches!(
                    domain.get("recommendation").and_then(Value::as_str),
                    Some("linear-guard" | "enum-state")
                ));
            } else {
                assert_eq!(number(domain, "energy"), 0.0);
            }
        }
        Ok(())
    }

    #[test]
    fn section_energy_counts_edges_independently_of_cycles() {
        let (mut index, _) = chain();
        for (size, split, energy) in [(2, true, 2.0), (3, true, 4.0), (3, false, 0.0)] {
            index.sheaf_domains = vec![SheafDomain {
                kind: SheafDomainKind::NearClone,
                label: "clone".into(),
                members: (0..size)
                    .map(|slice| SheafMember {
                        slice,
                        sig: InvariantSig {
                            writes_flag: split && slice == 0,
                            holds_lock: split && slice == 0,
                            resets_on_err: true,
                            exhaustive_enum_arms: true,
                        },
                    })
                    .collect(),
            }];
            let result = origin::sheaf_check(&index, 1);
            let domain = &rows(&result, "domains")[0];
            assert_eq!(number(domain, "energy"), energy);
            assert_eq!(domain.get("h1_nonzero"), Some(&of(&(size >= 3))));
            assert_eq!(
                domain.get("recommendation"),
                Some(&text("single-canonical-fn"))
            );
            if split {
                let discrepancy = &rows(domain, "discrepancies")[0];
                assert_eq!(number(discrepancy, "delta_e"), 2.0);
                assert_eq!(number(discrepancy, "edge_count"), crate::targets::count_score(size - 1));
            }
        }
    }

    #[test]
    fn alternate_entry_limits_deletion_and_creates_frontier() -> Result<(), String> {
        let (mut index, _) = chain();
        index.dir_edges.push(call(0, 3));
        let ledger = vec![bug(&index.slices[1]), bug(&index.slices[2])];
        let model = Model::new(&ledger);
        let result = origin::chokepoints(&index, &model, &ledger, 10);
        let cluster = &rows(&result, "chokepoints")[0];
        assert_eq!(
            cluster.get("lcd").and_then(|v| v.get("name")),
            Some(&text("mid_helper"))
        );
        let frontier = rows(cluster, "dominator_frontier");
        assert_eq!(frontier.len(), 1);
        assert_eq!(frontier[0].get("name"), Some(&text("leaf_symptom_b")));

        let both = vec![bug(&index.slices[2]), bug(&index.slices[3])];
        let result = origin::origins(&index, &Model::new(&both), &both, 0.25, 30, 4);
        let mid = rows(&result, "origins")
            .iter()
            .find(|v| v.get("name") == Some(&text("mid_helper")))
            .ok_or("mid")?;
        assert_eq!(number(mid, "downstream_affected"), 1.0);
        assert_eq!(number(mid, "counterfactual_delta"), 0.5);
        Ok(())
    }

    #[test]
    fn cover_resource_extremes() {
        let (index, ledger) = chain();
        let model = Model::new(&ledger);
        for (budget, workers) in [(0, usize::MAX), (usize::MAX, 0)] {
            let plan = origin::cover(&index, &model, &ledger, budget, workers);
            assert!(rows(&plan, "bundles").is_empty());
            assert_eq!(number(&plan, "total_coverage_ratio"), 0.0);
        }
        let plan = origin::cover(&index, &model, &ledger, usize::MAX, usize::MAX);
        assert_eq!(number(&plan, "total_coverage_ratio"), 1.0);
        assert_eq!(rows(&plan, "bundles").len(), 1);
    }

    #[test]
    fn cover_compares_absolute_gain_with_gain_per_cost() {
        let (mut index, _) = chain();
        index.dir_edges = vec![call(0, 2), call(0, 3)];
        index.slices[0].line_end = 201;
        let ledger: Vec<_> = index.slices[1..].iter().map(bug).collect();
        let model = Model::new(&ledger);
        // One slot favors fixing both leaves at the expensive common origin.
        let single = origin::cover(&index, &model, &ledger, 3, 1);
        let first = &rows(&single, "bundles")[0];
        assert_eq!(first.get("target_name"), Some(&text("root_origin")));
        assert_eq!(number(first, "cost"), 3.0);
        assert_eq!(number(first, "covered_count"), 2.0);
        // With three slots, the same budget buys all three individual fixes.
        let parallel = origin::cover(&index, &model, &ledger, 3, 3);
        assert_eq!(rows(&parallel, "bundles").len(), 3);
        assert_eq!(number(&parallel, "total_coverage_ratio"), 1.0);
    }

    #[test]
    fn a_cycle_reserves_even_the_nonrepresentative_file() {
        let (mut index, _) = chain();
        index.dir_edges = vec![call(0, 1), call(1, 0)];
        index.slices[2].path = index.slices[1].path.clone();
        let ledger: Vec<_> = index.slices.iter().map(bug).collect();
        let result = origin::cover(&index, &Model::new(&ledger), &ledger, 4, 4);
        let picks = rows(&result, "bundles");
        assert_eq!(picks.len(), 2);
        assert_eq!(rows(&picks[0], "files").len(), 2);
        assert_eq!(number(&result, "total_coverage_ratio"), 0.75);
        assert_eq!(result.get("all_files_disjoint"), Some(&of(&true)));
    }

    #[test]
    fn cover_rejects_conflicting_files_even_with_spare_budget() -> Result<(), String> {
        let (mut index, _) = chain();
        index.dir_edges.clear();
        index.slices.truncate(3);
        index.slices[1].path = index.slices[0].path.clone();
        let ledger: Vec<_> = index.slices.iter().map(bug).collect();
        let result = origin::cover(&index, &Model::new(&ledger), &ledger, 10, 3);
        let bundles = rows(&result, "bundles");
        assert_eq!(result.get("all_files_disjoint"), Some(&of(&true)));
        assert_eq!(bundles.len(), 2);
        let mut files = BTreeSet::new();
        for bundle in bundles {
            assert!(number(bundle, "marginal_gain") > 0.0);
            assert!(!rows(bundle, "files").is_empty());
            for path in rows(bundle, "files") {
                assert!(files.insert(path.as_str().ok_or("file path")?));
            }
        }
        // At most two of three identical-risk isolated targets can be edited.
        assert!((number(&result, "total_coverage_ratio") - 2.0 / 3.0).abs() < 1e-6);
        Ok(())
    }
}
