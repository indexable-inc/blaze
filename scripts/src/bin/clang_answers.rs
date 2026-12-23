//! clang_answers: fills tools/pins/answers/clang.json, what the pinned clang answers to the compiler
//! probes a wasm build script makes (`DOC` below says what it does and takes).
//!
//!     blaze run -q -p scripts --bin clang_answers -- '{"shelf": "/Users/me/.blaze/toolchain/clang/5d31…", "sdk": "/Library/Developer/CommandLineTools/SDKs/MacOSX27.2.sdk", "table": "tools/pins/answers/clang.json", "work": "/tmp/clang-answers", "deadline_secs": 60}'

#![forbid(unsafe_code)]

const DOC: &str = r#"clang_answers: answers every PENDING row of tools/pins/answers/clang.json with the shelf's clang.

    blaze run -q -p scripts --bin clang_answers -- '{"shelf": PATH, "sdk": PATH, "table": "tools/pins/answers/clang.json", "work": PATH, "deadline_secs": 60}'

`shelf` is the unpacked clang shelf (`<home>/.blaze/toolchain/clang/<archive sha256>`): its
folder's name is the `clang` of the rows it answers, and a row of another clang is left as it is.
`sdk` is the SDK folder `$SDKROOT` stands for. `work` is an empty folder (made when missing): row
n runs in `work/n`, which is `$OUT_DIR`. `deadline_secs` bounds each run; a run past it fails
the script naming the row.

Each PENDING row runs `env -i <its env> <shelf>/bin/clang-23 [--driver-mode=g++ for c++]
-fintegrated-cc1 --no-default-config <its args> [-isysroot <sdk> when the args name no sysroot]`,
the prefix and the sysroot as blaze-proc-macro native_c's ShelfClang runs every object, with
each of the row's `files` written from `sources` (checked by sha256) and stdin empty. A path
placeholder `$IN<n><ext>` (a file the probe reads, its content in `files`) or `$OUT<n><ext>` (a
path it writes) is `work/n/in<n><ext>` or `work/n/out<n><ext>`. Its exit status, stdout and
stderr become the row's `answer`, each placeholder's path spelled as the placeholder, `work/n`
`$OUT_DIR` and the SDK `$SDKROOT`; an answer that still names the shelf, the work folder or the SDK fails the script
(the table holds no machine path). The table is written back in place, sorted as it was.

The JSON is inline, a file's path, or `-` for stdin.
"#;

use std::{path::Path, time::Duration};

use blaze_script::{
    Map, Put, Value, expect, fail,
    input::{self, Fields, Input, InputError},
    json, os_error, run_within,
};

#[path = "thirdparty/atomic.rs"]
mod atomic;
#[path = "thirdparty/lock.rs"]
mod lock;

const SCRIPT: &str = "clang_answers";
/// The one form of the table this script reads and writes.
const FORM: u64 = 1;
/// The shelf's compiler (tools/pins/clang.json, blaze-build-script `toolchain::SHELF_MEMBERS`).
const CLANG: &str = "bin/clang-23";

/// The input (`blaze_script::input`: an unknown field is refused naming it), every field
/// required but `sdk`.
#[derive(Debug, PartialEq)]
struct Given {
    shelf: String,
    sdk: Option<String>,
    table: String,
    work: String,
    deadline: Duration,
}

impl Input for Given {
    const FIELDS: &'static [&'static str] = &["shelf", "sdk", "table", "work", "deadline_secs"];

    fn parse(f: &Fields<'_>) -> Result<Given, InputError> {
        let text_of = |name: &str| -> Result<String, InputError> {
            let it = f.str(name, None)?;
            if it.is_empty() {
                return Err(InputError(format!("{} is a non-empty string", f.at(name))));
            }
            Ok(it)
        };
        let secs = f.int("deadline_secs", None)?;
        if !(1..=3600).contains(&secs) {
            return Err(InputError(format!("{} is a whole number of seconds from 1 to 3600, not {secs}", f.at("deadline_secs"))));
        }
        let shelf = text_of("shelf")?;
        // env treats every operand containing '=' before the command as an assignment.
        if shelf.contains('=') {
            return Err(InputError(format!("{} cannot contain '=' when launching through env", f.at("shelf"))));
        }
        if !Path::new(&shelf).is_absolute() {
            return Err(InputError(format!("{} is an absolute path, not {shelf}", f.at("shelf"))));
        }
        let sdk = f.str_or_null("sdk")?.filter(|it| !it.is_empty());
        if let Some(sdk) = &sdk {
            if !Path::new(sdk).is_absolute() {
                return Err(InputError(format!("{} is an absolute path, not {sdk}", f.at("sdk"))));
            }
        }
        Ok(Given { shelf, sdk, table: text_of("table")?, work: text_of("work")?, deadline: Duration::from_secs(secs.unsigned_abs()) })
    }
}

/// `hex` of `bytes`, lowercase.
fn hex(bytes: &[u8]) -> String {
    blaze_hex::Hex(bytes).to_string()
}

/// A row's string field, or the script fails naming the row and the field.
fn row_text<'r>(row: &'r Map, at: usize, name: &str) -> &'r str {
    row.get(name).and_then(Value::as_str).unwrap_or_else(|| fail(SCRIPT, &format!("rows[{at}].{name} is a string")))
}

/// A row's map of strings to strings (`env`, `files`), in the table's order.
fn row_pairs<'r>(row: &'r Map, at: usize, name: &str) -> Vec<(&'r str, &'r str)> {
    let Some(Value::Map(map)) = row.get(name) else { fail(SCRIPT, &format!("rows[{at}].{name} is an object")) };
    map.iter()
        .map(|(key, value)| {
            (key, value.as_str().unwrap_or_else(|| fail(SCRIPT, &format!("rows[{at}].{name}.{key} is a string"))))
        })
        .collect()
}

/// A row's path placeholder (blaze-build-script c_tasks_probe.rs `INPUT`, `OUTPUT`): `$IN<n><ext>`
/// is the n-th file under `$OUT_DIR` the probe reads (its content is in `files`), `$OUT<n><ext>`
/// the n-th path under it the probe names that holds no file (what it writes); `<ext>` is the
/// name's extension, which tells clang the language. The host name is `<work>/<row>/in<n><ext>`
/// or `out<n><ext>`. `None` for any other text (`$OUT_DIR` among them).
fn placeholder(text: &str) -> Option<String> {
    let (head, rest) = match (text.strip_prefix("$IN"), text.strip_prefix("$OUT")) {
        (Some(rest), _) => ("in", rest),
        (None, Some(rest)) => ("out", rest),
        (None, None) => return None,
    };
    let ext = rest.trim_start_matches(|c: char| c.is_ascii_digit());
    if ext.len() == rest.len() {
        return None;
    }
    if !ext.is_empty() {
        let suffix = ext.strip_prefix('.')?;
        if suffix.is_empty() || !suffix.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'+' | b'_' | b'-')) {
            return None;
        }
    }
    Some(format!("{head}{rest}"))
}

/// `text` with the guest spellings put back for the machine's paths: each placeholder's host
/// path first (longest first, so no path is spelled by a shorter one inside it), then the
/// folders.
fn to_guest(text: &str, paths: &[(String, String)], out_dir: &str, sdk: Option<&str>) -> String {
    let mut text = text.to_owned();
    for (spelled, host) in paths {
        text = text.replace(host.as_str(), spelled);
    }
    let text = text.replace(out_dir, "$OUT_DIR");
    match sdk {
        Some(sdk) => text.replace(sdk, "$SDKROOT"),
        None => text,
    }
}

/// An argument with the machine's paths for the guest spellings: a placeholder argument is its
/// host path whole.
fn to_host(text: &str, paths: &[(String, String)], out_dir: &str, sdk: Option<&str>) -> String {
    if let Some((_, host)) = paths.iter().find(|(spelled, _)| spelled == text) {
        return host.clone();
    }
    let text = text.replace("$OUT_DIR", out_dir);
    match sdk {
        Some(sdk) => text.replace("$SDKROOT", sdk),
        None => text,
    }
}

fn answer(given: &Given, sources: &Map, row: &Map, at: usize) -> Value {
    let program = row_text(row, at, "program");
    let driver_cxx = match program.rsplit('/').next().unwrap_or(program) {
        "cc" | "clang" | "gcc" => false,
        "c++" | "clang++" | "g++" => true,
        other => fail(SCRIPT, &format!("rows[{at}].program `{other}` is not a C or C++ compiler name")),
    };
    let Some(Value::List(args)) = row.get("args") else { fail(SCRIPT, &format!("rows[{at}].args is a list")) };
    let args: Vec<&str> = args
        .iter()
        .map(|arg| arg.as_str().unwrap_or_else(|| fail(SCRIPT, &format!("rows[{at}].args holds strings"))))
        .collect();
    // The child runs inside this directory, so relative paths would resolve twice.
    let work = std::path::absolute(&given.work).unwrap_or_else(|e| fail(SCRIPT, &os_error(&e, &given.work)));
    let work = work.to_str().unwrap_or_else(|| fail(SCRIPT, "work path is not UTF-8"));
    let dir = Path::new(work).join(at.to_string());
    let out_dir = dir.to_str().unwrap_or_else(|| fail(SCRIPT, "row path is not UTF-8")).to_owned();
    std::fs::create_dir_all(&given.work).unwrap_or_else(|e| fail(SCRIPT, &os_error(&e, &given.work)));
    std::fs::create_dir(&dir).unwrap_or_else(|e| fail(SCRIPT, &os_error(&e, &out_dir)));
    // Every placeholder the row names, with its host path, longest host path first.
    let mut paths: Vec<(String, String)> = Vec::new();
    for spelled in args.iter().copied().chain(row_pairs(row, at, "files").into_iter().map(|(guest, _)| guest)) {
        if let Some(name) = placeholder(spelled) {
            paths.push((spelled.to_owned(), format!("{out_dir}/{name}")));
        }
    }
    paths.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then_with(|| a.0.cmp(&b.0)));
    paths.dedup();
    for (guest, digest) in row_pairs(row, at, "files") {
        let Some(Value::Text(text)) = sources.get(digest) else {
            fail(SCRIPT, &format!("rows[{at}].files names {digest}, which `sources` lacks"))
        };
        if hex(&blaze_sha256::digest(text.as_str().as_bytes())) != digest {
            fail(SCRIPT, &format!("sources.{digest} is not the text of that sha256"));
        }
        if !guest.starts_with("$IN") || placeholder(guest).is_none() {
            fail(SCRIPT, &format!("rows[{at}].files names {guest}, not an input placeholder `$IN<n><ext>`"));
        }
        let host = to_host(guest, &paths, &out_dir, given.sdk.as_deref());
        if let Err(e) = std::fs::write(&host, text.as_str()) {
            fail(SCRIPT, &os_error(&e, &host));
        }
    }
    let clang = format!("{}/{CLANG}", given.shelf.trim_end_matches('/'));
    let mut argv: Vec<String> = vec!["/usr/bin/env".to_owned(), "-i".to_owned()];
    for (name, value) in row_pairs(row, at, "env") {
        if name.is_empty() || name.starts_with('-') || name.contains('=') {
            fail(SCRIPT, &format!("rows[{at}].env has invalid name {name:?}"));
        }
        argv.push(format!("{name}={}", to_host(value, &paths, &out_dir, given.sdk.as_deref())));
    }
    argv.push(clang);
    if driver_cxx {
        argv.push("--driver-mode=g++".to_owned());
    }
    argv.push("-fintegrated-cc1".to_owned());
    argv.push("--no-default-config".to_owned());
    argv.extend(args.iter().map(|arg| to_host(arg, &paths, &out_dir, given.sdk.as_deref())));
    if let Some(sdk) = given.sdk.as_deref() {
        if !args.iter().any(|arg| arg.starts_with("-isysroot") || arg.starts_with("--sysroot")) {
            argv.push("-isysroot".to_owned());
            argv.push(sdk.to_owned());
        }
    }
    let argv: Vec<&str> = argv.iter().map(String::as_str).collect();
    let ran = match run_within(&argv, Path::new(&out_dir), given.deadline) {
        Ok(Some(ran)) => ran,
        Ok(None) => fail(SCRIPT, &format!("rows[{at}] ran past {}s: {}", given.deadline.as_secs(), argv.join(" "))),
        Err(why) => fail(SCRIPT, &format!("rows[{at}]: {why}")),
    };
    // A probe can legitimately fail (e.g. an unsupported flag). A signal or
    // env's own launch failure is never an answer from the pinned compiler.
    if ran.status < 0 || matches!(ran.status, 125..=127) {
        fail(SCRIPT, &format!("rows[{at}]: {CLANG} probe failed with status {}: {}", ran.status, ran.err().trim()));
    }
    let guest_output = |name: &str, bytes: &[u8]| {
        let text = std::str::from_utf8(bytes).unwrap_or_else(|e| fail(SCRIPT, &format!("rows[{at}].{name}: {e}")));
        to_guest(text, &paths, &out_dir, given.sdk.as_deref())
    };
    let (stdout, stderr) = (guest_output("stdout", &ran.stdout), guest_output("stderr", &ran.stderr));
    for (name, text) in [("stdout", &stdout), ("stderr", &stderr)] {
        for (what, path) in [("the shelf", given.shelf.as_str()), ("the work folder", work)] {
            if text.contains(path) {
                fail(SCRIPT, &format!("rows[{at}]'s {name} names {what} ({path}), a machine path the table may not hold"));
            }
        }
    }
    json!({"code": ran.status, "stdout": stdout, "stderr": stderr})
}

/// The table as written: serde_json's two-space pretty form (no float is in it; every key in
/// the order read) and a newline, the bytes the checked-in tools/pins/answers/clang.json is.
fn written(table: &Value) -> String {
    let mut out = json::to_string_pretty(table);
    out.push('\n');
    out
}

fn selftest() {
    let script = "clang_answers selftest";
    let good = r#"{"shelf": "/s/aa", "table": "t.json", "work": "/w", "deadline_secs": 60}"#;
    let given = input::of::<Given>(&json::parse(good).unwrap_or_else(|e| fail(script, &e.to_string())), "");
    expect(SCRIPT, given.as_ref().is_ok_and(|it| it.sdk.is_none() && it.deadline == Duration::from_secs(60)), &format!("a good input: {given:?}"));
    let extra = r#"{"shelf": "/s/aa", "table": "t.json", "work": "/w", "deadline_secs": 60, "sdkk": "/x"}"#;
    let said = input::of::<Given>(&json::parse(extra).unwrap_or_else(|e| fail(script, &e.to_string())), "");
    expect(SCRIPT, said.as_ref().is_err_and(|e| e.0.starts_with("no field sdkk ")), &format!("an unknown field is refused naming it: {said:?}"));
    let table = r#"{"form": 1, "sources": {}, "rows": [{"clang": "c", "args": ["-E", "$IN0.c"], "answer": {"code": 0, "stdout": "a\tb\u0001é", "stderr": ""}}], "empty": []}"#;
    let parsed = json::parse(table).unwrap_or_else(|e| fail(script, &e.to_string()));
    let want = "{\n  \"form\": 1,\n  \"sources\": {},\n  \"rows\": [\n    {\n      \"clang\": \"c\",\n      \"args\": [\n        \"-E\",\n        \"$IN0.c\"\n      ],\n      \"answer\": {\n        \"code\": 0,\n        \"stdout\": \"a\\tb\\u0001é\",\n        \"stderr\": \"\"\n      }\n    }\n  ],\n  \"empty\": []\n}\n";
    expect(SCRIPT, written(&parsed) == want, &format!("the table is written as serde_json wrote it: {:?}", written(&parsed)));
    println!("{SCRIPT} selftest: ok");
}

fn main() {
    let args: Vec<String> = std::env::args_os()
        .skip(1)
        .map(|arg| arg.into_string().unwrap_or_else(|bad| blaze_script::fail(SCRIPT, &format!("argument is not UTF-8: {bad:?}")))).collect();
    let one = match args.as_slice() {
        [one] if one == "selftest" => return selftest(),
        [one] => one,
        _ => {
            eprint!("{DOC}");
            std::process::exit(2)
        }
    };
    let given = input::parse::<Given>(one, SCRIPT);
    let clang = Path::new(&given.shelf).file_name().and_then(|it| it.to_str())
        .unwrap_or_else(|| fail(SCRIPT, &format!("invalid shelf path {:?}", given.shelf)));
    if clang.len() != 64 || !clang.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) {
        fail(SCRIPT, &format!("the shelf's folder is named by its archive's sha256, not `{clang}`"));
    }
    let table_dir = Path::new(&given.table).parent().unwrap_or_else(|| fail(SCRIPT, "table must name a file"));
    let _guard = lock::directory(table_dir).unwrap_or_else(|e| fail(SCRIPT, &format!("locking {}: {e}", table_dir.display())));
    let text = std::fs::read_to_string(&given.table).unwrap_or_else(|e| fail(SCRIPT, &os_error(&e, &given.table)));
    // Strict: a key given twice or an integer past u64 is refused (the checked-in table has
    // neither).
    let mut table: Value = json::parse(&text).unwrap_or_else(|e| fail(SCRIPT, &format!("{} is not JSON: {e}", given.table)));
    if table.get("form").and_then(Value::as_u64) != Some(FORM) {
        fail(SCRIPT, &format!("{} is not form {FORM}", given.table));
    }
    let Some(sources) = table.get("sources").cloned().and_then(Value::into_map) else {
        fail(SCRIPT, &format!("{} has no `sources` object", given.table))
    };
    let Some(Value::List(rows)) = table.get_mut("rows") else { fail(SCRIPT, &format!("{} has no `rows` list", given.table)) };
    let (mut answered, mut others, mut kept) = (0usize, 0usize, 0usize);
    for (at, row) in rows.iter_mut().enumerate() {
        let Value::Map(row) = row else { fail(SCRIPT, &format!("rows[{at}] is an object")) };
        if row_text(row, at, "clang") != clang {
            others += 1;
            continue;
        }
        match row.get("answer") {
            Some(Value::Map(answer)) => {
                if answer.get("code").and_then(Value::as_u64).map_or(true, |code| code > 255)
                    || answer.get("stdout").and_then(Value::as_str).is_none()
                    || answer.get("stderr").and_then(Value::as_str).is_none()
                {
                    fail(SCRIPT, &format!("rows[{at}].answer requires an exit code and string stdout and stderr"));
                }
                kept += 1;
                continue;
            }
            Some(Value::Text(text)) if text.as_str() == "PENDING" => {}
            Some(Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                | Value::Text(_) | Value::Bytes(_) | Value::List(_))
            | None => fail(SCRIPT, &format!("rows[{at}].answer must be an object or PENDING")),
        }
        let answer = answer(&given, &sources, row, at);
        row.put("answer", answer);
        answered += 1;
    }
    if let Err(e) = atomic::write(Path::new(&given.table), written(&table).as_bytes()) {
        fail(SCRIPT, &os_error(&e, &given.table));
    }
    println!("{SCRIPT}: answered {answered} rows of clang {clang}; {kept} already answered; {others} of other clangs left");
}
