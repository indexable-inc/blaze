//! land: lands the current branch on `main` with a verified smoke quote, and waits for it.
//!
//! Replaces the deleted Python `.github/scripts/land.py` under Rule 101 (`no-python-dogfood-blaze`)
//! and Rule 42 (`scripts-take-typed-input`): one strict typed JSON object in, zero `cargo`/`rustc`
//! (verifies the smoke quote through `blaze run -q -p scripts --bin smoke --`).
//!
//!     blaze run -q -p scripts --bin land -- '{"what": "what the branch does", "smoke": "<empty directory outside the checkout>/quote.txt"}'
//!     blaze run -q -p scripts --bin land -- '{"follow": true}'
//!     blaze run -q -p scripts --bin land -- '{"follow": 1234}'
//!     blaze run -q -p scripts --bin land -- selftest

#![forbid(unsafe_code)]

use std::{
    fmt::Write as _,
    fs,
    io::Write as _,
    path::{Path, PathBuf},
    thread,
    time::{Duration, Instant},
};

use blaze_script::{
    Value, exit, expect, fail,
    input::{self, Fields, Input, InputError},
    json,
    pyjson::dumps,
    run_within, utc_now,
};

#[path = "thirdparty/atomic.rs"]
mod atomic;

const SCRIPT: &str = "land";
const REPO: &str = "indexable-inc/blaze";
const POLL: Duration = Duration::from_secs(20);
const GIVE_UP: Duration = Duration::from_secs(3 * 3600);
/// A `gh` call that fails this many times in a row (network, GitHub) ends the waiting.
const TRIES: u32 = 15;
const EXIT_PREFIX: &str = "land exit ";
const LEGACY_EXIT_PREFIX: &str = "land.py exit ";
/// Ceiling for one `blaze run -q -p scripts --bin smoke -- '{"verify": ...}'` check.
const VERIFY_TIMEOUT: Duration = Duration::from_secs(900);
/// Ceiling for one `git` or `gh` CLI call.
const CMD_TIMEOUT: Duration = Duration::from_secs(300);
#[cfg(unix)]
const KILL_TIMEOUT: Duration = Duration::from_secs(5);
const MAX_PR_NUMBER: u64 = 2_147_483_647;
const SMOKE_RUN: &str =
    r#"blaze run -q -p scripts --bin smoke -- '{"blaze": "<a release blaze built from this head>", "work": "<empty directory outside the checkout>"}'"#;
const QUOTE_START: &str = "<!-- smoke quote (land writes this) -->";
const LEGACY_QUOTE_START: &str = "<!-- smoke quote (land.py writes this) -->";
const QUOTE_END: &str = "<!-- end of the smoke quote -->";

const DOC: &str = r#"land: lands the current branch on main, and waits for it.

    blaze run -q -p scripts --bin land -- '{"what": "what the branch does", "smoke": "<empty directory outside the checkout>/quote.txt"}'
    blaze run -q -p scripts --bin land -- '{"follow": true}'
    blaze run -q -p scripts --bin land -- '{"follow": 1234}'
    blaze run -q -p scripts --bin land -- selftest

The input is one JSON object (inline, the path of a .json file, or `-` for standard input),
unknown fields refused (rule scripts-take-typed-input):

    what    what the branch does; the pull request is "Merge <branch>: <what>"
    smoke   the file holding the smoke quote (its first line `blaze-smoke 2`) that
            scripts/src/bin/smoke.rs printed for a release blaze built from this branch's head
    wait    follow the waiting until the merge (true); false leaves it running in the background
    follow  instead of landing: follow the waiting of this branch's pull request (true) or of
            pull request N (positive integer), starting it again if it is gone
"#;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Follow {
    No,
    Branch,
    Pr(u64),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Asked {
    what: String,
    smoke: String,
    wait: bool,
    follow: Follow,
}

impl Input for Asked {
    const FIELDS: &'static [&'static str] = &["what", "smoke", "wait", "follow"];

    fn parse(f: &Fields<'_>) -> Result<Self, InputError> {
        let what = f.str("what", Some(""))?;
        let smoke = f.str("smoke", Some(""))?;
        let wait = f.bool("wait", Some(true))?;
        let follow = match f.get("follow") {
            None | Some(Value::Bool(false)) => Follow::No,
            Some(Value::Bool(true)) => Follow::Branch,
            Some(Value::Int(n)) => match n.as_u64() {
                Some(num) if num > 0 && num <= MAX_PR_NUMBER => Follow::Pr(num),
                Some(_) | None => {
                    return Err(InputError(format!(
                        "{} is a positive 32-bit int or bool, not {}",
                        f.at("follow"),
                        dumps(&Value::Int(*n))
                    )));
                }
            },
            Some(other @ (Value::Null | Value::Float(_) | Value::Text(_) | Value::Bytes(_) | Value::List(_) | Value::Map(_))) => {
                return Err(InputError(format!(
                    "{} is a bool or positive int, not {}",
                    f.at("follow"),
                    dumps(other)
                )));
            }
        };
        let has_what = !what.is_empty();
        let has_follow = follow != Follow::No;
        if has_what == has_follow {
            return Err(InputError(
                "give `what` (to land) or `follow` (to follow a waiting), one of the two".to_owned(),
            ));
        }
        Ok(Self { what, smoke, wait, follow })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PrState {
    state: String,
    mergeable: String,
    url: String,
    base_ref_name: String,
    head_ref_name: String,
    body: String,
    head: String,
    head_tree: String,
    main: String,
    merge_commit_oid: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct RequiredCheck {
    name: String,
    bucket: String,
    link: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct OpenPr {
    number: u64,
    url: String,
    body: String,
    has_auto_merge: bool,
}

fn write_stdout_line(line: &str) {
    let mut out = std::io::stdout().lock();
    if let Err(e) = writeln!(out, "{line}").and_then(|()| out.flush()) {
        fail(SCRIPT, &format!("stdout: {e}"));
    }
}

fn write_stderr_line(line: &str) {
    let mut err = std::io::stderr().lock();
    if writeln!(err, "{line}").and_then(|()| err.flush()).is_err() {
        exit(1);
    }
}

fn tail_chars(text: &str, max_chars: usize) -> &str {
    let mut indices = text.char_indices().rev();
    match indices.nth(max_chars.saturating_sub(1)) {
        Some((byte_idx, _)) => text.get(byte_idx..).unwrap_or_else(|| fail(SCRIPT, "invalid UTF-8 tail boundary")),
        None => text,
    }
}

fn short_oid(oid: &str) -> &str {
    match oid.char_indices().nth(10) {
        Some((byte_idx, _)) => oid.get(..byte_idx).unwrap_or_else(|| fail(SCRIPT, "invalid object ID boundary")),
        None => oid,
    }
}

fn run_cmd(argv: &[&str], cwd: &Path) -> Result<(i32, String, String), String> {
    match run_within(argv, cwd, CMD_TIMEOUT)? {
        Some(ran) => Ok((ran.status, ran.out(), ran.err())),
        None => Err(format!("`{}` timed out after {} s", argv.join(" "), CMD_TIMEOUT.as_secs())),
    }
}

fn run_checked(argv: &[&str], cwd: &Path) -> String {
    match run_cmd(argv, cwd) {
        Ok((0, out, _)) => out.trim().to_owned(),
        Ok((_, out, err)) => {
            let detail = if err.trim().is_empty() { out.trim() } else { err.trim() };
            fail(SCRIPT, &format!("{} failed:\n{detail}", argv.join(" ")))
        }
        Err(why) => fail(SCRIPT, &why),
    }
}

fn gh(args: &[&str], cwd: &Path) -> Result<String, String> {
    let mut argv = vec!["gh"];
    argv.extend_from_slice(args);
    let (status, out, err) = run_cmd(&argv, cwd)?;
    if status != 0 {
        let detail = if err.trim().is_empty() { out.trim() } else { err.trim() };
        return Err(detail.to_owned());
    }
    Ok(out.trim().to_owned())
}

fn get_map_field<'a>(map: &'a blaze_script::Map, field: &str) -> Result<&'a blaze_script::Map, String> {
    map.get(field)
        .and_then(Value::as_map)
        .ok_or_else(|| format!("missing JSON object field `{field}`"))
}

fn get_map<'a>(val: &'a Value, field: &str) -> Result<&'a blaze_script::Map, String> {
    let Value::Map(map) = val else {
        return Err(format!("expected JSON object at `{field}`"));
    };
    get_map_field(map, field)
}

fn get_str<'a>(map: &'a blaze_script::Map, field: &str) -> Result<&'a str, String> {
    map.get(field)
        .and_then(Value::as_str)
        .ok_or_else(|| format!("missing JSON string field `{field}`"))
}

fn get_opt_str<'a>(map: &'a blaze_script::Map, field: &str) -> &'a str {
    map.get(field).and_then(Value::as_str).unwrap_or("")
}

fn get_u64(map: &blaze_script::Map, field: &str) -> Result<u64, String> {
    map.get(field)
        .and_then(Value::as_u64)
        .ok_or_else(|| format!("missing JSON integer field `{field}`"))
}

fn parse_pr_state(text: &str) -> Result<PrState, String> {
    let root = json::parse(text).map_err(|e| format!("invalid GraphQL JSON: {e}"))?;
    let data = get_map(&root, "data")?;
    let repo = get_map_field(data, "repository")?;
    let main_ref = get_map_field(repo, "main")?;
    let main_target = get_map_field(main_ref, "target")?;
    let main_oid = get_str(main_target, "oid")?.to_owned();

    let pr = get_map_field(repo, "pullRequest")?;
    let commits = get_map_field(pr, "commits")?;
    let node = commits.get("nodes").and_then(Value::as_list).and_then(|nodes| nodes.last())
        .ok_or_else(|| "pull request has no commits".to_owned())?;
    let head_commit = get_map(node, "commit")?;
    let head_oid = get_str(head_commit, "oid")?.to_owned();
    let head_tree_map = get_map_field(head_commit, "tree")?;
    let head_tree = get_str(head_tree_map, "oid")?.to_owned();

    let merge_commit_oid = pr.get("mergeCommit").and_then(Value::as_map)
        .and_then(|mc| mc.get("oid")).and_then(Value::as_str).map(str::to_owned);

    Ok(PrState {
        state: get_str(pr, "state")?.to_owned(),
        mergeable: get_opt_str(pr, "mergeable").to_owned(),
        url: get_str(pr, "url")?.to_owned(),
        base_ref_name: get_opt_str(pr, "baseRefName").to_owned(),
        head_ref_name: get_str(pr, "headRefName")?.to_owned(),
        body: get_opt_str(pr, "body").to_owned(),
        head: head_oid,
        head_tree,
        main: main_oid,
        merge_commit_oid,
    })
}

fn pr_state(number: u64, cwd: &Path) -> Result<PrState, String> {
    let query = concat!(
        r#"query($number: Int!) { repository(owner: "indexable-inc", name: "blaze") {"#,
        r#"  main: ref(qualifiedName: "refs/heads/main") { target { oid } }"#,
        r#"  pullRequest(number: $number) { state mergeable url baseRefName headRefName body"#,
        r#"    autoMergeRequest { enabledAt } mergeCommit { oid }"#,
        r#"    commits(last: 1) { nodes { commit { oid tree { oid } } } } } } }"#,
    );
    let q_arg = format!("query={query}");
    let n_arg = format!("number={number}");
    let out = gh(&["api", "graphql", "-f", &q_arg, "-F", &n_arg], cwd)?;
    parse_pr_state(&out)
}

fn parse_required_checks(text: &str) -> Result<Vec<RequiredCheck>, String> {
    let trimmed = text.trim();
    let parsed = json::parse(trimmed).map_err(|e| format!("invalid required-checks JSON: {e}"))?;
    let Some(items) = parsed.as_list() else {
        return Err("required-checks response is not a JSON array".to_owned());
    };
    let mut out = Vec::new();
    for item in items.iter() {
        let Value::Map(map) = item else {
            return Err("required-checks entry is not a JSON object".to_owned());
        };
        out.push(RequiredCheck {
            name: get_str(map, "name")?.to_owned(),
            bucket: get_str(map, "bucket")?.to_owned(),
            link: get_opt_str(map, "link").to_owned(),
        });
    }
    Ok(out)
}

fn required_checks(number: u64, cwd: &Path) -> Result<Vec<RequiredCheck>, String> {
    let num = number.to_string();
    // `gh pr checks` exits non-zero while checks fail (1) or are pending (8), while still printing
    // the JSON list to stdout; any transport/CLI error prints non-JSON or empty stdout with stderr.
    let (status, out, err) =
        run_cmd(&["gh", "pr", "checks", &num, "--repo", REPO, "--required", "--json", "name,bucket,link"], cwd)?;
    if !matches!(status, 0 | 1 | 8) || out.trim().is_empty() {
        let detail = err.trim();
        let why = if detail.is_empty() { "no output" } else { detail };
        return Err(format!("gh pr checks exited {status}: {why}"));
    }
    let checks = parse_required_checks(&out)?;
    if status != 0 && checks.iter().all(|c| c.bucket == "pass" || c.bucket == "skipping") {
        return Err(format!("gh pr checks exited {status} despite no pending or failed checks: {}", err.trim()));
    }
    Ok(checks)
}

fn refusal(why: &str) -> String {
    format!(
        "{SCRIPT}: refused: {why}\n\
         \x20\x20A merge carries the smoke quote of a release blaze built from its exact tree (rule proof-before-merge);\n\
         \x20\x20admin merges need the smoke quote too: rule 68. No flag skips it.\n\
         \x20\x20Run on the Mac or build VM: {SMOKE_RUN}\n\
         \x20\x20then: blaze run -q -p scripts --bin land -- '{{\"what\": \"...\", \"smoke\": \"<empty directory outside the checkout>/quote.txt\"}}'"
    )
}

/// Returns `None` when `quote` holds a smoke quote of `tree` whose verdict is `ok`,
/// else `Some(why)` as `scripts/src/bin/smoke.rs` reports it.
fn quote_refusal(quote: &str, tree: &str, cwd: &Path) -> Option<String> {
    let payload = json::object([(
        "verify",
        json::object([("quote", json::text(quote)), ("tree", json::text(tree))]),
    )]);
    let asked = json::to_string(&payload);
    let argv = ["blaze", "run", "-q", "-p", "scripts", "--bin", "smoke", "--", &asked];
    let ran = match run_within(&argv, cwd, VERIFY_TIMEOUT) {
        Ok(Some(ran)) => ran,
        Ok(None) => return Some(format!("`smoke` did not answer within {} s", VERIFY_TIMEOUT.as_secs())),
        Err(why) => return Some(format!("`smoke` could not run: {why}")),
    };
    let out = ran.out();
    let last_line = out.trim().lines().last();
    if ran.status == 0 && last_line == Some("ok") {
        return None;
    }
    if let (1, Some(line)) = (ran.status, last_line) {
        return Some(line.to_owned());
    }
    let err = ran.err();
    let detail = if err.trim().is_empty() { out.trim() } else { err.trim() };
    Some(format!("`smoke` exited {}: {}", ran.status, tail_chars(detail, 2000)))
}

/// Replaces the smoke section in `body` with `quote`, or appends a new section.
fn with_quote(body: &str, quote: &str) -> String {
    let section = format!("{QUOTE_START}\n```\n{}\n```\n{QUOTE_END}", quote.trim());
    for marker in [QUOTE_START, LEGACY_QUOTE_START] {
        let Some((before, rest)) = body.split_once(marker) else { continue };
        let Some((_, after)) = rest.split_once(QUOTE_END) else { continue };
        return format!("{before}{section}{after}");
    }
    format!("{}\n\n{section}\n", body.trim_end())
}

fn common_checkout_root(common_git_dir: &Path, fallback: &Path) -> PathBuf {
    if common_git_dir.file_name().and_then(|it| it.to_str()) == Some(".git") {
        return common_git_dir.parent().unwrap_or(fallback).to_path_buf();
    }
    fallback.to_path_buf()
}

fn waiter_files(number: u64, cwd: &Path) -> (PathBuf, PathBuf, PathBuf) {
    let raw_common = run_checked(&["git", "rev-parse", "--git-common-dir"], cwd);
    let common_path = PathBuf::from(&raw_common);
    let common_abs = if common_path.is_absolute() {
        common_path
    } else {
        cwd.join(common_path)
    };
    let common = fs::canonicalize(&common_abs).unwrap_or_else(|e| fail(SCRIPT, &format!("{}: {e}", common_abs.display())));
    let work_root = if cwd.join("scripts/src/bin/land.rs").is_file() {
        fs::canonicalize(cwd).unwrap_or_else(|e| fail(SCRIPT, &format!("{}: {e}", cwd.display())))
    } else {
        common_checkout_root(&common, cwd)
    };
    let dir = common.join("land");
    if let Err(e) = fs::create_dir_all(&dir) {
        fail(SCRIPT, &format!("could not create {}: {e}", dir.display()));
    }
    (dir.join(format!("pr-{number}.log")), dir.join(format!("pr-{number}.pid")), work_root)
}

fn alive(pid_file: &Path, cwd: &Path) -> Option<u32> {
    let text = match fs::read_to_string(pid_file) {
        Ok(text) => text,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return None,
        Err(e) => fail(SCRIPT, &format!("reading {}: {e}", pid_file.display())),
    };
    let pid = match text.trim().parse::<u32>() {
        Ok(pid) if pid > 0 => pid,
        Ok(_) | Err(_) => fail(SCRIPT, &format!("invalid PID in {}", pid_file.display())),
    };
    #[cfg(unix)]
    {
        let pid_str = pid.to_string();
        match run_within(&["kill", "-0", &pid_str], cwd, KILL_TIMEOUT) {
            Ok(Some(ran)) if ran.status == 0 => Some(pid),
            Ok(Some(ran)) if ran.status == 1 => None,
            Ok(Some(ran)) => fail(SCRIPT, &format!("checking waiter {pid}: kill exited {}", ran.status)),
            Ok(None) => fail(SCRIPT, &format!("checking waiter {pid} timed out")),
            Err(why) => fail(SCRIPT, &format!("checking waiter {pid}: {why}")),
        }
    }
    #[cfg(not(unix))]
    {
        let _ = cwd;
        None
    }
}

fn detach(number: u64, log_path: &Path, pid_path: &Path, work_root: &Path) {
    let num = number.to_string();
    let log_str = log_path.to_str().unwrap_or_else(|| fail(SCRIPT, &format!("log path is not UTF-8: {log_path:?}")));
    #[cfg(unix)]
    {
        // `nohup` ignores SIGHUP, `&` backgrounds the waiter, and `run_within` reaps the
        // short-lived `sh` parent immediately so the waiter is reparented cleanly with zero
        // zombie processes and zero `unsafe`. Invokes via `blaze run` so JIT runs work too.
        // Open the log before forking so a redirection failure reaches the caller.
        let launcher = r#"exec 3>>"$1" || exit 1; shift; nohup "$@" </dev/null >&3 2>&1 3>&- & printf '%s\n' "$!""#;
        let argv = [
            "sh",
            "-c",
            launcher,
            "land-detach",
            log_str,
            "blaze",
            "run",
            "-q",
            "-p",
            "scripts",
            "--bin",
            "land",
            "--",
            "--waiter",
            &num,
        ];
        let ran = match run_within(&argv, work_root, CMD_TIMEOUT) {
            Ok(Some(ran)) if ran.status == 0 => ran,
            Ok(Some(ran)) => {
                let err = ran.err();
                let out = ran.out();
                let detail = if err.trim().is_empty() { out.trim() } else { err.trim() };
                fail(SCRIPT, &format!("could not spawn waiter for PR #{number}: {detail}"));
            }
            Ok(None) => fail(SCRIPT, &format!("timed out spawning waiter for PR #{number}")),
            Err(why) => fail(SCRIPT, &format!("could not spawn waiter for PR #{number}: {why}")),
        };
        let pid_text = ran.out();
        let pid_trimmed = pid_text.trim();
        if !pid_trimmed.parse::<u32>().is_ok_and(|p| p > 0) {
            fail(SCRIPT, &format!("waiter launcher returned invalid PID `{pid_trimmed}`"));
        }
        if let Err(e) = atomic::write(pid_path, pid_trimmed.as_bytes()) {
            fail(SCRIPT, &format!("could not write {}: {e}", pid_path.display()));
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (num, log_str, pid_path, work_root);
        fail(SCRIPT, "background detached waiter is supported on Unix hosts only");
    }
}

fn has_exit_marker(text: &str) -> bool {
    text.lines().any(|line| line.starts_with(EXIT_PREFIX) || line.starts_with(LEGACY_EXIT_PREFIX))
}

fn parse_exit_marker(line: &str) -> Option<i32> {
    let rest = line.strip_prefix(EXIT_PREFIX).or_else(|| line.strip_prefix(LEGACY_EXIT_PREFIX))?;
    Some(rest.trim().parse::<i32>().unwrap_or_else(|e| fail(SCRIPT, &format!("invalid waiter outcome {line:?}: {e}"))))
}

fn start_waiter(number: u64, cwd: &Path) -> (PathBuf, PathBuf) {
    let (log_path, pid_path, work_root) = waiter_files(number, cwd);
    // A separate inode stays locked across PID replacement and log rotation.
    let lock_path = pid_path.with_extension("lock");
    let lock = fs::OpenOptions::new().write(true).create(true).truncate(false).open(&lock_path)
        .unwrap_or_else(|e| fail(SCRIPT, &format!("opening {}: {e}", lock_path.display())));
    lock.lock().unwrap_or_else(|e| fail(SCRIPT, &format!("locking {}: {e}", lock_path.display())));
    if alive(&pid_path, cwd).is_none() {
        let finished = match fs::read(&log_path) {
            Ok(bytes) => has_exit_marker(&String::from_utf8_lossy(&bytes)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
            Err(e) => fail(SCRIPT, &format!("reading {}: {e}", log_path.display())),
        };
        if finished {
            let mut old_name = log_path.as_os_str().to_os_string();
            old_name.push(".old");
            let old_path = PathBuf::from(old_name);
            if let Err(e) = fs::rename(&log_path, &old_path) {
                fail(SCRIPT, &format!("could not rotate {}: {e}", log_path.display()));
            }
        }
        detach(number, &log_path, &pid_path, &work_root);
    }
    (log_path, pid_path)
}

fn follow_waiter(number: u64, cwd: &Path) -> ! {
    let (log_path, pid_path) = start_waiter(number, cwd);
    write_stdout_line(&format!(
        "{SCRIPT}: waiting in the background; log {} (blaze run -q -p scripts --bin land -- '{{\"follow\": {number}}}' follows it again)",
        log_path.display()
    ));
    use std::io::{Read, Seek, SeekFrom};
    let mut position = 0u64;
    let mut idle = 0u32;
    let mut bytes = Vec::new();
    loop {
        // Retain a partial line and scan only newly appended bytes on each poll.
        let pending_len = bytes.len();
        let read = match fs::File::open(&log_path) {
            Ok(mut file) => {
                file.seek(SeekFrom::Start(position)).and_then(|_| file.read_to_end(&mut bytes))
                    .unwrap_or_else(|e| fail(SCRIPT, &format!("reading {}: {e}", log_path.display())))
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => 0,
            Err(e) => fail(SCRIPT, &format!("opening {}: {e}", log_path.display())),
        };
        // Keep offsets in file bytes even when lossy decoding replaces invalid UTF-8.
        let complete_len = bytes.iter().enumerate().skip(pending_len).rev()
            .find_map(|(idx, &byte)| (byte == b'\n').then_some(idx + 1))
            .unwrap_or(0);
        let complete_bytes = bytes.get(..complete_len)
            .unwrap_or_else(|| fail(SCRIPT, &format!("invalid line boundary in {}", log_path.display())));
        let complete = String::from_utf8_lossy(complete_bytes);
        let consumed = u64::try_from(read).unwrap_or_else(|e| fail(SCRIPT, &format!("log offset: {e}")));
        position = position.checked_add(consumed)
            .unwrap_or_else(|| fail(SCRIPT, &format!("log offset overflow in {}", log_path.display())));
        let had_new = !complete.is_empty();
        for line in complete.lines() {
            if let Some(code) = parse_exit_marker(line) {
                exit(code);
            }
            write_stdout_line(line);
        }
        if had_new {
            drop(bytes.drain(..complete_len));
        }
        if !had_new && alive(&pid_path, cwd).is_none() {
            idle += 1;
            if idle >= 3 {
                // Flush any trailing unterminated line before failing.
                let trailing = String::from_utf8_lossy(&bytes);
                let remainder = trailing.as_ref();
                if let Some(code) = parse_exit_marker(remainder) {
                    exit(code);
                }
                if !remainder.is_empty() {
                    write_stdout_line(remainder);
                }
                fail(
                    SCRIPT,
                    &format!(
                        "the waiting process ended without an outcome; see {}, then blaze run -q -p scripts --bin land -- '{{\"follow\": {number}}}'",
                        log_path.display()
                    ),
                );
            }
        } else {
            idle = 0;
        }
        thread::sleep(Duration::from_secs(1));
    }
}

fn wait_for_merge(number: u64, cwd: &Path) -> ! {
    let say = |line: &str| {
        write_stdout_line(&format!("{} {line}", utc_now()));
    };
    let end = |code: i32, line: &str| -> ! {
        say(line);
        write_stdout_line(&format!("{EXIT_PREFIX}{code}"));
        exit(code)
    };

    let mut said: Option<&str> = None;
    let mut asked = 0u32;
    let mut failures = 0u32;
    let start = Instant::now();
    let num = number.to_string();

    while start.elapsed() < GIVE_UP {
        let pr = match pr_state(number, cwd) {
            Ok(pr) => pr,
            Err(why) => {
                failures += 1;
                if failures >= TRIES {
                    end(1, &format!("{SCRIPT}: gh failed {TRIES} times in a row, last: {why}"));
                }
                thread::sleep(POLL);
                continue;
            }
        };
        if pr.state == "MERGED" {
            let oid = pr.merge_commit_oid.as_deref().map(short_oid).unwrap_or("unknown");
            end(0, &format!("merged: main is at {oid} or after it"));
        }
        if pr.state == "CLOSED" {
            end(1, &format!("{SCRIPT}: {} was closed", pr.url));
        }
        if !pr.base_ref_name.is_empty() && pr.base_ref_name != "main" {
            end(
                1,
                &format!(
                    "{SCRIPT}: {} targets `{}` instead of `main`; refusing to merge",
                    pr.url, pr.base_ref_name
                ),
            );
        }
        if asked > 0 {
            failures = 0;
            asked += 1;
            if asked > 3 {
                end(1, &format!("{SCRIPT}: {} was merged by `gh pr merge` and is still open; see it", pr.url));
            }
            thread::sleep(POLL);
            continue;
        }
        if pr.mergeable == "CONFLICTING" {
            end(
                1,
                &format!(
                    "{SCRIPT}: {} conflicts with main: merge origin/main into it, smoke it again, then run land again",
                    pr.head_ref_name
                ),
            );
        }
        let checks = match required_checks(number, cwd) {
            Ok(checks) => {
                failures = 0;
                checks
            }
            Err(why) => {
                failures += 1;
                if failures >= TRIES {
                    end(1, &format!("{SCRIPT}: gh pr checks failed {TRIES} times in a row, last: {why}"));
                }
                thread::sleep(POLL);
                continue;
            }
        };
        let failed: Vec<&RequiredCheck> = checks.iter().filter(|c| c.bucket == "fail" || c.bucket == "cancel").collect();
        if !failed.is_empty() {
            let mut msg = String::from("land: the pull request's checks failed, so it did not merge:");
            for c in failed {
                match write!(msg, "\n  {}: {}", c.name, c.link) {
                    Ok(()) | Err(_) => {}
                }
            }
            end(1, &msg);
        }
        if !checks.is_empty() && checks.iter().all(|c| c.bucket == "pass" || c.bucket == "skipping") {
            let check_behind = |main_oid: &str, head_oid: &str| {
                let compare_path = format!("repos/{REPO}/compare/{main_oid}...{head_oid}");
                gh(&["api", &compare_path, "--jq", ".behind_by"], cwd)
                    .and_then(|out| out.parse::<u64>().map_err(|e| format!("bad behind_by `{out}`: {e}")))
            };
            let behind = match check_behind(&pr.main, &pr.head) {
                Ok(n) => n,
                Err(why) => end(1, &format!("{SCRIPT}: could not compare {} with main: {why}", pr.head_ref_name)),
            };
            if behind > 0 {
                end(
                    1,
                    &refusal(&format!(
                        "main moved {behind} commit(s) past {}'s head after its smoke, so the merge's tree is not the quote's: git merge origin/main, build a release blaze of it, run the smoke on it, then land again",
                        pr.head_ref_name
                    )),
                );
            }
            if let Some(why) = quote_refusal(&pr.body, &pr.head_tree, cwd) {
                end(
                    1,
                    &refusal(&format!("the pull request's smoke quote, for head {}: {why}", short_oid(&pr.head))),
                );
            }
            // Re-sample main right after quote verification (which can take minutes) to narrow the race.
            let latest_pr = match pr_state(number, cwd) {
                Ok(latest) => latest,
                Err(why) => end(1, &format!("{SCRIPT}: could not re-read PR #{number} before merge: {why}")),
            };
            if latest_pr.state != "OPEN" {
                end(1, &refusal(&format!("pull request #{number} is now {}; not merging", latest_pr.state)));
            }
            if latest_pr.base_ref_name != "main" {
                end(
                    1,
                    &refusal(&format!(
                        "pull request #{number} was retargeted to `{}` during smoke verification; refusing to merge",
                        latest_pr.base_ref_name
                    )),
                );
            }
            if latest_pr.head != pr.head || latest_pr.body != pr.body {
                end(1, &refusal("pull request head or body changed during smoke verification; re-run land"));
            }
            let behind_after = match check_behind(&latest_pr.main, &latest_pr.head) {
                Ok(n) => n,
                Err(why) => end(1, &format!("{SCRIPT}: could not re-compare {} with main: {why}", pr.head_ref_name)),
            };
            if behind_after > 0 {
                end(
                    1,
                    &refusal(&format!(
                        "main moved {behind_after} commit(s) past {}'s head during smoke verification: git merge origin/main, build a release blaze of it, run the smoke on it, then land again",
                        pr.head_ref_name
                    )),
                );
            }
            match run_cmd(&["gh", "pr", "merge", &num, "--repo", REPO, "--merge", "--match-head-commit", &pr.head], cwd) {
                Ok((0, _, _)) => {}
                Ok((_, out, err)) => {
                    let detail = if err.trim().is_empty() { out.trim() } else { err.trim() };
                    end(1, &format!("{SCRIPT}: gh pr merge failed:\n{detail}"));
                }
                Err(why) => end(1, &format!("{SCRIPT}: gh pr merge failed:\n{why}")),
            }
            say(&format!("checks passed and the smoke quote holds for {}: merged", short_oid(&pr.head)));
            asked = 1;
            continue;
        }
        let now = "waiting for the pull request's checks";
        if said != Some(now) {
            say(now);
            said = Some(now);
        }
        thread::sleep(POLL);
    }
    end(
        1,
        &format!("{SCRIPT}: gave up waiting after {} hours; pull request #{number} did not merge", GIVE_UP.as_secs() / 3600),
    );
}

fn parse_first_pr_number(text: &str) -> Result<Option<u64>, String> {
    let parsed = json::parse(text).map_err(|e| format!("invalid PR list JSON: {e}"))?;
    let Some(list) = parsed.as_list() else {
        return Err("PR list response is not a JSON array".to_owned());
    };
    let Some(first) = list.first() else {
        return Ok(None);
    };
    let Value::Map(map) = first else {
        return Err("PR list entry is not a JSON object".to_owned());
    };
    Ok(Some(get_u64(map, "number")?))
}

fn parse_open_pr(text: &str) -> Result<Option<OpenPr>, String> {
    let parsed = json::parse(text).map_err(|e| format!("invalid open PR JSON: {e}"))?;
    let Some(list) = parsed.as_list() else {
        return Err("open PR response is not a JSON array".to_owned());
    };
    let Some(first) = list.first() else {
        return Ok(None);
    };
    let Value::Map(map) = first else {
        return Err("open PR entry is not a JSON object".to_owned());
    };
    let has_auto_merge = matches!(map.get("autoMergeRequest"), Some(Value::Map(_)));
    Ok(Some(OpenPr {
        number: get_u64(map, "number")?,
        url: get_str(map, "url")?.to_owned(),
        body: get_str(map, "body")?.to_owned(),
        has_auto_merge,
    }))
}

fn pr_number_from_url(url: &str) -> Result<u64, String> {
    url.trim()
        .trim_end_matches('/')
        .rsplit('/')
        .next()
        .ok_or_else(|| format!("malformed PR URL: `{url}`"))?
        .parse::<u64>()
        .map_err(|e| format!("could not parse PR number from `{url}`: {e}"))
}

fn land_branch(asked: &Asked, cwd: &Path) -> ! {
    match asked.follow {
        Follow::Pr(number) => follow_waiter(number, cwd),
        Follow::Branch => {
            let branch = run_checked(&["git", "rev-parse", "--abbrev-ref", "HEAD"], cwd);
            let out = run_checked(
                &["gh", "pr", "list", "--repo", REPO, "--base", "main", "--head", &branch, "--state", "all", "--limit", "1", "--json", "number"],
                cwd,
            );
            let number = match parse_first_pr_number(&out) {
                Ok(Some(num)) => num,
                Ok(None) => fail(SCRIPT, &format!("{branch} has no pull request")),
                Err(why) => fail(SCRIPT, &why),
            };
            follow_waiter(number, cwd)
        }
        Follow::No => {}
    }

    let branch = run_checked(&["git", "rev-parse", "--abbrev-ref", "HEAD"], cwd);
    if branch == "HEAD" || branch == "main" {
        fail(SCRIPT, "check out the lane's branch first; main moves only by merged pull requests");
    }
    if !run_checked(&["git", "status", "--porcelain", "--untracked-files=no"], cwd).is_empty() {
        fail(SCRIPT, "commit or drop the changes in the worktree first; only what is committed lands");
    }
    let head = run_checked(&["git", "rev-parse", "--verify", "HEAD^{commit}"], cwd);
    run_checked(&["git", "fetch", "-q", "origin", "refs/heads/main:refs/remotes/origin/main"], cwd);
    let main = run_checked(&["git", "rev-parse", "--verify", "refs/remotes/origin/main^{commit}"], cwd);
    if run_checked(&["git", "rev-list", &format!("{main}..{head}")], cwd).is_empty() {
        fail(SCRIPT, &format!("{branch} has nothing that main does not have"));
    }
    match run_cmd(&["git", "merge-base", "--is-ancestor", &main, &head], cwd) {
        Ok((0, _, _)) => {}
        Ok((1, _, _)) => {
            write_stderr_line(&refusal(&format!(
                "{branch} does not contain origin/main, so the merge's tree would be one nothing ran on: git merge origin/main, build a release blaze of the result, run the smoke on it, then land again"
            )));
            exit(1);
        }
        Ok((status, _, err)) => fail(SCRIPT, &format!("git merge-base exited {status}: {}", err.trim())),
        Err(why) => fail(SCRIPT, &why),
    }
    if asked.smoke.is_empty() {
        write_stderr_line(&refusal("no `smoke` file was given"));
        exit(1);
    }
    let quote = match fs::read_to_string(&asked.smoke) {
        Ok(text) => text,
        Err(e) => {
            write_stderr_line(&refusal(&format!("the smoke file: {e}")));
            exit(1);
        }
    };
    let head_tree = run_checked(&["git", "rev-parse", &format!("{head}^{{tree}}")], cwd);
    if let Some(why) = quote_refusal(&quote, &head_tree, cwd) {
        write_stderr_line(&refusal(&format!("{}: {why}", asked.smoke)));
        exit(1);
    }

    let open_json = run_checked(
        &[
            "gh", "pr", "list", "--repo", REPO, "--base", "main", "--head", &branch, "--state", "open", "--json",
            "number,url,body,autoMergeRequest",
        ],
        cwd,
    );
    let existing = parse_open_pr(&open_json).unwrap_or_else(|why| fail(SCRIPT, &why));
    if let Some(pr) = existing.as_ref().filter(|pr| pr.has_auto_merge) {
        run_checked(&["gh", "pr", "merge", &pr.number.to_string(), "--repo", REPO, "--disable-auto"], cwd);
    }
    if run_checked(&["git", "rev-parse", "HEAD"], cwd) != head
        || run_checked(&["git", "rev-parse", "--abbrev-ref", "HEAD"], cwd) != branch
    {
        fail(SCRIPT, "HEAD or branch changed during smoke verification");
    }
    // HEAD can move between the check and push. Publish only the verified commit.
    let refspec = format!("{head}:refs/heads/{branch}");
    match run_cmd(&["git", "push", "-q", "origin", &refspec], cwd) {
        Ok((0, _, _)) => {}
        Ok((_, out, err)) => {
            let detail = if err.trim().is_empty() { out.trim() } else { err.trim() };
            fail(
                SCRIPT,
                &format!("origin's {branch} has commits this one does not (git pull, or push it yourself):\n{detail}"),
            );
        }
        Err(why) => fail(SCRIPT, &why),
    }

    // A commit-ID refspec gives push -u no local branch to configure.
    run_checked(&["git", "branch", &format!("--set-upstream-to=origin/{branch}"), "--", &branch], cwd);
    let (number, url) = match existing {
        Some(existing) => {
            let num = existing.number.to_string();
            let updated_body = with_quote(&existing.body, &quote);
            run_checked(&["gh", "pr", "edit", &num, "--repo", REPO, "--body", &updated_body], cwd);
            (existing.number, existing.url)
        }
        None => {
            let log = run_checked(&["git", "log", "--no-merges", "--format=- %s", &format!("{main}..{head}")], cwd);
            let body = with_quote(&log, &quote);
            let title = format!("Merge {branch}: {}", asked.what);
            let created_url = run_checked(
                &["gh", "pr", "create", "--repo", REPO, "--base", "main", "--head", &branch, "--title", &title, "--body", &body],
                cwd,
            );
            let num = match pr_number_from_url(&created_url) {
                Ok(num) => num,
                Err(why) => fail(SCRIPT, &why),
            };
            (num, created_url)
        }
    };

    write_stdout_line(&url);
    if !asked.wait {
        let (log_path, _) = start_waiter(number, cwd);
        write_stdout_line(&format!(
            "{SCRIPT}: the waiting merges it once its checks pass; log {} (blaze run -q -p scripts --bin land -- '{{\"follow\": {number}}}' follows it)",
            log_path.display()
        ));
        exit(0);
    }
    follow_waiter(number, cwd)
}

fn selftest() {
    let land = input::read(r#"{"what": "drop python", "smoke": "smoke.txt"}"#)
        .and_then(|v| input::of::<Asked>(&v, ""));
    expect(
        SCRIPT,
        land == Ok(Asked {
            what: "drop python".to_owned(),
            smoke: "smoke.txt".to_owned(),
            wait: true,
            follow: Follow::No,
        }),
        "valid land input parses with default wait=true",
    );

    let follow_branch = input::read(r#"{"follow": true}"#).and_then(|v| input::of::<Asked>(&v, ""));
    expect(
        SCRIPT,
        follow_branch == Ok(Asked {
            what: String::new(),
            smoke: String::new(),
            wait: true,
            follow: Follow::Branch,
        }),
        "follow=true selects current branch",
    );

    let follow_num = input::read(r#"{"follow": 42}"#).and_then(|v| input::of::<Asked>(&v, ""));
    expect(
        SCRIPT,
        follow_num == Ok(Asked {
            what: String::new(),
            smoke: String::new(),
            wait: true,
            follow: Follow::Pr(42),
        }),
        "follow=<int> selects PR number",
    );

    let both = input::read(r#"{"what": "x", "follow": true}"#).and_then(|v| input::of::<Asked>(&v, ""));
    expect(SCRIPT, both.is_err(), "both what and follow refused");

    let neither = input::read(r#"{}"#).and_then(|v| input::of::<Asked>(&v, ""));
    expect(SCRIPT, neither.is_err(), "neither what nor follow refused");

    let zero_pr = input::read(r#"{"follow": 0}"#).and_then(|v| input::of::<Asked>(&v, ""));
    expect(SCRIPT, zero_pr.is_err(), "follow=0 refused");

    let unknown = input::read(r#"{"follow": true, "admin": true}"#).and_then(|v| input::of::<Asked>(&v, ""));
    expect(SCRIPT, unknown.is_err(), "unknown field refused");

    let appended = with_quote("- one commit\n", "blaze-smoke 2\nverdict ok\n");
    expect(
        SCRIPT,
        appended.contains(QUOTE_START) && appended.contains("blaze-smoke 2") && appended.ends_with(&format!("{QUOTE_END}\n")),
        "with_quote appends smoke section",
    );
    let replaced = with_quote(&appended, "blaze-smoke 2\nverdict ok 2\n");
    expect(
        SCRIPT,
        replaced.matches(QUOTE_START).count() == 1 && replaced.contains("verdict ok 2") && !replaced.contains("verdict ok\n"),
        "with_quote replaces existing smoke section",
    );
    let legacy = format!("intro\n{LEGACY_QUOTE_START}\n```\nold\n```\n{QUOTE_END}\ntail");
    let migrated = with_quote(&legacy, "new");
    expect(
        SCRIPT,
        !migrated.contains(LEGACY_QUOTE_START) && migrated.contains(QUOTE_START) && migrated.contains("new") && migrated.ends_with("tail"),
        "with_quote upgrades legacy land.py markers in place",
    );

    expect(SCRIPT, pr_number_from_url("https://github.com/indexable-inc/blaze/pull/3482/") == Ok(3482), "pr_number_from_url parses trailing slash");
    expect(SCRIPT, parse_exit_marker("land exit 0") == Some(0), "parse_exit_marker parses land exit");
    expect(SCRIPT, parse_exit_marker("land.py exit 1") == Some(1), "parse_exit_marker parses legacy exit");
    expect(SCRIPT, short_oid("0123456789abcdef") == "0123456789", "short_oid trims to 10 chars");
    expect(SCRIPT, tail_chars("abcéfg", 3) == "éfg", "tail_chars respects UTF-8 boundaries");

    let checks = parse_required_checks(r#"[{"name":"ci","bucket":"pass","link":"https://example.com"}]"#);
    expect(
        SCRIPT,
        checks.as_ref().is_ok_and(|c| matches!(c.as_slice(), [only] if only.bucket == "pass")),
        "parse_required_checks decodes checks",
    );
    expect(SCRIPT, parse_required_checks("not json").is_err(), "parse_required_checks refuses invalid JSON");
    let huge_pr = input::read(r#"{"follow": 3000000000}"#).and_then(|v| input::of::<Asked>(&v, ""));
    expect(SCRIPT, huge_pr.is_err(), "follow > i32::MAX refused");

    let graphql = r#"{
        "data": {
            "repository": {
                "main": { "target": { "oid": "1111111111222222222233333333334444444444" } },
                "pullRequest": {
                    "state": "OPEN",
                    "mergeable": "MERGEABLE",
                    "url": "https://github.com/indexable-inc/blaze/pull/99",
                    "baseRefName": "main",
                    "headRefName": "feat/test",
                    "body": "hello",
                    "autoMergeRequest": null,
                    "mergeCommit": null,
                    "commits": {
                        "nodes": [{
                            "commit": {
                                "oid": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
                                "tree": { "oid": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" }
                            }
                        }]
                    }
                }
            }
        }
    }"#;
    let parsed_state = parse_pr_state(graphql);
    expect(
        SCRIPT,
        parsed_state.as_ref().is_ok_and(|s| s.state == "OPEN" && s.head_ref_name == "feat/test" && s.head_tree == "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"),
        "parse_pr_state decodes GraphQL response",
    );

    let open = parse_open_pr(r#"[{"number":99,"url":"https://github.com/indexable-inc/blaze/pull/99","body":"hi","autoMergeRequest":{"enabledAt":"2026-12-10"}}]"#);
    expect(
        SCRIPT,
        open.as_ref().is_ok_and(|p| p.as_ref().is_some_and(|pr| pr.number == 99 && pr.has_auto_merge)),
        "parse_open_pr decodes open PR and autoMergeRequest",
    );
    expect(SCRIPT, parse_first_pr_number(r#"[{"number":77}]"#) == Ok(Some(77)), "parse_first_pr_number decodes PR number");
    expect(SCRIPT, parse_first_pr_number("[]") == Ok(None), "parse_first_pr_number handles empty array");
}

fn main() {
    let args: Vec<String> = std::env::args_os()
        .skip(1)
        .map(|arg| arg.into_string().unwrap_or_else(|bad| blaze_script::fail(SCRIPT, &format!("argument is not UTF-8: {bad:?}")))).collect();
    let cwd = Path::new(".");
    match args.as_slice() {
        [flag, num] if flag == "--waiter" => match num.parse::<u64>() {
            Ok(number) if number > 0 && number <= MAX_PR_NUMBER => wait_for_merge(number, cwd),
            Ok(_) | Err(_) => fail(SCRIPT, &format!("invalid PR number for --waiter: `{num}`")),
        },
        [one] if one == "selftest" => {
            selftest();
            write_stdout_line("land selftest: ok");
        }
        [one] => {
            let asked: Asked = input::parse(one, SCRIPT);
            land_branch(&asked, cwd);
        }
        _ => {
            write_stderr_line(DOC);
            exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::selftest;

    #[test]
    fn selftest_passes() {
        selftest();
    }
}
