//! Interactive TTY picker & non-TTY loud refusal for `blaze run ~<query>`, plus the shared
//! `$HOME/.blaze/pkg-index.bzix` zero-copy `BZIX01` loader used by both `blaze __complete` and
//! `blaze run ~<query>` (Rule 30: one home).
//!
//! - Paths starting with `~/` or `~\` (or bare `~`) are OS home-directory paths and are NEVER
//!   treated as tilde package queries.
//! - On a non-TTY (`!out.is_terminal() || !err.is_terminal()`), `blaze run ~<query>` NEVER
//!   guesses silently (Rule 3): it returns a clear error listing copy-paste-ready explicit
//!   `blaze run github:<owner>/<repo>` commands.
//! - On an interactive TTY, it renders a numbered menu with star counts and summaries, prompts
//!   `[1-N / Enter=1 / q]`, prints `→ blaze run <target>`, and hands the chosen explicit target
//!   (allocated in `cx.frame()`) to `blaze run`.

use core::fmt::Write as _;

use blaze_fetch::pkg_index::{
    MAX_INDEX_BYTES, PkgIndexView, PkgMatch, search_with_overlay, write_completion_description,
    write_stars,
};
use blaze_own::{Alloc, Erased, Heap, String as OwnString};
use bstd::Cx;
use bstd::env::Env;
use bstd::fs::{Fs, FsKind};
use bstd::mem::{Bytes, Frame};
use bstd::out::Out;
use bstd::path::Path;

use crate::CliError;

/// Filename of the optional live `BZIX01` package index stored under `$HOME/.blaze/`.
pub(crate) const PKG_INDEX_NAME: &str = "pkg-index.bzix";

/// Maximum ranked matches shown in the interactive picker and non-TTY refusal message.
const MAX_PICKER_MATCHES: usize = 8;

/// Maximum bytes read from stdin for one interactive picker selection line (Rule 18).
const MAX_PROMPT_INPUT_BYTES: usize = 128;

#[derive(Clone, Copy)]
enum Ignore {
    PkgIndexEnv,
    PkgIndexIo,
    PkgIndexDecode,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::PkgIndexEnv => {
                "pkg-index-env: HOME environment variable unavailable while probing optional ~/.blaze/pkg-index.bzix; continuing with curated built-in package seed"
            }
            Ignore::PkgIndexIo => {
                "pkg-index-io: optional ~/.blaze/pkg-index.bzix could not be opened or read; continuing with curated built-in package seed"
            }
            Ignore::PkgIndexDecode => {
                "pkg-index-decode: optional ~/.blaze/pkg-index.bzix failed BZIX01 verification; ignoring corrupt overlay and continuing with curated built-in package seed"
            }
        }
    }
}

fn picker_err(msg: core::fmt::Arguments<'_>, heap: &'static Heap) -> CliError {
    let mut s = OwnString::new_in(heap.alloc());
    let _ = core::fmt::write(&mut s, msg);
    CliError::ShellAssets(s)
}

/// Extracts the package query from a `blaze run` target when it has the `~<query>` form.
///
/// Returns `None` for OS home-directory paths (`"~"`, `"~/foo"`, `"~\\foo"`) and for all
/// non-tilde targets (`"./foo"`, `"github:owner/repo"`, etc.).
#[must_use]
pub(crate) fn parse_tilde_query(raw_dir: &str) -> Option<&str> {
    let rest = raw_dir.strip_prefix('~')?;
    if rest.is_empty() || rest.starts_with('/') || rest.starts_with('\\') {
        return None;
    }
    Some(rest)
}

/// Loads optional `$HOME/.blaze/pkg-index.bzix` into `frame` if present and within
/// [`MAX_INDEX_BYTES`]. Returns `None` when absent or unreadable so callers transparently serve
/// the curated built-in seed.
pub(crate) fn load_home_pkg_index_bytes<'f>(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    frame: &'f Frame,
) -> Option<Bytes<'f>> {
    let home = match crate::user_home(env) {
        Ok(Some(h)) if !h.is_empty() => h,
        Ok(_) => return None,
        Err(err) => {
            bstd::error::ignored(err, Ignore::PkgIndexEnv);
            return None;
        }
    };
    let root_rel = Path::new(blaze_paths::home::ROOT).ok()?;
    let blaze_dir = match fs.home(cx, home, &root_rel) {
        Ok(d) => d,
        Err(err) => {
            bstd::error::ignored(err, Ignore::PkgIndexIo);
            return None;
        }
    };
    let leaf = Path::new(PKG_INDEX_NAME).ok()?;
    match blaze_dir.stat(cx, &leaf) {
        Ok(Some(meta)) if !meta.dir && (meta.len as usize) <= MAX_INDEX_BYTES => {}
        Ok(_) => return None,
        Err(err) if matches!(err.kind, FsKind::NotFound) => return None,
        Err(err) => {
            bstd::error::ignored(err, Ignore::PkgIndexIo);
            return None;
        }
    }
    let mut raw = Bytes::new_in(frame, "pkg-index.bzix read");
    match blaze_dir.read_all(cx, &leaf, &mut raw) {
        Ok(_) if raw.as_slice().len() <= MAX_INDEX_BYTES => Some(raw),
        Ok(_) => None,
        Err(err) if matches!(err.kind, FsKind::NotFound) => None,
        Err(err) => {
            bstd::error::ignored(err, Ignore::PkgIndexIo);
            None
        }
    }
}

/// Verifies `bytes` as a `BZIX01` package index view once (Rule 74), logging and ignoring any
/// corrupt local overlay so interactive completions and the picker never break on a stale file.
pub(crate) fn open_home_pkg_index(bytes: &[u8]) -> Option<PkgIndexView<'_>> {
    match PkgIndexView::open(bytes) {
        Ok(view) => Some(view),
        Err(err) => {
            bstd::error::ignored(err, Ignore::PkgIndexDecode);
            None
        }
    }
}

/// Production entry point called by `engine_start::command` for `blaze run`.
///
/// Returns `Ok(None)` immediately when `raw_dir` is not a `~<query>` package query (including
/// `~/path` home-directory paths). Otherwise resolves via TTY picker or refuses loudly on
/// non-TTY with copy-paste-ready explicit commands.
#[expect(clippy::too_many_arguments, reason = "explicit capabilities passed from engine_start::command")]
pub(crate) fn resolve_tilde_query<'f>(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
    err: &Out,
    raw_dir: &str,
    frame: &'f Frame,
    heap: &'static Heap,
) -> Result<Option<&'f str>, CliError> {
    if parse_tilde_query(raw_dir).is_none() {
        return Ok(None);
    }
    let is_tty = out.is_terminal() && err.is_terminal();
    resolve_tilde_query_with(
        cx,
        fs,
        env,
        err,
        is_tty,
        raw_dir,
        frame,
        heap,
        |alloc| read_stdin_selection_in(alloc, heap),
    )
}

/// Sans-IO-friendly core of [`resolve_tilde_query`] with injectable TTY flag and line reader.
#[expect(clippy::too_many_arguments, reason = "explicit capabilities and injectable reader for deterministic tests")]
pub(crate) fn resolve_tilde_query_with<'f, FRead>(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    err: &Out,
    is_tty: bool,
    raw_dir: &str,
    frame: &'f Frame,
    heap: &'static Heap,
    read_line: FRead,
) -> Result<Option<&'f str>, CliError>
where
    FRead: FnOnce(Alloc<'_>) -> Result<Option<OwnString<Alloc<'_>>>, CliError>,
{
    let Some(query) = parse_tilde_query(raw_dir) else {
        return Ok(None);
    };

    let overlay_bytes = load_home_pkg_index_bytes(cx, fs, env, frame);
    let overlay = overlay_bytes.as_ref().and_then(|b| open_home_pkg_index(b.as_slice()));

    let mut matches = [PkgMatch::EMPTY; MAX_PICKER_MATCHES];
    let count = search_with_overlay(overlay, query, &mut matches);

    if count == 0 {
        return Err(picker_err(
            format_args!(
                "no package matches `~{query}` in the Blaze package index.\n\
                 Pass an explicit reproducible target instead, e.g.:\n  \
                 blaze run github:<owner>/<repo>"
            ),
            heap,
        ));
    }

    let found = matches.get(..count).unwrap_or(&[]);

    // Non-TTY: NEVER guess silently (Rule 3). Print copy-paste-ready explicit commands.
    if !is_tty {
        let mut msg = OwnString::new_in(heap.alloc());
        let _ = writeln!(
            msg,
            "`blaze run ~{query}` requires an interactive TTY (Blaze never guesses a remote package silently in non-TTY)."
        );
        let _ = writeln!(msg, "Run one of these explicit targets directly:");
        for m in found {
            let _ = write!(msg, "  blaze run {}  # ", m.entry.target);
            let _ = write_completion_description(m.entry, &mut msg);
            let _ = writeln!(msg);
        }
        return Err(CliError::ShellAssets(msg));
    }

    // Interactive TTY menu rendered to stderr (stdout remains reserved for the child program).
    let erased = Erased::new(frame);
    let alloc = erased.handle();

    err.line(cx, format_args!("Select a package for `~{query}`:"))?;
    for (idx, m) in found.iter().enumerate() {
        let mut stars_buf = OwnString::new_in(alloc);
        let _ = write_stars(m.entry.stars, &mut stars_buf);
        let (_, repo) = m.entry.owner_repo();
        let show_alias = !m.entry.alias.is_empty() && !m.entry.alias.eq_ignore_ascii_case(repo);
        if show_alias {
            err.line(
                cx,
                format_args!(
                    "  {}) {}  {}  {} ({})",
                    idx + 1,
                    m.entry.target,
                    stars_buf.as_str(),
                    m.entry.summary,
                    m.entry.alias
                ),
            )?;
        } else {
            err.line(
                cx,
                format_args!(
                    "  {}) {}  {}  {}",
                    idx + 1,
                    m.entry.target,
                    stars_buf.as_str(),
                    m.entry.summary
                ),
            )?;
        }
    }

    let prompt = bstd::mem::format_in!(frame, "Choose [1-{count} / Enter=1 / q]: ");
    err.write_all(cx, prompt.as_bytes())?;

    let raw_choice = read_line(alloc)?;
    let Some(line) = raw_choice else {
        return Err(picker_err(
            format_args!("cancelled package selection for `~{query}`"),
            heap,
        ));
    };

    let trimmed = line.as_str().trim();
    if trimmed.eq_ignore_ascii_case("q") || trimmed.eq_ignore_ascii_case("quit") {
        return Err(picker_err(
            format_args!("cancelled package selection for `~{query}`"),
            heap,
        ));
    }

    let chosen_idx = if trimmed.is_empty() {
        0usize
    } else {
        match trimmed.parse::<usize>() {
            Ok(n) if (1..=count).contains(&n) => n - 1,
            _ => {
                return Err(picker_err(
                    format_args!(
                        "invalid selection `{trimmed}` for `~{query}` (expected 1-{count}, Enter for 1, or q)"
                    ),
                    heap,
                ));
            }
        }
    };

    let Some(chosen) = found.get(chosen_idx) else {
        return Err(picker_err(
            format_args!("selection out of bounds for `~{query}`"),
            heap,
        ));
    };

    let target = chosen.entry.target;
    err.line(cx, format_args!("→ blaze run {target}"))?;
    Ok(Some(crate::work::held_str(target, frame)))
}

/// Thin OS-edge stdin reader for interactive TTY selection (bounded to [`MAX_PROMPT_INPUT_BYTES`]).
fn read_stdin_selection_in<'a>(
    alloc: Alloc<'a>,
    heap: &'static Heap,
) -> Result<Option<OwnString<Alloc<'a>>>, CliError> {
    use std::io::BufRead as _;

    let stdin = std::io::stdin();
    let mut locked = stdin.lock();
    let mut buf = std::vec::Vec::new();
    let mut total = 0usize;
    loop {
        let available = locked
            .fill_buf()
            .map_err(|err| picker_err(format_args!("failed reading selection from stdin: {err}"), heap))?;
        if available.is_empty() {
            if total == 0 {
                return Ok(None);
            }
            break;
        }
        let mut consumed = 0usize;
        let mut saw_newline = false;
        for &b in available {
            consumed += 1;
            if b == b'\n' {
                saw_newline = true;
                break;
            }
            if total < MAX_PROMPT_INPUT_BYTES {
                buf.push(b);
                total += 1;
            }
        }
        locked.consume(consumed);
        if saw_newline || total >= MAX_PROMPT_INPUT_BYTES {
            break;
        }
    }
    let text = core::str::from_utf8(&buf)
        .map_err(|_| picker_err(format_args!("selection on stdin is not valid UTF-8"), heap))?;
    Ok(Some(OwnString::from_str_in(text, alloc)))
}

#[cfg(test)]
mod tests {
    use blaze_fetch::pkg_index::{PkgEntry, encode_pkg_index_in};
    use blaze_own::String as OwnString;
    use bstd::fs::{Content, Durable};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::path::Path;
    use bstd::test::BUDGET;

    use super::{parse_tilde_query, resolve_tilde_query_with};
    use crate::CliError;

    fn sim_with(args: &[&str], envs: &[(&str, &str)]) -> Io {
        let mut world = SimWorld::new(7, Limits::USUAL);
        world.args = args.iter().map(|&s| s.into()).collect();
        for &(k, v) in envs {
            world.env.push((k.into(), v.into()));
        }
        Io::simulated(world)
    }

    fn stderr_of(io: &Io) -> std::string::String {
        let bytes = io.script(|host| host.err.clone()).expect("sim host");
        std::string::String::from_utf8(bytes).expect("utf8")
    }

    #[test]
    fn tilde_home_paths_are_never_treated_as_package_queries() {
        assert_eq!(parse_tilde_query("~/foo"), None);
        assert_eq!(parse_tilde_query("~/projects/my-crate"), None);
        assert_eq!(parse_tilde_query("~"), None);
        assert_eq!(parse_tilde_query("~\\windows\\path"), None);
        assert_eq!(parse_tilde_query("./local"), None);
        assert_eq!(parse_tilde_query("github:BurntSushi/ripgrep"), None);

        assert_eq!(parse_tilde_query("~rg"), Some("rg"));
        assert_eq!(parse_tilde_query("~ripgrep"), Some("ripgrep"));
        assert_eq!(parse_tilde_query("~fd"), Some("fd"));

        let heap = blaze_own::testing::heap();
        let io = sim_with(&["blaze", "run", "~/foo"], &[("HOME", "/h")]);
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let err = io.need_err().expect("err");

        let res = match resolve_tilde_query_with(
            &cx,
            &fs,
            io.env().as_ref(),
            &err,
            false,
            "~/foo",
            cx.frame(),
            heap,
            |_| panic!("stdin reader must not be called for ~/foo"),
        ) {
            Ok(v) => v,
            Err(e) => panic!("home path passes through: {e}"),
        };
        assert_eq!(res, None);
    }

    #[test]
    fn non_tty_refuses_loudly_with_copy_paste_commands() {
        let heap = blaze_own::testing::heap();
        let io = sim_with(&["blaze", "run", "~rg"], &[("HOME", "/h")]);
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let err = io.need_err().expect("err");

        let msg = match resolve_tilde_query_with(
            &cx,
            &fs,
            io.env().as_ref(),
            &err,
            false,
            "~rg",
            cx.frame(),
            heap,
            |_| panic!("non-TTY must never read stdin"),
        ) {
            Err(CliError::ShellAssets(s)) => format!("{}", s.as_str()),
            Err(other) => panic!("expected picker refusal error, got {other}"),
            Ok(v) => panic!("non-TTY must refuse ~rg loudly, got Ok({v:?})"),
        };

        assert!(msg.contains("interactive TTY"), "missing TTY guidance: {msg}");
        assert!(
            msg.contains("blaze run github:BurntSushi/ripgrep"),
            "missing copy-paste command: {msg}"
        );
        assert!(msg.contains("52k★ fast regex search (rg)"), "missing metadata: {msg}");
    }

    #[test]
    fn tty_picker_selects_enter_explicit_number_and_handles_quit() {
        let heap = blaze_own::testing::heap();

        // 1. Pressing Enter selects #1 (`github:BurntSushi/ripgrep`).
        let io = sim_with(&["blaze", "run", "~ripg"], &[("HOME", "/h")]);
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let err = io.need_err().expect("err");

        let picked = match resolve_tilde_query_with(
            &cx,
            &fs,
            io.env().as_ref(),
            &err,
            true,
            "~ripg",
            cx.frame(),
            heap,
            |alloc| Ok(Some(OwnString::from_str_in("", alloc))),
        ) {
            Ok(v) => v,
            Err(e) => panic!("TTY enter selection failed: {e}"),
        };
        assert_eq!(picked, Some("github:BurntSushi/ripgrep"));
        let tty_out = stderr_of(&io);
        assert!(
            tty_out.contains("1) github:BurntSushi/ripgrep  52k★  fast regex search (rg)"),
            "missing numbered menu row: {tty_out}"
        );
        assert!(tty_out.contains("Choose [1-"), "missing prompt: {tty_out}");
        assert!(
            tty_out.contains("→ blaze run github:BurntSushi/ripgrep"),
            "missing chosen command echo: {tty_out}"
        );

        // 2. Selecting explicit index "2" for `~sharkdp/` picks #2 (`github:sharkdp/fd`).
        let io2 = sim_with(&["blaze", "run", "~sharkdp/"], &[("HOME", "/h")]);
        let cx2 = io2.cx(BUDGET, TASK_FRAME).expect("cx2");
        let fs2 = io2.need_fs().expect("fs2");
        let err2 = io2.need_err().expect("err2");
        let picked2 = match resolve_tilde_query_with(
            &cx2,
            &fs2,
            io2.env().as_ref(),
            &err2,
            true,
            "~sharkdp/",
            cx2.frame(),
            heap,
            |alloc| Ok(Some(OwnString::from_str_in("2", alloc))),
        ) {
            Ok(v) => v,
            Err(e) => panic!("TTY #2 selection failed: {e}"),
        };
        assert_eq!(picked2, Some("github:sharkdp/fd"));

        // 3. Typing "q" cancels cleanly.
        let io3 = sim_with(&["blaze", "run", "~rg"], &[("HOME", "/h")]);
        let cx3 = io3.cx(BUDGET, TASK_FRAME).expect("cx3");
        let fs3 = io3.need_fs().expect("fs3");
        let err3 = io3.need_err().expect("err3");
        let cancelled_msg = match resolve_tilde_query_with(
            &cx3,
            &fs3,
            io3.env().as_ref(),
            &err3,
            true,
            "~rg",
            cx3.frame(),
            heap,
            |alloc| Ok(Some(OwnString::from_str_in("q", alloc))),
        ) {
            Err(CliError::ShellAssets(s)) => format!("{}", s.as_str()),
            Err(other) => panic!("expected cancelled error, got {other}"),
            Ok(v) => panic!("q must cancel, got Ok({v:?})"),
        };
        assert!(cancelled_msg.contains("cancelled"), "unexpected cancel message: {cancelled_msg}");
    }

    #[test]
    fn home_bzix01_overlay_is_loaded_and_served_by_picker() {
        let heap = blaze_own::testing::heap();
        let io = sim_with(&["blaze", "run", "~customtool"], &[("HOME", "/h")]);
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let err = io.need_err().expect("err");

        let encoded = encode_pkg_index_in(
            &[PkgEntry::new("customtool", "github:acme/customtool", 9_100, "live cdn cli")],
            heap.alloc(),
        )
        .expect("encode BZIX01");
        let index_rel = format!("h/{}/{}", blaze_paths::home::ROOT, super::PKG_INDEX_NAME);
        fs.root()
            .publish(
                &cx,
                &Path::new(&index_rel).expect("path"),
                Content::bytes(encoded.as_slice()),
                Durable::No,
            )
            .expect("write ~/.blaze/pkg-index.bzix");

        let picked = match resolve_tilde_query_with(
            &cx,
            &fs,
            io.env().as_ref(),
            &err,
            true,
            "~customtool",
            cx.frame(),
            heap,
            |alloc| Ok(Some(OwnString::from_str_in("1", alloc))),
        ) {
            Ok(v) => v,
            Err(e) => panic!("overlay picker match failed: {e}"),
        };
        assert_eq!(picked, Some("github:acme/customtool"));
    }

    #[test]
    fn e2e_engine_start_run_tilde_refuses_in_non_tty_sim() {
        let heap = blaze_own::testing::heap();
        let io = sim_with(&["blaze", "run", "~rg"], &[("HOME", "/h")]);
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let args = io.need_args().expect("args");
        let fs = io.need_fs().expect("fs");
        let host = io.need_host().expect("host");
        let clock = io.need_clock().expect("clock");
        let mut rng = io.need_rng().expect("rng");
        let out = io.need_out().expect("out");
        let err = io.need_err().expect("err");
        let env = io.env();
        let net = io.net();
        let mut phases = std::boxed::Box::new(crate::phases::Phases::new(clock.clone()));

        let result = crate::engine_start::command(
            &cx,
            &args,
            &fs,
            env.as_ref(),
            net.as_ref(),
            &host,
            &clock,
            &mut rng,
            &out,
            &err,
            &mut phases,
            heap,
            blaze_drive::Command::Run,
        );
        match result {
            Err(CliError::ShellAssets(msg)) => {
                assert!(
                    msg.as_str().contains("blaze run github:BurntSushi/ripgrep"),
                    "E2E refusal must list copy-paste command: {}",
                    msg.as_str()
                );
            }
            other => panic!("expected picker refusal error from engine_start::command, got {other:?}"),
        }
    }
}
