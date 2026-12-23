//! A build script's spawn routed in one fixed order decided from text (READINESS.md 1a, S3):
//! `rustc` from the probe table, `git` as a derived fact (D54), a derived fact of
//! `blaze_build_script::facts` (pkg-config, `sw_vers`, a compiler's identity), a deferred C or
//! native tool in `CMode::Deferred`, and everything else to the deterministic sandbox's
//! executor (`blaze_spawn::Executor`), or refused by name when the sandbox is off (D92, D94).
//! No route is tried after another fails (rule 3): the first route that claims a spawn answers
//! it or stops the script.
//!
//! The executor's answer is a function of the request's key, so the script's read list holds
//! `spawn:<request key hex>` with the answer's digest. A matching `spawn-grant:<request key hex>`
//! names the command's grant when its immutable tree is covered by the package pin or by checkout
//! file and listing cells. Written files land in the in-memory `OUT_DIR` through the script's
//! ordinary write limits.

#![blaze::host_glue]

use std::sync::Arc;

use blaze_build_script::c_tasks_probe;
use blaze_build_script::facts::{self, Fact};
use blaze_build_script::host_tools::{SPAWN_ANSWER, SPAWN_GRANT};
use blaze_build_script::guarded::GuardedVec;
use blaze_build_script::key::CMode;
use blaze_build_script::probe;
use blaze_format::cursor::{self, Put as _};
use blaze_ids::ContentId;
use blaze_own::{Alloc, cap::{self, BTreeMap}};
use blaze_spawn::{Files, Input, MACHINE_V1, NoSandbox, Personality, SpawnRefused, SpawnRequest, Status, Tool, Written};
use crate::vfs::Stop;

use blaze_expand::seen::SeenRoot;

use crate::guarded::{Scratch, format_scratch, guard};
use crate::script_sandbox::{Malformed, Refusal, STDERR_TAIL, Script, ScriptSandbox, SpawnRefusal, Tree, git_words};

const MAX_TOOLS: usize = 1 << 16;
pub(crate) const MAX_ARGUMENTS: u32 = 1 << 16;

/// One spawn as the shim encoded it, whole: what `decode` used to read past (the environment
/// and the two output modes) is kept, because the executor's request holds the child's whole
/// environment and the modes decide where its output goes.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Decoded<'w> {
    pub argv: GuardedVec<'w, &'w str>,
    pub env_clear: bool,
    /// `(set, name, value)` in the order the script made them: `set` false is an unset.
    pub env_ops: GuardedVec<'w, (bool, &'w str, &'w str)>,
    pub cwd: Option<&'w str>,
    pub stdin: &'w [u8],
    /// `[stdout, stderr]`: 0 inherit, 1 null, 2 pipe, 3 a file, 4 the parent's stdout, 5 the
    /// parent's stderr (guest/script_process.rs).
    pub modes: [u8; 2],
}

impl Decoded<'_> {
    /// A refusal outlives the request frame and names the program separately.
    pub(crate) fn refused_args(&self) -> Arc<[String]> {
        self.argv.iter().skip(1).copied().map(str::to_owned).collect()
    }
}

/// The shim's request (guest/script_process.rs): argc, argv, env_clear u8, env count, (u8 set,
/// key, value) each, cwd (u8 has, string, empty without), stdin, stdout mode u8, stderr mode u8;
/// numbers u32 LE, strings length-first.
pub(crate) fn decode_full<'w>(bytes: &'w [u8], alloc: Alloc<'w>) -> Result<Decoded<'w>, Malformed> {
    if crate::wire_len(bytes.len()) > crate::record::MAX_RECORD {
        return Err(Malformed::Invalid("oversized spawn request"));
    }
    let field = |name| move |error| Malformed::Field { name, error };
    let flag = |r: &mut cursor::Reader<'_>, name: &'static str| match r.u8().map_err(field(name))? {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(Malformed::Invalid(name)),
    };
    let text = |r: &mut cursor::Reader<'w>, name| r.str_u32().map_err(field(name));
    let mut r = cursor::Reader::new(bytes);
    let argc = r.u32().map_err(field("argument count"))?;
    if argc > MAX_ARGUMENTS {
        return Err(Malformed::Arguments(argc));
    }
    let mut argv = GuardedVec::new_in(alloc);
    for _ in 0..argc {
        argv.push(text(&mut r, "an argument")?);
    }
    let env_clear = flag(&mut r, "env_clear flag")?;
    let mut env_ops = GuardedVec::new_in(alloc);
    let operations = r.u32().map_err(field("environment operation count"))?;
    if operations > 1 << 16 {
        return Err(Malformed::Invalid("too many environment operations"));
    }
    for _ in 0..operations {
        let set = flag(&mut r, "environment operation")?;
        let name = text(&mut r, "an environment name")?;
        let value = text(&mut r, "an environment value")?;
        env_ops.push((set, name, value));
    }
    let has_cwd = flag(&mut r, "folder flag")?;
    let cwd = text(&mut r, "the folder")?;
    if !has_cwd && !cwd.is_empty() {
        return Err(Malformed::Invalid("folder without a folder flag"));
    }
    let stdin = r.bytes_u32().map_err(field("stdin"))?;
    let &modes = r.array::<2>().map_err(field("output modes"))?;
    r.finish().map_err(field("end of request after output modes"))?;
    Ok(Decoded { argv, env_clear, env_ops, cwd: has_cwd.then_some(cwd), stdin, modes })
}

/// The child's environment by std's `Command` semantics: the script's own unless `env_clear`,
/// then each operation in order (a set inserts or replaces, an unset removes); sorted by name.
pub(crate) fn child_env<'s, 'a>(
    script_env: &'s [(String, String)],
    d: &Decoded<'s>,
    alloc: Alloc<'a>,
) -> GuardedVec<'a, (&'s str, &'s str)> {
    // Apply updates in order without shifting a sorted vector for every insert or removal.
    let mut env = std::collections::BTreeMap::new();
    if !d.env_clear {
        for (name, value) in script_env {
            env.insert(name.as_str(), value.as_str());
        }
    }
    for &(set, name, value) in &d.env_ops {
        if set {
            env.insert(name, value);
        } else {
            env.remove(name);
        }
    }
    let mut pairs = GuardedVec::with_capacity_in(env.len(), alloc);
    pairs.extend_from_iter(env);
    pairs
}

/// Which answerer takes a spawn ([`route`]). (No derives: `Fact` is W5's, whose derives this
/// file does not assume.)
pub(crate) enum Route<'s> {
    /// A program by name that no machine with the pinned base tool set has and blaze does not
    /// answer ([`program_found`] is false, D192). The shim asks first (`found`) and its
    /// `Command::spawn` gives `io::ErrorKind::NotFound` without spawning, so a spawn that still
    /// arrives here came from a module built with a shim that does not ask: refused by name.
    NotFound,
    /// `rustc`: the probe table.
    Rustc,
    /// `cargo -V` (`--version`, `version`): the pinned cargo's line, `blaze_pins::CARGO_V`,
    /// held in the base key with rustc's version text (`probe::answers_id`), so no read.
    CargoVersion,
    /// `git ...`, or a shell's `-c "git ..."`: a derived fact (D54), or a refusal naming the
    /// git command when it has quoting no row reads.
    Git,
    /// A fact derived from text and pins, needing no sandbox.
    Fact(Fact<'s>),
    /// A C or native tool in `check`: kept as a C request, answered exit 0.
    Deferred,
    /// The deterministic sandbox's executor.
    Executor,
    /// No answerer: the sandbox is off on this machine.
    Refused,
}

/// The route of the spawn of `name` (the program's last path component) with `args`, in this
/// fixed order: a program not `found` ([`program_found`] of the program as spawned); `rustc`;
/// a git question; a derived fact; a deferred tool in `CMode::Deferred`; then the executor when
/// there is one, else a refusal. Decided from text alone. Not found is first, so a name the
/// shim was told is missing is never answered here either (`found_covers_every_answered_route`
/// in the tests holds that every name a later arm answers is found).
#[cfg(test)]
pub(crate) fn route<'s>(name: &'s str, args: &'s [&'s str], c_mode: CMode, found: bool, has_executor: bool) -> Route<'s> {
    route_with_stdin(name, args, false, c_mode, found, has_executor)
}

#[cfg(test)]
pub(crate) fn route_with_stdin<'s>(
    program: &'s str,
    args: &'s [&'s str],
    has_stdin: bool,
    c_mode: CMode,
    found: bool,
    has_executor: bool,
) -> Route<'s> {
    route_with_stdin_in(program, args, has_stdin, c_mode, found, has_executor, Alloc::global())
}

/// Like [`route`], additionally excluding `Fact::CcProbe` when `has_stdin` is true or `program`
/// is path-qualified (`program.contains('/')`) so nonempty-stdin and explicit-path compiler
/// invocations stay on the ordinary compiler route instead of being redirected to pinned clang-23.
pub(crate) fn route_with_stdin_in<'s>(
    program: &'s str,
    args: &'s [&'s str],
    has_stdin: bool,
    c_mode: CMode,
    found: bool,
    has_executor: bool,
    alloc: Alloc<'_>,
) -> Route<'s> {
    let name = program.rsplit('/').next().unwrap_or(program);
    let is_path_qualified = program.contains('/');
    if !found {
        return Route::NotFound;
    }
    if name == "rustc" {
        return Route::Rustc;
    }
    if probe::is_cargo_version(name, args) {
        return Route::CargoVersion;
    }
    let shell_git = matches!(name, "sh" | "bash") && matches!(args, ["-c", command] if command.starts_with("git "));
    if name == "git" || shell_git || (matches!(name, "sh" | "bash") && git_words(name, args, alloc).is_some()) {
        return Route::Git;
    }
    if let Some(fact) = facts::question(name, args) {
        if !((has_stdin || is_path_qualified) && matches!(fact, Fact::CcProbe { .. })) {
            return Route::Fact(fact);
        }
    }
    if (probe::is_deferred_tool(program, args) || (has_stdin && probe::is_c_tool(name))) && c_mode == CMode::Deferred {
        return Route::Deferred;
    }
    if has_executor { Route::Executor } else { Route::Refused }
}

/// The head of a missing program's read subject, `absent-program\n<host>\n<name>`: a derived
/// fact (fact_pins.rs `fact_now` answers it again), so a record that saw `NotFound` stands only
/// while the program is still missing from today's list (rule 21).
pub const ABSENT_HEAD: &str = "absent-program";

/// Programs blaze answers by name whatever the base tool set holds: each is claimed by an arm
/// of [`route`] above the executor: `rustc`; `cargo` (its version: any other cargo command is
/// refused, rule 1); `git`, and the shells that run `git` or a `configure` (`sh`, `bash`); the
/// derived facts' `pkgconf` and `sw_vers`. With these, the C toolchain's names
/// ([`probe::C_TOOLS`]: the compilers' facts and probes, the deferred compiles) and the native
/// tools `check` defers ([`probe::NATIVE_TOOLS`]) are found.
const ANSWERED: &[&str] = &["bash", "cargo", "git", "pkgconf", "rustc", "sh", "sw_vers"];

/// Why a program could not be looked up: the host has no pinned base tool set to look in.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NoToolSet {
    pub program: String,
    pub host: String,
    pub why: String,
}

impl core::fmt::Display for NoToolSet {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let NoToolSet { program, host, why } = self;
        write!(f, "spawned `{program}`, which blaze looks up in the pinned base tool set of the host `{host}`, and there is none: {why} (D192)")
    }
}

/// Whether `program`, as a build script names it to `Command::new`, is a program the script's
/// machine has: the closed list of D192 ("a tool missing from the set is the error a machine
/// without that tool gives, never a reach to the OS"): a name blaze answers ([`ANSWERED`], the C
/// toolchain, the deferred native tools) or a program of the pinned base tool set of `host`
/// (`tools/pins/base-tools.json`: its names, which are pinned while its archive's digest may still be
/// `PENDING`). A path (`./configure`, `/usr/bin/cc`) is not looked up on `PATH`: it is found, and
/// routed by its last component as before. `false` is what the OS says of a missing program:
/// `Command::spawn` fails with `io::ErrorKind::NotFound` (not exit 127: that is a shell's
/// answer).
pub fn program_found(program: &str, host: &str, alloc: Alloc<'_>) -> Result<bool, NoToolSet> {
    if program.contains('/') {
        return Ok(true);
    }
    if ANSWERED.contains(&program) || probe::C_TOOLS.contains(&program) || probe::NATIVE_TOOLS.contains(&program) {
        return Ok(true);
    }
    let missing = |why: String| NoToolSet { program: program.to_owned(), host: host.to_owned(), why };
    let Some(platform) = blaze_base_tools::Platform::from_triple(host) else {
        return Err(missing(format!("{} has no platform of that triple", blaze_base_tools::pins::PATH)));
    };
    let file = blaze_base_tools::PinsFile::parse(blaze_pins::BASE_TOOLS_JSON, alloc).map_err(|error| missing(error.to_string()))?;
    let Some(row) = file.row(platform) else {
        return Err(missing(format!("{} has no row for it", blaze_base_tools::pins::PATH)));
    };
    Ok(row.groups.iter().any(|group| group.programs.iter().any(|have| *have == program)))
}

/// The read subject of `name` found missing on `host` ([`ABSENT_HEAD`]).
pub(crate) fn absent_subject(host: &str, name: &str) -> String {
    format!("{ABSENT_HEAD}\n{host}\n{name}")
}

/// The answer a missing program's read holds: one value per (host, name), the same on every
/// machine (rule 25).
pub(crate) fn absent_digest(host: &str, name: &str) -> ContentId {
    let mut hash = blaze_ids::Hasher::new("blaze build-script absent program 1");
    hash.part(host.as_bytes()).part(name.as_bytes());
    hash.finish()
}

/// What a missing program's read `subject` is today: `None` when the subject is not one
/// ([`ABSENT_HEAD`]); `Some(Some(digest))` while the program is still missing; `Some(None)`
/// when it is found now (added to the set, or answered by blaze) or cannot be looked up, which
/// differs from every recorded answer, so the script runs again.
pub fn absent_now(subject: &str, alloc: Alloc<'_>) -> Option<Option<ContentId>> {
    let mut lines = subject.splitn(3, '\n');
    if lines.next() != Some(ABSENT_HEAD) {
        return None;
    }
    let (Some(host), Some(name)) = (lines.next(), lines.next()) else { return Some(None) };
    Some(match program_found(name, host, alloc) {
        Ok(false) => Some(absent_digest(host, name)),
        Ok(true) | Err(_) => None,
    })
}

/// A pinned program a spawn may name: its bytes' SHA-256 and where the guest sees it (never a
/// host path).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PinnedTool {
    pub name: String,
    pub digest: [u8; 32],
    pub guest_path: String,
}

/// The pins the derived facts answer from (`blaze_build_script::facts::Pins`, owned).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct FactPins {
    pub clang_version_text: String,
    pub macos_product_version: String,
    pub macos_build_version: String,
}

/// What the command's setting says about spawns, chosen once per command beside its executor
/// ([`Script::spawner`]).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SpawnSetting {
    /// Whether the owner allowed hvbox to run (D94): only says which refusal a spawn with no
    /// executor gets; it never starts anything.
    pub hvbox_allowed: bool,
    /// The pinned tools, by name.
    pub tools: Vec<PinnedTool>,
    /// The guest userland's identity (on macOS the host's OS build digest); `None` when the
    /// command has none.
    pub userland: Option<ContentId>,
    /// The derived facts' pins; `None` refuses a fact that needs them by name.
    pub pins: Option<FactPins>,
}

impl SpawnSetting {
    /// Everything the command can change about the executor's grant without changing the
    /// script or its served tree. Guest paths identify immutable program images. A host
    /// checkout, deployment folder or search path never enters this identity.
    pub fn executor_id(&self, alloc: Alloc<'_>) -> Option<ContentId> {
        let userland = self.userland?;
        if !self.hvbox_allowed || self.tools.is_empty() || self.tools.len() > MAX_TOOLS {
            return None;
        }
        let mut tools = with alloc = alloc {
            let mut tools = Scratch::with_capacity(self.tools.len());
            tools.extend_from_iter(self.tools.iter());
            tools
        };
        tools.sort_unstable_by(|a, b| a.guest_path.cmp(&b.guest_path));
        if tools.windows(2).any(|pair| matches!(pair, [a, b] if a.guest_path == b.guest_path)) {
            return None;
        }
        tools.sort_unstable_by(|a, b| a.name.cmp(&b.name));
        if tools.windows(2).any(|pair| matches!(pair, [a, b] if a.name == b.name)) {
            return None;
        }
        let mut hash = blaze_ids::Hasher::new("blaze build-script executor grant 1");
        hash.update(&[u8::from(self.hvbox_allowed)]).id(&userland);
        hash.update(&[u8::from(self.pins.is_some())]);
        if let Some(pins) = &self.pins {
            hash.part(pins.clang_version_text.as_bytes()).part(pins.macos_product_version.as_bytes()).part(pins.macos_build_version.as_bytes());
        }
        for tool in tools.iter() {
            let path = tool.guest_path.strip_prefix('/')?;
            if tool.name.is_empty() || tool.name.contains('/') || path.contains('\0') || path.split('/').any(|part| matches!(part, "" | "." | "..")) {
                return None;
            }
            hash.part(tool.name.as_bytes()).part(tool.guest_path.as_bytes()).update(&tool.digest);
        }
        Some(hash.finish())
    }

    /// The sandbox off: hvbox not allowed, no tool pinned, no userland, no pins.
    pub fn off() -> SpawnSetting {
        SpawnSetting { hvbox_allowed: false, tools: Vec::new(), userland: None, pins: None }
    }

    /// The derived facts answered from `pins`, and nothing else: hvbox not allowed, no tool
    /// pinned, no userland (brief P; the pins from `crate::fact_pins::command_spawn_setting`).
    pub fn facts_only(pins: FactPins) -> SpawnSetting {
        SpawnSetting { hvbox_allowed: false, tools: Vec::new(), userland: None, pins: Some(pins) }
    }

    /// Why a spawn finds no sandbox: the owner's word first, then the missing pin.
    pub fn no_sandbox(&self) -> NoSandbox {
        if self.hvbox_allowed { NoSandbox::ToolNotPinned } else { NoSandbox::OwnerHasNotAllowed }
    }
}

impl core::fmt::Debug for Script {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Script")
            .field("package", &self.package)
            .field("tree", &self.tree)
            .field("root", &self.root)
            .field("env", &self.env)
            .field("target", &self.target)
            .field("host", &self.host)
            .field("c_mode", &self.c_mode)
            .field("limits", &self.limits)
            .field("table", &self.table)
            .field("spawner", &self.spawner.as_ref().map(|executor| executor.name()))
            .field("step", &self.step)
            .field("spawn_setting", &self.spawn_setting)
            .finish()
    }
}

/// The digest of a reply (code, stdout, stderr), for a fact's read.
pub(crate) use blaze_fact_shim::reply_digest;

/// Whether `subject` is a derived fact's reply (`pkg-config`, `sw_vers`, `cc-version`: the
/// subjects fact_pins.rs `fact_now` answers): a function of the command's pins, kept as a reply
/// file under the fact mount and followed under the next command's pins.
pub fn is_fact_reply(subject: &str, alloc: Alloc<'_>) -> bool {
    crate::fact_pins::fact_now(subject, None, alloc) != crate::fact_pins::FactNow::NotAFact
}

/// Checks the observed digest of a derived fact's reply against what the pins (and optional C
/// probe cache) answer now. Propagates host/deadline failures from computing the live C-probe
/// runtime closure identity instead of turning them into a cache miss.
pub fn fact_reply_matches_with_probes<'a>(
    subject: &str,
    observed: Option<ContentId>,
    pins: Option<&FactPins>,
    c_probes: Option<&crate::probe_clang::CScriptProbes>,
    alloc: Alloc<'a>,
) -> Result<bool, blaze_own::String<Alloc<'a>>> {
    if observed.is_none() || !is_fact_reply(subject, alloc) {
        return Ok(false);
    }
    let now = crate::fact_pins::fact_now_with_probes(subject, pins, c_probes, alloc)
        .map_err(|why| blaze_own::String::from_str_in(why.as_str(), alloc))?;
    Ok(now == crate::fact_pins::FactNow::Answer(observed))
}

/// Checks the observed digest of a derived fact's reply against what the pins answer now
/// (the deterministic pkg-config database with its nonzero "not found" reply, the pinned
/// `sw_vers`, the pinned clang's version text). A native caller also has to identify the image
/// that ran.
pub fn fact_reply_matches(subject: &str, observed: Option<ContentId>, pins: Option<&FactPins>, alloc: Alloc<'_>) -> bool {
    if observed.is_none() || !is_fact_reply(subject, alloc) {
        return false;
    }
    crate::fact_pins::fact_now(subject, pins, alloc) == crate::fact_pins::FactNow::Answer(observed)
}

/// A file's digest in a spawn request (`present`).
pub(crate) fn file_digest(bytes: &[u8]) -> ContentId {
    blaze_spawn::digest::file_digest(bytes)
}

/// The served tree's digest, the coarse proof covering every file under `/workspace`: each
/// file's path and its bytes' digest, in path order (the tree's files are sorted by path).
fn tree_digest(files: &[(String, Vec<u8>)]) -> Result<ContentId, Refusal> {
    let mut hash = blaze_ids::Hasher::new(blaze_spawn::digest::TREE_DOMAIN);
    for (path, file) in files {
        let len = u32::try_from(path.len()).map_err(|_| Refusal::Path("spawn tree path exceeds u32 length".to_owned()))?;
        hash.update(&len.to_le_bytes()).update(path.as_bytes()).id(&file_digest(file));
    }
    Ok(hash.finish())
}


/// The bytes behind a request's reads and present files: the served tree at the script's mount
/// (`/package` or `/workspace`, D96) and the in-memory `OUT_DIR`, by guest path.
struct SpawnFiles<'s> {
    tree: &'s [(String, Vec<u8>)],
    seen: SeenRoot<'s>,
    sandbox: &'s ScriptSandbox,
    out_dir: &'s str,
}

impl Files for SpawnFiles<'_> {
    fn bytes(&self, path: &str) -> Option<&[u8]> {
        if let Some(rel) = self.seen.in_tree(path) {
            let at = self.tree.binary_search_by(|(have, _)| have.as_str().cmp(rel)).ok()?;
            return self.tree.get(at).map(|(_, bytes)| bytes.as_slice());
        }
        let rel = path.strip_prefix(self.out_dir).and_then(|rest| rest.strip_prefix('/'))?;
        self.sandbox.out.get(rel).and_then(|held| held.as_deref())
    }
}

/// Normalizes `cwd_override` (relative to `mount` when not starting with `/`) and returns
/// whether it denotes the exact same guest directory as `mount`, so spellings like `.`, `./`,
/// `/package/.`, or `sub/..` are not spuriously refused.
pub(crate) fn same_guest_dir(cwd_override: &str, mount: &str) -> bool {
    const MAX_PARTS: usize = 64;
    fn push_parts<'a>(path: &'a str, out: &mut [&'a str; MAX_PARTS], len: &mut usize) -> bool {
        for seg in path.split('/') {
            if seg.is_empty() || seg == "." {
                continue;
            }
            if seg == ".." {
                *len = len.saturating_sub(1);
                continue;
            }
            let Some(slot) = out.get_mut(*len) else {
                return false;
            };
            *slot = seg;
            *len += 1;
        }
        true
    }
    if cwd_override.is_empty() || cwd_override.contains('\0') {
        return false;
    }
    let mut norm_mount = [""; MAX_PARTS];
    let mut mount_len = 0usize;
    if !push_parts(mount, &mut norm_mount, &mut mount_len) {
        return cwd_override == mount;
    }
    let mut norm_cwd = [""; MAX_PARTS];
    let mut cwd_len = 0usize;
    if !cwd_override.starts_with('/') {
        if let (Some(dst), Some(src)) = (norm_cwd.get_mut(..mount_len), norm_mount.get(..mount_len)) {
            dst.copy_from_slice(src);
        }
        cwd_len = mount_len;
    }
    if !push_parts(cwd_override, &mut norm_cwd, &mut cwd_len) {
        return cwd_override == mount;
    }
    cwd_len == mount_len && norm_cwd.get(..cwd_len) == norm_mount.get(..mount_len)
}

/// If `cwd_override` is a clean, absolute directory strictly contained under `base`
/// (collapsing trailing/duplicate `/` and `.` components, while rejecting empty, relative,
/// NUL-containing, root-only `base`, prefix-confusion sibling, or `..`-traversing paths),
/// returns its normalized `base`-relative path (e.g. `"out-c11"` or `"a/b"`).
pub(crate) fn guest_dir_under_rel<'a>(
    cwd_override: &str,
    base: &str,
) -> Option<crate::guarded::Guarded<'a, blaze_own::cap::String>> using alloc: Alloc<'a> {
    if !cwd_override.starts_with('/')
        || !base.starts_with('/')
        || cwd_override.contains('\0')
        || base.contains('\0')
    {
        return None;
    }
    let mut base_parts = base.split('/').filter(|seg| !seg.is_empty() && *seg != ".");
    let mut cwd_parts = cwd_override.split('/').filter(|seg| !seg.is_empty() && *seg != ".");
    let mut saw_base = false;
    for base_seg in &mut base_parts {
        if base_seg == ".." {
            return None;
        }
        saw_base = true;
        let cwd_seg = cwd_parts.next()?;
        if cwd_seg == ".." || cwd_seg != base_seg {
            return None;
        }
    }
    if !saw_base {
        return None;
    }
    let mut rel = crate::guarded::guard(blaze_own::cap::String::new(), alloc);
    for cwd_seg in cwd_parts {
        if cwd_seg == ".." {
            return None;
        }
        if !rel.0.is_empty() {
            rel.0.push('/');
        }
        rel.0.push_str(cwd_seg);
    }
    if rel.0.is_empty() {
        return None;
    }
    Some(rel)
}

/// Classification of a compiler probe's `current_dir` override against `mount` and `out_dir`.
pub(crate) enum ProbeCwd<'a> {
    /// Equal to the script's `mount` or `out_dir` itself (both always exist).
    MountOrOutDir,
    /// Clean, traversal-free subdirectory strictly under `out_dir`, normalized to its
    /// `OUT_DIR`-relative key (e.g. `"out-c11"` or `"a/b"`), which the caller must verify
    /// exists as a directory (`Some(None)`) in the in-memory `OUT_DIR`.
    OutSubdir(crate::guarded::Guarded<'a, blaze_own::cap::String>),
    /// Disallowed path (outside `mount`/`out_dir`, relative, NUL-containing, or traversing `..`).
    Disallowed,
}

/// Classifies `cwd_override` for a compiler probe against `mount` and `out_dir`.
pub(crate) fn classify_probe_cwd<'a>(cwd_override: &str, mount: &str, out_dir: &str) -> ProbeCwd<'a> using alloc: Alloc<'a> {
    if same_guest_dir(cwd_override, mount) {
        return ProbeCwd::MountOrOutDir;
    }
    if !cwd_override.starts_with('/')
        || cwd_override.contains('\0')
        || cwd_override.split('/').any(|seg| seg == "..")
    {
        return ProbeCwd::Disallowed;
    }
    if same_guest_dir(cwd_override, out_dir) {
        return ProbeCwd::MountOrOutDir;
    }
    match guest_dir_under_rel(cwd_override, out_dir) {
        Some(rel) => ProbeCwd::OutSubdir(rel),
        None => ProbeCwd::Disallowed,
    }
}

impl ScriptSandbox {
    /// The reply the shim reads: code i32 LE, then stdout and stderr each u32 length-first.
    fn set_reply(&mut self, code: i32, stdout: &[u8], stderr: &[u8]) -> Result<(), Stop> {
        if crate::wire_len(stdout.len().saturating_add(stderr.len()).saturating_add(12)) > crate::record::MAX_RECORD {
            return Err(self.refuse(Refusal::Output("spawn reply exceeds record limit".to_owned())));
        }
        self.reply.clear();
        self.reply.put_i32(code);
        self.reply.put_bytes_u32(stdout);
        self.reply.put_bytes_u32(stderr);
        Ok(())
    }

    fn stderr_push(&mut self, bytes: &[u8]) {
        let (_, tail) = bytes.split_at(bytes.len().saturating_sub(STDERR_TAIL));
        self.stderr.extend_from_slice(tail);
        if self.stderr.len() > STDERR_TAIL {
            self.stderr.drain(..self.stderr.len() - STDERR_TAIL);
        }
    }

    /// A child's outputs sent where its modes say: inherited (0) or the parent's stdout (4)
    /// stdout joins the script's own through the line limit (a child's `cargo:` lines count
    /// as the script's, as under cargo); a pipe (2) goes back in the reply; null (1) is
    /// dropped; a file (3) is refused by name.
    pub(crate) fn deliver(&mut self, program: &str, modes: [u8; 2], code: i32, stdout: &[u8], stderr: &[u8]) -> Result<(), Stop> {
        let mut reply_out: &[u8] = &[];
        let mut reply_err: &[u8] = &[];
        for ((stream, bytes), mode) in [("stdout", stdout), ("stderr", stderr)].into_iter().zip(modes) {
            match (stream, mode) {
                (_, 1) => {}
                ("stdout", 2) => reply_out = bytes,
                (_, 2) => reply_err = bytes,
                ("stdout", 0) | (_, 4) => self.stdout_write(bytes)?,
                (_, 0) | (_, 5) => self.stderr_push(bytes),
                _ => return Err(self.refuse(Refusal::Spawn(SpawnRefusal::Mode { program: program.to_owned(), stream, mode }))),
            }
        }
        self.set_reply(code, reply_out, reply_err)
    }

    /// A derived fact's answer (W5), recorded as its subject with the reply's digest.
    pub(crate) fn spawn_fact(&mut self, fact: &Fact<'_>, program: &str, args: &[&str], spawned: &Decoded<'_>) -> Result<(), Stop> {
        if let Fact::CcProbe { .. } = fact {
            return self.spawn_probe(program, args, spawned);
        }
        let script = Arc::clone(&self.script);
        let refused = |why: String| SpawnRefusal::Fact { program: program.to_owned(), args: spawned.refused_args(), why };
        // The fact's answer and subject live in a frame of this call: both are copied out
        // (the record's subject, the delivered reply) before it ends.
        let frame = match blaze_mem::Frame::new(blaze_mem::Tag::Other) {
            Ok(frame) => frame,
            Err(e) => return Err(self.refuse(Refusal::Spawn(refused(format!("no frame for the fact's answer: {e}"))))),
        };
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let Some(pins) = &script.spawn_setting.pins else {
            return Err(self.refuse(Refusal::Spawn(refused("the command gave no pins for derived facts".to_owned()))));
        };
        let pins = facts::Pins {
            clang_version_text: &pins.clang_version_text,
            macos_product_version: &pins.macos_product_version,
            macos_build_version: &pins.macos_build_version,
        };
        let answer = match facts::answer(fact, &pins, alloc) {
            Ok(answer) => answer,
            Err(why) => return Err(self.refuse(Refusal::Spawn(refused(why.to_string())))),
        };
        let subject = with alloc = alloc { facts::subject(fact) };
        let digest = reply_digest(answer.code, answer.stdout.as_bytes(), answer.stderr.as_bytes());
        self.record(subject.as_str().to_owned(), Some(digest));
        self.deliver(program, spawned.modes, answer.code, answer.stdout.as_bytes(), answer.stderr.as_bytes())
    }

    /// A compiler probe, answered strictly through the command's
    /// [`crate::probe_clang::CScriptProbes`] strategy seam and content-addressed cache
    /// (`c_tasks_probe::resolve`), recording a per-probe read
    /// (`cc-probe\n<answerer>\n<clang>\n<sdk>\n<key>` -> canonical reply digest before `unspell`).
    /// Never silently switches to an offline table when `c_probes` is absent (rule 3).
    fn spawn_probe(&mut self, program: &str, args: &[&str], spawned: &Decoded<'_>) -> Result<(), Stop> {
        let script = Arc::clone(&self.script);
        let refused = |why: String| SpawnRefusal::Fact { program: program.to_owned(), args: spawned.refused_args(), why };
        let frame = match blaze_mem::Frame::new(blaze_mem::Tag::Other) {
            Ok(frame) => frame,
            Err(e) => return Err(self.refuse(Refusal::Spawn(refused(format!("no frame for the probe's answer: {e}"))))),
        };
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let clang = match blaze_build_script::toolchain::clang_pin(blaze_pins::CLANG_JSON, &script.host) {
            Ok(pin) => pin.sha256,
            Err(why) => return Err(self.refuse(Refusal::Spawn(refused(why.to_string())))),
        };
        let env = child_env(&script.env, spawned, alloc);
        let sdk = env.iter().find(|(k, _)| *k == "SDKROOT").map_or("", |(_, v)| *v);
        let mount = script.cwd();
        let out_dir = script.out_dir();
        // `cc-rs` spawns compiler flag probes (`flag_check.c`) with `.current_dir(OUT_DIR)` or an
        // existing subdirectory beneath `OUT_DIR` (e.g. `aws-lc-sys`'s `out-c11`). `c_tasks_probe`
        // refuses any relative or non-`OUT_DIR` file argument, so `mount`, `out_dir`, and existing
        // clean subdirectories strictly under `out_dir` are hermetic probe working directories
        // (rule 21).
        if let Some(cwd_override) = spawned.cwd {
            let cwd = with alloc = alloc { classify_probe_cwd(cwd_override, mount.as_str(), out_dir) };
            let bad_reason = match cwd {
                ProbeCwd::MountOrOutDir => None,
                ProbeCwd::OutSubdir(rel) => match self.out.get(rel.0.as_str()) {
                    Some(None) => None,
                    Some(Some(_)) => Some("is a regular file under OUT_DIR, not a directory"),
                    None => Some("does not exist under OUT_DIR"),
                },
                ProbeCwd::Disallowed => Some("differs from script cwd and is not under OUT_DIR"),
            };
            if let Some(reason) = bad_reason {
                return Err(self.refuse(Refusal::Spawn(refused(format!(
                    "compiler probe current_dir `{cwd_override}` {reason} (script cwd `{mount}`, OUT_DIR `{out_dir}`, rule 21)"
                )))));
            }
        }
        let out = &self.out;
        let held_digest = |name: &str| out.get(name).and_then(|held| held.as_deref()).map(blaze_sha256::digest);

        #[cfg(not(target_os = "linux"))]
        {
            let table = match c_tasks_probe::Table::parse(blaze_pins::CLANG_ANSWERS_JSON.as_bytes(), alloc) {
                Ok(table) => table,
                Err(why) => return Err(self.refuse(Refusal::Spawn(refused(why.to_string())))),
            };
            let probe = c_tasks_probe::Spawn {
                program,
                args,
                env: env.as_slice(),
                out_dir: script.out_dir(),
                sdk,
                mount: mount.as_str(),
                sdk_id: "",
                stdin: spawned.stdin,
            };
            match table.answer(&clang, &probe, held_digest, alloc) {
                Ok(answer) => self.deliver(program, spawned.modes, answer.code, answer.stdout.as_bytes(), answer.stderr.as_bytes()),
                Err(why) => Err(self.refuse(Refusal::Spawn(refused(why.to_string())))),
            }
        }

        #[cfg(target_os = "linux")]
        {
            let mut held_bytes = |name: &str| out.get(name).and_then(|held| held.as_deref());

            // Oversized probe inputs (exceeding `MAX_PROBE_INPUT_BYTES`) fail explicitly with the
            // named bound error in every `CMode` (rule 3: never silently switch executors or defer).
            if crate::probe_clang::has_oversized_probe_input(args, script.out_dir(), &mut held_bytes, alloc) {
                return Err(self.refuse(Refusal::Spawn(refused(format!(
                    "compiler probe input exceeds {} bytes (rule 3)",
                    crate::probe_clang::MAX_PROBE_INPUT_BYTES
                )))));
            }

            match &script.c_probes {
                Some(crate::probe_clang::CProbeSetting::Ready(c_probes)) => {
                    let configured_sdk = c_probes.sdk_dir.as_ref();
                    if sdk != configured_sdk {
                        return Err(self.refuse(Refusal::Spawn(refused(format!(
                            "compiler probe SDKROOT `{sdk}` does not match configured command SDK `{configured_sdk}` (rule 21)"
                        )))));
                    }
                    let probe = c_tasks_probe::Spawn {
                        program,
                        args,
                        env: env.as_slice(),
                        out_dir: script.out_dir(),
                        sdk,
                        mount: mount.as_str(),
                        sdk_id: &c_probes.sdk_id,
                        stdin: spawned.stdin,
                    };
                    let cache = crate::probe_clang::CacheAdapter(&*c_probes.records);
                    let resolved = match c_tasks_probe::resolve(&*c_probes.answerer, &cache, &clang, &probe, held_digest, &mut held_bytes, alloc) {
                        Ok(resolved) => resolved,
                        Err(why) => return Err(self.refuse(Refusal::Spawn(refused(why.as_str().to_owned())))),
                    };
                    let subject = with alloc = alloc { facts::cc_probe_subject(&resolved.answerer_id, &clang, &c_probes.sdk_digest, &resolved.key) };
                    self.record(subject.as_str().to_owned(), Some(resolved.canonical_digest));
                    let answer = resolved.answered;
                    self.deliver(program, spawned.modes, answer.code, answer.stdout.as_bytes(), answer.stderr.as_bytes())
                }
                Some(crate::probe_clang::CProbeSetting::Unavailable(why)) => {
                    Err(self.refuse(Refusal::Spawn(refused(why.as_ref().to_owned()))))
                }
                None => Err(self.refuse(Refusal::Spawn(refused(
                    "no C compiler probe setting configured on this Script (rule 3)".to_owned(),
                )))),
            }
        }
    }

    /// The spawn sent to the executor as a request record; its written files applied to
    /// `OUT_DIR`, its answer recorded as `spawn:<request key hex>`.
    pub(crate) fn spawn_executor(&mut self, program: &str, args: &[&str], spawned: &Decoded<'_>) -> Result<(), Stop> {
        let script = Arc::clone(&self.script);
        let setting = &script.spawn_setting;
        // The request, its key and the executor's answer live in a frame of this call: what
        // outlives it (the recorded subjects and digests, the files written to `OUT_DIR`) is
        // copied out before it ends.
        let frame = match blaze_mem::Frame::new(blaze_mem::Tag::Other) {
            Ok(frame) => frame,
            Err(e) => return Err(self.refuse(Refusal::Spawn(SpawnRefusal::Executor(format!("`{program}`: no frame for the spawn's request: {e}"))))),
        };
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let no_sandbox = |why: NoSandbox| Refusal::Spawn(SpawnRefusal::NoSandbox { program: program.to_owned(), args: spawned.refused_args(), why });
        let Some(executor) = script.spawner.as_ref() else {
            return Err(self.refuse(no_sandbox(setting.no_sandbox())));
        };
        let name = program.rsplit('/').next().unwrap_or(program);
        let Some(tool) = setting.tools.iter().find(|tool| tool.name == name) else {
            return Err(self.refuse(no_sandbox(NoSandbox::ToolNotPinned)));
        };
        let personality = if script.host.ends_with("-apple-darwin") { Personality::Xnu } else { Personality::Linux };
        let userland = match (setting.userland, &personality) {
            (Some(userland), Personality::Xnu | Personality::Linux) => userland,
            (None, Personality::Xnu) => return Err(self.refuse(no_sandbox(NoSandbox::NoAppleUserland))),
            (None, Personality::Linux) => {
                return Err(self.refuse(Refusal::Spawn(SpawnRefusal::Executor(format!("`{program}`: the command names no guest userland for a Linux tool")))));
            }
        };
        let Tree::Mem { files: tree, submodules, .. } = &script.tree else {
            return Err(self.refuse(Refusal::Spawn(SpawnRefusal::TreeOnDisk { program: program.to_owned(), args: spawned.refused_args() })));
        };
        if let Some((sub, commit)) = submodules.first() {
            let hex = blaze_hex::Hex(commit);
            return Err(self.refuse(Refusal::Spawn(SpawnRefusal::Executor(format!(
                "`{program}`: package contains unpopulated git submodule `{sub}` at commit {hex}; executor spawns refuse unpopulated submodules"
            )))));
        }
        let out_dir = script.out_dir();
        let digest = tree_digest(tree).map_err(|why| self.refuse(why))?;
        let built = with alloc = alloc {
            let text = |value: &str| with alloc = alloc { cap::String::from_str(value) };

            let program_tool = Tool { name: text(&tool.name), digest: tool.digest, guest_path: text(&tool.guest_path) };
            let mut tools = cap::Vec::new();
            for other in setting.tools.iter().filter(|other| other.name != tool.name) {
                tools.push(Tool { name: text(&other.name), digest: other.digest, guest_path: text(&other.guest_path) });
            }
            let mut arg_list = cap::Vec::new();
            for arg in args {
                arg_list.push(text(arg));
            }
            let mut env = cap::Vec::new();
            for (key, value) in child_env(&script.env, spawned, alloc) {
                env.push((text(key), text(value)));
            }
            let cwd = match spawned.cwd {
                None => script.cwd(),
                Some(path) if path.is_empty() || path.starts_with('/') => path.to_owned(),
                Some(path) => format!("{}/{path}", script.cwd()),
            };
            let stdin = cap::Vec::from_slice(spawned.stdin);
            let mut reads = cap::Vec::new();
            reads.push(Input::Tree { path: text(script.root.seen().mount()), digest });
            let mut writes = cap::Vec::new();
            writes.push(text(out_dir));
            let mut present = cap::Vec::new();
            for (rel, bytes) in self.out_files() {
                present.push((text(&format!("{out_dir}/{rel}")), file_digest(bytes)));
            }
            SpawnRequest::new(
                script.step,
                personality,
                MACHINE_V1,
                userland,
                program_tool,
                tools,
                arg_list,
                env,
                text(&cwd),
                stdin,
                reads,
                writes,
                present,
            )
        };
        let request = match built {
            Ok(request) => guard(request, alloc),
            Err(why) => {
                let why = guard(why, alloc);
                return Err(self.refuse(Refusal::Spawn(SpawnRefusal::Executor(format!("`{program}`: its spawn request is refused: {why:?}")))));
            }
        };
        let key = request.0.key(alloc);
        let answered = with alloc = alloc {
            executor.answer(&request.0, &SpawnFiles { tree, seen: script.root.seen(), sandbox: &*self, out_dir })
        };
        let held = match answered {
            Ok(answer) => guard(answer, alloc),
            Err(error) => {
                let error = guard(error, alloc);
                if let SpawnRefused::NoSandbox { why, .. } = &error.0 {
                    return Err(self.refuse(no_sandbox(*why)));
                }
                return Err(self.refuse(Refusal::Spawn(SpawnRefusal::Executor(error.0.to_string()))));
            }
        };
        let answer = &held.0;
        if !crate::spawn_records::answer_fits(answer) {
            return Err(self.refuse(Refusal::Output("spawn answer exceeds record limit".to_owned())));
        }
        let code = match answer.status {
            Status::Code(code) => code,
            Status::Signal(signal) => {
                return Err(self.refuse(Refusal::Spawn(SpawnRefusal::Executor(format!(
                    "`{program}` was ended by signal {signal}, which a build script's spawn reply cannot carry"
                )))));
            }
        };
        self.apply_written(program, out_dir, answer.written.as_slice())?;
        let key = blaze_hex::Hex(&key.0);
        let subject = |prefix: &str| format_scratch(alloc, format_args!("{prefix}{key}")).0.as_str().to_owned();
        self.record(subject(SPAWN_ANSWER), Some(answer.digest(alloc)));
        if let Some(grant) = setting.executor_id(alloc) {
            // The package pin covers a fetched tree (a registry crate's, or a git package's
            // repository at the locked commit, its submodules at their gitlinks' commits: D230).
            // A member's tree is mutable between commands, so reproduce the request's whole
            // read grant with checkout cells.
            if matches!(script.root.seen(), SeenRoot::Package | SeenRoot::Git { .. })
                || (with alloc = alloc { self.record_executor_tree(tree) })
            {
                self.record(subject(SPAWN_GRANT), Some(grant));
            }
        }
        self.deliver(program, spawned.modes, code, answer.stdout.as_slice(), answer.stderr.as_slice())
    }

    /// Project the immutable tree actually supplied to the executor into the same file and
    /// listing observations followed by the checkout sweep. Listings cover negative lookups
    /// (including an empty root); file digests cover edits under an unchanged directory.
    /// A noncanonical or too-large grant keeps the ordinary opaque spawn observation.
    fn record_executor_tree(&mut self, tree: &[(String, Vec<u8>)]) -> bool using alloc: Alloc<'_> {
        use crate::script_sandbox::{READS_CAP, file_answer, listing_answer};
        let room = READS_CAP.saturating_sub(self.reads.len());
        if room < 2 || tree.len() > room - 2 || tree.windows(2).any(|pair| matches!(pair, [a, b] if a.0 >= b.0)) {
            return false;
        }
        // Every edge is one immediate directory entry. A well-formed tree with N edges
        // needs N + 1 observations (one per file or directory, including the root).
        let mut entries = guard(BTreeMap::new(), alloc);
        for (path, _) in tree {
            if path.contains('\0') || path.split('/').any(|part| matches!(part, "" | "." | "..")) {
                return false;
            }
            let mut at = path.as_str();
            let mut folder = false;
            loop {
                let (parent, child) = at.rsplit_once('/').unwrap_or(("", at));
                if let Some(previous) = entries.0.get(&(parent, child)) {
                    if *previous != folder {
                        return false;
                    }
                    break;
                }
                if entries.0.len() == room - 2 {
                    return false;
                }
                entries.0.insert((parent, child), folder);
                if parent.is_empty() {
                    break;
                }
                at = parent;
                folder = true;
            }
        }
        let tagged = |tag: &str, path: &str| format_scratch(alloc, format_args!("{tag}{path}")).0.as_str().to_owned();
        for (path, bytes) in tree {
            self.record(tagged("file:", path), Some(file_answer(bytes)));
        }
        if entries.0.is_empty() {
            self.record("dir:".to_owned(), Some(listing_answer(core::iter::empty())));
        }
        let mut entries = entries.0.iter().peekable();
        while let Some((&(parent, _), _)) = entries.peek().copied() {
            let children = core::iter::from_fn(|| {
                let (&(_, child), &is_dir) = entries.next_if(|((dir, _), _)| *dir == parent)?;
                Some((child.as_bytes(), is_dir))
            });
            self.record(tagged("dir:", parent), Some(listing_answer(children)));
        }
        true
    }

    /// The files an answer wrote or removed, applied to `OUT_DIR` through its limits: a path
    /// outside `OUT_DIR`, or one climbing, is refused by name; a missing folder on the way is
    /// made, counted as a file.
    fn apply_written(&mut self, program: &str, out_dir: &str, written: &[Written]) -> Result<(), Stop> {
        for one in written {
            let path = one.path.as_str();
            let rel = path.strip_prefix(out_dir).and_then(|rest| rest.strip_prefix('/')).unwrap_or("");
            if rel.is_empty() || rel.split('/').any(|part| matches!(part, "" | "." | "..")) {
                return Err(self.refuse(Refusal::Path(format!("the spawned `{program}` wrote {path}, outside OUT_DIR, the only folder a build script's spawn may write"))));
            }
            match &one.bytes {
                Some(bytes) => {
                    for (slash, _) in rel.match_indices('/') {
                        let (folder, _) = rel.split_at(slash);
                        match self.out.get(folder) {
                            Some(None) => {}
                            Some(Some(_)) => {
                                return Err(self.refuse(Refusal::Path(format!("the spawned `{program}` wrote {path}, under a file of OUT_DIR"))));
                            }
                            None => {
                                self.count_file(folder)?;
                                self.out.edit().insert(folder.to_owned(), None);
                            }
                        }
                    }
                    let old = match self.out.get(rel) {
                        Some(None) => {
                            return Err(self.refuse(Refusal::Path(format!("the spawned `{program}` wrote {path}, which is a folder of OUT_DIR"))));
                        }
                        Some(Some(old)) => Some(crate::wire_len(old.len())),
                        None => None,
                    };
                    let new = crate::wire_len(bytes.len());
                    self.grow(new.saturating_sub(old.unwrap_or(0)))?;
                    if old.is_none() {
                        self.count_file(rel)?;
                    }
                    self.out.edit().insert(rel.to_owned(), Some(bytes.as_slice().to_vec()));
                    self.out_bytes = self.out_bytes - old.unwrap_or(0) + new;
                }
                None => match self.out.get(rel) {
                    Some(Some(old)) => {
                        if self.out_file_open(rel) {
                            return Err(self.refuse(Refusal::Path(format!("the spawned `{program}` removed {path}, which the script still has open"))));
                        }
                        let len = crate::wire_len(old.len());
                        self.out.edit().remove(rel);
                        self.out_bytes -= len;
                    }
                    Some(None) => {
                        let prefix = format!("{rel}/");
                        if self.out.range(prefix.clone()..).next().map_or(false, |(key, _)| key.starts_with(prefix.as_str())) {
                            return Err(self.refuse(Refusal::Path(format!("the spawned `{program}` removed {path}, a folder of OUT_DIR that is not empty"))));
                        }
                        self.out.edit().remove(rel);
                    }
                    None => {
                        return Err(self.refuse(Refusal::Path(format!("the spawned `{program}` removed {path}, which OUT_DIR does not hold"))));
                    }
                },
            }
        }
        Ok(())
    }
}
