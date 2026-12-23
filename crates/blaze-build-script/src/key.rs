//! The key of a run's record (rules 21 and 65): a blaze-record base key over everything a run's
//! outputs can depend on that is known before it runs; the tracked reads are its read list,
//! filed under the base; the answer is the outputs record ([`crate::outputs`]).
//!
//! The base covers:
//!
//! - the module: the digest of the script's `wasm32-wasip1` bytes (the module record already
//!   keys the script crate, its build-dependencies, the toolchain and the shim);
//! - the environment given, whole ([`crate::env::Env::encode`]): wasi-libc copies it at start,
//!   so a read of one variable cannot be told from the rest, and the unit's configuration is
//!   what it varies with anyway;
//! - the answers the sandbox gives to a spawn: the pinned compiler's version text and the
//!   probe table ([`crate::probe::answers_id`]), target and cfg tables, and the C mode ([`CMode`]);
//! - the runner's limits, which decide whether a run is cut off.
//!
//! The run's reads (`file:`, `dir:`, `stat:` subjects with the digests found, as the sandbox
//! records them) are not in the base: they are the read list, so an edit of a file the script
//! did not read leaves its record found.

#![blaze::sans_io]

use blaze_ids::{ContentId, Hasher};
use blaze_own::{OnceCell, OnceCellError, OnceCellOpts, Yield};

use crate::env::Env;

/// What a spawn of a C compiler (or `ar`, `cmake`, `pkg-config`) is answered with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum CMode {
    /// Every command's (design A; blaze-cli scripts.rs `C_MODE`): the request is kept in the
    /// record and nothing is compiled at the script's run. `run` and `test` run the requests
    /// later (blaze-cli native_runner_c.rs) and link their built record, never this one.
    Deferred = 0,
    /// For `build`: each request answered by its own record from a sandboxed C toolchain (not
    /// built).
    Built = 1,
}

/// The runner's limits, as the key sees them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RunLimits {
    pub fuel: u64,
    pub memory: u64,
    pub out_dir_bytes: u64,
    pub out_dir_files: u32,
    pub output: u64,
    pub line: u64,
}

impl RunLimits {
    /// The design's limits (build-scripts.md): fuel tens of times the largest generator's,
    /// 1 GiB of memory, `OUT_DIR` 64 MiB in 4096 files, 16 MiB of output, 256 KiB a line.
    pub const STANDARD: RunLimits =
        RunLimits { fuel: 1 << 39, memory: 1 << 30, out_dir_bytes: 64 << 20, out_dir_files: 4096, output: 16 << 20, line: 256 << 10 };
}

/// What the base key is made of.
#[derive(Clone, Copy, Debug)]
pub struct KeyInputs<'k> {
    /// The SHA-256 of the module's bytes.
    pub module: [u8; 32],
    pub env: &'k Env<'k>,
    pub answers: ContentId,
    pub c_mode: CMode,
    pub limits: RunLimits,
    pub runner: RunnerKey<'k>,
}

/// Where the run happens, as the key sees it (D65, [`crate::native::runner`]): decided from the
/// dependency closure before the run.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RunnerKey<'k> {
    /// Native: the pinned C toolchain's shelf digest, the host target the binary is for, and the
    /// C headers' identity known before the run (D69): `macos-sdk <version>` (the version from
    /// the SDK's `SDKSettings.json`), or a pinned sysroot's digest. The headers actually read
    /// are the record's read list ([`crate::toolchain::headers_digest`]), not its key.
    ///
    /// `host_tools`: the host tools it is granted (D71, [`crate::host_tools`]), sorted by name,
    /// each by the SHA-256 of its binary, its row's `runs_out_dir` grant (D112, rule 21)
    /// and the pin table that supplies the remaining grants.
    Native { compiler: [u8; 32], target: &'k str, sysroot: &'k str, host_tools: &'k [HostToolKey<'k>] },
}

/// One granted program's identity. Its pin policy is shared by all programs and
/// hashed separately, so the local installation root never enters this row.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HostToolKey<'k> {
    pub name: &'k str,
    pub digest: [u8; 32],
    /// The row's `runs_out_dir` ([`crate::host_tools::HostTool::runs_out_dir`]): it widens the
    /// script's sandbox, so a row changed only there gives another key (D112, rule 21).
    pub runs_out_dir: bool,
}

impl<'k> HostToolKey<'k> {
    /// The key of one program `tool`'s row grants: `name` the tool's name (or `<tool>+<path>`
    /// for a program it starts), `digest` that program's SHA-256; the grant comes from the row.
    pub fn of(tool: &crate::host_tools::HostTool<'_>, name: &'k str, digest: [u8; 32]) -> HostToolKey<'k> {
        HostToolKey { name, digest, runs_out_dir: tool.runs_out_dir }
    }
}

// No scheduler capability in the key builder. With zero yield rounds a racing
// reader can use its own identical digest while another reader publishes.
struct NoPark;

impl Yield for NoPark {
    fn yield_now(&self) {
        core::hint::spin_loop();
    }
}

fn table_id(cell: &OnceCell<ContentId, NoPark>, hash: impl FnOnce() -> ContentId) -> ContentId {
    if let Some(id) = cell.get() {
        return *id;
    }
    let id = hash();
    match cell.get_or_try_init(|| Ok::<_, core::convert::Infallible>(id)) {
        Ok(published) => *published,
        Err(OnceCellError::Stuck(_)) => id,
        Err(OnceCellError::Failed(never)) => match never {},
    }
}

/// Native scripts and deferred trees use the same host-tool policy. A change to a
/// read grant, PATH placement or exported variable can change the result while
/// leaving every binary byte intact. Both runners select rows from CLANG_JSON.
pub(crate) fn host_tool_policy() -> ContentId {
    static POLICY: OnceCell<ContentId, NoPark> =
        OnceCell::new(OnceCellOpts { name: "host tool pins", yielder: NoPark, rounds: 0 });
    table_id(&POLICY, || ContentId::of("blaze host tool pins 1", blaze_pins::CLANG_JSON.as_bytes()))
}

pub(crate) fn hash_host_tools(hasher: &mut Hasher, tools: &[HostToolKey<'_>]) {
    hasher.update(&crate::wire_len(tools.len()).to_le_bytes());
    if !tools.is_empty() {
        hasher.id(&host_tool_policy());
    }
    for tool in tools {
        hasher.part(tool.name.as_bytes()).part(&tool.digest).update(&[u8::from(tool.runs_out_dir)]);
    }
}

/// The same target tables used by the native and traced `--print=cfg` handlers.
pub const RUSTC_ANSWERS: &str = include_str!("../../../tools/pins/answers/rustc.json");
/// Additional cfg answers for targets defined by Blaze.
pub const OWN_TARGET_ANSWERS: &str = include_str!("../../../tools/pins/answers/own_targets.json");

/// A script can explicitly query a triple other than HOST or TARGET. Bind every
/// answer it can observe, caching the immutable tables' digest per process.
fn print_answers() -> ContentId {
    static ID: OnceCell<ContentId, NoPark> =
        OnceCell::new(OnceCellOpts { name: "rustc print answers", yielder: NoPark, rounds: 0 });
    table_id(&ID, || {
        let mut hasher = Hasher::new("blaze build-script rustc print answers 1");
        hasher
            .part(RUSTC_ANSWERS.as_bytes())
            .part(OWN_TARGET_ANSWERS.as_bytes())
            .part(blaze_pins::RUST_TXT.as_bytes())
            // The target-features header, lists and architecture dispatch live together.
            .part(include_str!("probe.rs").as_bytes());
        for row in &blaze_pins::ARCHIVES {
            hasher.part(row.host.as_bytes()).part(row.target.as_bytes());
        }
        hasher.finish()
    })
}

/// The domain of the base key; a change to what it covers takes the next number.
/// The outputs record's layout word is hashed in too, so a record of another layout is never
/// looked up under a key of this one. 3: a deferred C request's relative paths are rooted at
/// its spawn's folder when recorded (c_tasks.rs `rooted`): a `bzbsout6` record of run 2 holds
/// them as spawned, which the C tasks refuse as host paths, so none is found again. 4: a
/// `--param` value is no longer taken for a path (`rooted` made it `/package/ssp-buffer-size=4`).
/// 5: compiler probes (`cc-probe`) are recorded per probe in the script's read list instead of
/// hashing the whole `tools/pins/answers/clang.json` table into every script's base key.
/// 6: target-specific Rust print answers and corrected deferred C probe routing.
/// 7: host-tool policy, deterministic process environment and stricter output parsing.
pub const DOMAIN: &str = "blaze v2 build-script run 7";

/// The base key.
pub fn base(inputs: &KeyInputs<'_>, scratch: &mut crate::guarded::GuardedVec<'_, u8>) -> ContentId {
    scratch.clear();
    inputs.env.encode(scratch);
    let l = inputs.limits;
    let mut hasher = Hasher::new(DOMAIN);
    hasher
        .update(&crate::outputs::LAYOUT.to_le_bytes())
        .part(&inputs.module)
        .part(scratch)
        .id(&inputs.answers)
        .id(&print_answers())
        .update(&[match inputs.c_mode {
            CMode::Deferred => 0,
            CMode::Built => 1,
        }])
        .update(&l.fuel.to_le_bytes())
        .update(&l.memory.to_le_bytes())
        .update(&l.out_dir_bytes.to_le_bytes())
        .update(&l.out_dir_files.to_le_bytes())
        .update(&l.output.to_le_bytes())
        .update(&l.line.to_le_bytes());
    let RunnerKey::Native { compiler, target, sysroot, host_tools } = inputs.runner;
    hasher.part(b"native").part(&compiler).part(target.as_bytes()).part(sysroot.as_bytes());
    hash_host_tools(&mut hasher, host_tools);
    for (name, value) in crate::toolchain::DETERMINISTIC_SCRIPT_ENV {
        hasher.part(name.as_bytes()).part(value.as_bytes());
    }
    hasher.finish()
}
