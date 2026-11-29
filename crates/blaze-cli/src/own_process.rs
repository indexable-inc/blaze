//! `blaze run` for every program (run.md piece 6 and "The cut to the lazy parent (D124)";
//! bottom.md section 11; decision D103): it runs in its own process, never inside blaze's: its
//! `process::exit` would end blaze, and its `argv` would be blaze's own.
//!
//! The steps, each a failure before the program's first instruction that ends `blaze run` with
//! `program::NOT_RUN` (125, main.rs) and names the step ([`OwnError`]):
//!
//! 1. the records folder under the home (`<HOME>/` [`crate::run_parent::RECORDS`]) and the
//!    lazy parent over the home's one store ([`crate::run_parent::Lazy`] over
//!    [`crate::code_store::HomeCodeStore`]): NOTHING is built yet;
//! 2. today's start list placed and the entry line ([`crate::run_parent::ahead_of`]): the list's
//!    under today's certificate, else the roots' (the one front-end piece made before the start);
//! 3. the launcher found beside this binary ([`LAUNCHER`]);
//! 4. the launcher started with the program's `argv[0]` (the binary target's name), the words
//!    after `--`, the command's own environment plus the run mode's variables ([`start_env`]:
//!    the entry line, and the grants for a hosted program), the command's working directory,
//!    and the command's own terminal as its standard input, output and error;
//! 5. then the parent's loop ([`crate::run_loop::run_program`]), under D103's signal rules,
//!    each first call answered by one step of the record walk, until the program ends: its
//!    status is `blaze run`'s ([`crate::run_parent::status_of`]).
//!
//! THE START LIST (start_list.rs; run.md stage 7, D124). Read before the spawn under the list's
//! name for this (program, request shape). Written under today's certificate, its rows whose
//! record file is there are placed as they are right after the start, before any need is read
//! ([`crate::run_parent::Needs::place_ahead`]); under another, it is its symbols only, and each
//! is resolved at its first call like any other (old code is never published). The parent
//! records its first answers as the program runs, and at exit the list of them is written
//! under today's certificate with today's entry line, unless it equals the one held. A list
//! that does not read (an older form, torn bytes) is said on the error stream, the run starts
//! as with none, and today's list replaces it at exit; a list that could not be written is said
//! there too, after the program's end, and the program's status stands (the run is over; the
//! list is a hint).
//!
//! THE ONE WAIT WITHOUT A DEADLINE (D103, rule 18's named exemption): the program's lifetime
//! is the user's (a server runs for days), so the loop's run has no deadline of its own
//! ([`crate::run_loop::Bounds::run`]); each of its waits is still one tick long, and every
//! step of the parent's own work keeps its bound (the start, a write of answers, the grace
//! after a forwarded SIGTERM). The span it runs in says so: [`PROGRAM_SPAN`].

use core::cell::RefCell;
use core::fmt;
use core::num::{NonZeroU32, NonZeroUsize};
use core::time::Duration;

use blaze_cas::Key as CasKey;
use blaze_cas::plain::{Lent, LentError, Namespace};
use blaze_code::record::{CodeView, Subject, Symbol as CodeSymbol, TrapKind, TrapSource};
use blaze_core::Driver;
use blaze_emit::{Isa, Os};
use blaze_hash::ByHash;
use blaze_ids::{ContentId, Hasher};
use blaze_keyed::kind::ReservedTag;
use blaze_ladder::body_ids::{BodyIds, Form};
use blaze_ladder::code_records::{
    Builder, Callee, CodeKey, CodeStore, EntryError, ForeignStatic, InstanceNames, TierName,
    emit_code_record_for_machine, export_machine,
};
use blaze_ladder::front2::builtins_shim::Routines;
use blaze_ladder::run::make_one::export_lto::{ExportLtoMachine, built_lir_cache_key, prepare_built_lir_in_place};
use blaze_ladder::run::make_one::{BuiltCallee, BuiltForeignStatic, BuiltLir};
use blaze_ladder::run::special::EntryForm;
use blaze_launch::Slot;
use blaze_launch::grants::{self, GrantsError, MOST_BYTES};
use blaze_launch::wire::run::Symbol as WireSymbol;
use blaze_launch::wire::tier_up::{
    MAX_INFLIGHT_TIERUP, TIER_UP_CALL_THRESHOLD, TierUpDown, TierUpReady, TierUpUp, is_tier_up_frame,
};
use blaze_launch::wire::{LONGEST_FRAME, RecordId, split};
use blaze_mem::{Arena, ArenaLocal};
use blaze_own::{AVec, Alloc, Vec};
use blaze_screen::{Step, Watch};
use blaze_typeck::ItemKey;
use bstd::Cx;
use bstd::Deadline;
use bstd::env::VarName;
use bstd::io::Missing;
use bstd::mem::Frame;
use bstd::path::Path;
use bstd::procs::{
    ChannelError, Held, Message, ParentDeath, ParentSignals, Relay, RelayAct, RunChild, RunError,
    RunFault, RunSpec, RunStep, Spawner, Started, Streams, Waited, Write, whole_messages,
};
use bstd::sync::chan::{OwnedChan, RecvError, owned as owned_chan};

use crate::boot_image::{FLAG_SOTA_PROMOTED, SotaOverride};
use crate::code_store::HomeCodeStore;
use crate::host_grants::{HostGrantError, host_grant};
use crate::program::Launch;
use crate::run_bytes::{Chosen, Delivery};
use crate::run_loop::{self, Bounds, LoopError, Ran};
use crate::run_parent::{self, Front, Lazy, Needs, ParentError, Publication, RECORDS, RecordsDir, Resolve, WireOut, status_of, wire_out};
use crate::start_list;
use crate::store::plain_place::StoreAlloc;

/// Why own_process.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// A record for the next run (the verified cache, the PGO profile, the start list, the
    /// program's or the toolchain's root) not kept after the program ended, said on stderr.
    KeptAfterRun,
    /// A stderr line that failed before the run's own error was returned in its place, or after
    /// an earlier failed line was kept ([`keep_unsaid`]).
    Unsaid,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::KeptAfterRun => "kept-after-run: the program has ended and its status is the answer; the failure is said on stderr by name, and the next run builds or verifies what was not kept (the module doc: the list is a hint)",
            Ignore::Unsaid => "unsaid: a line to stderr failed while the run's own outcome was still to be returned; the run's error, or the first failed line when the run did not fail, is returned instead",
        }
    }
}

/// Keeps `told`'s failure in `unsaid`: the first failed stderr line kept, a later one ignored by
/// name ([`Ignore::Unsaid`]).
fn keep_unsaid(unsaid: &mut Option<bstd::out::OutError>, told: Result<(), bstd::out::OutError>) {
    if let Err(why) = told {
        match *unsaid {
            None => *unsaid = Some(why),
            Some(_) => bstd::error::ignored(why, Ignore::Unsaid),
        }
    }
}

/// Sans-IO decision for whether a finished `blaze run` should unlink its `.telem` and `.meta`
/// files immediately on child exit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum RunCleanup {
    UnlinkTelemAndMeta,
    KeepForViewer,
}

/// One of the run viewer's files written into `v2/runs/`, its outcome counted in `files`.
fn publish_run_file(cx: &Cx, dir: &bstd::fs::Dir<bstd::fs::ReadWrite>, name: &str, body: &[u8], files: &mut run_parent::TelemetryFiles) {
    match Path::new(name).map(|rel| dir.publish(cx, &rel, bstd::fs::Content::bytes(body), bstd::fs::Durable::No)) {
        Ok(Ok(_)) => files.written = files.written.saturating_add(1),
        Ok(Err(_)) | Err(_) => files.unwritten = files.unwritten.saturating_add(1),
    }
}

fn decide_run_cleanup(open: blaze_run::viewer::OpenExplore, viewer_active: bool) -> RunCleanup {
    match (open, viewer_active) {
        (blaze_run::viewer::OpenExplore::No, false) => RunCleanup::UnlinkTelemAndMeta,
        (blaze_run::viewer::OpenExplore::Open, _) | (_, true) => RunCleanup::KeepForViewer,
    }
}

/// The span the parent's loop runs in: the wait for the program's end, which D103 exempts from
/// a deadline (the module's doc says why).
pub(crate) const PROGRAM_SPAN: &str = "blaze run: the program to exit (no deadline: the program's lifetime is the user's, D103)";

/// The launcher's file name, beside this binary (crates/blaze-launcher, `[[bin]] name`).
pub(crate) const LAUNCHER: &str = "blaze-launcher";

/// The program's working directory: the command's own (`.` as the start resolves it in this
/// process), as `cargo run` and every shell give a program.
const WORKING_DIR: &str = ".";

/// Why `blaze run` could not run the program in a process of its own. Every one comes before
/// the program's first instruction, or is the parent's own failure while serving it.
#[derive(Debug)]
pub enum OwnError {
    /// The records, the records folder, or a first call.
    Parent(ParentError),
    /// Starting it, serving it, or the parent's signals (D103).
    Loop(LoopError),
    /// The command's world lacks what a run needs (`env`, `fs`, `host`, `exe`, `spawner`).
    Missing(Missing),
    /// This binary's own path has no folder to find the launcher in.
    NoLauncherFolder { exe: std::boxed::Box<str, std::alloc::Global> },
    /// The launcher at `launcher` (beside `exe`) could not be started; `there` says whether a
    /// file is at that path, looked at once the start failed ([`Beside`]).
    NotStarted { launcher: std::boxed::Box<str, std::alloc::Global>, exe: std::boxed::Box<str, std::alloc::Global>, there: Beside, error: bstd::procs::RunError },
    /// `count` `--grant` given to a program whose entry is `form`, not bstd's hosted entry:
    /// only a hosted program is handed grants (its host table); refused, never dropped.
    GrantsNotHosted { count: usize, form: EntryForm },
    /// A `--grant` a hosted program cannot be given (host_grants.rs).
    HostGrant(HostGrantError),
    /// The grants do not fit `BLAZE_LAUNCH_GRANTS` (blaze-launch grants.rs).
    Grants(GrantsError),
    /// The start list could not be read from the store (the store's own refusal).
    StartList(crate::start_list::ListError),
    /// `--open` was passed, but live telemetry is unavailable for this run.
    OpenWithoutTelemetry { why: &'static str },
    /// A line on the command's error stream.
    Out(bstd::out::OutError),
    /// A variable's name blaze reads (`HOME`, `BLAZE_NO_TELEMETRY`) is not a name.
    EnvName(bstd::env::VarNameError),
    /// The command's env may not read a variable the run reads: refused, never taken as unset.
    EnvNotAllowed(bstd::env::NotAllowed),
}

/// The command's variable `name` (`None`: unset); one the env may not read is an error.
fn own_var<'e>(env: &'e bstd::env::Env, name: &str) -> Result<Option<&'e str>, OwnError> {
    let key = VarName::new(name).map_err(OwnError::EnvName)?;
    env.get(&key).map_err(OwnError::EnvNotAllowed)
}

impl fmt::Display for OwnError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rule = "`blaze run` did not start the program (run.md piece 6)";
        match self {
            OwnError::Parent(error) => write!(f, "{error}"),
            OwnError::Loop(error) => write!(f, "{error}"),
            OwnError::Missing(missing) => write!(f, "{rule}: {missing}"),
            OwnError::NoLauncherFolder { exe } => write!(f, "{rule}: this binary's path `{exe}` has no folder, and `{LAUNCHER}` is looked for beside it"),
            OwnError::NotStarted { launcher, exe, there, error } => match there {
                Beside::Absent => write!(f, "{rule}: no `{LAUNCHER}` beside `{exe}` (looked for at `{launcher}`): it is built with blaze and installed next to it ({error})"),
                Beside::Present => write!(f, "{rule}: the launcher `{launcher}` is there and did not start: {error}"),
                Beside::NotLooked(why) => write!(f, "{rule}: the launcher `{launcher}` did not start: {error}; whether it is there could not be looked at: {why}"),
            },
            OwnError::GrantsNotHosted { count, form } => write!(
                f,
                "{rule}: {count} `--grant` given, and the program's entry is `{}`, not bstd's hosted entry: only a hosted program is handed grants (run.md, \"What a program is given\")",
                form.word()
            ),
            OwnError::HostGrant(error) => write!(f, "{rule}: {error}"),
            OwnError::Grants(error) => write!(f, "{rule}: {error}"),
            OwnError::StartList(error) => write!(f, "`blaze run` did not start the program (run.md stage 7): {error}"),
            OwnError::OpenWithoutTelemetry { why } => write!(f, "{rule}: `--open` needs live telemetry, and {why}"),
            OwnError::Out(error) => write!(f, "`blaze run`: the error stream: {error}"),
            OwnError::EnvName(error) => write!(f, "{rule}: {error}"),
            OwnError::EnvNotAllowed(error) => write!(f, "{rule}: {error}"),
        }
    }
}

impl core::error::Error for OwnError {}

/// Whether a file is at the launcher's path, looked at only after its start failed (one stat,
/// on the error's path alone: a start that works costs nothing more).
#[derive(Debug)]
pub enum Beside {
    Absent,
    Present,
    /// The folder or the stat was refused: the refusal's words.
    NotLooked(std::boxed::Box<str, std::alloc::Global>),
}

/// Looks at `launcher` (an absolute path, [`launcher_beside`]): its folder is opened as a tree
/// of its own (bstd `Fs::home` over the folder's parent, the folder's name beneath it) and the
/// file's name is stat'ed there.
fn beside(cx: &Cx, fs: &bstd::fs::Fs, launcher: &str, frame: &Frame) -> Beside {
    let not_looked = |why: &dyn fmt::Display| Beside::NotLooked(std::boxed::Box::from(bstd::mem::format_in!(frame, "{why}").as_str()));
    let Some((folder, file)) = launcher.rsplit_once('/') else { return not_looked(&"the path has no folder") };
    let Some((parent, name)) = folder.rsplit_once('/') else { return not_looked(&"the folder is not an absolute path") };
    let parent = if parent.is_empty() { "/" } else { parent };
    let (name, file) = match (Path::new(name), Path::new(file)) {
        (Ok(name), Ok(file)) => (name, file),
        (Err(why), _) | (_, Err(why)) => return not_looked(&why),
    };
    let dir = match fs.home(cx, parent, &name) {
        Ok(dir) => dir,
        Err(why) => return not_looked(&why),
    };
    match dir.stat(cx, &file) {
        Ok(Some(_)) => Beside::Present,
        Ok(None) => Beside::Absent,
        Err(why) => not_looked(&why),
    }
}

/// The launcher's path: [`LAUNCHER`] in the folder of `exe`, this binary's own path.
pub(crate) fn launcher_beside<'f>(exe: &str, frame: &'f Frame) -> Result<bstd::mem::String<&'f Frame>, OwnError> {
    let Some((folder, _)) = exe.rsplit_once('/') else {
        return Err(OwnError::NoLauncherFolder { exe: std::boxed::Box::from(exe) });
    };
    Ok(bstd::mem::format_in!(frame, "{folder}/{LAUNCHER}"))
}

/// Optional overrides used when `blaze jit-exec` boots a built JIT-on-call executable directly:
/// - `launcher`: spawn the built executable itself (`./out`) with `BLAZE_LAUNCH_FD=3` so
///   `std::env::current_exe()` inside the program resolves to `./out` rather than `blaze-launcher`;
/// - `arg0`: forward the caller's exact `argv[0]`;
/// - `store_home`: locate `.blaze/v2/run/records` and `.blaze/v2/runs` even when the caller cleared
///   `HOME` via `env_clear()`, without injecting `HOME` into the child process's environment;
/// - `pgo_key`: CAS pointer key for persisting the program's cross-run `BPG1` PGO profile on exit.
#[derive(Clone, Copy, Default)]
pub(crate) struct OwnOverrides<'a> {
    pub(crate) launcher: Option<&'a str>,
    pub(crate) arg0: Option<&'a str>,
    pub(crate) store_home: Option<&'a str>,
    pub(crate) pgo_key: Option<blaze_cas::Key>,
}

/// Runs the root package `package` in a process of its own under the lazy parent: the
/// program's status. See the module's doc. `builder` is what its records are made for
/// (run_parent.rs `builder_for`: the edition, the profile's overflow checks and panic strategy,
/// the code builder's identity). `front` makes the front end on demand (run_parent.rs
/// `CommandFront`: the names records and the body ids, each made on the first need of it).
/// `lent` is the command's one store (main.rs opens it before the request and commits it after
/// the answer): the program's code entries are found in it and put into it
/// ([`crate::code_store::HomeCodeStore`]), so the next `blaze run` finds what this one made.
/// `today` is the request's certificate and the start list's name (main.rs's
/// `Effect::StartProgram` site): the list is read under it before the start and written under
/// it at exit (the module's doc). `native` is the program's native library when its image holds
/// native code (engine_native.rs `NativeSend`): named in the child's start
/// (`BLAZE_LAUNCH_NATIVE`) and told as the first frame, before today's list and the
/// personality (blaze-launch wire/run.rs `Down::Native`); `None` sends neither.
#[expect(clippy::too_many_arguments, reason = "the own-process run's edge: each argument one input, handle or allocator of it")]
pub(crate) fn run_own<'h, F: Front<Maker = crate::run_parent::VerifiedRunMaker<'h>>>(
    cx: &Cx,
    launch: &Launch<'_>,
    package: &str,
    builder: Builder,
    front: F,
    native: Option<crate::engine_native::NativeSend<'_>>,
    lent: &crate::store::CommandLent,
    today: start_list::Today,
    overrides: OwnOverrides<'_>,
    grants_wire: Option<&str>,
    run_verified_id: blaze_ids::ContentId,
    closed_crates_digest: [u8; 32],
    // The run's closing count, for the profile's `run` line on every run (phases.rs): set once
    // the program's loop ends, whether it ended well or not.
    counted: &mut Option<crate::run_parent::RunTally>,
    frame: &Frame,
) -> Result<u8, OwnError> {
    let env = launch.env.ok_or(OwnError::Missing(bstd::io::Missing { capability: "env" }))?;
    let fs = launch.fs;
    let host = launch.host;
    let err = launch.err;
    // 1. The records folder, under the home the command was started with (or the built JIT
    // executable's embedded store home when `HOME` was cleared), and the lazy parent: nothing built.
    // The folder is the launcher's `BLAZE_LAUNCH_STORE` either way (the program's native
    // library is a file there, engine_native.rs).
    let home: &str = match overrides.store_home {
        Some(h) => h,
        None => own_var(env, "HOME")?.ok_or_else(|| OwnError::Parent(ParentError::NoHome))?,
    };
    let records = Path::new(RECORDS).map_err(|why| OwnError::Parent(ParentError::Path(why)))?;
    let folder = fs.home(cx, home, &records).map_err(|why| OwnError::Parent(ParentError::Home(why)))?;
    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();
    let toolchain = builder.toolchain;
    // Trusted builders compile portable SOTA features so R2-published `Namespace::PUBLIC` code
    // runs on every machine of the target OS/ISA; developer runs target full host-native features
    // while still hitting portable R2-fetched SOTA records via `load_sota_cas_for_machine`.
    let machine = if crate::store::TRUSTED_BUILDER {
        portable_sota_machine(builder.isa)
    } else {
        export_machine(builder.isa)
    };
    let producer_id = builder.producer.id().0;
    let tier_arena = Arena::new(bstd::mem::Tag::Other);
    let front = TierUpFront::new(front, lent, builder.isa, machine, producer_id, alloc);
    let mut codes = HomeCodeStore::new(lent);
    // THE SEAM LINE: how the records reach the program (run_bytes.rs `Delivery`; `Inline` sends
    // them over descriptor 3 and files none).
    let mut lazy = Lazy::new(cx, front, Chosen::of(Delivery::Inline, RecordsDir { cx, dir: &folder }, alloc), &mut codes, builder, alloc);
    let store = bstd::mem::format_in!(frame, "{}/{RECORDS}", home.trim_end_matches('/'));
    // 2. The start list held for this (program, request shape), read before the spawn; its
    // rows placed, and the entry line.
    let held = start_list::held(lent, &today.name).map_err(OwnError::StartList)?;
    // What the list was, for the profile's start-list line (an older form is said there too).
    let mut listed = run_parent::ListHeld::None;
    let list = match held.map(|bytes| start_list::read(bytes, alloc)) {
        None => None,
        Some(Ok(view)) => {
            // Seed pure `(CodeKey -> RecordId)` hash-skip memo before pre-placement/lazy resolution.
            for (key, record) in view.content_record_ids() {
                lazy.seed_key_record(key, record);
            }
            Some(view.under(&today.certificate))
        }
        Some(Err(why)) => {
            listed = run_parent::ListHeld::Unread(why);
            run_parent::Resolve::watch(&lazy).see(blaze_screen::Step::Says);
            err.line(cx, format_args!("blaze run: {why}; the program starts without it, and this run's list replaces it at exit")).map_err(OwnError::Out)?;
            None
        }
    };
    let mut needs = Needs::new(alloc);
    let mut ahead = wire_out(alloc);
    let mut placed = Vec::new_in(alloc);
    let boot_geom = crate::boot_image::Geometry::for_host().ok();
    let mut boot_image_path: Option<bstd::mem::String<&Frame>> = None;
    let mut boot_image_keys: Vec<(blaze_ids::ContentId, blaze_cas::Key, blaze_cas::Key), _> = Vec::new_in(alloc);
    let mut loaded_sota_symbols: ByHash<[u8; 32], (), Alloc<'_>> = ByHash::new_in(alloc);
    let mut pre_sota_cas_keys: Vec<(CasKey, CasKey), _> = Vec::new_in(alloc);
    // The native library first: before any `Declare` (the child hands the entry over only once
    // it has loaded it).
    if let Some(send) = native {
        needs.tell_native(send.library, send.words, &mut ahead).map_err(OwnError::Parent)?;
    }
    let head = match list {
        Some(start_list::Held::Today(rows)) => {
            listed = run_parent::ListHeld::Today;
            let today_head = rows.head();
            let mut hit = false;
            if native.is_none()
                && today_head.line.form != EntryForm::Comptime
                && let (Some(geom), Some(held_bytes)) = (boot_geom, held)
            {
                let img_key = crate::boot_image::ImageKey::full(&today.certificate, today_head, held_bytes, geom, builder.isa);
                let name_buf = img_key.file_name();
                if let Ok(name) = core::str::from_utf8(&name_buf) {
                    placed.extend(rows.groups());
                    let existing = crate::boot_image::find_and_materialize(cx, &folder, lent, img_key)
                        .ok()
                        .flatten();
                    let existing_has_sota = existing
                        .as_ref()
                        .and_then(|(_, _, img_bytes)| crate::boot_image::ImageView::read(img_bytes).ok())
                        .is_some_and(|view| {
                            view.header.entry_symbol == today_head.line.symbol.0
                                && view.header.geometry == geom
                                && (view.header.flags & FLAG_SOTA_PROMOTED) != 0
                        });
                    // SOTA-first pre-spawn `BZBI01`: if no SOTA-promoted slab exists yet, check
                    // CAS for SOTA records across the start list and pre-build the SOTA `BZBI01`
                    // slab BEFORE spawning the child so run #1 already mmap-boots SOTA code.
                    if existing.is_none() || !existing_has_sota {
                        let mut pre_sota: ByHash<[u8; 32], SotaOverride<'_>, Alloc<'_>> = ByHash::new_in(alloc);
                        for group in placed.iter() {
                            let row = group.code();
                            if pre_sota.contains_key(&row.symbol.0) {
                                continue;
                            }
                            if let Ok(Some((p, r, sota_bytes))) = load_sota_cas_for_machine(
                                lent,
                                row.symbol.0,
                                row.key.0.0,
                                builder.isa,
                                machine.features,
                            ) && CodeView::read(sota_bytes).is_ok_and(|v| v.positions() == 0)
                            {
                                pre_sota_cas_keys.push((p, r));
                                pre_sota.insert(
                                    row.symbol.0,
                                    SotaOverride {
                                        record_id: blaze_blake3::hash(sota_bytes),
                                        code_bytes: sota_bytes,
                                        values: &[],
                                    },
                                );
                            }
                        }
                        let should_build = existing.is_none() || !pre_sota.is_empty();
                        if should_build && !placed.is_empty() {
                            let (img_front, img_store) = lazy.image_sources();
                            let sota_arg = (!pre_sota.is_empty()).then_some(&pre_sota);
                            let mut img_buf = Vec::new_in(alloc);
                            if let Ok(true) = crate::boot_image::build_from_today_groups_with_sota(
                                today_head,
                                placed.as_slice(),
                                img_front,
                                img_store,
                                sota_arg,
                                geom,
                                false,
                                alloc,
                                &mut img_buf,
                            ) && let Ok(view) = crate::boot_image::ImageView::read(img_buf.as_slice())
                                && view.header.entry_symbol == today_head.line.symbol.0
                                && view.header.geometry == geom
                                && let Ok((ptr, rec)) = crate::boot_image::save_cas(lent, img_key, img_buf.as_slice())
                                && crate::boot_image::materialize_file_replace(cx, &folder, img_key, img_buf.as_slice()).is_ok()
                            {
                                if (view.header.flags & FLAG_SOTA_PROMOTED) != 0 {
                                    record_loaded_sota_symbols(&view, placed.as_slice(), &mut loaded_sota_symbols, alloc);
                                }
                                needs.load_boot_image(&view, placed.as_slice()).map_err(OwnError::Parent)?;
                                lazy.note_boot_image_loaded(placed.as_slice());
                                boot_image_keys.push((img_key.root_id(), ptr, rec));
                                boot_image_path = Some(bstd::mem::format_in!(frame, "{}/{name}", store.as_str()));
                                hit = true;
                            }
                        }
                    }
                    if !hit
                        && let Some((ptr, rec, img_bytes)) = existing
                        && let Ok(view) = crate::boot_image::ImageView::read(img_bytes)
                        && view.header.entry_symbol == today_head.line.symbol.0
                        && view.header.geometry == geom
                    {
                        if (view.header.flags & FLAG_SOTA_PROMOTED) != 0 {
                            record_loaded_sota_symbols(&view, placed.as_slice(), &mut loaded_sota_symbols, alloc);
                        }
                        needs.load_boot_image(&view, placed.as_slice()).map_err(OwnError::Parent)?;
                        lazy.note_boot_image_loaded(placed.as_slice());
                        boot_image_keys.push((img_key.root_id(), ptr, rec));
                        boot_image_path = Some(bstd::mem::format_in!(frame, "{}/{name}", store.as_str()));
                        hit = true;
                    }
                }
            }
            if hit {
                today_head
            } else {
                placed.clear();
                run_parent::ahead_of(Some(rows), &mut lazy, &mut needs, &mut placed, &mut ahead).map_err(OwnError::Parent)?
            }
        }
        // Another certificate's list: derive today's fresh `StartHead` from `lazy.head()`, collect
        // proven closed groups PLUS unchanged workspace functions hitting CAS (so a 1-line
        // workspace edit keeps ~99% of the program in the instant-load SOTA-first `BZBI01` slab),
        // and leave edited/new functions stubbed for lazy on-demand compile.
        Some(start_list::Held::Other(symbols)) => {
            listed = run_parent::ListHeld::Other;
            lazy.make_by(run_parent::Codes::Pooled);
            let closed = lazy.verified_closed_contents(alloc);
            let mut hit_head = None;
            if native.is_none()
                && let Some(geom) = boot_geom
            {
                let closed_groups = if closed.is_empty() {
                    Vec::new_in(alloc)
                } else {
                    crate::boot_image::filter_standing_groups(symbols.closed_groups(&closed), alloc)
                };
                let fresh_head = lazy.head().map_err(OwnError::Parent)?;
                if fresh_head.line.form != EntryForm::Comptime {
                    // Collect unchanged workspace functions from the prior start list that hit CAS.
                    let mut all_syms: Vec<blaze_launch::wire::Symbol, _> = Vec::new_in(alloc);
                    all_syms.extend(symbols.iter());
                    let mut closed_placed: Vec<([u8; 32], crate::run_ids::Runnable), _> =
                        Vec::with_capacity_in(closed_groups.len(), alloc);
                    let mut closed_statics: Vec<[u8; 32], _> = Vec::new_in(alloc);
                    for g in closed_groups.iter() {
                        closed_placed.push((g.code().symbol.0, crate::run_ids::Runnable::listed(g)));
                        for d in g.view().data() {
                            closed_statics.push(d.symbol.0);
                        }
                    }
                    let unchanged_ws = lazy
                        .collect_unchanged_workspace_groups(
                            all_syms.as_slice(),
                            closed_placed.as_slice(),
                            closed_statics.as_slice(),
                            alloc,
                        )
                        .unwrap_or_else(|_| Vec::new_in(alloc));

                    if !unchanged_ws.is_empty() {
                        // Build a combined SOTA-first `BZBI01` slab containing closed groups +
                        // unchanged workspace overlay groups; edited functions stay stubbed.
                        let mut combined_owned: Vec<crate::run_parent::OwnedGroup<'_>, _> =
                            Vec::with_capacity_in(closed_groups.len() + unchanged_ws.len(), alloc);
                        let mut overlay_hash = Hasher::new("blaze-cli warm boot overlay key 1");
                        for g in closed_groups.iter() {
                            let v = g.view();
                            let mut data = Vec::new_in(alloc);
                            data.extend(v.data());
                            let mut named = Vec::new_in(alloc);
                            named.extend(v.named());
                            let mut values = Vec::new_in(alloc);
                            for chunk in v.values() {
                                values.extend_from_slice(chunk);
                            }
                            let code = g.code();
                            overlay_hash.part(&code.symbol.0).part(&code.key.0.0).part(&code.record.0);
                            combined_owned.push(crate::run_parent::OwnedGroup { data, named, values, code });
                        }
                        for (og, _) in unchanged_ws.iter() {
                            let code = og.code;
                            overlay_hash.part(&code.symbol.0).part(&code.key.0.0).part(&code.record.0);
                        }
                        let overlay_tag = overlay_hash.finish();
                        let overlay_key = crate::boot_image::ImageKey::full(
                            &today.certificate,
                            fresh_head,
                            &overlay_tag.0,
                            geom,
                            builder.isa,
                        );
                        let mut pre_sota: ByHash<[u8; 32], SotaOverride<'_>, Alloc<'_>> = ByHash::new_in(alloc);
                        let mut lookup_sota = |code: start_list::Row| {
                            if pre_sota.contains_key(&code.symbol.0) {
                                return;
                            }
                            if let Ok(Some((p, r, sota_bytes))) = load_sota_cas_for_machine(
                                lent,
                                code.symbol.0,
                                code.key.0.0,
                                builder.isa,
                                machine.features,
                            ) && CodeView::read(sota_bytes).is_ok_and(|v| v.positions() == 0)
                            {
                                pre_sota_cas_keys.push((p, r));
                                pre_sota.insert(
                                    code.symbol.0,
                                    SotaOverride {
                                        record_id: blaze_blake3::hash(sota_bytes),
                                        code_bytes: sota_bytes,
                                        values: &[],
                                    },
                                );
                            }
                        };
                        for og in combined_owned.iter() {
                            lookup_sota(og.code);
                        }
                        for (og, _) in unchanged_ws.iter() {
                            lookup_sota(og.code);
                        }
                        let sota_arg = (!pre_sota.is_empty()).then_some(&pre_sota);
                        let name_buf = overlay_key.file_name();
                        let (img_front, img_store) = lazy.image_sources();
                        let mut img_buf = Vec::new_in(alloc);
                        let combined_iter = combined_owned
                            .iter()
                            .map(crate::run_parent::OwnedGroup::as_group)
                            .chain(unchanged_ws.iter().map(|(og, _)| og.as_group()));
                        if let Ok(name) = core::str::from_utf8(&name_buf)
                            && let Ok(true) = crate::boot_image::build_from_groups_with_sota(
                                fresh_head,
                                combined_iter,
                                img_front,
                                img_store,
                                sota_arg,
                                geom,
                                true,
                                alloc,
                                &mut img_buf,
                            )
                            && let Ok(view) = crate::boot_image::ImageView::read(img_buf.as_slice())
                            && view.header.entry_symbol == fresh_head.line.symbol.0
                            && view.header.geometry == geom
                            && let Ok((ptr, rec)) = crate::boot_image::save_cas(lent, overlay_key, img_buf.as_slice())
                            && crate::boot_image::materialize_file_replace(cx, &folder, overlay_key, img_buf.as_slice()).is_ok()
                        {
                            if (view.header.flags & FLAG_SOTA_PROMOTED) != 0 {
                                let rows_iter = combined_owned
                                    .iter()
                                    .map(|og| og.code)
                                    .chain(unchanged_ws.iter().map(|(og, _)| og.code));
                                record_loaded_sota_symbols_rows(&view, rows_iter, &mut loaded_sota_symbols, alloc);
                            }
                            let load_iter = combined_owned
                                .iter()
                                .map(crate::run_parent::OwnedGroup::as_group)
                                .chain(unchanged_ws.iter().map(|(og, _)| og.as_group()));
                            needs.load_boot_image_groups(&view, load_iter).map_err(OwnError::Parent)?;
                            placed.extend_from_slice(closed_groups.as_slice());
                            lazy.note_boot_image_loaded(placed.as_slice());
                            lazy.note_boot_image_overlay_loaded(unchanged_ws.as_slice());
                            boot_image_keys.push((overlay_key.root_id(), ptr, rec));
                            boot_image_path = Some(bstd::mem::format_in!(frame, "{}/{name}", store.as_str()));
                            let _ = lazy.prewarm_start_list(symbols, placed.as_slice());
                            hit_head = Some(fresh_head);
                        }
                    }

                    // Fallback when no unchanged workspace groups overlaid (or overlay build skipped):
                    // use or SOTA-prebuild the closed-prefix `BZBI01` slab.
                    if hit_head.is_none() && !closed_groups.is_empty() {
                        let closed_key = crate::boot_image::ImageKey::closed_prefix(
                            closed_crates_digest,
                            fresh_head,
                            closed_groups.as_slice(),
                            geom,
                            builder.isa,
                        );
                        let name_buf = closed_key.file_name();
                        if let Ok(name) = core::str::from_utf8(&name_buf) {
                            let existing = crate::boot_image::find_and_materialize(cx, &folder, lent, closed_key)
                                .ok()
                                .flatten();
                            let existing_has_sota = existing
                                .as_ref()
                                .and_then(|(_, _, img_bytes)| crate::boot_image::ImageView::read(img_bytes).ok())
                                .is_some_and(|view| {
                                    view.header.entry_symbol == fresh_head.line.symbol.0
                                        && view.header.geometry == geom
                                        && (view.header.flags & FLAG_SOTA_PROMOTED) != 0
                                });
                            if existing.is_none() || !existing_has_sota {
                                let mut pre_sota: ByHash<[u8; 32], SotaOverride<'_>, Alloc<'_>> = ByHash::new_in(alloc);
                                for g in closed_groups.iter() {
                                    let row = g.code();
                                    if pre_sota.contains_key(&row.symbol.0) {
                                        continue;
                                    }
                                    if let Ok(Some((p, r, sota_bytes))) = load_sota_cas_for_machine(
                                        lent,
                                        row.symbol.0,
                                        row.key.0.0,
                                        builder.isa,
                                        machine.features,
                                    ) && CodeView::read(sota_bytes).is_ok_and(|v| v.positions() == 0)
                                    {
                                        pre_sota_cas_keys.push((p, r));
                                        pre_sota.insert(
                                            row.symbol.0,
                                            SotaOverride {
                                                record_id: blaze_blake3::hash(sota_bytes),
                                                code_bytes: sota_bytes,
                                                values: &[],
                                            },
                                        );
                                    }
                                }
                                if existing.is_none() || !pre_sota.is_empty() {
                                    let (img_front, img_store) = lazy.image_sources();
                                    let sota_arg = (!pre_sota.is_empty()).then_some(&pre_sota);
                                    let mut img_buf = Vec::new_in(alloc);
                                    if let Ok(true) = crate::boot_image::build_from_today_groups_with_sota(
                                        fresh_head,
                                        closed_groups.as_slice(),
                                        img_front,
                                        img_store,
                                        sota_arg,
                                        geom,
                                        true,
                                        alloc,
                                        &mut img_buf,
                                    ) && let Ok(view) = crate::boot_image::ImageView::read(img_buf.as_slice())
                                        && view.header.entry_symbol == fresh_head.line.symbol.0
                                        && view.header.geometry == geom
                                        && let Ok((ptr, rec)) = crate::boot_image::save_cas(lent, closed_key, img_buf.as_slice())
                                        && crate::boot_image::materialize_file_replace(cx, &folder, closed_key, img_buf.as_slice()).is_ok()
                                    {
                                        if (view.header.flags & FLAG_SOTA_PROMOTED) != 0 {
                                            record_loaded_sota_symbols(&view, closed_groups.as_slice(), &mut loaded_sota_symbols, alloc);
                                        }
                                        needs.load_boot_image(&view, closed_groups.as_slice()).map_err(OwnError::Parent)?;
                                        placed.extend_from_slice(closed_groups.as_slice());
                                        lazy.note_boot_image_loaded(placed.as_slice());
                                        boot_image_keys.push((closed_key.root_id(), ptr, rec));
                                        boot_image_path = Some(bstd::mem::format_in!(frame, "{}/{name}", store.as_str()));
                                        let _ = lazy.prewarm_start_list(symbols, placed.as_slice());
                                        hit_head = Some(fresh_head);
                                    }
                                }
                            }
                            if hit_head.is_none()
                                && let Some((ptr, rec, img_bytes)) = existing
                                && let Ok(view) = crate::boot_image::ImageView::read(img_bytes)
                                && view.header.entry_symbol == fresh_head.line.symbol.0
                                && view.header.geometry == geom
                            {
                                if (view.header.flags & FLAG_SOTA_PROMOTED) != 0 {
                                    record_loaded_sota_symbols(&view, closed_groups.as_slice(), &mut loaded_sota_symbols, alloc);
                                }
                                needs.load_boot_image(&view, closed_groups.as_slice()).map_err(OwnError::Parent)?;
                                placed.extend_from_slice(closed_groups.as_slice());
                                lazy.note_boot_image_loaded(placed.as_slice());
                                boot_image_keys.push((closed_key.root_id(), ptr, rec));
                                boot_image_path = Some(bstd::mem::format_in!(frame, "{}/{name}", store.as_str()));
                                let _ = lazy.prewarm_start_list(symbols, placed.as_slice());
                                hit_head = Some(fresh_head);
                            }
                        }
                    }
                }
            }
            let other_head = match hit_head {
                Some(h) => h,
                None => run_parent::ahead_of_closed(symbols, &closed, &mut lazy, &mut needs, &mut placed, &mut ahead).map_err(OwnError::Parent)?,
            };
            let _ = lazy.complete_prefetched();
            lazy.make_by(run_parent::Codes::Serial);
            other_head
        }
        None => run_parent::ahead_of(None, &mut lazy, &mut needs, &mut placed, &mut ahead).map_err(OwnError::Parent)?,
    };
    let line = head.line;
    let entry = bstd::mem::format_in!(frame, "{line}");
    // 3. The launcher (either the built JIT executable itself, or `blaze-launcher` beside `blaze`).
    let exe = host.exe().map_err(OwnError::Missing)?;
    let default_launcher = match overrides.launcher {
        Some(_) => None,
        None => Some(launcher_beside(&exe, frame)?),
    };
    let launcher_path: &str = match (overrides.launcher, default_launcher.as_ref()) {
        (Some(path), _) => path,
        (None, Some(path)) => path.as_str(),
        (None, None) => unreachable!(),
    };
    // 4. Its environment: the command's own, then the run mode's, then `__BLAZE_GRANTS`.
    let mut granted = [0u8; MOST_BYTES];
    let mut vars: Vec<(&str, &str), &Frame> = Vec::new_in(frame);
    start_env(env.each(), store.as_str(), entry.as_str(), line.form, launch.grants, &mut granted, frame, &mut vars)?;
    apply_blaze_grants(&mut vars, grants_wire);
    // `launch_env` left out any `BLAZE_LAUNCH_NATIVE` / `BLAZE_LAUNCH_IMAGE` of the command's own.
    if let Some(send) = native {
        vars.push(("BLAZE_LAUNCH_NATIVE", send.hex));
    }
    if let Some(ref path) = boot_image_path {
        vars.push(("BLAZE_LAUNCH_IMAGE", path.as_str()));
    }
    // Live shared-memory telemetry ring (non-comptime, opt-out via `BLAZE_NO_TELEMETRY=1`);
    // opening the Explore web page is opt-in via `blaze run --open`.
    let no_telemetry = own_var(env, "BLAZE_NO_TELEMETRY")?.is_some();
    let run_stem = if line.form != EntryForm::Comptime && !no_telemetry {
        let cert = today.certificate.prefix();
        Some(bstd::mem::format_in!(
            frame,
            "{}-{}",
            package,
            blaze_hex::Hex(&cert[..4]),
        ))
    } else {
        None
    };
    let telem_path = run_stem.as_ref().map(|stem| {
        bstd::mem::format_in!(frame, "{}/.blaze/v2/runs/{}.telem", home.trim_end_matches('/'), stem.as_str())
    });
    // The run viewer's folder, with telemetry on: one it cannot open is counted (TelemetryFiles).
    let mut files = run_stem.as_ref().map(|_| run_parent::TelemetryFiles::NONE);
    let runs_dir = match files.as_mut() {
        None => None,
        Some(files) => {
            let rel = Path::new(".blaze/v2/runs").map_err(|why| OwnError::Parent(ParentError::Path(why)))?;
            match fs.home(cx, home, &rel) {
                Ok(dir) => Some(dir),
                Err(_) => {
                    files.folder_unopened = true;
                    None
                }
            }
        }
    };
    if let (Some(dir), Some(stem), Some(files)) = (runs_dir.as_ref(), run_stem.as_ref(), files.as_mut()) {
        let reason = match listed {
            run_parent::ListHeld::Today => "Certificate cache hit (start list pre-placed)",
            run_parent::ListHeld::Other => "Certificate changed (source or dependency edit invalidated start list)",
            run_parent::ListHeld::None => "Cold first build (no prior start list for this target)",
            run_parent::ListHeld::Unread(_) => "Prior start list unreadable (rebuilding fresh list)",
        };
        let body = bstd::mem::format_in!(
            frame,
            "{{\"id\":\"{}\",\"package\":\"{}\",\"command\":\"blaze run\",\"status\":\"running\",\"exit_code\":null,\"errors\":0,\"warnings\":0,\"reached\":{},\"found\":{},\"made\":0,\"placed\":{},\"resolved\":0,\"frontend_built\":\"pending\",\"recompile_reason\":\"{}\",\"phases\":[]}}\n",
            stem.as_str(),
            package,
            placed.len(),
            placed.len(),
            placed.len(),
            reason,
        );
        let name = bstd::mem::format_in!(frame, "{}.build.json", stem.as_str());
        publish_run_file(cx, dir, name.as_str(), body.as_bytes(), files);
    }
    let telemetry = match (line.form, no_telemetry, telem_path.as_ref()) {
        (_, _, Some(path)) => Telemetry::On(path.as_str()),
        (EntryForm::Comptime, _, None) => Telemetry::Comptime,
        (_, _, None) => Telemetry::DisabledByEnv,
    };
    explore_env(launch.open, telemetry, &mut vars)?;
    let spawner = host.spawner().map_err(OwnError::Missing)?;
    // The program's command line, for every entry form: its name first (`arg0`), then the args.
    let arg0 = overrides.arg0.unwrap_or(package);
    let started = run_loop::Launch { launcher: launcher_path, arg0, args: launch.args, env: &vars, dir: WORKING_DIR };
    // 5. The loop, in the span that names its one exempt wait; today's list placed first.
    // Non-comptime runs opt into background SOTA tier-up (`TierUpDown::Enable` appended after
    // any `Down::Native`, `Down::Personality`, and start-list pre-placements).
    let mut promoted_sota: ByHash<[u8; 32], SotaPromoted<'_>, Alloc<'_>> = ByHash::new_in(alloc);
    let mut sota_cas_keys: Vec<(CasKey, CasKey), Alloc<'_>> = Vec::new_in(alloc);
    let mut blzlir_cas_keys: Vec<CasKey, Alloc<'_>> = Vec::new_in(alloc);
    let ran = {
        let cx = cx.span(PROGRAM_SPAN);
        if line.form == EntryForm::Comptime {
            run_loop::run_program(&cx, &spawner, &started, &mut needs, &mut lazy, &ahead, alloc)
        } else {
            let mut enable_buf: AVec<'_, u8> = Vec::new_in(alloc);
            let max_inflight = u32::try_from(MAX_INFLIGHT_TIERUP).unwrap_or(u32::MAX);
            let enable_msg = TierUpDown::Enable { threshold: TIER_UP_CALL_THRESHOLD, max_inflight };
            if enable_msg.encode(0, &mut enable_buf).is_ok() {
                ahead.extend_from_slice(enable_buf.as_slice());
            }
            run_program_tiered(
                &cx,
                &spawner,
                &started,
                &mut needs,
                &mut lazy,
                &ahead,
                lent,
                builder.isa,
                machine,
                &tier_arena,
                &loaded_sota_symbols,
                &mut promoted_sota,
                &mut sota_cas_keys,
                &mut blzlir_cas_keys,
                alloc,
            )
        }
    };
    let tally = lazy.tally();
    let start_tally = needs.start_tally(lazy.built(), listed);
    *counted = Some(run_parent::RunTally { codes: tally, start: start_tally, lowerings: lazy.lowering_counts(), walk: lazy.walk_counts(), telemetry: files });
    if let (Some(dir), Some(stem), Some(files)) = (runs_dir.as_ref(), run_stem.as_ref(), files.as_mut()) {
        let exit_code = ran.as_ref().ok().map(|r| r.status);
        let status_str = match exit_code {
            Some(0) => "ok",
            Some(_) | None => "failed",
        };
        let exit_json = match exit_code {
            Some(code) => bstd::mem::format_in!(frame, "{code}"),
            None => bstd::mem::format_in!(frame, "null"),
        };
        let (fe_built, reason) = match (start_tally.held, start_tally.built) {
            (run_parent::ListHeld::Today, run_parent::Built::No) => (
                "no",
                "100% certificate cache hit — zero front-end work, all functions served from cache",
            ),
            (run_parent::ListHeld::Today, run_parent::Built::Need { .. }) => (
                "lazy_need",
                "Start list hit, but a newly reached code path triggered lazy front-end resolution",
            ),
            (run_parent::ListHeld::Other, _) => (
                "head",
                "Certificate changed (source or dependency edit) — re-resolved changed functions",
            ),
            (run_parent::ListHeld::None, _) => (
                "head",
                "Cold first run — compiled reached functions and recorded start list for next run",
            ),
            (run_parent::ListHeld::Unread(_), _) => (
                "head",
                "Prior start list schema changed — rebuilt fresh start list",
            ),
            (run_parent::ListHeld::Today, run_parent::Built::Head) => (
                "head",
                "Rebuilt start head under today's certificate",
            ),
        };
        let body = bstd::mem::format_in!(
            frame,
            "{{\"id\":\"{}\",\"package\":\"{}\",\"command\":\"blaze run\",\"status\":\"{}\",\"exit_code\":{},\"errors\":{},\"warnings\":0,\"reached\":{},\"found\":{},\"made\":{},\"placed\":{},\"resolved\":{},\"frontend_built\":\"{}\",\"recompile_reason\":\"{}\",\"phases\":[]}}\n",
            stem.as_str(),
            package,
            status_str,
            exit_json.as_str(),
            if exit_code == Some(0) { 0u32 } else { 1u32 },
            tally.reached,
            tally.found,
            tally.made,
            start_tally.placed,
            start_tally.resolved,
            fe_built,
            reason,
        );
        let name = bstd::mem::format_in!(frame, "{}.build.json", stem.as_str());
        publish_run_file(cx, dir, name.as_str(), body.as_bytes(), files);
        // Reclaim the 256 KiB `.telem` ring and `.meta` immediately on child exit when `--open`
        // was not passed and no live viewer holds `v2/runs/viewer.lock` (1 stat fast path when
        // no viewer has run; leaves files for the viewer's 15s collector when one is active).
        let viewer_active = match launch.open {
            blaze_run::viewer::OpenExplore::Open => true,
            // A `.blaze` folder it cannot open: whether a viewer is there is unknown, so the ring
            // is kept (as under a viewer) for `blaze gc`, and that is counted.
            blaze_run::viewer::OpenExplore::No => match Path::new(".blaze").map(|rel| fs.home(cx, home, &rel)) {
                Ok(Ok(blaze_dir)) => crate::gc::viewer_lock_is_held(cx, &blaze_dir),
                Ok(Err(_)) | Err(_) => {
                    files.viewer_unknown = true;
                    true
                }
            },
        };
        if decide_run_cleanup(launch.open, viewer_active) == RunCleanup::UnlinkTelemAndMeta {
            for ext in [".telem", ".meta"] {
                let leaf = bstd::mem::format_in!(frame, "{}{ext}", stem.as_str());
                match Path::new(leaf.as_str()).map(|rel| dir.remove(cx, &rel, bstd::fs::Durable::No)) {
                    Ok(Ok(_)) => files.removed = files.removed.saturating_add(1),
                    Ok(Err(error)) if error.kind == bstd::fs::FsKind::NotFound => {}
                    Ok(Err(_)) | Err(_) => files.unremoved = files.unremoved.saturating_add(1),
                }
            }
        }
    }
    if let Some(tally) = counted.as_mut() {
        tally.telemetry = files;
    }
    // A crash the program's handler told by place, named while the walk is alive (rule 19,
    // run_fault.rs): the fn by its path, the trap by the instruction in its record.
    let mut struck_in = bstd::mem::Bytes::new_in(frame, "the code record a crash struck in");
    let crash = needs.fault().map(|fault| {
        let record = match fault.at {
            Some(spot) if spot.placed == blaze_launch::wire::fault::Placed::Code => Some(lazy.read_record(&spot.record, &mut struck_in).map(|()| struck_in.as_slice())),
            _ => None,
        };
        crate::run_fault::report(fault, &mut lazy, record)
    });
    // Encode this run's start list before dropping `lazy` so we can build & persist both the
    // full `Held::Today` and `Closed` prefix `WarmBootImage`s while `lazy.image_sources()` is live.
    let mut bytes = blaze_own::Vec::new_in(alloc);
    let encoded_list = needs.first().encode(&today.certificate, head, &mut bytes).map_err(start_list::ListError::Cap);
    let verified = lazy.take_verified();
    if ran.is_ok()
        && native.is_none()
        && line.form != EntryForm::Comptime
        && encoded_list.is_ok()
        && let Some(geom) = boot_geom
    {
        let (img_front, img_store) = lazy.image_sources();
        let mut sota_overrides: ByHash<[u8; 32], SotaOverride<'_>, Alloc<'_>> = ByHash::new_in(alloc);
        for (&sym, &prom) in promoted_sota.iter() {
            sota_overrides.insert(sym, SotaOverride { record_id: prom.record_id, code_bytes: prom.code_bytes, values: &[] });
        }
        for group in needs.first().groups() {
            let sym = group.code.symbol.0;
            if sota_overrides.contains_key(&sym) {
                continue;
            }
            if let Ok(Some((ptr, rec, sota_bytes))) = load_sota_cas_for_machine(
                lent,
                sym,
                group.code.key.0.0,
                builder.isa,
                machine.features,
            ) && CodeView::read(sota_bytes).is_ok_and(|view| view.positions() == 0)
            {
                sota_cas_keys.push((ptr, rec));
                sota_overrides.insert(
                    sym,
                    SotaOverride {
                        record_id: blaze_blake3::hash(sota_bytes),
                        code_bytes: sota_bytes,
                        values: &[],
                    },
                );
            }
        }
        let has_sota = !sota_overrides.is_empty();
        let sota_arg = has_sota.then_some(&sota_overrides);
        let newly_promoted = !promoted_sota.is_empty();
        // 1. Full `Held::Today` warm-boot image (preferring SOTA records over -O0 when available).
        let full_key = crate::boot_image::ImageKey::full(&today.certificate, head, bytes.as_slice(), geom, builder.isa);
        match crate::boot_image::load_cas(lent, full_key) {
            Ok(Some((ptr, rec, existing))) => {
                let existing_has_sota = crate::boot_image::ImageView::read(existing)
                    .is_ok_and(|view| (view.header.flags & FLAG_SOTA_PROMOTED) != 0);
                if has_sota && (!existing_has_sota || newly_promoted) {
                    let mut img_buf = Vec::new_in(alloc);
                    if let Ok(true) = crate::boot_image::build_from_groups_with_sota(
                        head,
                        needs.first().groups(),
                        img_front,
                        img_store,
                        sota_arg,
                        geom,
                        false,
                        alloc,
                        &mut img_buf,
                    ) && let Ok((new_ptr, new_rec)) = crate::boot_image::save_cas(lent, full_key, img_buf.as_slice())
                        && crate::boot_image::materialize_file_replace(cx, &folder, full_key, img_buf.as_slice()).is_ok()
                    {
                        boot_image_keys.push((full_key.root_id(), new_ptr, new_rec));
                    } else if crate::boot_image::materialize_file(cx, &folder, full_key, existing).is_ok() {
                        boot_image_keys.push((full_key.root_id(), ptr, rec));
                    }
                } else if crate::boot_image::materialize_file(cx, &folder, full_key, existing).is_ok() {
                    boot_image_keys.push((full_key.root_id(), ptr, rec));
                }
            }
            Ok(None) => {
                let mut img_buf = Vec::new_in(alloc);
                if let Ok(true) = crate::boot_image::build_from_groups_with_sota(
                    head,
                    needs.first().groups(),
                    img_front,
                    img_store,
                    sota_arg,
                    geom,
                    false,
                    alloc,
                    &mut img_buf,
                ) && let Ok((ptr, rec)) = crate::boot_image::save_cas(lent, full_key, img_buf.as_slice())
                    && crate::boot_image::materialize_file(cx, &folder, full_key, img_buf.as_slice()).is_ok()
                {
                    boot_image_keys.push((full_key.root_id(), ptr, rec));
                }
            }
            Err(_) => {}
        }
        // 2. `Closed` prefix warm-boot image so the next 1-line workspace edit (`Held::Other`)
        //    maps all closed toolchain/dependency functions in ~15 ms and only overlays changed fns.
        if let Some(ref verified_ref) = verified {
            let closed_set = verified_ref.closed_contents(alloc);
            if !closed_set.is_empty()
                && let Ok(list_view) = start_list::read(bytes.as_slice(), alloc)
                && let start_list::Held::Today(today_rows) = list_view.under(&today.certificate)
            {
                let closed_groups = crate::boot_image::filter_standing_groups(
                    today_rows.groups().filter(|g| closed_set.contains(&g.code().key.0.0)),
                    alloc,
                );
                if !closed_groups.is_empty() {
                    let closed_key = crate::boot_image::ImageKey::closed_prefix(
                        closed_crates_digest,
                        head,
                        closed_groups.as_slice(),
                        geom,
                        builder.isa,
                    );
                    match crate::boot_image::load_cas(lent, closed_key) {
                        Ok(Some((ptr, rec, existing))) => {
                            let existing_has_sota = crate::boot_image::ImageView::read(existing)
                                .is_ok_and(|view| (view.header.flags & FLAG_SOTA_PROMOTED) != 0);
                            if has_sota && (!existing_has_sota || newly_promoted) {
                                let mut img_buf = Vec::new_in(alloc);
                                if let Ok(true) = crate::boot_image::build_from_today_groups_with_sota(
                                    head,
                                    closed_groups.as_slice(),
                                    img_front,
                                    img_store,
                                    sota_arg,
                                    geom,
                                    true,
                                    alloc,
                                    &mut img_buf,
                                ) && let Ok((new_ptr, new_rec)) = crate::boot_image::save_cas(lent, closed_key, img_buf.as_slice())
                                    && crate::boot_image::materialize_file_replace(cx, &folder, closed_key, img_buf.as_slice()).is_ok()
                                {
                                    boot_image_keys.push((closed_key.root_id(), new_ptr, new_rec));
                                } else if crate::boot_image::materialize_file(cx, &folder, closed_key, existing).is_ok() {
                                    boot_image_keys.push((closed_key.root_id(), ptr, rec));
                                }
                            } else if crate::boot_image::materialize_file(cx, &folder, closed_key, existing).is_ok() {
                                boot_image_keys.push((closed_key.root_id(), ptr, rec));
                            }
                        }
                        Ok(None) => {
                            let mut img_buf = Vec::new_in(alloc);
                            if let Ok(true) = crate::boot_image::build_from_today_groups_with_sota(
                                head,
                                closed_groups.as_slice(),
                                img_front,
                                img_store,
                                sota_arg,
                                geom,
                                true,
                                alloc,
                                &mut img_buf,
                            ) && let Ok((ptr, rec)) = crate::boot_image::save_cas(lent, closed_key, img_buf.as_slice())
                                && crate::boot_image::materialize_file(cx, &folder, closed_key, img_buf.as_slice()).is_ok()
                            {
                                boot_image_keys.push((closed_key.root_id(), ptr, rec));
                            }
                        }
                        Err(_) => {}
                    }
                }
            }
        }
    }
    // Collect any SOTA CAS keys served directly on first `Need` before dropping `lazy`.
    lazy.image_sources().0.collect_loaded_sota_keys(&mut sota_cas_keys);
    // The walk is over: what the code store served and made is final (the program root's half).
    drop(lazy);
    // A stderr line that fails before the run's own outcome is read is kept, not `?`-returned
    // (which dropped the run's error): the run's error, when it failed, is the one returned.
    let mut unsaid = None;
    if let Err(why) = codes.ensure_persisted() {
        let told = err.line(cx, format_args!("blaze run: refreshing persisted code entries before rooting failed: {why}"));
        bstd::error::ignored(why, Ignore::KeptAfterRun);
        keep_unsaid(&mut unsaid, told);
    }
    let mut walked = codes.reached();
    for &(_, ptr, rec) in boot_image_keys.iter() {
        walked.push(ptr);
        walked.push(rec);
    }
    for &(ptr, rec) in pre_sota_cas_keys.iter() {
        walked.push(ptr);
        walked.push(rec);
    }
    for &(ptr, rec) in sota_cas_keys.iter() {
        walked.push(ptr);
        walked.push(rec);
    }
    for &key in blzlir_cas_keys.iter() {
        walked.push(key);
    }
    let mut toolchain_made = codes.toolchain_made();
    if crate::store::TRUSTED_BUILDER {
        // Root `Namespace::PUBLIC` SOTA code records under `tool.<toolchain>` so
        // `blaze store publish` bundles them for R2 fetch.
        for &(ptr, rec) in sota_cas_keys.iter() {
            toolchain_made.push(ptr);
            if rec != ptr {
                toolchain_made.push(rec);
            }
        }
    }
    if let Some(verified) = verified
        && let Err(why) = verified.save_split(lent, run_verified_id, *today.certificate.bytes(), closed_crates_digest, alloc)
    {
        let told = err.line(cx, format_args!("blaze run: verified cache was not kept: {why:?}"));
        bstd::error::ignored(why, Ignore::KeptAfterRun);
        keep_unsaid(&mut unsaid, told);
    }
    let ran = ran.map_err(|error| match error {
        LoopError::Start(error) => OwnError::NotStarted {
            launcher: std::boxed::Box::from(launcher_path),
            exe: std::boxed::Box::from(&*exe),
            there: beside(cx, &fs, launcher_path, frame),
            error,
        },
        other => OwnError::Loop(other),
    });
    let ran = match (ran, unsaid) {
        (Ok(ran), None) => ran,
        (Ok(_), Some(unsaid)) => return Err(OwnError::Out(unsaid)),
        (Err(run), None) => return Err(run),
        (Err(run), Some(unsaid)) => {
            bstd::error::ignored(unsaid, Ignore::Unsaid);
            return Err(run);
        }
    };
    if let Some(crash) = &crash {
        err.line(cx, format_args!("{crash}")).map_err(OwnError::Out)?;
    }
    // A clean run stays quiet on stderr so its output is the program's alone (`run_output.rs`);
    // the profile always records `{tally}`.
    let _ = tally;
    // Persist cross-run `BPG1` PGO profile from the functions observed executing during this run,
    // rooting both the pointer and the record under the program's CAS root for `blaze build --release`.
    if let Some(pgo_key) = overrides.pgo_key {
        let mut executed = Vec::new_in(alloc);
        for group in needs.first().groups() {
            executed.push(group.code.symbol.0);
        }
        match crate::pgo_store::record_jit_pgo(lent, &pgo_key, executed.as_slice(), alloc) {
            Ok(Some((ptr_key, rec_key))) => {
                walked.push(ptr_key);
                walked.push(rec_key);
            }
            Ok(None) => {}
            Err(why) => {
                let told = err.line(cx, format_args!("blaze run: the program ended with {}, and its PGO profile was not kept: {why}", ran.status));
                bstd::error::ignored(why, Ignore::KeptAfterRun);
                told.map_err(OwnError::Out)?;
            }
        }
    }
    // This run's first answers, the next start's list, under today's certificate.
    let wrote = encoded_list.and_then(|()| start_list::write(lent, &today.name, held, bytes.as_slice()));
    let list = match wrote {
        Ok(_) => Some(bytes.as_slice()),
        Err(why) => {
            let told = err.line(cx, format_args!("blaze run: the program ended with {}, and its start list was not kept: {why}", ran.status));
            bstd::error::ignored(why, Ignore::KeptAfterRun);
            told.map_err(OwnError::Out)?;
            None
        }
    };
    // The program's code and its list, named by the program root (per program, request shape
    // and user, store/roots.rs) for the next run from any checkout: the start list's keys and
    // the walk's, one index, one root.
    match crate::store::roots::keep_program(lent, &today, list, &walked) {
        Ok((_rooted, kept)) if kept.stale_rows > 0 => {
            err.line(cx, format_args!("blaze run: {} start-list rows name code the store no longer holds; the next run builds them again", kept.stale_rows)).map_err(OwnError::Out)?;
        }
        Ok(_) => {}
        Err(why) => {
            let told = err.line(cx, format_args!("blaze run: the program ended with {}, and its code was not kept for the next run: {why}", ran.status));
            bstd::error::ignored(why, Ignore::KeptAfterRun);
            told.map_err(OwnError::Out)?;
        }
    }
    // Root each warm boot image under its own `WarmBootImage` GC root (`boot.<id>`).
    for &(root_id, ptr, rec) in boot_image_keys.iter() {
        let _ = crate::store::roots::keep_warm_boot_image(lent, &root_id, &[ptr, rec]);
    }
    // The toolchain's code this run made, and the toolchain's root renewed: std's compiled code
    // outlives this program's root, for every project on this toolchain.
    if let Err(why) = crate::store::roots::keep_toolchain(lent, toolchain, &toolchain_made, &[]) {
        let told = err.line(cx, format_args!("blaze run: the program ended with {}, and the toolchain's code was not kept: {why}", ran.status));
        bstd::error::ignored(why, Ignore::KeptAfterRun);
        told.map_err(OwnError::Out)?;
    }
    Ok(ran.status)
}

/// Whether live telemetry is enabled for this run: disabled by `BLAZE_NO_TELEMETRY` or on a
/// compile-time entry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Telemetry<'a> {
    On(&'a str),
    Comptime,
    DisabledByEnv,
}

/// Pushes the launcher's telemetry and Explore variables onto `vars`:
/// - `BLAZE_LAUNCH_TELEMETRY` whenever telemetry is on;
/// - `BLAZE_LAUNCH_EXPLORE=1` ONLY when `--open` was passed (`OpenExplore::Open`).
/// Refuses `--open` when telemetry is unavailable so the flag is never quietly ignored (rule 3).
fn explore_env<'e>(
    open: blaze_run::viewer::OpenExplore,
    telemetry: Telemetry<'e>,
    vars: &mut Vec<(&'e str, &'e str), &Frame>,
) -> Result<(), OwnError> {
    match (open, telemetry) {
        (_, Telemetry::On(path)) => {
            vars.push((blaze_launch::telemetry::VAR, path));
            if open == blaze_run::viewer::OpenExplore::Open {
                vars.push(("BLAZE_LAUNCH_EXPLORE", "1"));
            }
            Ok(())
        }
        (blaze_run::viewer::OpenExplore::No, Telemetry::Comptime | Telemetry::DisabledByEnv) => Ok(()),
        (blaze_run::viewer::OpenExplore::Open, Telemetry::Comptime) => {
            Err(OwnError::OpenWithoutTelemetry { why: "a compile-time entry emits no telemetry" })
        }
        (blaze_run::viewer::OpenExplore::Open, Telemetry::DisabledByEnv) => {
            Err(OwnError::OpenWithoutTelemetry { why: "`BLAZE_NO_TELEMETRY` turned live telemetry off" })
        }
    }
}

/// The launcher run mode's environment for the entry line `entry` (`<form>:<64 hex>`, its form
/// `form`) and the command line's grants: the ONE place both are put. A HOSTED program is given
/// `BLAZE_LAUNCH_GRANTS`, even when empty: each `--grant` read by host_grants.rs `host_grant`,
/// written by blaze-launch grants.rs `format` into `granted`. Any other form is given no grants
/// variable, and a `--grant` for it is refused by count, never dropped.
#[expect(clippy::too_many_arguments, reason = "the environment's one home: each argument one part of it")]
/// Returns `true` when `(name, value)` is a capability shorthand pair (e.g. `fs=ro:.`,
/// `net=example.com:443`, `time=1700000000`) intended for `__BLAZE_GRANTS` rather than a
/// `bstd` hosted `<param>=whole` grant.
fn is_capability_grant_pair(name: &str, value: &str) -> bool {
    const WHOLE: &str = bstd::grant::Kind::Whole("").name();
    value != WHOLE
        || matches!(
            name,
            "all" | "fs" | "fs-read" | "fs-write" | "net" | "env" | "env-write" | "proc" | "time"
        )
}

fn start_env<'e>(
    env: impl Iterator<Item = (&'e str, &'e str)>,
    store: &'e str,
    entry: &'e str,
    form: EntryForm,
    grants: &'e [(&'e str, &'e str)],
    granted: &'e mut [u8; MOST_BYTES],
    frame: &Frame,
    out: &mut Vec<(&'e str, &'e str), &Frame>,
) -> Result<(), OwnError> {
    let value = match form {
        EntryForm::Hosted => {
            let mut pairs: Vec<(&str, &str), &Frame> = Vec::with_capacity_in(grants.len(), frame);
            for (at, &(name, value)) in grants.iter().enumerate() {
                if is_capability_grant_pair(name, value) {
                    continue;
                }
                pairs.push(host_grant(at + 1, name, value).map_err(OwnError::HostGrant)?);
            }
            Some(&*grants::format(&pairs, granted).map_err(OwnError::Grants)?)
        }
        EntryForm::Unit | EntryForm::CMain | EntryForm::Comptime => {
            let hosted_count = grants.iter().filter(|&&(name, value)| !is_capability_grant_pair(name, value)).count();
            if hosted_count > 0 {
                return Err(OwnError::GrantsNotHosted { count: hosted_count, form });
            }
            None
        }
    };
    run_parent::launch_env(env, store, entry, value, out);
    Ok(())
}

/// Applies `__BLAZE_GRANTS=<wire>` onto the child's environment `vars` when `grants_wire` is
/// `Some`, stripping any inherited `__BLAZE_GRANTS` first so ambient environment values can
/// never override explicit `--grant`/`--grants` flags or remote-checkout fail-closed `"1:"`.
fn apply_blaze_grants<'e>(
    vars: &mut Vec<(&'e str, &'e str), &Frame>,
    grants_wire: Option<&'e str>,
) {
    let Some(wire) = grants_wire else {
        return;
    };
    vars.retain(|(k, _)| *k != crate::grant_spec::VAR);
    vars.push((crate::grant_spec::VAR, wire));
}

/// Documented `caches.md` code-record pointer domain (`=blaze-ladder code record key`), tagged
/// internally with [`SOTA_CODE_TAG`] so SOTA tier-up records never collide with `-O0` entries.
const SOTA_CODE_KEY_DOMAIN: &str = "blaze-ladder code record key 1";
/// Documented `caches.md` code-record payload domain (`=blaze-ladder code`), shared from `blaze-ladder`.
const SOTA_CODE_REC_DOMAIN: &str = blaze_ladder::place::CODE_DOMAIN;
/// Disambiguating tag inside [`sota_ptr_key`] so SOTA tier-up pointers stay disjoint from `-O0`.
const SOTA_CODE_TAG: &[u8] = b"sota-tier-up-v1";
/// `BLZLIR02` cached LIR magic (matches `blaze-ladder` `export_lto.rs`).
const BLZLIR02_MAGIC: &[u8; 8] = b"BLZLIR02";

/// Portable baseline [`ExportLtoMachine`] for `isa` (no M4-only extensions like SME/SME2/CSSC/SHA3)
/// so `TRUSTED_BUILDER` publishes `Namespace::PUBLIC` SOTA records usable on every machine of the
/// target OS/ISA without SIGILL, while developer machines still hit them via [`load_sota_cas_for_machine`].
pub(crate) fn portable_sota_machine(isa: Isa) -> ExportLtoMachine {
    use blaze_tier::{Arch, Machine, Os as TierOs};
    let os = match isa.os {
        Os::MacOs => TierOs::MacOs,
        Os::Linux => TierOs::Linux,
    };
    let features = (if isa.lse { Machine::LSE } else { 0 })
        | (if isa.os == Os::MacOs { Machine::DOTPROD | Machine::CRC32 } else { 0 });
    Machine { arch: Arch::Arm64, os, features }
}

/// Wraps a [`Front`] to:
/// 1. Serve CAS-cached SOTA `CodeRecord`s on first `Need` BEFORE falling back to `-O0` baseline
///    entries (`Front::sota_record_for`), keeping crash trap decoding working (`Front::read_sota_record`);
/// 2. Capture `symbol -> BLZLIR02 cache key` on every `record_made` call so background SOTA
///    tier-up can fetch pre-lowered LIR from CAS with zero front-end work.
struct TierUpFront<'a, 'l, F, D: Driver> {
    inner: F,
    lent: &'l Lent<D, StoreAlloc>,
    isa: Isa,
    machine: ExportLtoMachine,
    producer: [u8; 32],
    blzlir_keys: RefCell<ByHash<[u8; 32], [u8; 32], Alloc<'a>>>,
    loaded_sota_records: RefCell<ByHash<[u8; 32], &'l [u8], Alloc<'a>>>,
    loaded_sota_keys: RefCell<AVec<'a, (CasKey, CasKey)>>,
    loaded_sota_symbols: RefCell<ByHash<[u8; 32], (), Alloc<'a>>>,
}

impl<'a, 'l, F, D: Driver> TierUpFront<'a, 'l, F, D> {
    fn new(
        inner: F,
        lent: &'l Lent<D, StoreAlloc>,
        isa: Isa,
        machine: ExportLtoMachine,
        producer: [u8; 32],
        alloc: Alloc<'a>,
    ) -> TierUpFront<'a, 'l, F, D> {
        TierUpFront {
            inner,
            lent,
            isa,
            machine,
            producer,
            blzlir_keys: RefCell::new(ByHash::new_in(alloc)),
            loaded_sota_records: RefCell::new(ByHash::new_in(alloc)),
            loaded_sota_keys: RefCell::new(Vec::new_in(alloc)),
            loaded_sota_symbols: RefCell::new(ByHash::new_in(alloc)),
        }
    }

    fn blzlir_key(&self, symbol: &[u8; 32]) -> Option<[u8; 32]> {
        self.blzlir_keys.borrow().get(symbol).copied()
    }

    fn producer(&self) -> [u8; 32] {
        self.producer
    }

    fn is_sota_served_on_first_need(&self, symbol: &[u8; 32]) -> bool {
        self.loaded_sota_symbols.borrow().contains_key(symbol)
    }

    fn collect_loaded_sota_keys(&self, out: &mut Vec<(CasKey, CasKey), Alloc<'_>>) {
        for &pair in self.loaded_sota_keys.borrow().iter() {
            out.push(pair);
        }
    }
}

impl<F: Publication, D: Driver> Publication for TierUpFront<'_, '_, F, D> {
    fn for_publication(&mut self, symbol: [u8; 32], record: &[u8], no_personality: bool, values: &mut AVec<'_, u8>) -> Result<bool, ParentError> {
        self.inner.for_publication(symbol, record, no_personality, values)
    }
}

impl<F: Front, D: Driver> Front for TierUpFront<'_, '_, F, D> {
    type Start = F::Start;
    type Ids = F::Ids;
    type Maker = F::Maker;

    fn start(&mut self) -> Result<Self::Start, ParentError> {
        self.inner.start()
    }

    fn ids(&mut self) -> Result<Self::Ids, ParentError> {
        self.inner.ids()
    }

    fn maker(&mut self, start: &Self::Start, ids: &Self::Ids) -> Result<Self::Maker, ParentError> {
        self.inner.maker(start, ids)
    }

    fn form(&self) -> &dyn Form {
        self.inner.form()
    }

    fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> {
        self.inner.record_of(entry)
    }

    fn statics_named(&self, entry: &[u8], out: &mut AVec<'_, WireSymbol>) -> Result<(), EntryError> {
        self.inner.statics_named(entry, out)
    }

    fn each_vtable(&self, symbol: [u8; 32], entry: &[u8], each: &mut dyn FnMut(WireSymbol, &[u8]) -> Result<(), ParentError>) -> Result<(), ParentError> {
        self.inner.each_vtable(symbol, entry, each)
    }

    fn path_of(&mut self, item: ItemKey) -> Option<std::boxed::Box<str>> {
        self.inner.path_of(item)
    }

    fn named(&mut self, maker: Option<&Self::Maker>, tabled: ItemKey, name: &[u8]) -> crate::run_fault::Named {
        self.inner.named(maker, tabled, name)
    }

    fn site_shown(&mut self, maker: Option<&Self::Maker>, item: ItemKey, site: u32) -> Option<crate::run_fault::SiteShown> {
        self.inner.site_shown(maker, item, site)
    }

    fn watch(&self) -> &dyn Watch {
        self.inner.watch()
    }

    fn set_local_enclosers(&self, maker: &mut Self::Maker, enclosers: crate::test_drive::suite_cache::LocalEnclosers) {
        self.inner.set_local_enclosers(maker, enclosers);
    }

    fn record_made(
        &self,
        maker: &mut Self::Maker,
        ids: &Self::Ids,
        symbol: CodeSymbol,
        tabled: ItemKey,
        name: &[u8],
        entry: &[u8],
        under: CodeKey,
        builder: &Builder,
    ) {
        self.inner.record_made(maker, ids, symbol, tabled, name, entry, under, builder);
        if let Some(body) = ids.body_check(tabled)
            && !body.reads.is_empty()
        {
            let key = built_lir_cache_key(self.producer, self.machine, symbol, under.0.0, body.key.0, body.reads);
            self.blzlir_keys.borrow_mut().insert(symbol.0, key);
        }
    }

    fn verified_closed_contents<'v>(&self, alloc: Alloc<'v>) -> crate::test_cache::VerifiedClosedContents<'v> {
        self.inner.verified_closed_contents(alloc)
    }

    fn take_verified(&mut self, maker: Option<&mut Self::Maker>) -> Option<crate::test_cache::VerifiedCache> {
        self.inner.take_verified(maker)
    }

    fn build_blzlir(
        &self,
        maker: &mut Self::Maker,
        grant: &crate::run_ids::Runnable,
        tabled: ItemKey,
        name: &[u8],
        machine: ExportLtoMachine,
        out: &mut AVec<'_, u8>,
    ) -> bool {
        self.inner.build_blzlir(maker, grant, tabled, name, machine, out)
    }

    fn sota_record_for(&mut self, symbol: WireSymbol, base_key: CodeKey, out: &mut AVec<'_, u8>) -> bool {
        if let Ok(Some((ptr, rec, sota_bytes))) = load_sota_cas_for_machine(
            self.lent,
            symbol.0,
            base_key.0.0,
            self.isa,
            self.machine.features,
        ) && CodeView::read(sota_bytes).is_ok_and(|v| v.positions() == 0)
        {
            let rec_id = blaze_blake3::hash(sota_bytes);
            self.loaded_sota_records.borrow_mut().insert(rec_id, sota_bytes);
            self.loaded_sota_keys.borrow_mut().push((ptr, rec));
            self.loaded_sota_symbols.borrow_mut().insert(symbol.0, ());
            out.extend_from_slice(sota_bytes);
            return true;
        }
        false
    }

    fn read_sota_record(&self, record: &blaze_launch::wire::RecordId, into: &mut bstd::mem::Bytes<'_>) -> bool {
        let map = self.loaded_sota_records.borrow();
        if let Some(&bytes) = map.get(&record.0) {
            into.clear();
            into.extend_from_slice(bytes);
            return true;
        }
        false
    }
}

/// Records symbols whose `BZBI01` slot already holds a SOTA-promoted `CodeRecord` (differing from
/// the `-O0` start-list record id) so redundant tier-up requests are skipped.
fn record_loaded_sota_symbols(
    view: &crate::boot_image::ImageView<'_>,
    groups: &[start_list::TodayGroup<'_>],
    loaded_sota: &mut ByHash<[u8; 32], (), Alloc<'_>>,
    alloc: Alloc<'_>,
) {
    record_loaded_sota_symbols_rows(view, groups.iter().map(start_list::TodayGroup::code), loaded_sota, alloc);
}

fn record_loaded_sota_symbols_rows(
    view: &crate::boot_image::ImageView<'_>,
    rows: impl Iterator<Item = start_list::Row>,
    loaded_sota: &mut ByHash<[u8; 32], (), Alloc<'_>>,
    alloc: Alloc<'_>,
) {
    let mut o0_records: ByHash<[u8; 32], [u8; 32], Alloc<'_>> = ByHash::new_in(alloc);
    for row in rows {
        o0_records.insert(row.symbol.0, row.record.0);
    }
    for i in 0..view.slot_count() {
        let entry = view.slot(i);
        if let Some(&o0_rec) = o0_records.get(&entry.symbol)
            && entry.record_id != o0_rec
        {
            loaded_sota.insert(entry.symbol, ());
        }
    }
}

/// Deterministic, input-complete CAS key for a SOTA-tiered `CodeRecord` (Rule 21),
/// covering `symbol`, the full `-O0` `base_code_key` (body, reads, ground types, edition,
/// settings, toolchain, producer), target OS/LSE, `features`, and `TierName::Optimized`.
pub(crate) fn sota_ptr_key(symbol: [u8; 32], base_code_key: [u8; 32], isa: Isa, features: u64) -> CasKey {
    let os_byte: u8 = match isa.os {
        Os::MacOs => 1,
        Os::Linux => 2,
    };
    let tier_byte: u8 = match TierName::Optimized {
        TierName::Reference => 0,
        TierName::Fast => 1,
        TierName::Optimized => 2,
    };
    let mut h = Hasher::new(SOTA_CODE_KEY_DOMAIN);
    h.part(SOTA_CODE_TAG);
    h.part(&symbol);
    h.part(&base_code_key);
    h.part(&[os_byte, u8::from(isa.lse), tier_byte]);
    h.part(&features.to_le_bytes());
    CasKey(h.finish())
}

/// Looks up a previously cached SOTA `CodeRecord` in CAS under `ReservedTag::Code` and verifies
/// its `CodeView` header before returning `(ptr_key, rec_key, bytes)`.
///
/// Supports BOTH direct `ReservedTag::Code` records stored at `ptr` (used for `Namespace::PUBLIC`
/// R2-published `std` + `bstd` SOTA records, since `Lent::point` is `LOCAL`-only) and legacy
/// `Namespace::LOCAL` pointer entries (`LentError::PointerTag`).
pub(crate) fn load_sota_cas<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    ptr: CasKey,
) -> Result<Option<(CasKey, CasKey, &'m [u8])>, LentError> {
    let tag = ReservedTag::Code.tag();
    match lent.get(&ptr) {
        Ok(Some(held)) => {
            if held.tag == tag && CodeView::read(held.bytes).is_ok() {
                return Ok(Some((ptr, ptr, held.bytes)));
            }
            return Ok(None);
        }
        Ok(None) => return Ok(None),
        Err(LentError::PointerTag { .. }) => {}
        Err(why) => return Err(why),
    }
    let rec = match lent.pointed(tag, &ptr) {
        Ok(Some(rec)) => rec,
        Ok(None) | Err(LentError::TargetGone { .. }) => return Ok(None),
        Err(why) => return Err(why),
    };
    let Some(held) = lent.get(&rec)? else {
        return Ok(None);
    };
    if CodeView::read(held.bytes).is_err() {
        return Ok(None);
    }
    Ok(Some((ptr, rec, held.bytes)))
}

/// Looks up a SOTA `CodeRecord` in CAS for `(symbol, base_code_key, isa)`: tries exact
/// `host_features` first, then falls back to [`portable_sota_machine`]`(isa).features` so
/// developer machines (e.g. Apple M4) hit portable R2-fetched `std` + `bstd` SOTA records.
pub(crate) fn load_sota_cas_for_machine<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    symbol: [u8; 32],
    base_code_key: [u8; 32],
    isa: Isa,
    host_features: u64,
) -> Result<Option<(CasKey, CasKey, &'m [u8])>, LentError> {
    let host_ptr = sota_ptr_key(symbol, base_code_key, isa, host_features);
    if let Some(hit) = load_sota_cas(lent, host_ptr)? {
        return Ok(Some(hit));
    }
    let portable = portable_sota_machine(isa).features;
    if portable != host_features {
        let port_ptr = sota_ptr_key(symbol, base_code_key, isa, portable);
        if let Some(hit) = load_sota_cas(lent, port_ptr)? {
            return Ok(Some(hit));
        }
    }
    Ok(None)
}

/// Persists verified SOTA `CodeRecord` bytes directly at `ptr` in `Namespace::PUBLIC` under
/// `ReservedTag::Code` so `blaze store publish` bundles them for R2 fetch.
pub(crate) fn save_sota_cas_public<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr: CasKey,
    code_bytes: &[u8],
) -> Result<(CasKey, CasKey), LentError> {
    let tag = ReservedTag::Code.tag();
    if lent.tag_of(&ptr)?.is_none() {
        lent.put(&ptr, Namespace::PUBLIC, tag, code_bytes)?;
    }
    Ok((ptr, ptr))
}

/// Persists verified SOTA `CodeRecord` bytes into CAS under `ReservedTag::Code`: writes directly
/// into `Namespace::PUBLIC` when `TRUSTED_BUILDER` is set, and into `Namespace::LOCAL` otherwise.
/// Returns `(ptr_key, rec_key)` for GC rooting.
pub(crate) fn save_sota_cas<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr: CasKey,
    code_bytes: &[u8],
) -> Result<(CasKey, CasKey), LentError> {
    if crate::store::TRUSTED_BUILDER {
        return save_sota_cas_public(lent, ptr, code_bytes);
    }
    let rec = CasKey(ContentId::of(SOTA_CODE_REC_DOMAIN, code_bytes));
    let tag = ReservedTag::Code.tag();
    if !matches!(lent.pointed(tag, &ptr), Ok(Some(cur)) if cur == rec) {
        lent.put(&rec, Namespace::LOCAL, tag, code_bytes)?;
        lent.point(tag, &ptr, &rec)?;
    }
    Ok((ptr, rec))
}

struct LirReader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> LirReader<'a> {
    fn new(bytes: &'a [u8]) -> LirReader<'a> {
        LirReader { bytes, at: 0 }
    }

    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let end = self.at.checked_add(n)?;
        let slice = self.bytes.get(self.at..end)?;
        self.at = end;
        Some(slice)
    }

    fn u8(&mut self) -> Option<u8> {
        self.take(1)?.first().copied()
    }

    fn u32(&mut self) -> Option<u32> {
        let raw: [u8; 4] = self.take(4)?.try_into().ok()?;
        Some(u32::from_le_bytes(raw))
    }

    fn u64(&mut self) -> Option<u64> {
        let raw: [u8; 8] = self.take(8)?.try_into().ok()?;
        Some(u64::from_le_bytes(raw))
    }

    fn u128(&mut self) -> Option<u128> {
        let raw: [u8; 16] = self.take(16)?.try_into().ok()?;
        Some(u128::from_le_bytes(raw))
    }

    fn len(&mut self) -> Option<usize> {
        usize::try_from(self.u32()?).ok()
    }

    fn sym(&mut self) -> Option<CodeSymbol> {
        let raw: [u8; 32] = self.take(32)?.try_into().ok()?;
        Some(CodeSymbol(raw))
    }

    fn at_end(&self) -> bool {
        self.at == self.bytes.len()
    }
}

fn trap_kind_from_byte(byte: u8) -> Option<TrapKind> {
    match byte {
        0 => Some(TrapKind::MatchNoArm),
        1 => Some(TrapKind::LetElse),
        2 => Some(TrapKind::NeverValue),
        3 => Some(TrapKind::AfterDivergingCall),
        4 => Some(TrapKind::Intrinsic),
        5 => Some(TrapKind::Discriminant),
        6 => Some(TrapKind::SliceLength),
        7 => Some(TrapKind::NoreturnAsm),
        8 => Some(TrapKind::BodyEnd),
        9 => Some(TrapKind::AfterPanic),
        _ => None,
    }
}

/// Decodes a `BLZLIR02` cached LIR payload directly into a worker's bump `Alloc<'a>` (Rule 11).
fn decode_built_lir_in<'a>(bytes: &[u8], alloc: Alloc<'a>) -> Option<BuiltLir<Alloc<'a>>> {
    let mut r = LirReader::new(bytes);
    if r.take(8)? != BLZLIR02_MAGIC {
        return None;
    }
    let func_len = usize::try_from(r.u64()?).ok()?;
    let func_bytes = r.take(func_len)?;
    let func = blaze_lir::persist::read_to_func_in(func_bytes, alloc).ok()?;

    let funcs_len = r.len()?;
    let mut funcs: AVec<'a, BuiltCallee> = Vec::with_capacity_in(funcs_len, alloc);
    for _ in 0..funcs_len {
        match r.u8()? {
            0 => funcs.push(BuiltCallee::Symbol(r.sym()?)),
            1 => {
                let start = r.u32()?;
                let len = r.u32()?;
                funcs.push(BuiltCallee::C { start, len });
            }
            _ => return None,
        }
    }

    let statics_len = r.len()?;
    let mut statics: AVec<'a, ItemKey> = Vec::with_capacity_in(statics_len, alloc);
    for _ in 0..statics_len {
        statics.push(ItemKey(r.u128()?));
    }

    let c_statics_len = r.len()?;
    let mut c_statics: AVec<'a, BuiltForeignStatic> = Vec::with_capacity_in(c_statics_len, alloc);
    for _ in 0..c_statics_len {
        let item = ItemKey(r.u128()?);
        let start = r.u32()?;
        let len = r.u32()?;
        let weak = match r.u8()? {
            0 => false,
            1 => true,
            _ => return None,
        };
        c_statics.push(BuiltForeignStatic { item, start, len, weak });
    }

    let vtables_len = r.len()?;
    let mut vtables: AVec<'a, CodeSymbol> = Vec::with_capacity_in(vtables_len, alloc);
    for _ in 0..vtables_len {
        vtables.push(r.sym()?);
    }

    let vtable_data_len = r.len()?;
    let mut vtable_data: AVec<'a, (CodeSymbol, AVec<'a, u8>)> = Vec::with_capacity_in(vtable_data_len, alloc);
    for _ in 0..vtable_data_len {
        let vsym = r.sym()?;
        let dlen = r.len()?;
        let dbytes = r.take(dlen)?;
        let mut copy: AVec<'a, u8> = Vec::with_capacity_in(dlen, alloc);
        copy.extend_from_slice(dbytes);
        vtable_data.push((vsym, copy));
    }

    let tls_len = r.len()?;
    let mut tls: AVec<'a, ItemKey> = Vec::with_capacity_in(tls_len, alloc);
    for _ in 0..tls_len {
        tls.push(ItemKey(r.u128()?));
    }

    let traps_len = r.len()?;
    let mut traps: AVec<'a, TrapSource> = Vec::with_capacity_in(traps_len, alloc);
    for _ in 0..traps_len {
        let ordinal = r.u32()?;
        let kind = trap_kind_from_byte(r.u8()?)?;
        let site = match r.u8()? {
            0 => None,
            1 => Some((r.u128()?, r.u32()?)),
            _ => return None,
        };
        let subject = match r.u8()? {
            0 => None,
            1 => {
                let item = r.u128()?;
                let count = r.u32()?;
                let mut discriminants = [0u64; 8];
                for d in discriminants.iter_mut() {
                    *d = r.u64()?;
                }
                Some(Subject { item, count, discriminants })
            }
            _ => return None,
        };
        traps.push(TrapSource { ordinal, kind, site, subject });
    }

    let c_text_len = r.len()?;
    let c_text_slice = r.take(c_text_len)?;
    let mut c_text: AVec<'a, u8> = Vec::with_capacity_in(c_text_len, alloc);
    c_text.extend_from_slice(c_text_slice);

    // Validate trailing declared-instance rows framing (`BLZLIR02`).
    let declared_len = r.len()?;
    for _ in 0..declared_len {
        let _item = r.u128()?;
        let nlen = r.len()?;
        let _name = r.take(nlen)?;
    }
    if !r.at_end() {
        return None;
    }

    Some(BuiltLir { func, funcs, statics, c_statics, vtables, vtable_data, tls, traps, c_text })
}

/// Compiles a cached `BLZLIR02` payload to a sealed SOTA `CodeRecord` for `machine` inside the
/// background worker's resettable `worker_frame`, copying only the finished record bytes into
/// `out_arena`. Returns `None` if legalization requires extra undeclared soft-float symbols or
/// source-position rows that cannot be pushed asynchronously.
fn compile_blzlir_to_sota_in<'t>(
    blzlir_bytes: &[u8],
    machine: ExportLtoMachine,
    worker_frame: &mut Frame,
    out_arena: &ArenaLocal<'t>,
) -> Option<([u8; 32], &'t [u8])> {
    worker_frame.reset();
    let erased = blaze_own::Erased::new(&*worker_frame);
    let scratch = erased.handle();
    let mut built = decode_built_lir_in(blzlir_bytes, scratch)?;
    prepare_built_lir_in_place(&mut built, machine, scratch).ok()?;
    let verified = blaze_lir::verify::verify_in(built.func.view(), scratch).ok()?;

    let c_text = built.c_text.as_slice();
    let mut funcs: AVec<'_, Callee<'_>> = Vec::with_capacity_in(built.funcs.len(), scratch);
    for callee in built.funcs.iter() {
        match *callee {
            BuiltCallee::Symbol(sym) => funcs.push(Callee::Symbol(sym)),
            BuiltCallee::C { start, len } => {
                let st = usize::try_from(start).ok()?;
                let end = st.checked_add(usize::try_from(len).ok()?)?;
                let cname = core::str::from_utf8(c_text.get(st..end)?).ok()?;
                funcs.push(Callee::C(cname));
            }
        }
    }
    let mut c_statics: AVec<'_, ForeignStatic<'_>> = Vec::with_capacity_in(built.c_statics.len(), scratch);
    for cs in built.c_statics.iter() {
        let st = usize::try_from(cs.start).ok()?;
        let end = st.checked_add(usize::try_from(cs.len).ok()?)?;
        let cname = core::str::from_utf8(c_text.get(st..end)?).ok()?;
        c_statics.push(ForeignStatic { item: cs.item, name: cname, weak: cs.weak });
    }
    let names = InstanceNames {
        funcs: funcs.as_slice(),
        statics: built.statics.as_slice(),
        c_statics: c_statics.as_slice(),
        vtables: built.vtables.as_slice(),
        tls: built.tls.as_slice(),
    };
    let (code, extra_declared) = emit_code_record_for_machine(
        verified,
        &names,
        Routines::NONE,
        built.traps.as_slice(),
        machine,
        scratch,
    )
    .ok()?;
    if !extra_declared.is_empty() {
        return None;
    }
    let view = CodeView::read(code.as_slice()).ok()?;
    if view.positions() != 0 {
        return None;
    }
    let record_id = blaze_blake3::hash(code.as_slice());
    let persisted: &'t [u8] = out_arena.alloc_slice_copy(code.as_slice());
    Some((record_id, persisted))
}

#[derive(Clone, Copy)]
struct SotaPromoted<'t> {
    record_id: [u8; 32],
    code_bytes: &'t [u8],
}

/// Maximum concurrent background SOTA tier-up workers sharing the bounded MPMC `OwnedChan`.
const TIER_UP_WORKERS: u32 = 2;

#[derive(Clone, Copy)]
struct TierUpJob<'t> {
    slot: Slot,
    symbol: [u8; 32],
    base_key: [u8; 32],
    blzlir_bytes: &'t [u8],
}

fn run_tier_up_worker<'t>(
    wcx: &Cx,
    jobs_ref: &OwnedChan<TierUpJob<'t>, ArenaLocal<'t>>,
    done_ref: &OwnedChan<TierUpDone<'t>, ArenaLocal<'t>>,
    tier_arena: &'t Arena,
    machine: ExportLtoMachine,
) -> Result<(), core::convert::Infallible> {
    let out_local = tier_arena.local();
    let Ok(mut worker_frame) = Frame::new(bstd::mem::Tag::Other) else {
        return Ok(());
    };
    loop {
        match jobs_ref.recv(wcx) {
            Ok(job) => {
                if let Some((record_id, code_bytes)) =
                    compile_blzlir_to_sota_in(job.blzlir_bytes, machine, &mut worker_frame, &out_local)
                {
                    let _ = done_ref.try_send(TierUpDone {
                        slot: job.slot,
                        symbol: job.symbol,
                        base_key: job.base_key,
                        record_id,
                        code_bytes,
                    });
                }
            }
            Err(RecvError::Closed { .. } | RecvError::Stopped(_) | RecvError::Empty { .. }) => break,
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct TierUpDone<'t> {
    slot: Slot,
    symbol: [u8; 32],
    base_key: [u8; 32],
    record_id: [u8; 32],
    code_bytes: &'t [u8],
}

/// Closes a bounded channel on drop so the background SOTA worker never deadlocks on early return
/// or unwind before `scope.join`.
struct CloseOnDrop<'c, T, A: core::alloc::Allocator>(&'c OwnedChan<T, A>);

impl<T, A: core::alloc::Allocator> Drop for CloseOnDrop<'_, T, A> {
    fn drop(&mut self) {
        self.0.close();
    }
}

fn append_tier_up_ready(
    seq: &mut u64,
    slot: Slot,
    symbol: [u8; 32],
    record_id: [u8; 32],
    code_bytes: &[u8],
    alloc: Alloc<'_>,
    out: &mut WireOut<Alloc<'_>>,
) {
    let mut buf: AVec<'_, u8> = Vec::new_in(alloc);
    let msg = TierUpDown::Ready(TierUpReady {
        slot,
        symbol: WireSymbol(symbol),
        record: RecordId(record_id),
        code_record: code_bytes,
        values: &[],
    });
    let max_wire_len = usize::try_from(LONGEST_FRAME).unwrap_or(usize::MAX).saturating_add(4);
    if msg.encode(*seq, &mut buf).is_ok() && buf.len() <= max_wire_len {
        *seq = seq.wrapping_add(1);
        out.extend_from_slice(buf.as_slice());
    }
}

#[expect(clippy::too_many_arguments, reason = "tiered parent loop edge: each argument one handle, store, or output sink")]
fn run_program_tiered<'r, 'a, 'm, 't, F: Front>(
    cx: &Cx,
    spawner: &Spawner,
    launch: &run_loop::Launch<'_>,
    needs: &mut Needs<'a>,
    lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, bstd::io::LentDriver>, Chosen<'r, 'a>>,
    ahead: &[u8],
    lent: &'m crate::store::CommandLent,
    isa: Isa,
    machine: ExportLtoMachine,
    tier_arena: &'t Arena,
    loaded_sota_symbols: &ByHash<[u8; 32], (), Alloc<'a>>,
    promoted_sota: &mut ByHash<[u8; 32], SotaPromoted<'t>, Alloc<'a>>,
    sota_cas_keys: &mut Vec<(CasKey, CasKey), Alloc<'a>>,
    blzlir_cas_keys: &mut Vec<CasKey, Alloc<'a>>,
    alloc: Alloc<'a>,
) -> Result<Ran, LoopError>
where
    'm: 't,
{
    let spec = RunSpec {
        program: launch.launcher,
        arg0: Some(launch.arg0),
        args: launch.args,
        env: launch.env,
        dir: launch.dir,
        streams: Streams::INHERIT,
        own_group: false,
        parent_death: ParentDeath::STRONGEST,
    };
    lazy.watch().see(Step::Started);
    let Started { child, pipes: _ } = spawner.start_served(cx, &spec).map_err(LoopError::Start)?;
    let mut held = Held::hold().map_err(LoopError::Signals)?;

    let cap = NonZeroUsize::new(MAX_INFLIGHT_TIERUP).unwrap_or(NonZeroUsize::MIN);
    let job_ch = owned_chan::<TierUpJob<'t>, _>("blaze run: tier-up jobs", cap, tier_arena.local());
    let done_ch = owned_chan::<TierUpDone<'t>, _>("blaze run: tier-up done", cap, tier_arena.local());
    let mut inbox = Vec::new_in(alloc);
    let mut out = wire_out(alloc);
    let bounds = Bounds::run();

    let ran = {
        let scope = cx.scope();
        // Spawner (mutator parent loop) plus up to `TIER_UP_WORKERS` background SOTA workers.
        scope.narrow_workers(NonZeroU32::MIN.saturating_add(TIER_UP_WORKERS), bstd::task::Class::Background);
        let jobs_ref = &job_ch;
        let done_ref = &done_ch;
        let worker_0 = scope.must_overlap("blaze run: background SOTA tier-up worker 0", bstd::mem::TASK_FRAME, move |wcx: &Cx| {
            run_tier_up_worker(wcx, jobs_ref, done_ref, tier_arena, machine)
        });
        let worker_1 = scope.must_overlap("blaze run: background SOTA tier-up worker 1", bstd::mem::TASK_FRAME, move |wcx: &Cx| {
            run_tier_up_worker(wcx, jobs_ref, done_ref, tier_arena, machine)
        });
        let _close_jobs = CloseOnDrop(&job_ch);
        let tier_local = tier_arena.local();
        let result = drive_tiered(
            child,
            needs,
            lazy,
            ahead,
            &bounds,
            &mut held,
            &mut inbox,
            &mut out,
            lent,
            isa,
            machine,
            &tier_local,
            &job_ch,
            &done_ch,
            loaded_sota_symbols,
            promoted_sota,
            sota_cas_keys,
            blzlir_cas_keys,
            alloc,
        );
        drop(_close_jobs);
        if let Ok(worker) = worker_0 {
            let _ = worker.join(cx);
        }
        if let Ok(worker) = worker_1 {
            let _ = worker.join(cx);
        }
        let _ = scope.join(cx);
        result
    };

    // Persist any SOTA records finished while the child was exiting so `BZBI01` embeds them.
    while let Ok(done) = done_ch.try_recv() {
        let ptr = sota_ptr_key(done.symbol, done.base_key, isa, machine.features);
        if let Ok((p, r)) = save_sota_cas(lent, ptr, done.code_bytes) {
            sota_cas_keys.push((p, r));
        }
        promoted_sota.insert(
            done.symbol,
            SotaPromoted { record_id: done.record_id, code_bytes: done.code_bytes },
        );
    }

    drop(held);
    ran
}

#[expect(clippy::too_many_arguments, reason = "tiered loop driver: each argument one channel, buffer, or store")]
fn drive_tiered<'r, 'a, 'm, 't, C: RunChild, S: ParentSignals, F: Front, StoreD: Driver>(
    mut child: C,
    needs: &mut Needs<'a>,
    lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, StoreD>, Chosen<'r, 'a>>,
    ahead: &[u8],
    bounds: &Bounds,
    signals: &mut S,
    inbox: &mut AVec<'a, u8>,
    out: &mut WireOut<Alloc<'a>>,
    lent: &'m Lent<StoreD, StoreAlloc>,
    isa: Isa,
    machine: ExportLtoMachine,
    tier_local: &ArenaLocal<'t>,
    job_ch: &OwnedChan<TierUpJob<'t>, ArenaLocal<'t>>,
    done_ch: &OwnedChan<TierUpDone<'t>, ArenaLocal<'t>>,
    loaded_sota_symbols: &ByHash<[u8; 32], (), Alloc<'a>>,
    promoted_sota: &mut ByHash<[u8; 32], SotaPromoted<'t>, Alloc<'a>>,
    sota_cas_keys: &mut Vec<(CasKey, CasKey), Alloc<'a>>,
    blzlir_cas_keys: &mut Vec<CasKey, Alloc<'a>>,
    alloc: Alloc<'a>,
) -> Result<Ran, LoopError>
where
    'm: 't,
{
    let mut open = true;
    let mut served = 0u64;
    let mut torn = None;
    let mut relay = Relay::new(bounds.grace);
    let mut out_at = 0usize;
    let mut write_since: Option<Duration> = None;
    let mut tier_up_seq = 1u64;
    let mut requested_sota: ByHash<[u8; 32], (), Alloc<'a>> = ByHash::new_in(alloc);

    out.clear();
    if !ahead.is_empty() {
        let whole = whole_messages(ahead);
        if whole != ahead.len() {
            return Err(LoopError::Child(RunError {
                step: RunStep::Send,
                proc: None,
                fault: RunFault::Channel(ChannelError::NotWhole { at: whole, of: ahead.len() }),
            }));
        }
        out.extend_from_slice(ahead);
    }

    loop {
        // Drain completed background SOTA records non-blockingly onto `out` and into CAS.
        while let Ok(done) = done_ch.try_recv() {
            let ptr = sota_ptr_key(done.symbol, done.base_key, isa, machine.features);
            if let Ok((p, r)) = save_sota_cas(lent, ptr, done.code_bytes) {
                sota_cas_keys.push((p, r));
            }
            promoted_sota.insert(
                done.symbol,
                SotaPromoted { record_id: done.record_id, code_bytes: done.code_bytes },
            );
            if open {
                if out_at > 0 {
                    let rem = out.len().saturating_sub(out_at);
                    out.copy_within(out_at.., 0);
                    out.truncate(rem);
                    out_at = 0;
                }
                append_tier_up_ready(&mut tier_up_seq, done.slot, done.symbol, done.record_id, done.code_bytes, alloc, out);
            }
        }

        let now = child.now();
        if bounds.until.passed(now) {
            let killed = child.kill().map_err(LoopError::Child)?;
            return Err(LoopError::Deadline { at: now, killed: killed.exit });
        }
        let terminate = signals.take_terminate(now);
        match relay.turn(now, terminate) {
            RelayAct::Nothing => {}
            RelayAct::Kill => {
                let killed = child.kill().map_err(LoopError::Child)?;
                return Ok(Ran { status: status_of(killed.exit), served, torn, terminated: true });
            }
            RelayAct::Forward => child.terminate().map_err(LoopError::Child)?,
        }
        let grace_end = relay.bound();

        if open
            && let Some(pending) = out.get(out_at..)
            && !pending.is_empty()
        {
            match child.send_some(pending, Deadline::PASSED) {
                Ok(Write::Bytes(n)) if n > 0 => {
                    out_at += n;
                    if out_at >= out.len() {
                        out.clear();
                        out_at = 0;
                        write_since = None;
                    } else {
                        write_since = Some(child.now());
                    }
                }
                Ok(Write::Bytes(_) | Write::Deadline) => {
                    let cur = child.now();
                    if bounds.until.passed(cur) {
                        let killed = child.kill().map_err(LoopError::Child)?;
                        return Err(LoopError::Deadline { at: cur, killed: killed.exit });
                    }
                    let since = *write_since.get_or_insert(cur);
                    if cur.saturating_sub(since) >= bounds.write {
                        return Err(LoopError::Child(RunError {
                            step: RunStep::Send,
                            proc: None,
                            fault: RunFault::Channel(ChannelError::WriteDeadline { sent: out_at, of: out.len() }),
                        }));
                    }
                }
                Err(RunError { fault: RunFault::Channel(ChannelError::Hangup), .. }) => {
                    open = false;
                    out.clear();
                    out_at = 0;
                    write_since = None;
                }
                Err(error) => return Err(LoopError::Child(error)),
            }
        }

        let write_bound = write_since.map_or(Deadline::NEVER, |since| Deadline::after(since, bounds.write));
        let tick = Deadline::after(now, bounds.tick).min(bounds.until).min(grace_end).min(write_bound);
        if open {
            let mut try_recv = true;
            let mut recv_deadline = tick;
            if out_at < out.len() {
                let ready = child.wait_ready(true, true, tick).map_err(LoopError::Child)?;
                if ready.writable && !ready.readable {
                    continue;
                }
                try_recv = ready.readable;
                recv_deadline = Deadline::PASSED;
            }
            if try_recv {
                match child.recv_message(inbox, LONGEST_FRAME, recv_deadline) {
                    Ok(Message::Whole { .. }) => {
                        if out_at > 0 {
                            let rem = out.len().saturating_sub(out_at);
                            out.copy_within(out_at.., 0);
                            out.truncate(rem);
                            out_at = 0;
                        }
                        let mut taken = 0usize;
                        loop {
                            let Some(rest) = inbox.get(taken..) else {
                                break;
                            };
                            let Some((item, len)) = split(rest).map_err(|why| LoopError::Parent(ParentError::Wire(why)))? else {
                                break;
                            };
                            if is_tier_up_frame(item) {
                                let (_, up) = TierUpUp::decode(item)
                                    .map_err(|why| LoopError::Parent(ParentError::Wire(why)))?;
                                match up {
                                    TierUpUp::Request(req) => {
                                        let sym = req.symbol.0;
                                        let already_sota = loaded_sota_symbols.contains_key(&sym)
                                            || lazy.image_sources().0.is_sota_served_on_first_need(&sym);
                                        if !already_sota && !requested_sota.contains_key(&sym) {
                                            requested_sota.insert(sym, ());
                                            if let Some(base_key) = needs
                                                .first()
                                                .groups()
                                                .find(|g| g.code.symbol.0 == sym)
                                                .map(|g| g.code.key.0.0)
                                            {
                                                if let Ok(Some((p, r, cached_bytes))) = load_sota_cas_for_machine(
                                                    lent,
                                                    sym,
                                                    base_key,
                                                    isa,
                                                    machine.features,
                                                ) && CodeView::read(cached_bytes).is_ok_and(|v| v.positions() == 0)
                                                {
                                                    sota_cas_keys.push((p, r));
                                                    let record_id = blaze_blake3::hash(cached_bytes);
                                                    promoted_sota.insert(
                                                        sym,
                                                        SotaPromoted { record_id, code_bytes: cached_bytes },
                                                    );
                                                    append_tier_up_ready(
                                                        &mut tier_up_seq,
                                                        req.slot,
                                                        sym,
                                                        record_id,
                                                        cached_bytes,
                                                        alloc,
                                                        out,
                                                    );
                                                } else {
                                                    let producer = lazy.image_sources().0.producer();
                                                    let fast_hit: Option<(&'t [u8], Option<CasKey>)> = lazy
                                                        .image_sources()
                                                        .0
                                                        .blzlir_key(&sym)
                                                        .and_then(|lir_key| {
                                                            let cas_key = CasKey(ContentId(lir_key));
                                                            lent.get(&cas_key)
                                                                .ok()
                                                                .flatten()
                                                                .map(|held_lir| (held_lir.bytes, Some(cas_key)))
                                                        });
                                                    let blzlir = fast_hit.or_else(|| {
                                                        lazy.fetch_or_build_blzlir(
                                                            sym,
                                                            base_key,
                                                            producer,
                                                            machine,
                                                            lent,
                                                            tier_local,
                                                        )
                                                    });
                                                    if let Some((blzlir_bytes, blzlir_key)) = blzlir {
                                                        if let Some(k) = blzlir_key {
                                                            blzlir_cas_keys.push(k);
                                                        }
                                                        let _ = job_ch.try_send(TierUpJob {
                                                            slot: req.slot,
                                                            symbol: sym,
                                                            base_key,
                                                            blzlir_bytes,
                                                        });
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                taken = taken.saturating_add(len);
                                served = served.saturating_add(1);
                            } else {
                                let Some(end) = taken.checked_add(len) else {
                                    break;
                                };
                                let Some(frame_slice) = inbox.get(taken..end) else {
                                    break;
                                };
                                lazy.watch().see(Step::Waits);
                                let used = needs.serve(lazy, frame_slice, out).map_err(LoopError::Parent)?;
                                lazy.watch().see(Step::Answers);
                                if used == 0 {
                                    break;
                                }
                                taken = taken.saturating_add(used);
                                served = served.saturating_add(1);
                            }
                        }
                        if taken > 0 {
                            let left = inbox.len().saturating_sub(taken);
                            inbox.copy_within(taken.., 0);
                            inbox.truncate(left);
                        }
                        if let Some(pending) = out.get(out_at..)
                            && !pending.is_empty()
                        {
                            match child.send_some(pending, Deadline::PASSED) {
                                Ok(Write::Bytes(n)) if n > 0 => {
                                    out_at += n;
                                    if out_at >= out.len() {
                                        out.clear();
                                        out_at = 0;
                                        write_since = None;
                                    } else {
                                        write_since = Some(child.now());
                                    }
                                }
                                Ok(Write::Bytes(_) | Write::Deadline) => {
                                    write_since.get_or_insert_with(|| child.now());
                                }
                                Err(RunError { fault: RunFault::Channel(ChannelError::Hangup), .. }) => {
                                    open = false;
                                    out.clear();
                                    out_at = 0;
                                    write_since = None;
                                }
                                Err(error) => return Err(LoopError::Child(error)),
                            }
                        }
                        continue;
                    }
                    Ok(Message::Deadline) => {}
                    Ok(Message::Closed) => open = false,
                    Err(RunError { fault: RunFault::Channel(ChannelError::Torn { have, want }), .. }) => {
                        torn = Some((have, want));
                        inbox.clear();
                        open = false;
                    }
                    Err(error) => return Err(LoopError::Child(error)),
                }
            }
            if out_at < out.len() {
                continue;
            }
        }
        let look = match open {
            true => Deadline::PASSED,
            false => Deadline::after(child.now(), bounds.tick).min(bounds.until).min(grace_end),
        };
        child = match child.wait(look).map_err(LoopError::Child)? {
            Waited::Ended(ended) => return Ok(Ran { status: status_of(ended.exit), served, torn, terminated: relay.forwarded() }),
            Waited::Running(running) => running,
        };
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A variable the run reads that the command's env may not read is refused by name, not
    /// taken as unset: `HOME` is not "no home", `BLAZE_NO_TELEMETRY` is not "telemetry on".
    #[test]
    fn a_run_variable_the_env_may_not_read_is_an_error_not_unset() {
        let vars = bstd::env::Vars::from_pairs_in(&[("HOME", "/h"), ("BLAZE_NO_TELEMETRY", "1")], blaze_own::testing::heap().shared());
        let whole = bstd::env::Env::from_vars(vars);
        let path = VarName::new("PATH").expect("a name");
        let narrowed = whole.only(core::slice::from_ref(&path));
        for name in ["HOME", "BLAZE_NO_TELEMETRY"] {
            match own_var(&narrowed, name) {
                Err(OwnError::EnvNotAllowed(_)) => {}
                Err(other) => panic!("{name} through a narrowed env: {other:?}"),
                Ok(_) => panic!("{name} read as unset through a narrowed env"),
            }
            assert!(bstd::test::expect_ok(own_var(&whole, name)).is_some(), "{name} not read where it may be");
        }
        assert!(bstd::test::expect_ok(own_var(&narrowed, "PATH")).is_none(), "an allowed, unset variable");
    }

    /// Asserts: the launcher is found beside the binary; a hosted program gets
    /// `BLAZE_LAUNCH_GRANTS` (empty with no grant, the pair with one); a `c-main` program gets
    /// no grants variable, and a `--grant` for it is refused by count; the entry line is set
    /// once, over a command variable of the same name.
    /// Prints "own process: the launcher beside the binary; grants for a hosted entry alone".
    #[test]
    fn the_launcher_is_beside_and_grants_go_to_a_hosted_entry_alone() {
        let frame = Frame::new(bstd::mem::Tag::Other).expect("a frame");
        assert_eq!(launcher_beside("/opt/blaze/bin/blaze", &frame).expect("a folder").as_str(), "/opt/blaze/bin/blaze-launcher");
        match launcher_beside("blaze", &frame) {
            Err(OwnError::NoLauncherFolder { .. }) => {}
            Err(other) => panic!("a bare binary name: {other:?}"),
            Ok(_) => panic!("a bare binary name found a launcher folder"),
        }
        let command = [("PATH", "/bin"), ("BLAZE_LAUNCH_ENTRY", "theirs")];
        let var = |vars: &[(&str, &str)], name: &str| vars.iter().filter(|(n, _)| *n == name).map(|(_, v)| std::string::String::from(*v)).collect::<std::vec::Vec<_>>();

        let mut granted = [0u8; MOST_BYTES];
        let mut vars: Vec<(&str, &str), &Frame> = Vec::new_in(&frame);
        start_env(command.iter().copied(), "/h/records", "hosted:00", EntryForm::Hosted, &[], &mut granted, &frame, &mut vars).expect("a hosted start");
        assert_eq!(var(&vars, grants::VAR), [""], "a hosted program with no grant is not told so");
        assert_eq!(var(&vars, "BLAZE_LAUNCH_ENTRY"), ["hosted:00"], "the command's own entry variable was kept");

        let mut granted = [0u8; MOST_BYTES];
        let mut vars: Vec<(&str, &str), &Frame> = Vec::new_in(&frame);
        let given = [("out", "whole")];
        start_env(command.iter().copied(), "/h/records", "hosted:00", EntryForm::Hosted, &given, &mut granted, &frame, &mut vars).expect("a hosted start");
        assert_eq!(var(&vars, grants::VAR).len(), 1);
        assert!(var(&vars, grants::VAR)[0].contains("out"), "the grant's name is not in the value: {:?}", var(&vars, grants::VAR));

        let mut granted = [0u8; MOST_BYTES];
        let mut vars: Vec<(&str, &str), &Frame> = Vec::new_in(&frame);
        start_env(command.iter().copied(), "/h/records", "c-main:00", EntryForm::CMain, &[], &mut granted, &frame, &mut vars).expect("a c-main start");
        assert!(var(&vars, grants::VAR).is_empty(), "a c-main program was given a grants variable");
        let mut granted = [0u8; MOST_BYTES];
        let mut vars: Vec<(&str, &str), &Frame> = Vec::new_in(&frame);
        match start_env(command.iter().copied(), "/h/records", "c-main:00", EntryForm::CMain, &given, &mut granted, &frame, &mut vars) {
            Err(OwnError::GrantsNotHosted { count: 1, form: EntryForm::CMain }) => {}
            Err(other) => panic!("a grant for a c-main program was refused otherwise: {other:?}"),
            Ok(_) => panic!("a grant for a c-main program was not refused"),
        }
        println!("own process: the launcher beside the binary; grants for a hosted entry alone");
    }

    /// Asserts: once a start fails, the launcher's path is looked at: with no file there the
    /// error says "no `blaze-launcher` beside `<exe>`" and names the path tried; with the file
    /// there it is `Present` (the control: a probe that always said absent fails it).
    /// Prints "own process: a launcher not beside blaze is named as missing".
    #[test]
    fn a_launcher_not_beside_blaze_is_named_as_missing() {
        use bstd::fs::{Content, Durable};
        use bstd::io::{Io, Limits, SimWorld};
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
        let fs = io.need_fs().expect("files");
        let frame = Frame::new(bstd::mem::Tag::Other).expect("a frame");
        let exe = "/opt/blaze/bin/blaze";
        let launcher = launcher_beside(exe, &frame).expect("a folder");
        let there = beside(&cx, &fs, launcher.as_str(), &frame);
        assert!(matches!(there, Beside::Absent), "no launcher was written, and the probe said {there:?}");
        let error = OwnError::NotStarted {
            launcher: std::boxed::Box::from(launcher.as_str()),
            exe: std::boxed::Box::from(exe),
            there,
            error: bstd::procs::RunError { step: bstd::procs::RunStep::Start, proc: None, fault: bstd::procs::RunFault::Host { what: "starting it", os: 0 } },
        };
        let said = std::format!("{error}");
        assert!(said.contains("no `blaze-launcher` beside `/opt/blaze/bin/blaze`") && said.contains("/opt/blaze/bin/blaze-launcher"), "{said}");
        fs.root().publish(&cx, &Path::new("opt/blaze/bin/blaze-launcher").expect("a path"), Content::bytes(b"launcher"), Durable::No).expect("write");
        let there = beside(&cx, &fs, launcher.as_str(), &frame);
        assert!(matches!(there, Beside::Present), "the launcher was written, and the probe said {there:?}");
        println!("own process: a launcher not beside blaze is named as missing");
    }

    /// Asserts: by default (`OpenExplore::No`), `BLAZE_LAUNCH_EXPLORE` is not set even when
    /// telemetry is on; `--open` (`OpenExplore::Open`) sets `BLAZE_LAUNCH_EXPLORE=1`; `--open`
    /// with telemetry disabled or on a comptime entry is refused by name instead of ignored.
    #[test]
    fn explore_opens_only_when_requested_and_refuses_without_telemetry() {
        use blaze_run::viewer::OpenExplore;
        let frame = Frame::new(bstd::mem::Tag::Other).expect("a frame");
        fn var<'a, 'f>(vars: &[(&str, &'a str)], name: &str, frame: &'f Frame) -> Vec<&'a str, &'f Frame> {
            let mut out = Vec::new_in(frame);
            for &(n, v) in vars {
                if n == name {
                    out.push(v);
                }
            }
            out
        }

        let mut vars: Vec<(&str, &str), &Frame> = Vec::new_in(&frame);
        explore_env(OpenExplore::No, Telemetry::On("/h/.blaze/v2/runs/app.telem"), &mut vars).expect("default run");
        assert_eq!(var(&vars, blaze_launch::telemetry::VAR, &frame).as_slice(), ["/h/.blaze/v2/runs/app.telem"]);
        assert!(var(&vars, "BLAZE_LAUNCH_EXPLORE", &frame).is_empty(), "default `blaze run` must not set BLAZE_LAUNCH_EXPLORE");

        let mut vars: Vec<(&str, &str), &Frame> = Vec::new_in(&frame);
        explore_env(OpenExplore::Open, Telemetry::On("/h/.blaze/v2/runs/app.telem"), &mut vars).expect("--open run");
        assert_eq!(var(&vars, blaze_launch::telemetry::VAR, &frame).as_slice(), ["/h/.blaze/v2/runs/app.telem"]);
        assert_eq!(var(&vars, "BLAZE_LAUNCH_EXPLORE", &frame).as_slice(), ["1"]);

        let mut vars: Vec<(&str, &str), &Frame> = Vec::new_in(&frame);
        match explore_env(OpenExplore::Open, Telemetry::DisabledByEnv, &mut vars) {
            Err(OwnError::OpenWithoutTelemetry { .. }) => {}
            Err(other) => panic!("--open with telemetry disabled by the env: {other:?}"),
            Ok(_) => panic!("--open with telemetry disabled by the env was taken"),
        }
        match explore_env(OpenExplore::Open, Telemetry::Comptime, &mut vars) {
            Err(OwnError::OpenWithoutTelemetry { .. }) => {}
            Err(other) => panic!("--open with telemetry off at comptime: {other:?}"),
            Ok(_) => panic!("--open with telemetry off at comptime was taken"),
        }
    }

    #[test]
    fn sota_ptr_key_is_deterministic_and_sensitive_to_every_input() {
        let sym = [0x11u8; 32];
        let base = [0x22u8; 32];
        let mac_lse = Isa { os: Os::MacOs, lse: true };
        let k1 = sota_ptr_key(sym, base, mac_lse, 0x03);
        let k2 = sota_ptr_key(sym, base, mac_lse, 0x03);
        assert_eq!(k1, k2, "sota_ptr_key must be deterministic");
        assert_ne!(k1, sota_ptr_key([0x12u8; 32], base, mac_lse, 0x03), "symbol must affect key");
        assert_ne!(k1, sota_ptr_key(sym, [0x23u8; 32], mac_lse, 0x03), "base_code_key must affect key");
        assert_ne!(k1, sota_ptr_key(sym, base, Isa { os: Os::Linux, lse: true }, 0x03), "os must affect key");
        assert_ne!(k1, sota_ptr_key(sym, base, Isa { os: Os::MacOs, lse: false }, 0x03), "lse must affect key");
        assert_ne!(k1, sota_ptr_key(sym, base, mac_lse, 0x07), "host features must affect key");
    }

    #[test]
    fn sota_cas_round_trip_persists_and_verifies_code_record() {
        use blaze_cas::plain::{Liveness, Settings as StoreSettings};
        use blaze_code::record::CodeRecord;
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
        let sim = Sim::new(7, Faults::default());
        let settings = StoreSettings { trusted_writer: true, ..StoreSettings::default() };
        let mut cfg = config(FileName::new("store").expect("dir"), &settings, Facts { boot: Some(1), nonce: 1 }, alloc);
        cfg.liveness = Liveness::Reached;
        let lent = open(sim, cfg, alloc).expect("open store");

        let ptr = sota_ptr_key([0x33u8; 32], [0x44u8; 32], Isa { os: Os::MacOs, lse: true }, 0x01);
        assert!(load_sota_cas(&lent, ptr).expect("miss").is_none());

        let mut rec = CodeRecord::new_in(alloc);
        rec.code.extend_from_slice(&0xd280_0540u32.to_le_bytes()); // mov x0, #42
        rec.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
        let mut code_bytes = Vec::new_in(alloc);
        rec.seal().expect("seal").encode(&mut code_bytes);

        let (saved_ptr, saved_rec) = save_sota_cas(&lent, ptr, code_bytes.as_slice()).expect("save");
        assert_eq!(saved_ptr, ptr);
        let (loaded_ptr, loaded_rec, loaded_bytes) = load_sota_cas(&lent, ptr).expect("load").expect("hit");
        assert_eq!(loaded_ptr, saved_ptr);
        assert_eq!(loaded_rec, saved_rec);
        assert_eq!(loaded_bytes, code_bytes.as_slice());

        // Direct `Namespace::PUBLIC` SOTA persistence (used by TRUSTED_BUILDER / R2 publish)
        // must hit via `load_sota_cas` AND `load_sota_cas_for_machine` portable fallback!
        let mac_isa = Isa { os: Os::MacOs, lse: true };
        let portable_features = portable_sota_machine(mac_isa).features;
        let pub_ptr = sota_ptr_key([0x66u8; 32], [0x77u8; 32], mac_isa, portable_features);
        let (pp, pr) = save_sota_cas_public(&lent, pub_ptr, code_bytes.as_slice()).expect("save public");
        assert_eq!(pp, pub_ptr);
        assert_eq!(pr, pub_ptr);
        assert_eq!(lent.get(&pub_ptr).expect("get public").expect("present").namespace, Namespace::PUBLIC);
        // Simulate an M4 host with extra feature bits hitting the portable PUBLIC record:
        let m4_features = portable_features | blaze_tier::Machine::SME | blaze_tier::Machine::SME2;
        let (hp, hr, hbytes) = load_sota_cas_for_machine(&lent, [0x66u8; 32], [0x77u8; 32], mac_isa, m4_features)
            .expect("load portable")
            .expect("portable hit");
        assert_eq!(hp, pub_ptr);
        assert_eq!(hr, pub_ptr);
        assert_eq!(hbytes, code_bytes.as_slice());

        // Corrupt bytes stored under a separate pointer must be rejected by `CodeView::read`.
        let bad_ptr = sota_ptr_key([0x55u8; 32], [0x44u8; 32], Isa { os: Os::MacOs, lse: true }, 0x01);
        let _ = save_sota_cas(&lent, bad_ptr, b"not a valid code record").expect("save bad");
        assert!(load_sota_cas(&lent, bad_ptr).expect("load bad").is_none());
    }

    #[test]
    fn apply_blaze_grants_overrides_inherited_var_and_capability_grants_coexist_with_unit_entry() {
        let frame = Frame::new(bstd::mem::Tag::Other).expect("a frame");
        let command = [("PATH", "/bin"), (crate::grant_spec::VAR, "1:all")];
        let cap_grants = [("fs", "ro:."), ("net", "example.com:443")];
        let mut granted = [0u8; MOST_BYTES];
        let mut vars: Vec<(&str, &str), &Frame> = Vec::new_in(&frame);
        // Capability grants must NOT be rejected by `start_env` on `EntryForm::Unit`.
        start_env(
            command.iter().copied(),
            "/h/records",
            "unit:00",
            EntryForm::Unit,
            &cap_grants,
            &mut granted,
            &frame,
            &mut vars,
        )
        .expect("unit entry with capability grants");
        // Fail-closed remote checkout wire `"1:"` must replace any inherited `__BLAZE_GRANTS=1:all`.
        apply_blaze_grants(&mut vars, Some("1:"));
        let found: std::vec::Vec<&str> = vars
            .iter()
            .filter(|(k, _)| *k == crate::grant_spec::VAR)
            .map(|(_, v)| *v)
            .collect();
        assert_eq!(found, ["1:"]);
    }

    fn test_leaf_blzlir(alloc: Alloc<'static>) -> AVec<'static, u8> {
        use blaze_ladder::body_ids::DeclaredList;
        use blaze_lir::{
            BlockKind, Builder as LirBuilder, Flags, Full, Op, Ty,
            builder::{Param, Variadic},
            func::Conv,
        };

        let mut b: LirBuilder<Alloc<'static>, Full> = LirBuilder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let k = b.iconst(Ty::I64, 42);
        let sum = b.binary(Op::Add, Flags::NONE, x, k);
        b.ret(&[sum]);
        let func = b.finish_checked().expect("valid leaf LIR");

        let built = BuiltLir {
            func,
            funcs: Vec::new_in(alloc),
            statics: Vec::new_in(alloc),
            c_statics: Vec::new_in(alloc),
            vtables: Vec::new_in(alloc),
            vtable_data: Vec::new_in(alloc),
            tls: Vec::new_in(alloc),
            traps: Vec::new_in(alloc),
            c_text: Vec::new_in(alloc),
        };
        let declared = DeclaredList::new_in(alloc);
        let mut encoded: AVec<'static, u8> = Vec::new_in(alloc);
        crate::run_parent::encode_built_lir_in(&built, &declared, alloc, &mut encoded)
            .expect("encode_built_lir_in must succeed");
        encoded
    }

    #[test]
    fn tier_up_job_from_arena_blzlir_compiles_to_sota_and_persists_cas() {
        use blaze_cas::plain::{Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
        let encoded = test_leaf_blzlir(alloc);
        assert!(decode_built_lir_in(encoded.as_slice(), alloc).is_some(), "BLZLIR02 round-trip must decode");

        // Stage non-CAS `BLZLIR02` bytes in `tier_arena` (lifetime `'t`), send via `TierUpJob<'t>`,
        // compile to a verified SOTA `CodeRecord`, save to CAS, and reload cleanly.
        let tier_arena = Arena::new(bstd::mem::Tag::Other);
        let producer_local = tier_arena.local();
        let arena_blzlir: &[u8] = producer_local.alloc_slice_copy(encoded.as_slice());

        let cap = NonZeroUsize::new(4).expect("nonzero");
        let job_ch = owned_chan::<TierUpJob<'_>, _>("test tier-up jobs", cap, tier_arena.local());
        let sym = [0x71u8; 32];
        let base_key = [0x82u8; 32];
        job_ch
            .try_send(TierUpJob {
                slot: Slot(3),
                symbol: sym,
                base_key,
                blzlir_bytes: arena_blzlir,
            })
            .expect("enqueue TierUpJob");
        let job = job_ch.try_recv().expect("dequeue TierUpJob");
        assert_eq!(job.slot, Slot(3));
        assert_eq!(job.symbol, sym);
        assert_eq!(job.base_key, base_key);

        let isa = Isa { os: Os::MacOs, lse: true };
        let machine = export_machine(isa);
        let mut worker_frame = Frame::new(bstd::mem::Tag::Other).expect("worker frame");
        let worker_out = tier_arena.local();
        let (record_id, code_bytes) =
            compile_blzlir_to_sota_in(job.blzlir_bytes, machine, &mut worker_frame, &worker_out)
                .expect("SOTA compilation of arena BLZLIR02 must succeed");
        assert_eq!(blaze_blake3::hash(code_bytes), record_id);
        let view = CodeView::read(code_bytes).expect("sealed SOTA CodeRecord");
        assert_eq!(view.positions(), 0);
        assert!(!view.code().is_empty());

        let sim = Sim::new(11, Faults::default());
        let settings = StoreSettings { trusted_writer: crate::store::TRUSTED_BUILDER, ..StoreSettings::default() };
        let mut cfg = config(
            FileName::new("store").expect("dir"),
            &settings,
            Facts { boot: Some(1), nonce: 2 },
            alloc,
        );
        cfg.liveness = Liveness::Reached;
        let lent = open(sim, cfg, alloc).expect("open store");
        let ptr = sota_ptr_key(job.symbol, job.base_key, isa, machine.features);
        let (saved_ptr, saved_rec) = save_sota_cas(&lent, ptr, code_bytes).expect("save SOTA CAS");
        let (loaded_ptr, loaded_rec, loaded_bytes) =
            load_sota_cas(&lent, ptr).expect("load SOTA CAS").expect("SOTA CAS hit");
        assert_eq!(loaded_ptr, saved_ptr);
        assert_eq!(loaded_rec, saved_rec);
        assert_eq!(loaded_bytes, code_bytes);
    }

    #[test]
    fn fetch_or_build_blzlir_caches_in_cas_and_hits_warm_without_relowering() {
        use core::cell::Cell;

        use blaze_cas::plain::{Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_ids::producer::{CodeBuilder, Producers};
        use blaze_ladder::body_ids::{BodyId, Make, Read};
        use blaze_ladder::code_records::MemoryStore;
        use blaze_ladder::run::special::{EntryLine, SpecialMade, StartHead};
        use blaze_ladder::run::{OverflowChecks, Panic, RunError as LadderRunError};
        use bstd::io::{Io, Limits, SimWorld};
        use crate::run_ids::{Checked, NotRunnable, Runnable};
        use crate::run_parent::{Gate, Start, builder_for};
        use crate::store::plain_place::{Facts, config, open};

        const ROOT_ITEM: u128 = 0x1001;
        const FACT: [u8; 32] = [0xfa; 32];
        const DIGEST: [u8; 32] = [0xd1; 32];

        struct StubStart {
            root_name: [u8; 20],
            root_sym: [u8; 32],
        }
        impl Start for StubStart {
            fn head(&self) -> StartHead {
                StartHead {
                    line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(self.root_sym) },
                    personality: None,
                }
            }
            fn root_count(&self) -> usize {
                1
            }
            fn root_row(&self, _i: usize) -> (ItemKey, &[u8]) {
                (ItemKey(ROOT_ITEM), &self.root_name)
            }
            fn maker_entry(&self) -> Option<ItemKey> {
                Some(ItemKey(ROOT_ITEM))
            }
            fn special(
                &self,
                _symbol: &CodeSymbol,
                _builder: &Builder,
                _store: &mut dyn CodeStore,
                _alloc: Alloc<'_>,
            ) -> Result<Option<SpecialMade>, ParentError> {
                Ok(None)
            }
        }

        struct StubIds {
            reads: [Read; 1],
        }
        impl BodyIds for StubIds {
            fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
                (item.0 == ROOT_ITEM).then_some(BodyId {
                    key: ContentId([0xab; 32]),
                    reads: &self.reads,
                })
            }
            fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
                (*fact == FACT).then_some(DIGEST)
            }
            fn crate_fact(&self, _item: ItemKey) -> Option<Read> {
                Some(self.reads[0])
            }
        }
        impl Gate for StubIds {
            fn runnable(&self, item: ItemKey) -> Result<Runnable, NotRunnable> {
                Checked::Clean.runs(item)
            }
        }

        struct StubMaker;
        impl Make for StubMaker {
            type Error = LadderRunError;
            type Grant = Runnable;
            fn make(&mut self, _: &Runnable, _: ItemKey, _: &[u8], _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                unreachable!("on-demand BLZLIR02 test does not invoke -O0 make")
            }
            fn make_static(&mut self, _: &Runnable, _: ItemKey, _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                unreachable!()
            }
            fn make_thread_local(&mut self, _: &Runnable, _: ItemKey, _: &mut AVec<'_, u8>) -> Result<(), LadderRunError> {
                unreachable!()
            }
            fn verify(&mut self, _: ItemKey, _: &[u8], _: &[u8]) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, LadderRunError> {
                Ok(None)
            }
        }

        struct StubFront<'b> {
            root_name: [u8; 20],
            root_sym: [u8; 32],
            blzlir: &'b [u8],
            builds: &'b Cell<usize>,
        }
        impl Publication for StubFront<'_> {
            fn for_publication(&mut self, _: [u8; 32], _: &[u8], _: bool, _: &mut AVec<'_, u8>) -> Result<bool, ParentError> {
                Ok(false)
            }
        }
        impl Front for StubFront<'_> {
            type Start = StubStart;
            type Ids = StubIds;
            type Maker = StubMaker;
            fn start(&mut self) -> Result<StubStart, ParentError> {
                Ok(StubStart { root_name: self.root_name, root_sym: self.root_sym })
            }
            fn ids(&mut self) -> Result<StubIds, ParentError> {
                Ok(StubIds { reads: [Read { fact: FACT, digest: DIGEST }] })
            }
            fn maker(&mut self, _start: &StubStart, _ids: &StubIds) -> Result<StubMaker, ParentError> {
                Ok(StubMaker)
            }
            fn build_blzlir(
                &self,
                _maker: &mut StubMaker,
                _grant: &Runnable,
                tabled: ItemKey,
                _name: &[u8],
                _machine: ExportLtoMachine,
                out: &mut AVec<'_, u8>,
            ) -> bool {
                if tabled.0 != ROOT_ITEM {
                    return false;
                }
                self.builds.set(self.builds.get() + 1);
                out.clear();
                out.extend_from_slice(self.blzlir);
                true
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let encoded = test_leaf_blzlir(alloc);
        let mut root_name = [0u8; 20];
        root_name[..16].copy_from_slice(&ROOT_ITEM.to_le_bytes());
        let root_sym = blaze_ladder::symbols::fn_symbol_of_name(&root_name).0;

        let isa = Isa { os: Os::MacOs, lse: true };
        let machine = export_machine(isa);
        let producer = Producers::for_tests(b"tier-up-blzlir-test").get::<CodeBuilder>();
        let producer_bytes = producer.id().0;
        let builder = builder_for("2024", OverflowChecks::Off, Panic::Abort, producer, isa).expect("builder");

        let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let root_dir = fs.root();

        let sim = Sim::new(13, Faults::default());
        let settings = StoreSettings { trusted_writer: crate::store::TRUSTED_BUILDER, ..StoreSettings::default() };
        let mut cfg = config(
            FileName::new("store").expect("dir"),
            &settings,
            Facts { boot: Some(1), nonce: 3 },
            alloc,
        );
        cfg.liveness = Liveness::Reached;
        let lent = open(sim, cfg, alloc).expect("open store");

        let tier_arena = Arena::new(bstd::mem::Tag::Other);
        let tier_local = tier_arena.local();
        let base_key = [0x99u8; 32];

        // 1. Cold run: `fetch_or_build_blzlir` lowers on demand, persists `BLZLIR02` into CAS,
        //    copies into `tier_arena`, and produces bytes that compile cleanly to SOTA.
        let cold_builds = Cell::new(0usize);
        let mut cold_store = MemoryStore::new_in(alloc);
        let cold_front = TierUpFront::new(
            StubFront { root_name, root_sym, blzlir: encoded.as_slice(), builds: &cold_builds },
            &lent,
            isa,
            machine,
            producer_bytes,
            alloc,
        );
        let mut cold_lazy = Lazy::new(&cx, cold_front, RecordsDir { cx: &cx, dir: &root_dir }, &mut cold_store, builder, alloc);
        let _ = cold_lazy.head().expect("cold head");

        let (cold_bytes, cold_cas_key) = cold_lazy
            .fetch_or_build_blzlir(root_sym, base_key, producer_bytes, machine, &lent, &tier_local)
            .expect("cold fetch_or_build_blzlir must build BLZLIR02");
        assert_eq!(cold_builds.get(), 1, "cold miss must lower exactly once");
        assert_eq!(cold_bytes, encoded.as_slice());
        let cas_key = cold_cas_key.expect("keyed body must persist BLZLIR02 to CAS");
        let stored = lent.get(&cas_key).expect("cas get").expect("BLZLIR02 present in CAS");
        assert_eq!(stored.bytes, encoded.as_slice());

        let mut worker_frame = Frame::new(bstd::mem::Tag::Other).expect("worker frame");
        let worker_out = tier_arena.local();
        let (record_id, sota_bytes) =
            compile_blzlir_to_sota_in(cold_bytes, machine, &mut worker_frame, &worker_out)
                .expect("SOTA compilation from cold on-demand BLZLIR02 must succeed");
        assert_eq!(blaze_blake3::hash(sota_bytes), record_id);
        let ptr = sota_ptr_key(root_sym, base_key, isa, machine.features);
        let _ = save_sota_cas(&lent, ptr, sota_bytes).expect("save SOTA CAS");
        assert_eq!(load_sota_cas(&lent, ptr).expect("load SOTA").expect("hit").2, sota_bytes);

        // Unknown symbol returns `None` without lowering.
        assert!(
            cold_lazy
                .fetch_or_build_blzlir([0xee; 32], base_key, producer_bytes, machine, &lent, &tier_local)
                .is_none()
        );
        assert_eq!(cold_builds.get(), 1);

        // 2. Warm run (fresh `Lazy`, empty `blzlir_keys`): hits persisted `BLZLIR02` in CAS in O(1)
        //    with ZERO re-lowering (`warm_builds == 0`).
        let warm_builds = Cell::new(0usize);
        let mut warm_store = MemoryStore::new_in(alloc);
        let warm_front = TierUpFront::new(
            StubFront { root_name, root_sym, blzlir: encoded.as_slice(), builds: &warm_builds },
            &lent,
            isa,
            machine,
            producer_bytes,
            alloc,
        );
        let mut warm_lazy = Lazy::new(&cx, warm_front, RecordsDir { cx: &cx, dir: &root_dir }, &mut warm_store, builder, alloc);
        let _ = warm_lazy.head().expect("warm head");

        let (warm_bytes, warm_cas_key) = warm_lazy
            .fetch_or_build_blzlir(root_sym, base_key, producer_bytes, machine, &lent, &tier_local)
            .expect("warm fetch_or_build_blzlir must hit CAS");
        assert_eq!(warm_builds.get(), 0, "warm CAS hit must not re-lower");
        assert_eq!(warm_cas_key, Some(cas_key));
        assert_eq!(warm_bytes, encoded.as_slice());
    }
}
