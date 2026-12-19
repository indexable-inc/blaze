//! The macOS SDK, resolved once at the command's start (rule 75): the edge half of
//! blaze-apple-sdk's [`blaze_apple_sdk::resolve`], which decides. Here `SDKROOT` is the value
//! `main` read from the command's environment; only when it is unset is xcrun asked, with the
//! command's `PATH`, `DEVELOPER_DIR`, `HOME` and `TOOLCHAINS` ([`XcrunEnv::vars`]: its whole
//! environment), by [`XCRUN_DEADLINE`] (rule 18), killed past
//! it; and the one folder chosen has its `SDKSettings.json` read. What comes out is a value
//! the request carries (`FetchEnv::sdk`): the native build-script runner takes
//! its folder and the scripts' keys its identity (scripts.rs); nothing deeper reads the machine
//! for it. A refusal fails only what needs the SDK (a script placed native), by name.
//!
//! **xcrun's answer as a record with a read list** (SPEC E, 2026-11-21). Starting xcrun is a
//! process on every command (4.9 ms on tempo, the phase "open checkout: the macOS SDK (xcrun
//! started: SDKROOT is unset)"); its answer depends on what this module can stat instead:
//!
//! - its inputs: the program and its arguments, and every variable it is started with
//!   ([`XcrunEnv::vars`], the one list the spawn and the key both read): the record's key
//!   ([`key_of`]), computed before xcrun runs, and the record's file name, so another
//!   environment is another record and never overwrites this one (rule 21);
//! - the developer folder `xcode-select` chose: the link [`SELECT_LINK`] (its target and its
//!   own status), and, read when it is absent, whether [`XCODE_DEFAULT`] and
//!   [`COMMAND_LINE_TOOLS`] are there;
//! - which `xcrun` runs: the first `<PATH entry>/xcrun` that is an executable file, and its
//!   status (a `PATH` with a relative entry is not recorded: it names the working folder);
//! - the folder it printed: its own status and link target, and its parent's status, the SDKs
//!   folder it was chosen from (an SDK added, removed or renamed there moves it).
//!
//! Each command reads its record (bstd: the records' folder opened beneath the home, a stat, one
//! sized read) and the list again (a readlink and a few stats, about 0.1 ms; among them one
//! `lstat` of the SDK folder the record names, so a folder an Xcode upgrade removed reads
//! unequal and is refused by name, [`Read::Answer`], then asked again) and takes the
//! recorded answer when every read is equal ([`Read`] names the first that is not); else it
//! asks xcrun and records the new answer. `SDKSettings.json` and `SystemVersion.plist` are read
//! every command either way, so the identity is always today's.
//!
//! **Why a recorded answer is xcrun's.** A record is written only when (1) the reads that do
//! not depend on the answer were equal before xcrun started and after it ended, (2) every
//! status read has its times before the wall clock at xcrun's start (the racy rule: a change
//! during or after xcrun's run shows as a time at or after it), and (3) the answer folder is
//! there. So the read list holds the state xcrun answered from, and a later change to any of
//! it differs on the next command's reads. What xcrun reads beyond these (its own cache,
//! `xcrun_db`) answers as it would; an SDK changed in place moves the identity, which is read
//! every command. [`Kept`] says why an answer was not recorded.
//!
//! Two ways to one answer behind one seam (rule 78), [`SdkFrom`]: `Recorded` (shipped) and
//! `Xcrun` (ask every command), held equal by tests/sdk_tests.rs over drawn histories of link
//! switches, installs, SDKs added and removed, a `PATH` that shadows xcrun, environments
//! switched, and changes made while xcrun runs; its plants drop the link from the list
//! ([`SdkPlant::SelectLinkUnread`]) and `TOOLCHAINS` from the key ([`SdkPlant::ToolchainsUnkeyed`]).
//!
//! The records are files of the home's folder `<HOME>/.blaze/sdk-answers` ([`ANSWERS`]), one
//! per key, named by its first 16 bytes in hex ([`record_name`]), form [`MAGIC`], holding the
//! whole key (a file of this name holding another key is refused as [`Ask::OtherInputs`]).
//! They are read and published through bstd (a stat, one sized read; a publish, unsynced, by
//! rename: a reader sees the old record or the new whole). The form before 2026-11-21 was one
//! file `<HOME>/.blaze/sdk` for every environment; it is never read.

use core::fmt;

use blaze_cli_core::env::held_str;
use blaze_tool_rt::guarded;
use blaze_tool_rt::home::HomeRoot;

use blaze_apple_sdk::{SETTINGS, SYSTEM_VERSION, Sdk, SdkRefused, Unread, XcrunFailed};
use blaze_ids::ContentId;
use blaze_build_script::guarded::GuardedVec;
use blaze_own::planted::{NoPlant, Planted, Plants};
use bstd::Cx;
use bstd::fs::{Content, Dir, Durable, Fs, FsError, HomeError, ReadWrite, SizedError};
use bstd::mem::{Bytes, Frame};
use bstd::path::{Path, PathError};

/// What the edge read of the command's environment for xcrun: `PATH` (where `xcrun` is
/// found), `DEVELOPER_DIR` (which developer folder xcrun asks), `HOME`, and `TOOLCHAINS` (the
/// toolchain xcrun selects). xcrun is started with these and nothing else of the command's
/// environment, so they are all of its environment, and the record's key covers them all.
#[derive(Clone, Copy)]
pub struct XcrunEnv<'e> {
    pub path: Option<&'e str>,
    pub developer_dir: Option<&'e str>,
    pub home: Option<&'e str>,
    pub toolchains: Option<&'e str>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<XcrunEnv<'_>>() == 64);

impl<'e> XcrunEnv<'e> {
    /// The variables xcrun is started with, by name: the one list the spawn ([`xcrun`]) passes
    /// and the key ([`key_of`]) digests, so neither can leave out what the other has.
    pub fn vars(&self) -> [(&'static str, Option<&'e str>); 4] {
        [("PATH", self.path), ("DEVELOPER_DIR", self.developer_dir), ("HOME", self.home), ("TOOLCHAINS", self.toolchains)]
    }
}

/// The link `xcode-select --switch` writes: the developer folder chosen.
pub const SELECT_LINK: &str = "/var/db/xcode_select_link";
/// The developer folder taken when no link is there and Xcode is installed.
pub const XCODE_DEFAULT: &str = "/Applications/Xcode.app/Contents/Developer";
/// The developer folder taken when no link is there and Xcode is not.
pub const COMMAND_LINE_TOOLS: &str = "/Library/Developer/CommandLineTools";
/// The records' folder, beneath the home: one file per key ([`record_name`]).
pub const ANSWERS: &str = blaze_paths::home::SDK_ANSWERS;
/// The records' folder relative to an already-opened `~/.blaze` directory (`Home::dir`).
const ANSWERS_IN_HOME: &str = blaze_paths::home::names::SDK_ANSWERS;
/// The record's form.
pub const MAGIC: &[u8; 4] = b"BSK2";
const KEY_DOMAIN: &str = "blaze-cli sdk: xcrun, its arguments and its environment 2";
/// The most bytes of a record read: a few paths and a few statuses.
const RECORD_MOST: u64 = 64 * 1024;

/// Which way the folder is found with `SDKROOT` unset (rule 78): two ways to one answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SdkFrom {
    /// xcrun started every command.
    Xcrun,
    /// xcrun's answer recorded with its read list, taken while the list reads equal.
    Recorded,
}

/// The bug a control plants in the read list (blaze_own::planted, D165).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SdkPlant {
    None,
    /// The read list leaves out [`SELECT_LINK`]: a developer folder switched is not seen.
    SelectLinkUnread,
    /// The key leaves out `TOOLCHAINS`: two environments that differ only there share one
    /// record, and the second overwrites the first.
    ToolchainsUnkeyed,
}

impl Plants for SdkPlant {}

/// One read of the list, in its order.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Read {
    SelectLink = 1,
    XcodeDefault = 2,
    CommandLineTools = 3,
    Xcrun = 4,
    Answer = 5,
    AnswerParent = 6,
}

impl Read {
    #[blaze::pure]
    const fn wire_byte(self) -> u8 {
        match self {
            Self::SelectLink => 1,
            Self::XcodeDefault => 2,
            Self::CommandLineTools => 3,
            Self::Xcrun => 4,
            Self::Answer => 5,
            Self::AnswerParent => 6,
        }
    }

    fn of(byte: u8) -> Option<Read> {
        [Read::SelectLink, Read::XcodeDefault, Read::CommandLineTools, Read::Xcrun, Read::Answer, Read::AnswerParent].into_iter().find(|read| read.wire_byte() == byte)
    }
}

impl fmt::Display for Read {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Read::SelectLink => SELECT_LINK,
            Read::XcodeDefault => XCODE_DEFAULT,
            Read::CommandLineTools => COMMAND_LINE_TOOLS,
            Read::Xcrun => "the xcrun on PATH",
            Read::Answer => "the SDK folder xcrun printed",
            Read::AnswerParent => "the folder of SDKs it was chosen from",
        })
    }
}

/// A record's folder, read or publish that bstd refused: the folder, the file or the call, and
/// why (each names its path).
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub enum RecordError {
    /// The records' folder beneath the home could not be opened.
    Home(HomeError),
    /// A record's name is no path (a bug: [`ANSWERS`] and hex names are paths).
    Path(PathError),
    /// A stat or the publish failed.
    Fs(FsError),
    /// The sized read failed, or the file moved under it.
    Read(SizedError),
    /// The file at the record's name is a folder, or longer than any record ([`RECORD_MOST`]).
    NotARecord { len: u64 },
}

/// Why xcrun was asked.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Ask {
    /// [`SdkFrom::Xcrun`].
    Always,
    /// `HOME` is unset or not absolute: no record has a place.
    NoHome,
    /// `PATH` is unset or has a relative entry: which xcrun runs depends on the working folder.
    PathNotAbsolute,
    /// No record of this key: the first command of this environment.
    NoRecord,
    /// The record could not be read (or its folder opened): why, naming it. Answered by xcrun,
    /// and recorded again when the folder can be written.
    RecordUnread(RecordError),
    /// A record of another form.
    OtherForm,
    /// The file of this key's name holds another key: a 128-bit prefix shared, or a file not
    /// written by this module.
    OtherInputs,
    /// A read of its list differs today.
    Stale(Read),
    /// A read of its list could not be made today: the system's error number.
    Unseen { read: Read, errno: u16 },
}

/// Whether xcrun's answer was recorded, and why not.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Kept {
    Kept,
    /// Recorded never ([`SdkFrom::Xcrun`]).
    NotAsked,
    /// xcrun failed: nothing to record.
    XcrunFailed,
    /// No place for a record (no home), or a `PATH` with a relative entry.
    NoPlace,
    /// It printed what is not an absolute path (the resolve refuses it).
    NotAbsolute,
    /// A read could not be made: the system's error number.
    Unseen { read: Read, errno: u16 },
    /// A read that does not depend on the answer moved while xcrun ran.
    Moved(Read),
    /// A status read has a time at or after xcrun's start (the racy rule).
    Racy(Read),
    /// The folder it printed is not there.
    AnswerAbsent,
    /// Writing the record failed: why, naming the file.
    Unwritten(RecordError),
}

/// How the command's SDK folder was found: the profile's phase name ([`SdkHow::phase`]).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SdkHow {
    /// `SDKROOT` named it (or nothing was asked: the resolve failed before).
    SdkRoot,
    /// The recorded answer, its read list equal: no process.
    Recorded,
    /// xcrun started.
    Asked { why: Ask, kept: Kept },
}

impl SdkHow {
    /// The profile's phase for this way (rule 17): which way, and why xcrun was asked.
    pub fn phase(&self) -> &'static str {
        match self {
            SdkHow::SdkRoot => "open checkout: the macOS SDK (SDKROOT's, its settings read)",
            SdkHow::Recorded => "open checkout: the macOS SDK (xcrun's recorded answer, its read list equal: no process)",
            SdkHow::Asked { kept: Kept::Kept, why } => match why {
                Ask::NoRecord => "open checkout: the macOS SDK (xcrun started: no record; recorded)",
                Ask::Stale(Read::SelectLink) => "open checkout: the macOS SDK (xcrun started: xcode_select_link moved; recorded)",
                Ask::Stale(Read::Xcrun) => "open checkout: the macOS SDK (xcrun started: another xcrun on PATH; recorded)",
                Ask::Stale(Read::Answer | Read::AnswerParent) => "open checkout: the macOS SDK (xcrun started: the SDK folders moved; recorded)",
                Ask::Stale(Read::XcodeDefault | Read::CommandLineTools) => "open checkout: the macOS SDK (xcrun started: a developer folder came or went; recorded)",
                Ask::OtherInputs => "open checkout: the macOS SDK (xcrun started: the record of this key's name held another key; recorded)",
                Ask::RecordUnread(_) => "open checkout: the macOS SDK (xcrun started: the record could not be read; recorded)",
                Ask::OtherForm => "open checkout: the macOS SDK (xcrun started: a record of another form; recorded)",
                Ask::Always | Ask::NoHome | Ask::PathNotAbsolute | Ask::Unseen { .. } => "open checkout: the macOS SDK (xcrun started; recorded)",
            },
            SdkHow::Asked { why: Ask::Always, .. } => "open checkout: the macOS SDK (xcrun started: asked every command)",
            SdkHow::Asked { kept: Kept::XcrunFailed, .. } => "open checkout: the macOS SDK (xcrun started, and failed)",
            SdkHow::Asked { kept: Kept::NoPlace, .. } => "open checkout: the macOS SDK (xcrun started: no HOME, or a PATH with a relative entry: not recorded)",
            SdkHow::Asked { kept: Kept::Racy(_) | Kept::Moved(_), .. } => "open checkout: the macOS SDK (xcrun started; not recorded: a read moved while it ran)",
            SdkHow::Asked { kept: Kept::Unwritten(_), .. } => "open checkout: the macOS SDK (xcrun started; not recorded: the write failed)",
            SdkHow::Asked { .. } => "open checkout: the macOS SDK (xcrun started; not recorded: a read could not be made, or the answer is no folder)",
        }
    }
}

/// A file's status as the read list compares it: equal statuses of one path at two reads say
/// it was not replaced, renamed, written or changed between them (every change moves `ctime`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Stat {
    pub dev: u64,
    pub ino: u64,
    /// Ns since the Unix epoch, on the file system's clock (the wall clock's).
    pub mtime_ns: u64,
    pub ctime_ns: u64,
    pub mode: u32,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Stat>() == 40);

impl Stat {
    fn executable_file(&self) -> bool {
        self.mode & 0o170_000 == 0o100_000 && self.mode & 0o111 != 0
    }
}

/// A read the system refused: its error number.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Unseen {
    pub errno: u16,
}

/// The machine the SDK is found on: the host's ([`Host`]), or a test's model. Every read of
/// the system is handed in here (rule 75); [`recorded`] decides from what they return. The
/// records are not the machine's: they are files of the command's [`Fs`] ([`Answers`]), one
/// way on the host and in the simulation.
pub trait Machine {
    /// `path`'s status (the link itself unless `follow`); `None` when it is not there.
    fn stat(&self, path: &str, follow: bool, frame: &Frame) -> Result<Option<Stat>, Unseen>;
    /// What the link `path` names; `None` when it is no link or not there.
    fn readlink<'f>(&self, path: &str, frame: &'f Frame) -> Result<Option<&'f str>, Unseen>;
    /// What `xcrun --sdk macosx --show-sdk-path` printed, run by its deadline.
    fn xcrun<'f>(&self, cx: &Cx, env: &XcrunEnv<'_>, frame: &'f Frame) -> Result<&'f str, XcrunFailed<'f>>;
    /// The text of `<folder>/SDKSettings.json`.
    fn settings<'f>(&self, folder: &str, frame: &'f Frame) -> Result<&'f str, Unread<'f>>;
    /// The text of `<folder>/System/Library/CoreServices/SystemVersion.plist`.
    fn system_version<'f>(&self, folder: &str, frame: &'f Frame) -> Result<&'f str, Unread<'f>>;
    /// The wall clock now, ns since the Unix epoch.
    fn wall_ns(&self) -> u64;
}

/// Resolves the macOS SDK on `machine`, its records in `fs`, with `plant`.
#[expect(clippy::too_many_arguments, reason = "the resolve's inputs, each one handle; the test's seam adds the machine and the plant")]
pub fn resolve_on<'f, M: Machine, P: Planted<SdkPlant>>(
    cx: &Cx,
    fs: &Fs,
    machine: &M,
    sdkroot: Option<&'f str>,
    env: &XcrunEnv<'_>,
    from: SdkFrom,
    plant: P,
    frame: &'f Frame,
) -> (Result<Sdk<'f>, SdkRefused<'f>>, SdkHow) {
    resolve_on_in_home(cx, fs, None, machine, sdkroot, env, from, plant, frame)
}

/// [`resolve_on`] optionally reusing an already-opened `~/.blaze` directory (`blaze_home`).
#[expect(clippy::too_many_arguments, reason = "the resolve's inputs, each one handle; the test's seam adds the machine and the plant")]
pub fn resolve_on_in_home<'f, M: Machine, P: Planted<SdkPlant>>(
    cx: &Cx,
    fs: &Fs,
    blaze_home: Option<&Dir<ReadWrite>>,
    machine: &M,
    sdkroot: Option<&'f str>,
    env: &XcrunEnv<'_>,
    from: SdkFrom,
    plant: P,
    frame: &'f Frame,
) -> (Result<Sdk<'f>, SdkRefused<'f>>, SdkHow) {
    let mut how = SdkHow::SdkRoot;
    let sdk = blaze_apple_sdk::resolve(
        sdkroot,
        || {
            let (folder, asked) = match from {
                SdkFrom::Xcrun => (machine.xcrun(cx, env, frame), SdkHow::Asked { why: Ask::Always, kept: Kept::NotAsked }),
                SdkFrom::Recorded => recorded(cx, fs, blaze_home, machine, env, plant, frame),
            };
            how = asked;
            folder
        },
        |folder| machine.settings(folder, frame),
        |folder| machine.system_version(folder, frame),
    );
    (sdk, how)
}

/// The key of everything xcrun's answer is a function of besides the read list: the program,
/// its arguments, and each variable it is started with ([`XcrunEnv::vars`]), by name, presence
/// and bytes. Computed from text before xcrun runs (rule 65). `plant`
/// [`SdkPlant::ToolchainsUnkeyed`] leaves `TOOLCHAINS` out.
fn key_of<P: Planted<SdkPlant>>(env: &XcrunEnv<'_>, plant: P, frame: &Frame) -> ContentId {
    let mut bytes = GuardedVec::new_in(blaze_own::Alloc::of(frame));
    let mut put = |text: &str| {
        bytes.extend_from_slice(&u32::try_from(text.len()).unwrap_or(u32::MAX).to_le_bytes());
        bytes.extend_from_slice(text.as_bytes());
    };
    put(blaze_apple_sdk::XCRUN);
    for arg in blaze_apple_sdk::XCRUN_ARGS {
        put(arg);
    }
    for (name, value) in env.vars() {
        if name == "TOOLCHAINS" && plant.has(SdkPlant::ToolchainsUnkeyed) {
            continue;
        }
        put(name);
        match value {
            None => put("\u{0}unset"),
            Some(value) => {
                put("\u{0}set");
                put(value);
            }
        }
    }
    ContentId::of(KEY_DOMAIN, &bytes)
}

/// The record's file name of `key` in [`ANSWERS`]: its first 16 bytes in hex (the record holds
/// the whole key, checked on read).
pub fn record_name(key: ContentId) -> Result<Path, PathError> {
    let mut first = [0; 16];
    first.copy_from_slice(&key.0[..16]);
    Path::new(blaze_hex::encode_array_str(&first, &mut [0; 32]))
}

/// The folder of xcrun's recorded answers, `<HOME>/.blaze/sdk-answers`, through bstd: a
/// record read by a stat and one sized read, written by an unsynced publish (a temporary name
/// renamed over: a reader sees the old record or the new, whole). Two commands writing one key
/// at once leave either's record; one torn by a crash is not a whole record, refused on read:
/// a reader takes a record only when its key and whole list equal today's, so neither is ever
/// a wrong answer, only a miss.
pub struct Answers {
    dir: Dir<ReadWrite>,
}

impl Answers {
    /// The folder beneath the absolute `home`, made by its first record.
    pub fn open(cx: &Cx, fs: &Fs, home: &str) -> Result<Answers, RecordError> {
        let folder = Path::new(ANSWERS).map_err(RecordError::Path)?;
        fs.home(cx, home, &folder).map(|dir| Answers { dir }).map_err(RecordError::Home)
    }

    /// The folder beneath an already-opened `~/.blaze` directory (`Home::dir`), avoiding a second
    /// `Fs::home` (`io.beside`) driver spawn.
    pub fn in_home(blaze_home: &Dir<ReadWrite>) -> Result<Answers, RecordError> {
        let folder = Path::new(ANSWERS_IN_HOME).map_err(RecordError::Path)?;
        Ok(Answers { dir: blaze_home.subdir(&folder) })
    }

    /// The bytes of the record `name`, held in `frame`; `None` when there is none.
    pub fn read<'f>(&self, cx: &Cx, name: &Path, frame: &'f Frame) -> Result<Option<&'f [u8]>, RecordError> {
        let Some(meta) = self.dir.stat(cx, name).map_err(RecordError::Fs)? else { return Ok(None) };
        if meta.dir || meta.len > RECORD_MOST {
            return Err(RecordError::NotARecord { len: meta.len });
        }
        let mut held = Bytes::new_in(frame, "sdk: xcrun's recorded answer");
        self.dir.read_sized(cx, name, meta.len, &mut held).map_err(RecordError::Read)?;
        Ok(Some(frame.alloc_slice_copy(held.as_slice())))
    }

    /// `bytes` made the record `name`, published whole.
    pub fn write(&self, cx: &Cx, name: &Path, bytes: &[u8]) -> Result<(), RecordError> {
        self.dir.publish(cx, name, Content::bytes(bytes), Durable::No).map(|_| ()).map_err(RecordError::Fs)
    }
}

/// Whether every entry of `path` is absolute (which xcrun runs does not depend on the
/// working folder).
fn path_absolute(path: Option<&str>) -> bool {
    path.map_or(false, |path| path.split(':').all(|entry| entry.starts_with('/')))
}

/// One read's bytes appended to `out`: its tag, its length, then `payload`'s.
fn segment(out: &mut GuardedVec<'_, u8>, read: Read, payload: impl FnOnce(&mut GuardedVec<'_, u8>)) {
    out.push(read.wire_byte());
    let at = out.len();
    out.extend_from_slice(&[0, 0]);
    payload(out);
    // A status and a path: under 64 KiB.
    let len = u16::try_from(out.len() - at - 2).unwrap_or(u16::MAX);
    out[at..at + 2].copy_from_slice(&len.to_le_bytes());
}

fn put_stat(out: &mut GuardedVec<'_, u8>, stat: Option<Stat>) {
    match stat {
        None => out.push(0),
        Some(stat) => {
            out.push(1);
            out.extend_from_slice(&stat.dev.to_le_bytes());
            out.extend_from_slice(&stat.ino.to_le_bytes());
            out.extend_from_slice(&stat.mode.to_le_bytes());
            out.extend_from_slice(&stat.mtime_ns.to_le_bytes());
            out.extend_from_slice(&stat.ctime_ns.to_le_bytes());
        }
    }
}

fn put_text(out: &mut GuardedVec<'_, u8>, text: Option<&str>) {
    match text {
        None => out.push(0),
        Some(text) => {
            out.push(1);
            out.extend_from_slice(&u16::try_from(text.len()).unwrap_or(u16::MAX).to_le_bytes());
            out.extend_from_slice(text.as_bytes());
        }
    }
}

/// What reading the list found beside its bytes: the newest time of any status read, and
/// whether the answer folder is there.
struct Listed {
    newest: Option<(u64, Read)>,
    answer_there: bool,
}

impl Listed {
    fn saw(&mut self, read: Read, stat: Option<Stat>) {
        if let Some(stat) = stat {
            let ns = stat.mtime_ns.max(stat.ctime_ns);
            if self.newest.map_or(true, |(newest, _)| ns > newest) {
                self.newest = Some((ns, read));
            }
        }
    }
}

/// The read list appended to `out`, in [`Read`]'s order: the reads of the developer folder and
/// of xcrun, then, given `answer`, those of the folder it printed. `Err` names the read the
/// system refused.
fn reads<M: Machine, P: Planted<SdkPlant>>(machine: &M, env: &XcrunEnv<'_>, answer: Option<&str>, plant: P, out: &mut GuardedVec<'_, u8>, frame: &Frame) -> Result<Listed, (Read, Unseen)> {
    let mut listed = Listed { newest: None, answer_there: false };
    let stat = |read: Read, path: &str, follow: bool| machine.stat(path, follow, frame).map_err(|unseen| (read, unseen));
    let link = |read: Read, path: &str| machine.readlink(path, frame).map_err(|unseen| (read, unseen));
    if !plant.has(SdkPlant::SelectLinkUnread) {
        let (status, target) = (stat(Read::SelectLink, SELECT_LINK, false)?, link(Read::SelectLink, SELECT_LINK)?);
        listed.saw(Read::SelectLink, status);
        segment(out, Read::SelectLink, |out| {
            put_stat(out, status);
            put_text(out, target);
        });
    }
    for (read, path) in [(Read::XcodeDefault, XCODE_DEFAULT), (Read::CommandLineTools, COMMAND_LINE_TOOLS)] {
        let status = stat(read, path, false)?;
        listed.saw(read, status);
        segment(out, read, |out| put_stat(out, status));
    }
    // The xcrun a spawn by name runs: the first executable file of that name on PATH.
    let mut found = None;
    for (index, entry) in env.path.unwrap_or("").split(':').enumerate() {
        let candidate = blaze_own::text::format(frame, core::format_args!("{}/xcrun", entry.trim_end_matches('/')));
        if let Some(status) = stat(Read::Xcrun, candidate.as_str(), true)?.filter(Stat::executable_file) {
            found = Some((index, status));
            break;
        }
    }
    listed.saw(Read::Xcrun, found.map(|(_, status)| status));
    segment(out, Read::Xcrun, |out| {
        out.extend_from_slice(&u16::try_from(found.map_or(u16::MAX.into(), |(index, _)| index)).unwrap_or(u16::MAX).to_le_bytes());
        put_stat(out, found.map(|(_, status)| status));
    });
    if let Some(answer) = answer {
        let answer = answer.trim_end_matches('/');
        let (status, target) = (stat(Read::Answer, answer, false)?, link(Read::Answer, answer)?);
        listed.saw(Read::Answer, status);
        listed.answer_there = status.is_some();
        segment(out, Read::Answer, |out| {
            put_stat(out, status);
            put_text(out, target);
        });
        let parent = answer.rsplit_once('/').map_or("/", |(parent, _)| if parent.is_empty() { "/" } else { parent });
        let status = stat(Read::AnswerParent, parent, false)?;
        listed.saw(Read::AnswerParent, status);
        segment(out, Read::AnswerParent, |out| put_stat(out, status));
    }
    Ok(listed)
}

/// The first read of a list: its tag, its bytes, and the list after it; `None` when the
/// bytes do not hold a whole read.
fn next_segment(bytes: &[u8]) -> Option<(u8, &[u8], &[u8])> {
    let (&tag, rest) = bytes.split_first()?;
    let len = usize::from(u16::from_le_bytes([*rest.first()?, *rest.get(1)?]));
    let payload = rest.get(2..2 + len)?;
    Some((tag, payload, &rest[2 + len..]))
}

/// Whether `list` is whole reads to its end.
fn whole_list(mut list: &[u8]) -> bool {
    while !list.is_empty() {
        match next_segment(list) {
            Some((_, _, rest)) => list = rest,
            None => return false,
        }
    }
    true
}

/// The first read whose bytes differ between the recorded list and today's; `None` when the
/// two are equal to their ends. A read on one side only, or bytes that are not whole, differ.
fn first_difference(mut recorded: &[u8], mut today: &[u8]) -> Option<Read> {
    loop {
        if recorded.is_empty() && today.is_empty() {
            return None;
        }
        match (next_segment(recorded), next_segment(today)) {
            (Some((a, x, after_a)), Some((b, y, after_b))) if a == b && x == y => {
                recorded = after_a;
                today = after_b;
            }
            (Some((tag, _, _)), _) | (None, Some((tag, _, _))) => return Some(Read::of(tag).unwrap_or(Read::SelectLink)),
            // Bytes that are not whole on both sides: the first read stands for them.
            (None, None) => return Some(Read::SelectLink),
        }
    }
}

/// A record's answer and read list, when it is this form and of `key`.
fn decode(bytes: &[u8], key: ContentId) -> Result<(&str, &[u8]), Ask> {
    let header = 4 + 32 + 2;
    if bytes.len() < header || !bytes.starts_with(MAGIC) {
        return Err(Ask::OtherForm);
    }
    if bytes[4..36] != key.0 {
        return Err(Ask::OtherInputs);
    }
    let len = usize::from(u16::from_le_bytes([bytes[36], bytes[37]]));
    let answer = bytes.get(header..header + len).and_then(|it| core::str::from_utf8(it).ok()).ok_or(Ask::OtherForm)?;
    let list = &bytes[header + len..];
    if !whole_list(list) {
        return Err(Ask::OtherForm);
    }
    Ok((answer, list))
}

/// xcrun's answer from the record whose read list reads equal today, else asked and recorded.
fn recorded<'f, M: Machine, P: Planted<SdkPlant>>(
    cx: &Cx,
    fs: &Fs,
    blaze_home: Option<&Dir<ReadWrite>>,
    machine: &M,
    env: &XcrunEnv<'_>,
    plant: P,
    frame: &'f Frame,
) -> (Result<&'f str, XcrunFailed<'f>>, SdkHow) {
    let Some(home) = env.home.filter(|home| home.starts_with('/')) else { return ask(cx, machine, env, plant, None, Ask::NoHome, frame) };
    if !path_absolute(env.path) {
        return ask(cx, machine, env, plant, None, Ask::PathNotAbsolute, frame);
    }
    // The key, from the environment's text before anything is read (rule 65): it names the
    // record's file, so each environment reads and writes its own.
    let key = key_of(env, plant, frame);
    let (place, why) = {
        let read_cx = cx.span("sdk: xcrun's recorded answer, its read list read");
        let answers = match blaze_home {
            Some(dir) => Answers::in_home(dir),
            None => Answers::open(&read_cx, fs, home),
        };
        let opened = match answers {
            Ok(answers) => record_name(key).map(|name| (answers, name)).map_err(RecordError::Path),
            Err(error) => Err(error),
        };
        match opened {
            Err(error) => (None, Ask::RecordUnread(error)),
            Ok((answers, name)) => {
                let why = match answers.read(&read_cx, &name, frame) {
                    Err(error) => Ask::RecordUnread(error),
                    Ok(None) => Ask::NoRecord,
                    // The record is validated before its answer is used: its form, its whole
                    // key, its whole list; then every read of the list today, the SDK folder's
                    // own status among them (an Xcode upgrade that removed it reads unequal).
                    Ok(Some(bytes)) => match decode(bytes, key) {
                        Err(why) => why,
                        Ok((answer, list)) => {
                            let mut today = GuardedVec::new_in(blaze_own::Alloc::of(frame));
                            match reads(machine, env, Some(answer), plant, &mut today, frame) {
                                Err((read, Unseen { errno })) => Ask::Unseen { read, errno },
                                Ok(_) => match first_difference(list, &today) {
                                    None => return (Ok(answer), SdkHow::Recorded),
                                    Some(read) => Ask::Stale(read),
                                },
                            }
                        }
                    },
                };
                (Some((answers, name)), why)
            }
        }
    };
    ask(cx, machine, env, plant, place.as_ref().map(|(answers, name)| (answers, name, key)), why, frame)
}

/// xcrun asked, and its answer recorded at `place` when the module's three conditions hold.
fn ask<'f, M: Machine, P: Planted<SdkPlant>>(
    cx: &Cx,
    machine: &M,
    env: &XcrunEnv<'_>,
    plant: P,
    place: Option<(&Answers, &Path, ContentId)>,
    why: Ask,
    frame: &'f Frame,
) -> (Result<&'f str, XcrunFailed<'f>>, SdkHow) {
    let wall_before = machine.wall_ns();
    let mut before = GuardedVec::new_in(blaze_own::Alloc::of(frame));
    let pre = reads(machine, env, None, plant, &mut before, frame);
    let printed = match machine.xcrun(cx, env, frame) {
        Ok(printed) => printed,
        Err(failed) => return (Err(failed), SdkHow::Asked { why, kept: Kept::XcrunFailed }),
    };
    let kept = match place {
        None => Kept::NoPlace,
        Some(place) => {
            let keep_cx = cx.span("sdk: xcrun's answer recorded with its read list");
            keep(&keep_cx, machine, env, plant, place, (wall_before, pre.map(|_| ()), &before[..]), printed.trim(), frame)
        }
    };
    (Ok(printed), SdkHow::Asked { why, kept })
}

/// Builds the `BSK2` record bytes for `answer` when the module's three conditions hold (reads
/// unchanged while xcrun ran, racy rule, answer folder present); returns `Err(Kept)` explaining
/// why the answer is not recorded otherwise (Rule 30: shared by [`keep`] and [`AsyncSdk`]).
#[expect(clippy::too_many_arguments, reason = "the record's inputs, each one handle or one read of xcrun's run")]
fn build_record_bytes<'f, M: Machine, P: Planted<SdkPlant>>(
    machine: &M,
    env: &XcrunEnv<'_>,
    plant: P,
    key: ContentId,
    (wall_before, pre, before): (u64, Result<(), (Read, Unseen)>, &[u8]),
    answer: &str,
    frame: &'f Frame,
) -> Result<guarded::Scratch<'f, u8>, Kept> {
    if let Err((read, Unseen { errno })) = pre {
        return Err(Kept::Unseen { read, errno });
    }
    if !answer.starts_with('/') {
        return Err(Kept::NotAbsolute);
    }
    let mut after = GuardedVec::new_in(blaze_own::Alloc::of(frame));
    let listed = match reads(machine, env, Some(answer), plant, &mut after, frame) {
        Ok(listed) => listed,
        Err((read, Unseen { errno })) => return Err(Kept::Unseen { read, errno }),
    };
    // (1) the reads that do not depend on the answer did not move while xcrun ran.
    if let Some(read) = first_difference(before, after.get(..before.len()).unwrap_or(&after[..])) {
        return Err(Kept::Moved(read));
    }
    // (2) the racy rule.
    if let Some((_, read)) = listed.newest.filter(|(ns, _)| *ns >= wall_before) {
        return Err(Kept::Racy(read));
    }
    // (3) the folder is there.
    if !listed.answer_there {
        return Err(Kept::AnswerAbsent);
    }
    with alloc = blaze_own::Alloc::of(frame) {
        let mut record = guarded::Scratch::with_capacity(4 + 32 + 2 + answer.len() + after.len());
        record.extend_from_slice(MAGIC);
        record.extend_from_slice(&key.0);
        record.extend_from_slice(&u16::try_from(answer.len()).unwrap_or(u16::MAX).to_le_bytes());
        record.extend_from_slice(answer.as_bytes());
        record.extend_from_slice(&after);
        Ok(record)
    }
}

/// The record of `answer` written, when the reads before xcrun (`before`, from `wall_before`)
/// and after it allow (the module's three conditions); why not, else.
#[expect(clippy::too_many_arguments, reason = "the keep's inputs, each one handle or one read of xcrun's run")]
fn keep<M: Machine, P: Planted<SdkPlant>>(
    cx: &Cx,
    machine: &M,
    env: &XcrunEnv<'_>,
    plant: P,
    (answers, name, key): (&Answers, &Path, ContentId),
    pre_state: (u64, Result<(), (Read, Unseen)>, &[u8]),
    answer: &str,
    frame: &Frame,
) -> Kept {
    let record = match build_record_bytes(machine, env, plant, key, pre_state, answer, frame) {
        Ok(record) => record,
        Err(why_not) => return why_not,
    };
    match answers.write(cx, name, &record) {
        Ok(()) => Kept::Kept,
        Err(error) => Kept::Unwritten(error),
    }
}

/// The host: its file system, its xcrun, its wall clock reading (handed in as `wall_ns`).
pub struct Host {
    wall_ns: u64,
}

/// Ns since the epoch of a status's seconds and nanoseconds; 0 before it.
#[cfg(unix)]
fn ns_of(secs: i64, nanos: i64) -> u64 {
    u64::try_from(secs).map_or(0, |secs| secs.saturating_mul(1_000_000_000).saturating_add(u64::try_from(nanos).unwrap_or(0)))
}

/// A read the system refused, by its error number (0 when it gave none).
fn unseen(error: &std::io::Error) -> Unseen {
    Unseen { errno: error.raw_os_error().and_then(|it| u16::try_from(it).ok()).unwrap_or(0) }
}

/// Whether `error` says the path is not there (or a folder on it is not a folder).
fn not_there(error: &std::io::Error) -> bool {
    matches!(error.kind(), std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory)
}

// The read list's reads go through std's `metadata`, `symlink_metadata` and `read_link`, as
// `settings` does: one `stat`/`lstat`/`readlink` each. bstd's `Meta` has no mode (xcrun's
// executable bit) and it reads no link's target, and its `Fs` reaches an absolute path only through a second driver
// (`Fs::home`); these are fixed absolute paths of the system, read at the command's edge.
// The records are bstd's ([`Answers`]).
impl Machine for Host {
    fn stat(
        &self,
        #[cfg_attr(not(unix), expect(unused_variables, reason = "macOS SDK stat is Unix-only"))] path: &str,
        #[cfg_attr(not(unix), expect(unused_variables, reason = "macOS SDK stat is Unix-only"))] follow: bool,
        _frame: &Frame,
    ) -> Result<Option<Stat>, Unseen> {
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt as _;
            let read = if follow { std::fs::metadata(path) } else { std::fs::symlink_metadata(path) };
            match read {
                Ok(meta) => Ok(Some(Stat {
                    dev: meta.dev(),
                    ino: meta.ino(),
                    mode: meta.mode(),
                    mtime_ns: ns_of(meta.mtime(), meta.mtime_nsec()),
                    ctime_ns: ns_of(meta.ctime(), meta.ctime_nsec()),
                })),
                Err(error) if not_there(&error) => Ok(None),
                Err(error) => Err(unseen(&error)),
            }
        }
        #[cfg(not(unix))]
        {
            Err(Unseen { errno: blaze_sys::Errno::NoSys.raw() })
        }
    }

    fn readlink<'f>(&self, path: &str, frame: &'f Frame) -> Result<Option<&'f str>, Unseen> {
        match std::fs::read_link(path) {
            // A target that is not UTF-8 is held by its lossy form: equal targets give equal
            // text, and the link's own status is read beside it.
            Ok(target) => Ok(Some(held(frame, format_args!("{}", target.display())))),
            // Not there, or there and no link (EINVAL).
            Err(error) if not_there(&error) || error.kind() == std::io::ErrorKind::InvalidInput => Ok(None),
            Err(error) => Err(unseen(&error)),
        }
    }

    fn xcrun<'f>(&self, cx: &Cx, env: &XcrunEnv<'_>, frame: &'f Frame) -> Result<&'f str, XcrunFailed<'f>> {
        xcrun(cx, env, frame)
    }

    fn settings<'f>(&self, folder: &str, frame: &'f Frame) -> Result<&'f str, Unread<'f>> {
        stamp(folder, SETTINGS, frame)
    }

    fn system_version<'f>(&self, folder: &str, frame: &'f Frame) -> Result<&'f str, Unread<'f>> {
        stamp(folder, SYSTEM_VERSION, frame)
    }

    fn wall_ns(&self) -> u64 {
        self.wall_ns
    }
}

/// `words` held in `frame`.
fn held<'f>(frame: &'f Frame, words: core::fmt::Arguments<'_>) -> &'f str {
    let text = blaze_own::text::format(frame, core::format_args!("{words}"));
    held_str(text.as_str(), frame)
}

/// Reads `<folder>/<file>` as UTF-8 text held in `frame`, distinguishing absence
/// (`ENOENT`/`ENOTDIR` -> `Ok(None)`) from real I/O or UTF-8 failures (`Err((path, why))`).
fn read_utf8_file<'f>(folder: &str, file: &str, frame: &'f Frame) -> Result<Option<&'f str>, (&'f str, &'f str)> {
    let path = held(frame, format_args!("{folder}/{file}"));
    match std::fs::read(path) {
        Ok(bytes) => match core::str::from_utf8(&bytes) {
            Ok(text) => Ok(Some(held_str(text, frame))),
            Err(_) => Err((path, "it is not UTF-8")),
        },
        Err(error) if not_there(&error) => Ok(None),
        Err(error) => Err((path, held(frame, format_args!("{error}")))),
    }
}

/// The text of `<folder>/<file>` (an SDK's settings or build file), held in `frame`.
fn stamp<'f>(folder: &str, file: &str, frame: &'f Frame) -> Result<&'f str, Unread<'f>> {
    match read_utf8_file(folder, file, frame) {
        Ok(Some(text)) => Ok(text),
        Ok(None) => Err(Unread { why: "No such file or directory (os error 2)" }),
        Err((_, why)) => Err(Unread { why }),
    }
}

/// What `xcrun --sdk macosx --show-sdk-path` printed, run by its deadline: started linked in a
/// group of its own, so a kill at the deadline ends all it started.
#[cfg(target_os = "macos")]
fn xcrun<'f>(cx: &Cx, env: &XcrunEnv<'_>, frame: &'f Frame) -> Result<&'f str, XcrunFailed<'f>> {
    let _cx = cx.span("sdk: xcrun --sdk macosx --show-sdk-path");
    xcrun_process(env, frame)
}

/// Spawns `xcrun --sdk macosx --show-sdk-path` directly without requiring `&Cx` so both
/// [`xcrun`] and [`AsyncSdk`]'s background thread share one implementation (Rule 30).
#[cfg(target_os = "macos")]
fn xcrun_process<'f>(env: &XcrunEnv<'_>, frame: &'f Frame) -> Result<&'f str, XcrunFailed<'f>> {
    use std::io::Read as _;

    use blaze_apple_sdk::{XCRUN, XCRUN_ARGS, XCRUN_DEADLINE};
    use blaze_core::linked::{Exit, Link, Piped, Waited, start_linked};
    use blaze_core::wait::Deadline;

    let failed = |words: core::fmt::Arguments<'_>| XcrunFailed::Failed { why: held(frame, words) };
    // Its whole environment, nothing else of this process's: the variables xcrun reads, the
    // list the record's key digests ([`XcrunEnv::vars`]).
    let mut vars = std::vec::Vec::new_in(std::alloc::Global);
    for (name, value) in env.vars() {
        if let Some(value) = value {
            vars.push((std::ffi::OsString::from(name), std::ffi::OsString::from(value)));
        }
    }
    let command = blaze_core::Command {
        program: std::path::PathBuf::from(XCRUN),
        args: XCRUN_ARGS.iter().map(std::ffi::OsString::from).collect(),
        env: vars,
        dir: std::path::PathBuf::from("/"),
        stdin: std::vec::Vec::new_in(std::alloc::Global),
        sandbox: blaze_core::Sandbox::Off,
        memory: None,
    };
    let Piped { child, stdout: out, stderr: err } =
        start_linked(&command, &Link { inherit: &[], own_group: true }).map_err(|error| failed(format_args!("{error}")))?;
    let ended = child.wait_until(Deadline::at(XCRUN_DEADLINE)).map_err(|error| failed(format_args!("{error}")))?;
    let read = |fd: std::os::fd::OwnedFd| {
        let mut bytes = std::vec::Vec::new_in(std::alloc::Global);
        std::fs::File::from(fd).read_to_end(&mut bytes).map(|_| bytes)
    };
    let exit = match ended {
        Waited::Running(child) => {
            child.kill_group().map_err(|error| failed(format_args!("{error}")))?;
            return Err(XcrunFailed::Expired { after: XCRUN_DEADLINE });
        }
        Waited::Ended(exit) => exit,
    };
    match exit {
        Exit::Signaled(signal) => Err(XcrunFailed::Signaled { signal }),
        Exit::Exited(0) => {
            let bytes = read(out).map_err(|error| failed(format_args!("reading its output: {error}")))?;
            core::str::from_utf8(&bytes).map(|text| held_str(text, frame)).map_err(|_| XcrunFailed::NotText)
        }
        Exit::Exited(status) => {
            let bytes = read(err).map_err(|error| failed(format_args!("reading its error stream: {error}")))?;
            Err(XcrunFailed::Exited { status, said: held(frame, format_args!("{}", std::string::String::from_utf8_lossy(&bytes).trim())) })
        }
    }
}

/// No xcrun off macOS: `SDKROOT` alone names an SDK there.
#[cfg(not(target_os = "macos"))]
fn xcrun<'f>(_cx: &Cx, _env: &XcrunEnv<'_>, _frame: &'f Frame) -> Result<&'f str, XcrunFailed<'f>> {
    Err(XcrunFailed::NotMacos)
}

#[cfg(not(target_os = "macos"))]
fn xcrun_process<'f>(_env: &XcrunEnv<'_>, _frame: &'f Frame) -> Result<&'f str, XcrunFailed<'f>> {
    Err(XcrunFailed::NotMacos)
}

/// The xcrun record caches a location only. Recompute the native cache input even
/// on a recorded hit. Unlike a pinned archive, a local SDK may contain absolute
/// links into its installation. Refuse those rather than hash a host path.
pub fn darwin_tree_digest(folder: &str) -> std::io::Result<ContentId> {
    use std::fs;
    use std::io::{self, Read as _};
    use std::path::{Component, Path as HostPath};

    fn visit(
        root: &HostPath,
        dir: &HostPath,
        depth: u32,
        hash: &mut blaze_ids::Hasher,
        buffer: &mut [u8],
    ) -> io::Result<()> {
        // Match the directory and name limits of native_setting::hash_pinned_tree.
        if depth > 64 {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Darwin SDK directory depth exceeds 64"));
        }
        let mut names = fs::read_dir(dir)?
            .map(|entry| entry.map(|item| item.file_name()))
            .collect::<io::Result<std::vec::Vec<_>>>()?;
        names.sort_unstable();
        for name in names {
            let path = dir.join(&name);
            let meta = fs::symlink_metadata(&path)?;
            let name = name.to_str().ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, format!("non-UTF-8 Darwin SDK entry {path:?}"))
            })?;
            hash.part(name.as_bytes());
            if meta.is_dir() {
                hash.update(b"D");
                visit(root, &path, depth + 1, hash, buffer)?;
            } else if meta.is_symlink() {
                let target = fs::read_link(&path)?;
                if target.has_root() || matches!(target.components().next(), Some(Component::Prefix(_))) {
                    return Err(io::Error::new(io::ErrorKind::InvalidData, format!("absolute Darwin SDK link {path:?}")));
                }
                // A parent traversal can leave the SDK through an unkeyed redirect and
                // end inside again. Check each such step after resolving earlier aliases.
                let external = || io::Error::new(io::ErrorKind::InvalidData, format!("external Darwin SDK link {path:?}"));
                let mut prefix = dir.to_path_buf();
                for step in target.components() {
                    prefix.push(step.as_os_str());
                    if step == Component::ParentDir && !fs::canonicalize(&prefix)?.starts_with(root) {
                        return Err(external());
                    }
                }
                if !fs::canonicalize(&path)?.starts_with(root) {
                    return Err(external());
                }
                hash.update(b"L").part(target.as_os_str().as_encoded_bytes());
            } else if meta.is_file() {
                let mut file = fs::File::open(&path)?;
                let opened = file.metadata()?;
                let changed = || io::Error::new(io::ErrorKind::InvalidData, "Darwin SDK file changed during hashing");
                if !opened.is_file() || opened.len() != meta.len() {
                    return Err(changed());
                }
                let mut left = opened.len();
                hash.update(b"F").update(&left.to_le_bytes());
                loop {
                    let count = file.read(buffer)?;
                    if count == 0 {
                        break;
                    }
                    left = left.checked_sub(u64::try_from(count).map_err(|_| changed())?).ok_or_else(changed)?;
                    hash.update(buffer.get(..count).ok_or_else(changed)?);
                }
                if left != 0 {
                    return Err(changed());
                }
            } else {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "special file in Darwin SDK"));
            }
        }
        // A length-prefixed empty name ends a directory and cannot be an entry.
        hash.part(b"");
        Ok(())
    }

    let root = fs::canonicalize(folder)?;
    if root.to_str().is_none() {
        return Err(io::Error::new(io::ErrorKind::InvalidData, format!("non-UTF-8 Darwin SDK root {root:?}")));
    }
    for marker in [SETTINGS, SYSTEM_VERSION] {
        let path = fs::canonicalize(root.join(marker))?;
        if !path.starts_with(&root) || !fs::metadata(&path)?.is_file() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, format!("expected regular Darwin SDK metadata inside SDK at {marker}")));
        }
    }
    let mut hash = blaze_ids::Hasher::new("blaze-cli Darwin SDK tree 1");
    visit(&root, &root, 0, &mut hash, &mut [0; 16384])?;
    Ok(hash.finish())
}

/// Resolves the macOS SDK for an `aarch64-apple-darwin` target:
/// 1. When `darwin_sysroot_env` (`BLAZE_SYSROOT_AARCH64_APPLE_DARWIN`) is set and non-empty, or
///    when running on a non-macOS host (cross-compiling to macOS from Linux!), resolves the pinned
///    Darwin sysroot via `BLAZE_SYSROOT_AARCH64_APPLE_DARWIN` / `<home_root>/sysroots/aarch64-apple-darwin`
///    and `blaze_build_script::toolchain::cross_sysroot_pin` + `VerifiedPinnedSysroot` (verifying
///    SHA-256 when pinned in `pins/clang.json`). When `BLAZE_SYSROOT_AARCH64_APPLE_DARWIN` is unset
///    and `home_root` is set, invokes `ensure_sysroot` first with `<home_root>/sysroots` to
///    auto-fetch and SHA-256-verify Blaze's public open-source Darwin sysroot if absent, then
///    validates `SDKSettings.json` + `SystemVersion.plist` so `.tbd` stubs and headers are ready
///    with ZERO macOS syscalls or `xcrun`.
/// 2. Only when running natively on macOS (`host_is_macos`) with `BLAZE_SYSROOT_AARCH64_APPLE_DARWIN`
///    unset does this fall back to `SDKROOT` / `xcrun` (`native_fallback`).
pub fn resolve_darwin_sdk_on<'f, M: Machine>(
    host_is_macos: bool,
    darwin_sysroot_env: Option<&str>,
    home_root: Option<HomeRoot<'_>>,
    machine: &M,
    frame: &'f Frame,
    ensure_sysroot: impl FnOnce(&str) -> Result<(), blaze_proc_macro::clang_shelf::ClangShelfError>,
    native_fallback: impl FnOnce() -> (Result<Sdk<'f>, SdkRefused<'f>>, Option<&'static str>),
) -> (Result<Sdk<'f>, SdkRefused<'f>>, Option<&'static str>) {
    const DARWIN_TRIPLE: &str = "aarch64-apple-darwin";
    let has_env_override = darwin_sysroot_env.map_or(false, |v| !v.trim_end_matches('/').is_empty());
    if host_is_macos && !has_env_override {
        return native_fallback();
    }
    let sysroots_root = home_root.map(|root| {
        root.format_subpath(blaze_build_script::toolchain::PINNED_SYSROOT_DIR_NAME, frame)
    });
    if let Some(root_str) = sysroots_root
        .as_ref()
        .map(|s| s.as_str())
        .filter(|dir| !has_env_override && !dir.trim_end_matches('/').is_empty())
    {
        if let Err(err) = ensure_sysroot(root_str) {
            let msg = held_str(blaze_own::text::format(frame, core::format_args!("{err}")).as_str(), frame);
            return (Err(SdkRefused::Neither { xcrun: XcrunFailed::Failed { why: msg } }), None);
        }
    }
    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();
    let (candidate_str, source) = match blaze_proc_macro::native_setting::resolve_verified_pinned_sysroot(
        DARWIN_TRIPLE,
        darwin_sysroot_env,
        sysroots_root.as_ref().map(|s| s.as_str()),
        alloc,
    ) {
        Ok((real_path, _digest, source)) => (held_str(real_path.as_str(), frame), source),
        Err(err) => {
            let msg = held_str(blaze_own::text::format(frame, core::format_args!("{err}")).as_str(), frame);
            return (Err(SdkRefused::Neither { xcrun: XcrunFailed::Failed { why: msg } }), None);
        }
    };
    let sdk = blaze_apple_sdk::resolve(
        Some(candidate_str),
        || Err(XcrunFailed::NotMacos),
        |folder| machine.settings(folder, frame),
        |folder| machine.system_version(folder, frame),
    );
    let sdk = match sdk {
        Ok(sdk) => Ok(sdk),
        Err(SdkRefused::SdkRoot { value, why }) => {
            let detail = blaze_own::text::format(
                frame,
                core::format_args!(
                    "pinned Darwin sysroot for `{DARWIN_TRIPLE}` at `{value}` ({}) is invalid: {why}; set `BLAZE_SYSROOT_AARCH64_APPLE_DARWIN` or install a macOS SDK at `~/.blaze/sysroots/{DARWIN_TRIPLE}`",
                    source.as_str(),
                ),
            );
            Err(SdkRefused::Neither {
                xcrun: XcrunFailed::Failed { why: held_str(detail.as_str(), frame) },
            })
        }
        Err(other) => Err(other),
    };
    let phase = Some("open checkout: the macOS SDK (pinned Darwin sysroot, its settings read)");
    (sdk, phase)
}

/// Host entry point for [`resolve_darwin_sdk_on`]: uses `cfg!(target_os = "macos")`,
/// [`blaze_proc_macro::clang_shelf::ensure_cross_sysroot_at_root`], and `Host`.
#[expect(clippy::too_many_arguments, reason = "explicit edge capabilities: shelf_mode, TLS cert places, heap, clock, frame (rule 75)")]
pub fn resolve_darwin_sdk_for_target<'f>(
    darwin_sysroot_env: Option<&str>,
    home_root: Option<HomeRoot<'_>>,
    shelf_mode: blaze_proc_macro::clang_shelf::ShelfMode,
    tls: blaze_proc_macro::clang_shelf::TlsCertPlaces<'_>,
    heap: &'static blaze_own::Heap,
    wall_ns: u64,
    frame: &'f Frame,
    native_fallback: impl FnOnce() -> (Result<Sdk<'f>, SdkRefused<'f>>, Option<&'static str>),
) -> (Result<Sdk<'f>, SdkRefused<'f>>, Option<&'static str>) {
    resolve_darwin_sdk_on(
        cfg!(target_os = "macos"),
        darwin_sysroot_env,
        home_root,
        &Host { wall_ns },
        frame,
        |sysroots_root| {
            blaze_proc_macro::clang_shelf::ensure_cross_sysroot_at_root(
                sysroots_root,
                "aarch64-apple-darwin",
                shelf_mode,
                tls,
                heap,
                None,
            )
            .map(|_| ())
        },
        native_fallback,
    )
}

/// What the edge read of the command's environment for Linux host sysroot resolution (`PATH`,
/// `NIX_CFLAGS_COMPILE`, and `NIX_LDFLAGS`). Never reads ambient process environment directly (rule 75).
#[derive(Clone, Copy, Default)]
pub struct LinuxSysrootEnv<'e> {
    pub path: Option<&'e str>,
    pub nix_cflags_compile: Option<&'e str>,
    pub nix_ldflags: Option<&'e str>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<LinuxSysrootEnv<'_>>() == 48);

/// Resolved Linux host C library sysroot: header root (`include/features.h`) plus optional
/// split libc runtime link inputs (e.g. NixOS `/nix/store/<hash>-glibc-<ver>/lib`, ELF dynamic
/// linker path, and preserved `-rpath` directories from `nix-support/libc-ldflags` / `NIX_LDFLAGS`)
/// needed when process-tree steps compile, link, and execute probes against glibc.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LinuxHostSysroot<'f> {
    pub dir: &'f str,
    pub lib_dir: Option<&'f str>,
    pub dynamic_linker: Option<&'f str>,
    pub rpaths: &'f [&'f str],
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<LinuxHostSysroot<'_>>() == 64);

/// Resolved Linux host sysroot together with its canonical roots and 32-byte content identity
/// (`sdk_version` SHA-256) computed once at the command's edge for `Script` task keying and native
/// execution, and revalidated via [`ResolvedLinuxHost::verify_unchanged`] immediately before
/// committing native outputs so mid-run mutations on live host paths can never persist stale bytes
/// under the earlier key (Rule 21, Rule 25, Rule 75).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ResolvedLinuxHost<'f> {
    pub sysroot: LinuxHostSysroot<'f>,
    pub canonical_sdk: &'f str,
    pub sdk_extra: Option<&'f str>,
    pub sdk_lib: Option<&'f str>,
    pub sdk_gcc_lib: Option<&'f str>,
    pub sdk_dynamic_linker: Option<&'f str>,
    pub sdk_rpaths: &'f [&'f str],
    pub sdk_extra_reads: &'f [&'f str],
    pub sdk_version: &'f str,
    pub id: [u8; 32],
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<ResolvedLinuxHost<'_>>() == 224);

impl<'f> ResolvedLinuxHost<'f> {
    /// Borrows this already-verified Linux host sysroot record for
    /// `native_setting::command_native_setting_from_resolved_linux`.
    pub fn as_setting(&self) -> blaze_proc_macro::native_setting::ResolvedLinuxSetting<'f> {
        blaze_proc_macro::native_setting::ResolvedLinuxSetting {
            sdk: self.canonical_sdk,
            sdk_extra: self.sdk_extra,
            sdk_lib: self.sdk_lib,
            sdk_gcc_lib: self.sdk_gcc_lib,
            sdk_dynamic_linker: self.sdk_dynamic_linker,
            sdk_rpaths: self.sdk_rpaths,
            sdk_extra_reads: self.sdk_extra_reads,
            sdk_version: self.sdk_version,
        }
    }

    /// Copies this resolved Linux host sysroot record into `frame` so shared worker state can
    /// revalidate it before committing native build-script outputs.
    pub fn within<'g>(&self, frame: &'g Frame) -> ResolvedLinuxHost<'g> {
        let paths = |items: &[&str]| {
            frame.alloc_slice_from_iter(items.iter().map(|path| held_str(path, frame)))
        };
        ResolvedLinuxHost {
            sysroot: LinuxHostSysroot {
                dir: held_str(self.sysroot.dir, frame),
                lib_dir: self.sysroot.lib_dir.map(|s| held_str(s, frame)),
                dynamic_linker: self.sysroot.dynamic_linker.map(|s| held_str(s, frame)),
                rpaths: paths(self.sysroot.rpaths),
            },
            canonical_sdk: held_str(self.canonical_sdk, frame),
            sdk_extra: self.sdk_extra.map(|s| held_str(s, frame)),
            sdk_lib: self.sdk_lib.map(|s| held_str(s, frame)),
            sdk_gcc_lib: self.sdk_gcc_lib.map(|s| held_str(s, frame)),
            sdk_dynamic_linker: self.sdk_dynamic_linker.map(|s| held_str(s, frame)),
            sdk_rpaths: paths(self.sdk_rpaths),
            sdk_extra_reads: paths(self.sdk_extra_reads),
            sdk_version: held_str(self.sdk_version, frame),
            id: self.id,
        }
    }

    /// Re-hashes the live Linux host sysroot immediately before committing outputs, failing if
    /// any hashed file, directory, or symlink changed since initial resolution.
    pub fn verify_unchanged<'a>(
        &self,
        host: &str,
        alloc: blaze_own::Alloc<'a>,
    ) -> Result<(), blaze_proc_macro::native_setting::NativeSettingError<'a>> {
        let link = blaze_proc_macro::native_setting::LinuxLinkInputs {
            lib_dir: self.sysroot.lib_dir,
            dynamic_linker: self.sysroot.dynamic_linker,
            rpaths: self.sysroot.rpaths,
        };
        blaze_proc_macro::native_setting::verify_linux_sysroot_unchanged(self.sysroot.dir, link, host, self.id, alloc)
    }
}

/// Computes the canonical roots and 32-byte content digest (`sdk_version` SHA-256) of a resolved
/// [`LinuxHostSysroot`] at the command's edge, retaining the inputs and digest in `frame` so
/// execution reuses the resolved paths and revalidates the digest before committing outputs.
pub fn linux_host_with_id<'f>(
    target_triple: &str,
    resolved: Result<Option<LinuxHostSysroot<'f>>, LinuxSysrootError<'f>>,
    alloc: blaze_own::Alloc<'_>,
    frame: &'f Frame,
) -> Result<Option<ResolvedLinuxHost<'f>>, &'f str> {
    let Some(sysroot) = resolved.map_err(|err| {
        let text = blaze_text::text_in(frame, |out| {
            use blaze_text::PutDisplay as _;
            out.put_display(&err)
        });
        held_str(text.as_str(), frame)
    })? else {
        return Ok(None);
    };
    let link = blaze_proc_macro::native_setting::LinuxLinkInputs {
        lib_dir: sysroot.lib_dir,
        dynamic_linker: sysroot.dynamic_linker,
        rpaths: sysroot.rpaths,
    };
    let keyed = blaze_proc_macro::native_setting::resolve_linux_sysroot(sysroot.dir, link, target_triple, alloc)
        .map_err(|err| {
            let text = blaze_text::text_in(frame, |out| {
                use blaze_text::PutDisplay as _;
                out.put_display(&err)
            });
            held_str(text.as_str(), frame)
        })?;
    let canonical_sdk = held_str(keyed.sdk.as_str(), frame);
    let sdk_extra = keyed.sdk_extra.as_ref().map(|s| held_str(s.as_str(), frame));
    let sdk_lib = keyed.sdk_lib.as_ref().map(|s| held_str(s.as_str(), frame));
    let sdk_gcc_lib = keyed.sdk_gcc_lib.as_ref().map(|s| held_str(s.as_str(), frame));
    let sdk_dynamic_linker = keyed.sdk_dynamic_linker.as_ref().map(|s| held_str(s.as_str(), frame));
    let sdk_rpaths = frame.alloc_slice_from_iter(keyed.sdk_rpaths.iter().map(|path| held_str(path.as_str(), frame)));
    let sdk_extra_reads = frame.alloc_slice_from_iter(keyed.sdk_extra_reads.iter().map(|path| held_str(path.as_str(), frame)));
    let sdk_version = held_str(keyed.sdk_version.as_str(), frame);
    Ok(Some(ResolvedLinuxHost {
        sysroot,
        canonical_sdk,
        sdk_extra,
        sdk_lib,
        sdk_gcc_lib,
        sdk_dynamic_linker,
        sdk_rpaths,
        sdk_extra_reads,
        sdk_version,
        id: keyed.sdk_digest,
    }))
}

/// Why Linux host sysroot discovery failed on a concrete host path (rule 3, rule 19):
/// clean absence (`ENOENT`/`ENOTDIR`) is represented as `Ok(None)`, whereas permission errors,
/// I/O errors, non-UTF-8 wrapper files, and symlink loops stop discovery immediately naming the
/// broken path instead of silently falling back to another compiler or `/usr`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LinuxSysrootError<'f> {
    /// `stat` failed on `path` with an error other than absence (`ENOENT`/`ENOTDIR`).
    Stat { path: &'f str, errno: u16 },
    /// `readlink` failed on `path` with an error other than absence or `EINVAL`.
    Readlink { path: &'f str, errno: u16 },
    /// Resolving symlinks along `path` exceeded the POSIX hop cap (symlink loop).
    SymlinkLoop { path: &'f str },
    /// Reading `path` (e.g. `nix-support/libc-cflags`) failed with a real I/O or UTF-8 error.
    ReadFile { path: &'f str, why: &'f str },
}

impl fmt::Display for LinuxSysrootError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LinuxSysrootError::Stat { path, errno } => write!(f, "{path}: stat failed while resolving the Linux host sysroot (os error {errno})"),
            LinuxSysrootError::Readlink { path, errno } => write!(f, "{path}: readlink failed while resolving the Linux host sysroot (os error {errno})"),
            LinuxSysrootError::SymlinkLoop { path } => write!(f, "{path}: too many levels of symbolic links while resolving the Linux host sysroot"),
            LinuxSysrootError::ReadFile { path, why } => write!(f, "{path}: could not read Linux host sysroot metadata: {why}"),
        }
    }
}

/// Host filesystem seam for resolving the Linux host sysroot (rule 75, rule 78).
pub trait LinuxHostFs {
    /// Whether `path` exists as a regular file (following symlinks): `Ok(false)` when absent
    /// or not a regular file; `Err` on real `stat` failures (`EACCES`, `ELOOP`, `EIO`, ...).
    fn has_file<'f>(&self, path: &str, frame: &'f Frame) -> Result<bool, LinuxSysrootError<'f>>;
    /// Symlink target of `path`: `Ok(None)` when absent or not a symlink (`EINVAL`); `Err` on
    /// real `readlink` failures.
    fn readlink<'f>(&self, path: &str, frame: &'f Frame) -> Result<Option<&'f str>, LinuxSysrootError<'f>>;
    /// UTF-8 text of `<folder>/<file>`: `Ok(None)` when absent (`ENOENT`/`ENOTDIR`); `Err` on
    /// real I/O errors or non-UTF-8 bytes.
    fn read_text<'f>(&self, folder: &str, file: &str, frame: &'f Frame) -> Result<Option<&'f str>, LinuxSysrootError<'f>>;
}

impl LinuxHostFs for Host {
    fn has_file<'f>(&self, path: &str, frame: &'f Frame) -> Result<bool, LinuxSysrootError<'f>> {
        match <Self as Machine>::stat(self, path, true, frame) {
            Ok(Some(st)) => Ok(st.mode & 0o170_000 == 0o100_000),
            Ok(None) => Ok(false),
            Err(Unseen { errno }) => Err(LinuxSysrootError::Stat {
                path: held_str(path, frame),
                errno,
            }),
        }
    }

    fn readlink<'f>(&self, path: &str, frame: &'f Frame) -> Result<Option<&'f str>, LinuxSysrootError<'f>> {
        match <Self as Machine>::readlink(self, path, frame) {
            Ok(target) => Ok(target),
            Err(Unseen { errno }) => Err(LinuxSysrootError::Readlink {
                path: held_str(path, frame),
                errno,
            }),
        }
    }

    fn read_text<'f>(&self, folder: &str, file: &str, frame: &'f Frame) -> Result<Option<&'f str>, LinuxSysrootError<'f>> {
        read_utf8_file(folder, file, frame).map_err(|(path, why)| LinuxSysrootError::ReadFile { path, why })
    }
}

/// Resolves the Linux host C library sysroot root directory (holding `include/features.h`) on
/// this machine using only injected edge environment values (`PATH`, `NIX_CFLAGS_COMPILE`):
/// 1. Fast FHS check: `/usr/include/features.h` -> `Ok(Some("/usr"))`.
/// 2. Nix `NIX_CFLAGS_COMPILE`: first `-isystem`/`-idirafter <root>/include` whose
///    `<root>/include/features.h` exists -> `Ok(Some("<root>"))`.
/// 3. NixOS `cc`/`clang`/`gcc` on `PATH`: resolve symlink chain (`realpath`) and read
///    `<cc_parent>/../nix-support/libc-cflags`, taking the first `-idirafter`/`-isystem`
///    `<root>/include` whose `<root>/include/features.h` exists -> `Ok(Some("<root>"))`.
/// 4. Clean absence -> `Ok(None)` (callers fall back to `LINUX_HOST_SYSROOT_DIR` so
///    `NativeSettingError::NoSdk` reports the missing sysroot cleanly). Real I/O, permission,
///    symlink-loop, or non-UTF-8 errors stop discovery immediately and return `Err(...)`.
pub fn resolve_linux_host_sysroot<'f>(
    env: &LinuxSysrootEnv<'_>,
    frame: &'f Frame,
) -> Result<Option<LinuxHostSysroot<'f>>, LinuxSysrootError<'f>> {
    resolve_linux_host_sysroot_on(&Host { wall_ns: 0 }, env, frame)
}

/// Resolved split NixOS libc runtime link inputs discovered beside a Nix wrapper or in
/// `NIX_LDFLAGS` / `propagated-build-inputs`.
struct NixLinkMeta<'f> {
    lib_dir: Option<&'f str>,
    dynamic_linker: Option<&'f str>,
    rpaths: &'f [&'f str],
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<NixLinkMeta<'_>>() == 48);

/// Resolves split NixOS glibc runtime link inputs (`lib_dir` holding `crt1.o`/`libc.so`, ELF
/// `dynamic_linker` from `nix-support/dynamic-linker` or `libc-ldflags`/`NIX_LDFLAGS`, and
/// preserved `-rpath` directories from `nix-support/libc-ldflags`/`NIX_LDFLAGS`). Clean absence
/// returns empty optional fields; real I/O, UTF-8, or `stat` failures stop discovery immediately.
fn resolve_nix_link_meta<'f, H: LinuxHostFs>(
    host: &H,
    wrapper_root: Option<&str>,
    sdk_dir: &str,
    nix_ldflags: Option<&str>,
    frame: &'f Frame,
) -> Result<NixLinkMeta<'f>, LinuxSysrootError<'f>> {
    use blaze_build_script::toolchain::{
        for_each_nix_lib_candidate, for_each_nix_rpath_in_flags, nix_dynamic_linker_in_flags,
    };

    let has_libc_link_inputs = |lib_dir: &str| -> Result<bool, LinuxSysrootError<'f>> {
        let crt1 = blaze_own::text::format(frame, core::format_args!("{lib_dir}/crt1.o"));
        if host.has_file(crt1.as_str(), frame)? {
            return Ok(true);
        }
        let libc_so = blaze_own::text::format(frame, core::format_args!("{lib_dir}/libc.so"));
        host.has_file(libc_so.as_str(), frame)
    };

    let first_lib_in_flags = |flags: &str| -> Result<Option<&'f str>, LinuxSysrootError<'f>> {
        let mut found: Option<&'f str> = None;
        let mut failed: Option<LinuxSysrootError<'f>> = None;
        for_each_nix_lib_candidate(flags, |dir| {
            if found.is_some() || failed.is_some() {
                return;
            }
            match has_libc_link_inputs(dir) {
                Ok(true) => found = Some(held_str(dir, frame)),
                Ok(false) => {}
                Err(error) => failed = Some(error),
            }
        });
        if let Some(error) = failed {
            return Err(error);
        }
        Ok(found)
    };

    let mut lib_dir: Option<&'f str> = None;
    let mut dynamic_linker: Option<&'f str> = None;
    let mut rpaths: GuardedVec<'_, &'f str> = GuardedVec::new_in(blaze_own::Alloc::of(frame));
    let mut collect_rpaths = |flags: &str| {
        for_each_nix_rpath_in_flags(flags, |dir| {
            if !rpaths.iter().any(|seen| *seen == dir) {
                rpaths.push(held_str(dir, frame));
            }
        });
    };

    if let Some(wrapper) = wrapper_root {
        if let Some(crt_flags) = host.read_text(wrapper, "nix-support/libc-crt1-cflags", frame)? {
            lib_dir = first_lib_in_flags(crt_flags)?;
        }
        if let Some(libc_ld) = host.read_text(wrapper, "nix-support/libc-ldflags", frame)? {
            if lib_dir.is_none() {
                lib_dir = first_lib_in_flags(libc_ld)?;
            }
            if let Some(dyn_path) = nix_dynamic_linker_in_flags(libc_ld) {
                if host.has_file(dyn_path, frame)? {
                    dynamic_linker = Some(held_str(dyn_path, frame));
                }
            }
            collect_rpaths(libc_ld);
        }
        if dynamic_linker.is_none() {
            if let Some(dyn_text) = host.read_text(wrapper, "nix-support/dynamic-linker", frame)? {
                let trimmed = dyn_text.trim();
                if trimmed.starts_with('/') && host.has_file(trimmed, frame)? {
                    dynamic_linker = Some(held_str(trimmed, frame));
                }
            }
        }
        if lib_dir.is_none() {
            if let Some(orig) = host.read_text(wrapper, "nix-support/orig-libc", frame)? {
                let trimmed = orig.trim().trim_end_matches('/');
                if trimmed.starts_with('/') && trimmed.len() > 1 {
                    let candidate = blaze_own::text::format(frame, core::format_args!("{trimmed}/lib"));
                    if has_libc_link_inputs(candidate.as_str())? {
                        lib_dir = Some(held_str(candidate.as_str(), frame));
                    }
                }
            }
        }
    }

    if let Some(ldflags) = nix_ldflags {
        if lib_dir.is_none() {
            lib_dir = first_lib_in_flags(ldflags)?;
        }
        if dynamic_linker.is_none() {
            if let Some(dyn_path) = nix_dynamic_linker_in_flags(ldflags) {
                if host.has_file(dyn_path, frame)? {
                    dynamic_linker = Some(held_str(dyn_path, frame));
                }
            }
        }
        collect_rpaths(ldflags);
    }

    if lib_dir.is_none() {
        if let Some(propagated) = host.read_text(sdk_dir, "nix-support/propagated-build-inputs", frame)? {
            for token in propagated.split_ascii_whitespace() {
                let trimmed = token.trim_end_matches('/');
                if !trimmed.starts_with('/') || trimmed.len() <= 1 {
                    continue;
                }
                let candidate = blaze_own::text::format(frame, core::format_args!("{trimmed}/lib"));
                if has_libc_link_inputs(candidate.as_str())? {
                    lib_dir = Some(held_str(candidate.as_str(), frame));
                    break;
                }
            }
        }
    }

    Ok(NixLinkMeta {
        lib_dir,
        dynamic_linker,
        rpaths: frame.alloc_slice_copy(rpaths.as_slice()),
    })
}

/// [`resolve_linux_host_sysroot`] over an injectable [`LinuxHostFs`] seam (rule 78).
pub fn resolve_linux_host_sysroot_on<'f, H: LinuxHostFs>(
    host: &H,
    env: &LinuxSysrootEnv<'_>,
    frame: &'f Frame,
) -> Result<Option<LinuxHostSysroot<'f>>, LinuxSysrootError<'f>> {
    use blaze_build_script::toolchain::{LINUX_HOST_SYSROOT_DIR, LINUX_HOST_SYSROOT_MARKER, for_each_nix_sysroot_candidate};

    let has_marker = |root: &str| -> Result<bool, LinuxSysrootError<'f>> {
        let path = blaze_own::text::format(frame, core::format_args!("{root}/{LINUX_HOST_SYSROOT_MARKER}"));
        host.has_file(path.as_str(), frame)
    };

    // 1. Standard FHS Linux (`/usr/include/features.h`).
    if has_marker(LINUX_HOST_SYSROOT_DIR)? {
        return Ok(Some(LinuxHostSysroot {
            dir: LINUX_HOST_SYSROOT_DIR,
            lib_dir: None,
            dynamic_linker: None,
            rpaths: &[],
        }));
    }

    let first_candidate = |flags: &str| -> Result<Option<&'f str>, LinuxSysrootError<'f>> {
        let mut found: Option<&'f str> = None;
        let mut failed: Option<LinuxSysrootError<'f>> = None;
        for_each_nix_sysroot_candidate(flags, |root| {
            if found.is_some() || failed.is_some() {
                return;
            }
            match has_marker(root) {
                Ok(true) => found = Some(held_str(root, frame)),
                Ok(false) => {}
                Err(error) => failed = Some(error),
            }
        });
        if let Some(error) = failed {
            return Err(error);
        }
        Ok(found)
    };

    // 2. `NIX_CFLAGS_COMPILE` (e.g. `nix develop` / Nix build shells).
    if let Some(cflags) = env.nix_cflags_compile {
        if let Some(dir) = first_candidate(cflags)? {
            let meta = resolve_nix_link_meta(host, None, dir, env.nix_ldflags, frame)?;
            return Ok(Some(LinuxHostSysroot {
                dir,
                lib_dir: meta.lib_dir,
                dynamic_linker: meta.dynamic_linker,
                rpaths: meta.rpaths,
            }));
        }
    }

    // 3. NixOS wrapped C compiler on `PATH` (`<realpath(cc)>/../../nix-support/libc-cflags`).
    if let Some(path_env) = env.path {
        for tool in ["cc", "clang", "gcc"] {
            for entry in path_env.split(':') {
                if !entry.starts_with('/') {
                    continue;
                }
                let trimmed = entry.trim_end_matches('/');
                let bin = blaze_own::text::format(frame, core::format_args!("{trimmed}/{tool}"));
                if !host.has_file(bin.as_str(), frame)? {
                    continue;
                }
                let real = realpath_on(host, bin.as_str(), frame)?;
                let Some((bin_dir, _)) = real.rsplit_once('/') else {
                    continue;
                };
                let Some((wrapper_root, _)) = bin_dir.rsplit_once('/') else {
                    continue;
                };
                if wrapper_root.is_empty() {
                    continue;
                }
                let Some(libc_cflags) = host.read_text(wrapper_root, "nix-support/libc-cflags", frame)? else {
                    continue;
                };
                if let Some(dir) = first_candidate(libc_cflags)? {
                    let meta = resolve_nix_link_meta(host, Some(wrapper_root), dir, env.nix_ldflags, frame)?;
                    return Ok(Some(LinuxHostSysroot {
                        dir,
                        lib_dir: meta.lib_dir,
                        dynamic_linker: meta.dynamic_linker,
                        rpaths: meta.rpaths,
                    }));
                }
            }
        }
    }

    Ok(None)
}

/// Resolves symlinks along an absolute path using `host.readlink`, capped at 40 hops
/// (POSIX `SYMLOOP_MAX`) to guard against symlink cycles.
fn realpath_on<'f, H: LinuxHostFs>(host: &H, raw: &str, frame: &'f Frame) -> Result<&'f str, LinuxSysrootError<'f>> {
    const MAX_HOPS: usize = 40;
    let raw_held = held_str(raw, frame);
    if !raw_held.starts_with('/') {
        return Ok(raw_held);
    }
    let components = raw_held.split('/').count();
    let mut resolved: GuardedVec<'_, &'f str> = GuardedVec::with_capacity_in(components, blaze_own::Alloc::of(frame));
    let mut pending: GuardedVec<'_, &'f str> = GuardedVec::with_capacity_in(components, blaze_own::Alloc::of(frame));
    for seg in raw_held.split('/').rev() {
        if !seg.is_empty() {
            pending.push(seg);
        }
    }
    let mut hops = 0usize;
    while let Some(seg) = pending.pop() {
        if seg == "." {
            continue;
        }
        if seg == ".." {
            let _ = resolved.pop();
            continue;
        }
        resolved.push(seg);
        let mut candidate = blaze_own::String::new_in(frame);
        for part in resolved.iter() {
            candidate.push('/');
            candidate.push_str(part);
        }
        if let Some(target) = host.readlink(candidate.as_str(), frame)? {
            hops += 1;
            if hops > MAX_HOPS {
                return Err(LinuxSysrootError::SymlinkLoop { path: raw_held });
            }
            let _ = resolved.pop();
            if target.starts_with('/') {
                resolved.clear();
            }
            for next in target.split('/').rev() {
                if !next.is_empty() {
                    pending.push(next);
                }
            }
        }
    }
    if resolved.is_empty() {
        return Ok("/");
    }
    let mut out = blaze_own::String::new_in(frame);
    for part in resolved.iter() {
        out.push('/');
        out.push_str(part);
    }
    Ok(held_str(out.as_str(), frame))
}

/// The way the host finds the SDK with `SDKROOT` unset: recorded on macOS; elsewhere xcrun's
/// refusal at once (there is none to record).
pub const SHIPPED: SdkFrom = if cfg!(target_os = "macos") { SdkFrom::Recorded } else { SdkFrom::Xcrun };

// ---- async background `xcrun` resolution (`AsyncSdk`) --------------------------------------

/// Bounded wall-clock wait when joining a background `xcrun` thread (`XCRUN_DEADLINE` = 20 s plus
/// headroom for reading `SDKSettings.json` / `SystemVersion.plist` and waking `Parker`; Rule 18).
const ASYNC_SDK_WAIT_BUDGET: core::time::Duration = core::time::Duration::from_secs(25);

/// Concrete heap-allocated string/byte buffers in `SharedAlloc<'static>` (no new `<A: Allocator>`
/// stored-allocator ADTs).
type SharedString = blaze_own::String<blaze_own::SharedAlloc<'static>>;
type SharedBytes = std::vec::Vec<u8, blaze_own::SharedAlloc<'static>>;

/// Background-thread machine seam (no `&Cx`, `Send + 'static` so the worker thread can run
/// overlapped with `locate`/`Units`/`Outlines`/`fetch` and tests can inject deterministic fakes).
trait BgMachine: Send + 'static {
    fn stat(&self, path: &str, follow: bool, frame: &Frame) -> Result<Option<Stat>, Unseen>;
    fn readlink<'f>(&self, path: &str, frame: &'f Frame) -> Result<Option<&'f str>, Unseen>;
    fn xcrun_bg<'f>(&self, env: &XcrunEnv<'_>, frame: &'f Frame) -> Result<&'f str, XcrunFailed<'f>>;
    fn settings<'f>(&self, folder: &str, frame: &'f Frame) -> Result<&'f str, Unread<'f>>;
    fn system_version<'f>(&self, folder: &str, frame: &'f Frame) -> Result<&'f str, Unread<'f>>;
    fn wall_ns(&self) -> u64;
}

impl BgMachine for Host {
    fn stat(&self, path: &str, follow: bool, frame: &Frame) -> Result<Option<Stat>, Unseen> {
        <Host as Machine>::stat(self, path, follow, frame)
    }

    fn readlink<'f>(&self, path: &str, frame: &'f Frame) -> Result<Option<&'f str>, Unseen> {
        <Host as Machine>::readlink(self, path, frame)
    }

    fn xcrun_bg<'f>(&self, env: &XcrunEnv<'_>, frame: &'f Frame) -> Result<&'f str, XcrunFailed<'f>> {
        xcrun_process(env, frame)
    }

    fn settings<'f>(&self, folder: &str, frame: &'f Frame) -> Result<&'f str, Unread<'f>> {
        <Host as Machine>::settings(self, folder, frame)
    }

    fn system_version<'f>(&self, folder: &str, frame: &'f Frame) -> Result<&'f str, Unread<'f>> {
        <Host as Machine>::system_version(self, folder, frame)
    }

    fn wall_ns(&self) -> u64 {
        <Host as Machine>::wall_ns(self)
    }
}

/// Adapts any `&M` where `M: BgMachine` to [`Machine`] for reusing [`reads`] and
/// [`build_record_bytes`] without duplicating logic (Rule 30).
struct BgAsMachine<'m, M: BgMachine>(&'m M);

impl<M: BgMachine> Machine for BgAsMachine<'_, M> {
    fn stat(&self, path: &str, follow: bool, frame: &Frame) -> Result<Option<Stat>, Unseen> {
        self.0.stat(path, follow, frame)
    }

    fn readlink<'f>(&self, path: &str, frame: &'f Frame) -> Result<Option<&'f str>, Unseen> {
        self.0.readlink(path, frame)
    }

    fn xcrun<'f>(&self, _cx: &Cx, env: &XcrunEnv<'_>, frame: &'f Frame) -> Result<&'f str, XcrunFailed<'f>> {
        self.0.xcrun_bg(env, frame)
    }

    fn settings<'f>(&self, folder: &str, frame: &'f Frame) -> Result<&'f str, Unread<'f>> {
        self.0.settings(folder, frame)
    }

    fn system_version<'f>(&self, folder: &str, frame: &'f Frame) -> Result<&'f str, Unread<'f>> {
        self.0.system_version(folder, frame)
    }

    fn wall_ns(&self) -> u64 {
        self.0.wall_ns()
    }
}

/// Owned copy of [`XcrunEnv`] allocated in `SharedAlloc<'static>` so it can move to the
/// background `xcrun` thread.
struct OwnedXcrunEnv {
    path: Option<SharedString>,
    developer_dir: Option<SharedString>,
    home: Option<SharedString>,
    toolchains: Option<SharedString>,
}

impl OwnedXcrunEnv {
    fn from_env(env: XcrunEnv<'_>, shared: blaze_own::SharedAlloc<'static>) -> Self {
        let copy = |v: Option<&str>| v.map(|s| blaze_own::String::from_str_in(s, shared));
        Self {
            path: copy(env.path),
            developer_dir: copy(env.developer_dir),
            home: copy(env.home),
            toolchains: copy(env.toolchains),
        }
    }

    fn as_ref(&self) -> XcrunEnv<'_> {
        XcrunEnv {
            path: self.path.as_ref().map(|s| s.as_str()),
            developer_dir: self.developer_dir.as_ref().map(|s| s.as_str()),
            home: self.home.as_ref().map(|s| s.as_str()),
            toolchains: self.toolchains.as_ref().map(|s| s.as_str()),
        }
    }
}

/// Owned counterpart of [`XcrunFailed`] stored across threads until [`AsyncSdk::wait`] copies its
/// words into the caller's request [`Frame`].
enum OwnedXcrunFailed {
    Failed(SharedString),
    Exited { status: i32, said: SharedString },
    Signaled { signal: i32 },
    Expired { after: core::time::Duration },
    NotText,
    NotMacos,
}

impl OwnedXcrunFailed {
    fn from_borrowed(failed: XcrunFailed<'_>, shared: blaze_own::SharedAlloc<'static>) -> Self {
        match failed {
            XcrunFailed::Failed { why } => Self::Failed(blaze_own::String::from_str_in(why, shared)),
            XcrunFailed::Exited { status, said } => {
                Self::Exited { status, said: blaze_own::String::from_str_in(said, shared) }
            }
            XcrunFailed::Signaled { signal } => Self::Signaled { signal },
            XcrunFailed::Expired { after } => Self::Expired { after },
            XcrunFailed::NotText => Self::NotText,
            XcrunFailed::NotMacos => Self::NotMacos,
        }
    }

    fn into_frame<'f>(&self, frame: &'f Frame) -> XcrunFailed<'f> {
        match self {
            Self::Failed(why) => XcrunFailed::Failed { why: held_str(why.as_str(), frame) },
            Self::Exited { status, said } => {
                XcrunFailed::Exited { status: *status, said: held_str(said.as_str(), frame) }
            }
            Self::Signaled { signal } => XcrunFailed::Signaled { signal: *signal },
            Self::Expired { after } => XcrunFailed::Expired { after: *after },
            Self::NotText => XcrunFailed::NotText,
            Self::NotMacos => XcrunFailed::NotMacos,
        }
    }
}

/// Completed background `xcrun` result stored inside [`AsyncSdkState::Ready`].
struct AsyncSdkDone {
    xcrun: Result<SharedString, OwnedXcrunFailed>,
    settings: Option<Result<SharedString, SharedString>>,
    system_version: Option<Result<SharedString, SharedString>>,
    why: Ask,
    kept: Kept,
    pending_record: Option<(ContentId, SharedBytes)>,
}

/// State machine guarded by [`blaze_core::lock::Lock`] inside [`AsyncSdkShared`].
enum AsyncSdkState {
    Pending,
    Ready(AsyncSdkDone),
}

/// Shared synchronization cell between the coordinator and the background `xcrun` thread.
struct AsyncSdkShared {
    state: blaze_core::lock::Lock<AsyncSdkState>,
    parker: blaze_core::wait::Parker,
}

enum AsyncSdkInner {
    /// Warm `sdk-answers` cache hit validated inline (`< 0.1 ms`, zero thread spawn).
    WarmRecorded { folder: SharedString },
    /// No background `xcrun` started (`SDKROOT` set, non-macOS, simulated world, or `SdkFrom::Xcrun`).
    Inline,
    /// Background thread spawned on cold miss, overlapped with `locate`/`Units`/`Outlines`/`fetch`.
    Background {
        shared: blaze_own::Arc<AsyncSdkShared, blaze_own::SharedAlloc<'static>>,
        wait_budget: core::time::Duration,
    },
}

/// Non-blocking macOS SDK resolver: validates the warm `sdk-answers` record inline (`< 0.1 ms`,
/// zero thread spawn on warm cache) and on cold miss spawns a single background thread running
/// `xcrun` + reading `SDKSettings.json` & `SystemVersion.plist` overlapped with `locate`, `Units`,
/// `Outlines`, and `fetch`, joining cleanly via [`blaze_core::wait::Parker`] with a bounded
/// deadline (Rule 18) when [`AsyncSdk::wait`] is called (`0 ms` critical-path stall).
pub struct AsyncSdk {
    inner: AsyncSdkInner,
}

enum WarmProbe<'f> {
    Hit(&'f str),
    Miss { why: Ask, record_key: Option<ContentId> },
    /// Unexpected host I/O error reading the record directly; delegate to `resolve_how` so
    /// `bstd`'s exact `RecordError` is reported (Rule 3).
    DeferToInline,
}

/// Checks whether a valid warm `sdk-answers` record already exists on disk (`< 0.1 ms`, zero
/// `xcrun` and zero thread spawn).
fn probe_warm_recorded<'f, M: Machine>(
    cx: &Cx,
    blaze_home: Option<&Dir<ReadWrite>>,
    machine: &M,
    env: &XcrunEnv<'_>,
    frame: &'f Frame,
) -> WarmProbe<'f> {
    let Some(home) = env.home.filter(|h| h.starts_with('/')) else {
        return WarmProbe::Miss { why: Ask::NoHome, record_key: None };
    };
    if !path_absolute(env.path) {
        return WarmProbe::Miss { why: Ask::PathNotAbsolute, record_key: None };
    }
    let key = key_of(env, NoPlant, frame);
    let Ok(name) = record_name(key) else {
        return WarmProbe::DeferToInline;
    };
    let bytes: Option<&'f [u8]> = match blaze_home {
        Some(dir) => match Answers::in_home(dir).and_then(|answers| answers.read(cx, &name, frame)) {
            Ok(bytes) => bytes,
            Err(_) => return WarmProbe::DeferToInline,
        },
        None => {
            let full = blaze_own::text::format(frame, core::format_args!("{}/{ANSWERS}/{}", home.trim_end_matches('/'), name.as_str()));
            match std::fs::metadata(full.as_str()) {
                Err(err) if not_there(&err) => None,
                Err(_) => return WarmProbe::DeferToInline,
                Ok(meta) if meta.is_dir() || meta.len() > RECORD_MOST => {
                    return WarmProbe::Miss {
                        why: Ask::RecordUnread(RecordError::NotARecord { len: meta.len() }),
                        record_key: Some(key),
                    };
                }
                Ok(_) => match std::fs::read(full.as_str()) {
                    Ok(raw) => Some(frame.alloc_slice_copy(&raw)),
                    Err(err) if not_there(&err) => None,
                    Err(_) => return WarmProbe::DeferToInline,
                },
            }
        }
    };
    let Some(bytes) = bytes else {
        return WarmProbe::Miss { why: Ask::NoRecord, record_key: Some(key) };
    };
    let (answer, list) = match decode(bytes, key) {
        Ok(decoded) => decoded,
        Err(why) => return WarmProbe::Miss { why, record_key: Some(key) },
    };
    let mut today = GuardedVec::new_in(blaze_own::Alloc::of(frame));
    match reads(machine, env, Some(answer), NoPlant, &mut today, frame) {
        Err((read, Unseen { errno })) => WarmProbe::Miss { why: Ask::Unseen { read, errno }, record_key: Some(key) },
        Ok(_) => match first_difference(list, &today) {
            None => WarmProbe::Hit(answer),
            Some(read) => WarmProbe::Miss { why: Ask::Stale(read), record_key: Some(key) },
        },
    }
}

/// Runs `xcrun`, prepares `BSK2` record bytes (if the 3 `keep` conditions hold), and reads
/// `SDKSettings.json` + `SystemVersion.plist` on the background worker thread.
fn run_background_probe<M: BgMachine>(
    machine: &M,
    env: &XcrunEnv<'_>,
    why: Ask,
    record_key: Option<ContentId>,
    shared: blaze_own::SharedAlloc<'static>,
) -> AsyncSdkDone {
    let bg_frame = match Frame::with_reserve(256 * 1024, bstd::mem::Tag::Other) {
        Ok(frame) => frame,
        Err(err) => {
            let mut msg = blaze_own::String::new_in(shared);
            let _ = core::fmt::Write::write_fmt(&mut msg, format_args!("background sdk frame: {err}"));
            return AsyncSdkDone {
                xcrun: Err(OwnedXcrunFailed::Failed(msg)),
                settings: None,
                system_version: None,
                why,
                kept: Kept::XcrunFailed,
                pending_record: None,
            };
        }
    };
    let adapter = BgAsMachine(machine);
    let wall_before = machine.wall_ns();
    let mut before = GuardedVec::new_in(blaze_own::Alloc::of(&bg_frame));
    let pre = reads(&adapter, env, None, NoPlant, &mut before, &bg_frame);
    let printed = match machine.xcrun_bg(env, &bg_frame) {
        Ok(printed) => printed,
        Err(failed) => {
            return AsyncSdkDone {
                xcrun: Err(OwnedXcrunFailed::from_borrowed(failed, shared)),
                settings: None,
                system_version: None,
                why,
                kept: Kept::XcrunFailed,
                pending_record: None,
            };
        }
    };
    let trimmed = printed.trim();
    let (pending_record, kept) = match record_key {
        None => (None, Kept::NoPlace),
        Some(key) => match build_record_bytes(&adapter, env, NoPlant, key, (wall_before, pre.map(|_| ()), &before[..]), trimmed, &bg_frame) {
            Ok(rec) => {
                let mut copied = SharedBytes::with_capacity_in(rec.len(), shared);
                copied.extend_from_slice(&rec);
                (Some((key, copied)), Kept::Kept)
            }
            Err(why_not) => (None, why_not),
        },
    };
    let (settings, system_version) = if trimmed.starts_with('/') {
        let s = match machine.settings(trimmed, &bg_frame) {
            Ok(text) => Ok(blaze_own::String::from_str_in(text, shared)),
            Err(Unread { why }) => Err(blaze_own::String::from_str_in(why, shared)),
        };
        let b = if s.is_ok() {
            Some(match machine.system_version(trimmed, &bg_frame) {
                Ok(text) => Ok(blaze_own::String::from_str_in(text, shared)),
                Err(Unread { why }) => Err(blaze_own::String::from_str_in(why, shared)),
            })
        } else {
            None
        };
        (Some(s), b)
    } else {
        (None, None)
    };
    AsyncSdkDone {
        xcrun: Ok(blaze_own::String::from_str_in(printed, shared)),
        settings,
        system_version,
        why,
        kept,
        pending_record,
    }
}

impl AsyncSdk {
    /// Starts non-blocking macOS SDK resolution at checkout open (`edge_at`).
    ///
    /// - When `SDKROOT` is set, on non-macOS, under a simulated world, or with `SdkFrom::Xcrun`:
    ///   spawns 0 threads (`Inline`).
    /// - On macOS warm cache (`sdk-answers` hit): validates inline in `< 0.1 ms` with 0 thread spawns.
    /// - On macOS cold miss (`Ask::NoRecord` / `Ask::Stale` / etc.): spawns one background thread
    ///   (`"blaze-sdk-xcrun"`) overlapped with `locate`/`Units`/`Outlines`/`fetch`.
    #[expect(clippy::too_many_arguments, reason = "matches resolve_how inputs plus heap for cross-thread sharing")]
    pub fn start(
        cx: &Cx,
        blaze_home: Option<&Dir<ReadWrite>>,
        sdkroot: Option<&str>,
        env: XcrunEnv<'_>,
        from: SdkFrom,
        wall_ns: u64,
        heap: &'static blaze_own::Heap,
        frame: &Frame,
    ) -> AsyncSdk {
        if cx.is_simulated() || !cfg!(target_os = "macos") || from != SdkFrom::Recorded {
            return AsyncSdk { inner: AsyncSdkInner::Inline };
        }
        Self::start_on(cx, blaze_home, Host { wall_ns }, sdkroot, env, from, ASYNC_SDK_WAIT_BUDGET, heap, frame)
    }

    /// Injectable-machine core of [`AsyncSdk::start`], shared by production (`Host`) and tests.
    #[expect(clippy::too_many_arguments, reason = "matches resolve_how inputs plus injectable BgMachine and wait budget")]
    fn start_on<M: BgMachine>(
        cx: &Cx,
        blaze_home: Option<&Dir<ReadWrite>>,
        machine: M,
        sdkroot: Option<&str>,
        env: XcrunEnv<'_>,
        from: SdkFrom,
        wait_budget: core::time::Duration,
        heap: &'static blaze_own::Heap,
        frame: &Frame,
    ) -> AsyncSdk {
        if sdkroot.map_or(false, |v| !v.is_empty()) || from != SdkFrom::Recorded {
            return AsyncSdk { inner: AsyncSdkInner::Inline };
        }
        let shared_alloc = heap.shared();
        let (why, record_key) = match probe_warm_recorded(cx, blaze_home, &BgAsMachine(&machine), &env, frame) {
            WarmProbe::Hit(folder) => {
                return AsyncSdk {
                    inner: AsyncSdkInner::WarmRecorded { folder: blaze_own::String::from_str_in(folder, shared_alloc) },
                };
            }
            WarmProbe::DeferToInline => return AsyncSdk { inner: AsyncSdkInner::Inline },
            WarmProbe::Miss { why, record_key } => (why, record_key),
        };

        let owned_env = OwnedXcrunEnv::from_env(env, shared_alloc);
        let shared = blaze_own::Arc::new_in(
            AsyncSdkShared {
                state: blaze_core::lock::Lock::new("sdk.async.state", AsyncSdkState::Pending),
                parker: blaze_core::wait::Parker::new(),
            },
            shared_alloc,
        );
        let worker_shared = blaze_own::Arc::clone(&shared);
        let worker_why = why.clone();
        let spawned = std::thread::Builder::new()
            .name(std::string::String::from("blaze-sdk-xcrun"))
            .spawn(move || {
                let done = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let env_ref = owned_env.as_ref();
                    run_background_probe(&machine, &env_ref, worker_why.clone(), record_key, shared_alloc)
                })) {
                    Ok(done) => done,
                    Err(payload) => {
                        let panic_text = if let Some(s) = payload.downcast_ref::<&'static str>() {
                            *s
                        } else if let Some(s) = payload.downcast_ref::<std::string::String>() {
                            s.as_str()
                        } else {
                            "background xcrun thread panicked"
                        };
                        let mut msg = blaze_own::String::new_in(shared_alloc);
                        let _ = core::fmt::Write::write_fmt(
                            &mut msg,
                            format_args!("background xcrun worker panicked: {panic_text}"),
                        );
                        AsyncSdkDone {
                            xcrun: Err(OwnedXcrunFailed::Failed(msg)),
                            settings: None,
                            system_version: None,
                            why: worker_why,
                            kept: Kept::XcrunFailed,
                            pending_record: None,
                        }
                    }
                };
                {
                    let mut guard = worker_shared.state.lock();
                    *guard = AsyncSdkState::Ready(done);
                }
                worker_shared.parker.unpark();
            });
        if let Err(err) = spawned {
            let mut msg = blaze_own::String::new_in(shared_alloc);
            let _ = core::fmt::Write::write_fmt(
                &mut msg,
                format_args!("failed to spawn background xcrun thread: {err}"),
            );
            let mut guard = shared.state.lock();
            *guard = AsyncSdkState::Ready(AsyncSdkDone {
                xcrun: Err(OwnedXcrunFailed::Failed(msg)),
                settings: None,
                system_version: None,
                why,
                kept: Kept::XcrunFailed,
                pending_record: None,
            });
        }
        AsyncSdk { inner: AsyncSdkInner::Background { shared, wait_budget } }
    }

    /// Returns `true` when a background `xcrun` thread was spawned (cold miss).
    #[cfg(test)]
    pub fn is_background(&self) -> bool {
        matches!(self.inner, AsyncSdkInner::Background { .. })
    }

    /// Joins the background `xcrun` resolution (if any) with a bounded deadline (Rule 18),
    /// publishes any newly built `BSK2` record via `bstd` (`Answers`), and returns the verified
    /// `Sdk<'f>` proof (Rule 74) plus [`SdkHow`].
    #[expect(clippy::too_many_arguments, reason = "matches resolve_how inputs for inline/publish paths")]
    pub fn wait<'f>(
        &self,
        cx: &Cx,
        fs: &Fs,
        blaze_home: Option<&Dir<ReadWrite>>,
        sdkroot: Option<&'f str>,
        env: &XcrunEnv<'_>,
        from: SdkFrom,
        wall_ns: u64,
        frame: &'f Frame,
    ) -> (Result<Sdk<'f>, SdkRefused<'f>>, SdkHow) {
        self.wait_on(cx, fs, blaze_home, &Host { wall_ns }, sdkroot, env, from, frame)
    }

    /// Injectable-machine core of [`AsyncSdk::wait`], shared by production (`Host`) and tests.
    #[expect(clippy::too_many_arguments, reason = "matches resolve_how inputs plus injectable Machine")]
    fn wait_on<'f, M: Machine>(
        &self,
        cx: &Cx,
        fs: &Fs,
        blaze_home: Option<&Dir<ReadWrite>>,
        machine: &M,
        sdkroot: Option<&'f str>,
        env: &XcrunEnv<'_>,
        from: SdkFrom,
        frame: &'f Frame,
    ) -> (Result<Sdk<'f>, SdkRefused<'f>>, SdkHow) {
        match &self.inner {
            AsyncSdkInner::Inline => {
                let cx = cx.span("sdk: the macOS SDK folder");
                resolve_on_in_home(&cx, fs, blaze_home, machine, sdkroot, env, from, NoPlant, frame)
            }
            AsyncSdkInner::WarmRecorded { folder } => {
                let _cx = cx.span("sdk: the macOS SDK folder (warm recorded answer)");
                let folder_f = held_str(folder.as_str(), frame);
                let sdk = blaze_apple_sdk::resolve(
                    None,
                    || Ok(folder_f),
                    |dir| machine.settings(dir, frame),
                    |dir| machine.system_version(dir, frame),
                );
                (sdk, SdkHow::Recorded)
            }
            AsyncSdkInner::Background { shared, wait_budget } => {
                use blaze_core::wait::{Clock as _, Deadline, Monotonic, Waited};

                let wait_cx = cx.span("sdk: wait for background xcrun");
                let ready = matches!(*shared.state.lock(), AsyncSdkState::Ready(_));
                if !ready {
                    let clock = Monotonic::new();
                    let deadline = Deadline::after(clock.now(), *wait_budget);
                    loop {
                        if matches!(*shared.state.lock(), AsyncSdkState::Ready(_)) {
                            break;
                        }
                        match shared.parker.park("sdk: background xcrun", Some(deadline), &clock) {
                            Ok(Waited::Ready(())) => continue,
                            Ok(Waited::Deadline) => {
                                return (
                                    Err(SdkRefused::Neither { xcrun: XcrunFailed::Expired { after: *wait_budget } }),
                                    SdkHow::Asked { why: Ask::NoRecord, kept: Kept::XcrunFailed },
                                );
                            }
                            Err(err) => {
                                return (
                                    Err(SdkRefused::Neither {
                                        xcrun: XcrunFailed::Failed { why: held(frame, format_args!("{err}")) },
                                    }),
                                    SdkHow::Asked { why: Ask::NoRecord, kept: Kept::XcrunFailed },
                                );
                            }
                        }
                    }
                }

                // Copy prefetched strings into `frame` and take any pending record bytes under a
                // short lock (never held across `Answers::write` IO; Rule 12).
                let (xcrun_res, settings_res, sysver_res, why, mut kept, pending_record) = {
                    let mut guard = shared.state.lock();
                    let AsyncSdkState::Ready(done) = &mut *guard else {
                        return (
                            Err(SdkRefused::Neither { xcrun: XcrunFailed::Failed { why: "background SDK result disappeared" } }),
                            SdkHow::Asked { why: Ask::NoRecord, kept: Kept::XcrunFailed },
                        );
                    };
                    let xcrun_res: Result<&'f str, XcrunFailed<'f>> = match &done.xcrun {
                        Ok(s) => Ok(held_str(s.as_str(), frame)),
                        Err(err) => Err(err.into_frame(frame)),
                    };
                    let settings_res: Option<Result<&'f str, Unread<'f>>> = done.settings.as_ref().map(|res| match res {
                        Ok(s) => Ok(held_str(s.as_str(), frame)),
                        Err(w) => Err(Unread { why: held_str(w.as_str(), frame) }),
                    });
                    let sysver_res: Option<Result<&'f str, Unread<'f>>> =
                        done.system_version.as_ref().map(|res| match res {
                            Ok(s) => Ok(held_str(s.as_str(), frame)),
                            Err(w) => Err(Unread { why: held_str(w.as_str(), frame) }),
                        });
                    (
                        xcrun_res,
                        settings_res,
                        sysver_res,
                        done.why.clone(),
                        done.kept.clone(),
                        done.pending_record.take(),
                    )
                };

                // Publish the `BSK2` record through `bstd` (`Answers`) outside the lock.
                if let Some((key, record_bytes)) = pending_record {
                    let keep_cx = wait_cx.span("sdk: xcrun's answer recorded with its read list");
                    let opened = match blaze_home {
                        Some(dir) => Answers::in_home(dir),
                        None => match env.home.filter(|h| h.starts_with('/')) {
                            Some(home) => Answers::open(&keep_cx, fs, home),
                            None => {
                                kept = Kept::NoPlace;
                                Err(RecordError::NotARecord { len: 0 })
                            }
                        },
                    };
                    if kept != Kept::NoPlace {
                        kept = match opened.and_then(|answers| {
                            let name = record_name(key).map_err(RecordError::Path)?;
                            answers.write(&keep_cx, &name, &record_bytes)
                        }) {
                            Ok(()) => Kept::Kept,
                            Err(err) => Kept::Unwritten(err),
                        };
                    }
                    let mut guard = shared.state.lock();
                    if let AsyncSdkState::Ready(done) = &mut *guard {
                        done.kept = kept.clone();
                    }
                }

                let sdk = blaze_apple_sdk::resolve(
                    None,
                    || xcrun_res,
                    |dir| match settings_res {
                        Some(res) => res,
                        None => machine.settings(dir, frame),
                    },
                    |dir| match sysver_res {
                        Some(res) => res,
                        None => machine.system_version(dir, frame),
                    },
                );
                (sdk, SdkHow::Asked { why, kept })
            }
        }
    }
}

#[cfg(test)]
#[path = "../../blaze-cli/src/tests/sdk_tests.rs"]
mod tests;

#[cfg(test)]
mod home_dir_tests {
    use crate::test_support::must_ok;
    use super::{
        Ask, COMMAND_LINE_TOOLS, Cx, Kept, Machine, NoPlant, SdkFrom, SdkHow, Stat, Unread, Unseen,
        XcrunEnv, XcrunFailed, resolve_on, resolve_on_in_home,
    };
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::{Frame, TASK_FRAME};
    use bstd::test::BUDGET;

    struct FakeMachine {
        xcrun_calls: core::cell::Cell<u32>,
    }

    impl Machine for FakeMachine {
        fn stat(&self, path: &str, _follow: bool, _frame: &Frame) -> Result<Option<Stat>, Unseen> {
            let mode = if path.ends_with("/xcrun") { 0o100_755 } else { 0o040_755 };
            if path == "/usr/bin/xcrun" || path == "/sdk/MacOSX.sdk" || path == "/sdk" || path == COMMAND_LINE_TOOLS {
                Ok(Some(Stat { dev: 1, ino: 42, mode, mtime_ns: 100, ctime_ns: 100 }))
            } else {
                Ok(None)
            }
        }

        fn readlink<'f>(&self, _path: &str, _frame: &'f Frame) -> Result<Option<&'f str>, Unseen> {
            Ok(None)
        }

        fn xcrun<'f>(&self, _cx: &Cx, _env: &XcrunEnv<'_>, _frame: &'f Frame) -> Result<&'f str, XcrunFailed<'f>> {
            self.xcrun_calls.set(self.xcrun_calls.get() + 1);
            Ok("/sdk/MacOSX.sdk\n")
        }

        fn settings<'f>(&self, _folder: &str, _frame: &'f Frame) -> Result<&'f str, Unread<'f>> {
            Ok(r#"{"Version":"27.2"}"#)
        }

        fn system_version<'f>(&self, _folder: &str, _frame: &'f Frame) -> Result<&'f str, Unread<'f>> {
            Ok("<key>ProductBuildVersion</key><string>26B118</string>")
        }

        fn wall_ns(&self) -> u64 {
            10_000
        }
    }

    #[test]
    fn resolve_on_in_home_shares_exact_answers_dir_with_resolve_on() {
        let io = Io::simulated(SimWorld::new(91, Limits::USUAL));
        let cx = must_ok(io.cx(BUDGET, TASK_FRAME), "root cx");
        let fs = must_ok(io.need_fs(), "fs");
        let home = must_ok(blaze_tool_rt::home::HomeRoot::UserHome("/h").open_private(&cx, &fs), "home");
        let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
        let env = XcrunEnv { path: Some("/usr/bin"), developer_dir: None, home: Some("/h"), toolchains: None };
        let machine = FakeMachine { xcrun_calls: core::cell::Cell::new(0) };

        // 1. Cold resolve via already-opened `Dir` writes `v2/sdk-answers/<hex>`.
        let (sdk1, how1) = resolve_on_in_home(&cx, &fs, Some(&home), &machine, None, &env, SdkFrom::Recorded, NoPlant, &frame);
        let sdk1 = must_ok(sdk1, "first sdk");
        assert_eq!(machine.xcrun_calls.get(), 1);
        assert_eq!(how1, SdkHow::Asked { why: Ask::NoRecord, kept: Kept::Kept });

        // 2. Warm resolve via `resolve_on` (`Answers::open`) hits the exact same record (0 xcrun calls).
        let (sdk2, how2) = resolve_on(&cx, &fs, &machine, None, &env, SdkFrom::Recorded, NoPlant, &frame);
        let sdk2 = must_ok(sdk2, "second sdk");
        assert_eq!(machine.xcrun_calls.get(), 1);
        assert_eq!(how2, SdkHow::Recorded);
        assert_eq!(sdk1, sdk2);

        // 3. Warm resolve via `resolve_on_in_home(Some(&home))` also hits Recorded (0 xcrun calls).
        let (sdk3, how3) = resolve_on_in_home(&cx, &fs, Some(&home), &machine, None, &env, SdkFrom::Recorded, NoPlant, &frame);
        let sdk3 = must_ok(sdk3, "third sdk");
        assert_eq!(machine.xcrun_calls.get(), 1);
        assert_eq!(how3, SdkHow::Recorded);
        assert_eq!(sdk1, sdk3);
    }
}

#[cfg(test)]
mod linux_sysroot_tests {
    use crate::test_support::{must_err, must_ok, must_some};
    use super::{
        Content, Durable, GuardedVec, LinuxHostFs, LinuxHostSysroot, LinuxSysrootEnv, LinuxSysrootError,
        Path, guarded, held_str, realpath_on, resolve_linux_host_sysroot, resolve_linux_host_sysroot_on,
    };
    use bstd::mem::Frame;

    struct FakeLinuxFs<'a> {
        files: GuardedVec<'a, (&'static str, &'static str)>,
        links: GuardedVec<'a, (&'static str, &'static str)>,
        stat_errors: GuardedVec<'a, (&'static str, u16)>,
        readlink_errors: GuardedVec<'a, (&'static str, u16)>,
        read_errors: GuardedVec<'a, (&'static str, &'static str)>,
    }

    impl<'a> FakeLinuxFs<'a> {
        fn new(frame: &'a Frame) -> Self {
            Self {
                files: GuardedVec::new_in(frame.arena().alloc()),
                links: GuardedVec::new_in(frame.arena().alloc()),
                stat_errors: GuardedVec::new_in(frame.arena().alloc()),
                readlink_errors: GuardedVec::new_in(frame.arena().alloc()),
                read_errors: GuardedVec::new_in(frame.arena().alloc()),
            }
        }

        fn file(&mut self, path: &'static str, body: &'static str) {
            self.files.push((path, body));
        }

        fn link(&mut self, path: &'static str, target: &'static str) {
            self.links.push((path, target));
        }

        fn stat_err(&mut self, path: &'static str, errno: u16) {
            self.stat_errors.push((path, errno));
        }

        fn readlink_err(&mut self, path: &'static str, errno: u16) {
            self.readlink_errors.push((path, errno));
        }

        fn read_err(&mut self, path: &'static str, why: &'static str) {
            self.read_errors.push((path, why));
        }
    }

    impl LinuxHostFs for FakeLinuxFs<'_> {
        fn has_file<'f>(&self, path: &str, frame: &'f Frame) -> Result<bool, LinuxSysrootError<'f>> {
            if let Some(&(_, errno)) = self.stat_errors.iter().find(|(k, _)| *k == path) {
                return Err(LinuxSysrootError::Stat {
                    path: held_str(path, frame),
                    errno,
                });
            }
            if self.files.iter().any(|(k, _)| *k == path) {
                return Ok(true);
            }
            let real = realpath_on(self, path, frame)?;
            if let Some(&(_, errno)) = self.stat_errors.iter().find(|(k, _)| *k == real) {
                return Err(LinuxSysrootError::Stat {
                    path: held_str(real, frame),
                    errno,
                });
            }
            Ok(self.files.iter().any(|(k, _)| *k == real))
        }

        fn readlink<'f>(&self, path: &str, frame: &'f Frame) -> Result<Option<&'f str>, LinuxSysrootError<'f>> {
            if let Some(&(_, errno)) = self.readlink_errors.iter().find(|(k, _)| *k == path) {
                return Err(LinuxSysrootError::Readlink {
                    path: held_str(path, frame),
                    errno,
                });
            }
            Ok(self.links.iter().find(|(k, _)| *k == path).map(|&(_, s)| held_str(s, frame)))
        }

        fn read_text<'f>(&self, folder: &str, file: &str, frame: &'f Frame) -> Result<Option<&'f str>, LinuxSysrootError<'f>> {
            let key = blaze_own::text::format(frame, core::format_args!("{folder}/{file}"));
            if let Some(&(_, why)) = self.read_errors.iter().find(|(k, _)| *k == key.as_str()) {
                return Err(LinuxSysrootError::ReadFile {
                    path: held_str(key.as_str(), frame),
                    why: held_str(why, frame),
                });
            }
            Ok(self.files.iter().find(|(k, _)| *k == key.as_str()).map(|&(_, s)| held_str(s, frame)))
        }
    }

    #[test]
    fn fhs_linux_prefers_usr_when_features_h_exists() {
        let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
        let mut fs = FakeLinuxFs::new(&frame);
        fs.file("/usr/include/features.h", "#define __GLIBC__ 2\n");
        let env = LinuxSysrootEnv {
            path: Some("/nix/store/fake/bin"),
            nix_cflags_compile: Some("-isystem /nix/store/other-glibc-dev/include"),
            nix_ldflags: None,
        };
        assert_eq!(
            resolve_linux_host_sysroot_on(&fs, &env, &frame),
            Ok(Some(LinuxHostSysroot { dir: "/usr", lib_dir: None, dynamic_linker: None, rpaths: &[] }))
        );
    }

    #[test]
    fn nix_cflags_compile_resolves_first_dir_with_features_h() {
        let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
        let mut fs = FakeLinuxFs::new(&frame);
        // First candidate has no features.h; second candidate does.
        fs.file("/nix/store/bbb-glibc-2.44-dev/include/features.h", "#define __GLIBC__ 2\n");
        fs.file("/nix/store/ccc-glibc-2.44/lib/crt1.o", "crt");
        fs.file("/nix/store/ccc-glibc-2.44/lib/ld-linux-aarch64.so.1", "ldso");
        let env = LinuxSysrootEnv {
            path: None,
            nix_cflags_compile: Some(
                "-O2 -isystem /nix/store/aaa-zlib-dev/include -idirafter /nix/store/bbb-glibc-2.44-dev/include",
            ),
            nix_ldflags: Some(
                "-L/nix/store/zzz-other/lib -L /nix/store/ccc-glibc-2.44/lib -rpath /nix/store/ccc-glibc-2.44/lib -dynamic-linker /nix/store/ccc-glibc-2.44/lib/ld-linux-aarch64.so.1",
            ),
        };
        assert_eq!(
            resolve_linux_host_sysroot_on(&fs, &env, &frame),
            Ok(Some(LinuxHostSysroot {
                dir: "/nix/store/bbb-glibc-2.44-dev",
                lib_dir: Some("/nix/store/ccc-glibc-2.44/lib"),
                dynamic_linker: Some("/nix/store/ccc-glibc-2.44/lib/ld-linux-aarch64.so.1"),
                rpaths: &["/nix/store/ccc-glibc-2.44/lib"],
            }))
        );

        // When `NIX_LDFLAGS` is unset, `propagated-build-inputs` under `<glibc-dev>` locates `<glibc>/lib`.
        fs.file(
            "/nix/store/bbb-glibc-2.44-dev/nix-support/propagated-build-inputs",
            " /nix/store/bin-only /nix/store/ccc-glibc-2.44\n",
        );
        let env_no_ld = LinuxSysrootEnv { nix_ldflags: None, ..env };
        assert_eq!(
            resolve_linux_host_sysroot_on(&fs, &env_no_ld, &frame),
            Ok(Some(LinuxHostSysroot {
                dir: "/nix/store/bbb-glibc-2.44-dev",
                lib_dir: Some("/nix/store/ccc-glibc-2.44/lib"),
                dynamic_linker: None,
                rpaths: &[],
            }))
        );
    }

    #[test]
    fn nixos_cc_wrapper_symlink_chain_resolves_libc_cflags() {
        let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
        let mut fs = FakeLinuxFs::new(&frame);
        // Realistic NixOS profile -> store -> clang-wrapper symlink chain (both absolute and relative hops).
        fs.link("/home/ix/.nix-profile", "/home/ix/.local/state/nix/profiles/profile");
        fs.link("/home/ix/.local/state/nix/profiles/profile", "profile-11-link");
        fs.link(
            "/home/ix/.local/state/nix/profiles/profile-11-link",
            "/nix/store/prof-profile",
        );
        fs.link(
            "/nix/store/prof-profile/bin/cc",
            "/nix/store/cw-clang-wrapper-21/bin/cc",
        );
        fs.link("/nix/store/cw-clang-wrapper-21/bin/cc", "clang");
        fs.file("/nix/store/cw-clang-wrapper-21/bin/clang", "#!/bin/sh\n");
        fs.file(
            "/nix/store/cw-clang-wrapper-21/nix-support/libc-cflags",
            "-idirafter /nix/store/g-glibc-2.44-57-dev/include -fmacro-prefix-map=/nix/store/g-glibc-2.44-57-dev/include=/nix/store/eeee/include \n",
        );
        fs.file(
            "/nix/store/cw-clang-wrapper-21/nix-support/libc-crt1-cflags",
            "-B/nix/store/g-glibc-2.44-57/lib/ \n",
        );
        fs.file(
            "/nix/store/cw-clang-wrapper-21/nix-support/libc-ldflags",
            "-rpath /nix/store/extra-rt/lib\n",
        );
        fs.file(
            "/nix/store/cw-clang-wrapper-21/nix-support/dynamic-linker",
            "/nix/store/g-glibc-2.44-57/lib/ld-linux-aarch64.so.1\n",
        );
        fs.file("/nix/store/g-glibc-2.44-57-dev/include/features.h", "#define __GLIBC__ 2\n");
        fs.file("/nix/store/g-glibc-2.44-57/lib/crt1.o", "crt1");
        fs.file("/nix/store/g-glibc-2.44-57/lib/ld-linux-aarch64.so.1", "ldso");

        let env = LinuxSysrootEnv {
            path: Some("relative/bin:/nonexistent:/home/ix/.nix-profile/bin"),
            nix_cflags_compile: None,
            nix_ldflags: None,
        };
        assert_eq!(
            resolve_linux_host_sysroot_on(&fs, &env, &frame),
            Ok(Some(LinuxHostSysroot {
                dir: "/nix/store/g-glibc-2.44-57-dev",
                lib_dir: Some("/nix/store/g-glibc-2.44-57/lib"),
                dynamic_linker: Some("/nix/store/g-glibc-2.44-57/lib/ld-linux-aarch64.so.1"),
                rpaths: &["/nix/store/extra-rt/lib"],
            }))
        );
    }

    #[test]
    fn missing_features_h_returns_none() {
        let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
        let mut fs = FakeLinuxFs::new(&frame);
        // Candidate exists in libc-cflags, but `include/features.h` is cleanly absent (negative control).
        fs.file("/nix/store/cw/bin/cc", "#!/bin/sh\n");
        fs.file("/nix/store/cw/nix-support/libc-cflags", "-idirafter /nix/store/empty-dev/include");
        let env = LinuxSysrootEnv {
            path: Some("/nix/store/cw/bin"),
            nix_cflags_compile: Some("-isystem /nix/store/also-missing/include"),
            nix_ldflags: None,
        };
        assert_eq!(resolve_linux_host_sysroot_on(&fs, &env, &frame), Ok(None));
    }

    #[test]
    fn io_utf8_and_symlink_loop_errors_propagate_instead_of_falling_back() {
        let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");

        // 1. Unreadable / non-UTF-8 `libc-cflags` stops immediately instead of falling through to a working `gcc`.
        let mut fs = FakeLinuxFs::new(&frame);
        fs.file("/nix/store/bad-cc/bin/cc", "#!/bin/sh\n");
        fs.read_err("/nix/store/bad-cc/nix-support/libc-cflags", "it is not UTF-8");
        fs.file("/nix/store/good-gcc/bin/gcc", "#!/bin/sh\n");
        fs.file(
            "/nix/store/good-gcc/nix-support/libc-cflags",
            "-idirafter /nix/store/good-glibc/include",
        );
        fs.file("/nix/store/good-glibc/include/features.h", "#define __GLIBC__ 2\n");
        let env = LinuxSysrootEnv {
            path: Some("/nix/store/bad-cc/bin:/nix/store/good-gcc/bin"),
            nix_cflags_compile: None,
            nix_ldflags: None,
        };
        assert_eq!(
            resolve_linux_host_sysroot_on(&fs, &env, &frame),
            Err(LinuxSysrootError::ReadFile {
                path: "/nix/store/bad-cc/nix-support/libc-cflags",
                why: "it is not UTF-8",
            })
        );

        // 2. Unreadable / non-UTF-8 `libc-crt1-cflags` stops immediately instead of silently dropping `lib_dir`.
        let mut fs_crt = FakeLinuxFs::new(&frame);
        fs_crt.file("/nix/store/cw/bin/cc", "#!/bin/sh\n");
        fs_crt.file(
            "/nix/store/cw/nix-support/libc-cflags",
            "-idirafter /nix/store/good-glibc/include",
        );
        fs_crt.file("/nix/store/good-glibc/include/features.h", "#define __GLIBC__ 2\n");
        fs_crt.read_err(
            "/nix/store/cw/nix-support/libc-crt1-cflags",
            "Permission denied (os error 13)",
        );
        let env_crt = LinuxSysrootEnv { path: Some("/nix/store/cw/bin"), nix_cflags_compile: None, nix_ldflags: None };
        assert_eq!(
            resolve_linux_host_sysroot_on(&fs_crt, &env_crt, &frame),
            Err(LinuxSysrootError::ReadFile {
                path: "/nix/store/cw/nix-support/libc-crt1-cflags",
                why: "Permission denied (os error 13)",
            })
        );

        // 3. `stat` EACCES stops immediately naming the broken path.
        let mut fs_stat = FakeLinuxFs::new(&frame);
        fs_stat.stat_err("/nix/store/locked/bin/cc", 13);
        let env_stat = LinuxSysrootEnv {
            path: Some("/nix/store/locked/bin:/nix/store/good-gcc/bin"),
            nix_cflags_compile: None,
            nix_ldflags: None,
        };
        assert_eq!(
            resolve_linux_host_sysroot_on(&fs_stat, &env_stat, &frame),
            Err(LinuxSysrootError::Stat { path: "/nix/store/locked/bin/cc", errno: 13 })
        );

        // 4. `readlink` EACCES stops immediately naming the broken path.
        let mut fs_link = FakeLinuxFs::new(&frame);
        fs_link.file("/nix/store/rl/bin/cc", "#!/bin/sh\n");
        fs_link.readlink_err("/nix/store/rl/bin/cc", 13);
        let env_link = LinuxSysrootEnv { path: Some("/nix/store/rl/bin"), nix_cflags_compile: None, nix_ldflags: None };
        assert_eq!(
            resolve_linux_host_sysroot_on(&fs_link, &env_link, &frame),
            Err(LinuxSysrootError::Readlink { path: "/nix/store/rl/bin/cc", errno: 13 })
        );

        // 5. Symlink loop terminates and propagates `SymlinkLoop` instead of silently falling back.
        let mut fs_loop = FakeLinuxFs::new(&frame);
        fs_loop.link("/loop/bin/clang", "/loop/bin/clang");
        let env_loop = LinuxSysrootEnv { path: Some("/loop/bin"), nix_cflags_compile: None, nix_ldflags: None };
        assert_eq!(
            resolve_linux_host_sysroot_on(&fs_loop, &env_loop, &frame),
            Err(LinuxSysrootError::SymlinkLoop { path: "/loop/bin/clang" })
        );
    }

    fn env_var<'e>(env: &'e bstd::env::Env, name: &str) -> Option<&'e str> {
        let key = must_ok(bstd::env::VarName::new(name), "var name");
        env.get(&key).ok().flatten()
    }

    /// End-to-end Landlock-confined `ShelfClang` smoke test on Linux ARM64 (including NixOS split
    /// glibc-dev + linux-headers store paths): resolves the host sysroot from `PATH`, verifies
    /// `command_native_setting`, compiles a C file including Clang builtin headers (`<stddef.h>`,
    /// `<stdarg.h>`, `<arm_neon.h>`), glibc headers (`<stdlib.h>`, `<stdint.h>`), and symlinked
    /// kernel headers (`<errno.h>` -> `<linux/errno.h>` -> `<asm/errno.h>`), and checks that no
    /// host sysroot path leaks into the resulting `.o` bytes.
    #[test]
    #[ignore = "requires unpacked Linux ARM64 clang-23 shelf; run with --ignored"]
    fn linux_host_sysroot_compiles_under_landlock_without_path_leaks() {
        assert!(cfg!(all(target_os = "linux", target_arch = "aarch64")), "requires Linux ARM64");
        use blaze_build_script::c_tasks::{Area as _, CCompiler as _, Compile, Compiled, Driver, GuestRoots, Lang};
        use blaze_proc_macro::native_c::{DiskFacts, FileArea, Laid, ShelfClang};
        use blaze_proc_macro::native_setting::{LinuxLinkInputs, NativeSettingError, command_native_setting, command_native_setting_with_link};
        use std::fs::canonicalize;

        let base = blaze_core::temp::TempDir::for_test("blaze-nixos-clang-");
        let io = must_ok(bstd::test::native(base.path()), "native io");
        let host_env = must_ok(io.need_env(), "env");
        let home = must_some(env_var(&host_env, "HOME"), "HOME");
        let path_env = env_var(&host_env, "PATH");
        let nix_cflags = env_var(&host_env, "NIX_CFLAGS_COMPILE");
        let nix_ldflags = env_var(&host_env, "NIX_LDFLAGS");
        let frame = must_ok(Frame::with_reserve(4 << 20, bstd::mem::Tag::Other), "frame");
        let env = LinuxSysrootEnv {
            path: path_env,
            nix_cflags_compile: nix_cflags,
            nix_ldflags,
        };
        let resolved = must_ok(resolve_linux_host_sysroot(&env, &frame), "Linux host sysroot discovery must not hit I/O errors");
        let resolved = must_some(resolved, "Linux host sysroot must resolve");
        let alloc = blaze_own::testing::heap().alloc();

        let setting = command_native_setting_with_link(
            home,
            resolved.dir,
            LinuxLinkInputs {
                lib_dir: resolved.lib_dir,
                dynamic_linker: resolved.dynamic_linker,
                rpaths: resolved.rpaths,
            },
            "test-nixos-sysroot",
            "aarch64-unknown-linux-gnu",
            alloc,
        );
        let owned = must_ok(setting, "command_native_setting_with_link");
        if !resolved.dir.ends_with("/usr") {
            assert!(owned.sdk_lib.is_some(), "NixOS host must resolve split glibc runtime lib dir");
            assert!(
                owned.sdk_dynamic_linker.as_ref().is_some_and(|p| p.as_str().contains("ld-linux")),
                "NixOS host must resolve ELF dynamic linker, got {:?}",
                owned.sdk_dynamic_linker
            );
        }

        // Negative control: empty dir without `include/features.h` fails cleanly with `NoSdk`.
        let empty = blaze_core::temp::TempDir::for_test("blaze-nosdk-");
        let empty_dir = must_some(empty.path().to_str(), "utf8");
        let err = must_err(
            command_native_setting(home, empty_dir, "test-nixos-sysroot", "aarch64-unknown-linux-gnu", alloc),
            "empty dir must fail with NoSdk",
        );
        assert!(matches!(err, NativeSettingError::NoSdk { .. }), "{err}");
        drop(empty);

        let pkg = base.join("pkg");
        let task_out = base.join("task");
        let area = base.join("area");
        let io_cx = must_ok(io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME), "io cx");
        let root_dir = must_ok(io.need_fs(), "fs").root();
        must_ok(root_dir.make_dir(&io_cx, &must_ok(Path::new("pkg"), "pkg"), Durable::No), "pkg");
        must_ok(root_dir.make_dir(&io_cx, &must_ok(Path::new("pkg/src"), "pkg/src"), Durable::No), "pkg/src");
        must_ok(root_dir.make_dir(&io_cx, &must_ok(Path::new("task"), "task"), Durable::No), "task");
        must_ok(root_dir.make_dir(&io_cx, &must_ok(Path::new("area"), "area"), Durable::No), "area");
        must_ok(
            root_dir.publish(
                &io_cx,
                &must_ok(Path::new("pkg/src/test.c"), "test.c"),
                Content::bytes(b"#include <stddef.h>\n#include <stdarg.h>\n#include <stdint.h>\n#include <stdlib.h>\n#include <limits.h>\n#include <errno.h>\n#include <arm_neon.h>\nint add_errno(int x) { return x + EINVAL + (int)sizeof(uint64x2_t); }\n"),
                Durable::No,
            ),
            "write test.c",
        );

        let pkg_real = must_ok(canonicalize(&pkg), "canon pkg");
        let task_real = must_ok(canonicalize(&task_out), "canon task");
        let area_real = must_ok(canonicalize(&area), "canon area");
        let clang_real = must_ok(
            canonicalize(blaze_own::text::format(&frame, core::format_args!("{}/bin/clang", owned.shelf.as_str())).as_str()),
            "canon clang",
        );

        let world = must_ok(bstd::test::native("/".as_ref()), "native root world");
        let fs_root = must_ok(world.need_fs(), "fs").root();
        let spawner = must_ok(world.need_host().and_then(|h| h.spawner()), "spawner");
        let clock = must_ok(world.need_clock(), "clock");
        let hermetic = bstd::procs::hermetic::Hermetic::new(bstd::procs::hermetic::HermeticCapOpts {
            spawner,
            clock: must_ok(world.need_clock(), "clock2"),
        });
        let cx = must_ok(world.cx(core::time::Duration::from_secs(60), bstd::mem::TASK_FRAME), "cx");
        let facts = DiskFacts::new(&fs_root, alloc);
        let sources = [Laid {
            guest: "/package",
            host: must_some(pkg_real.to_str(), "utf8"),
            digest: [1; 32],
            name: "package",
        }];
        let sdk_extra = owned.sdk_extra.as_ref().map(|host| Laid {
            guest: "/sdk-headers",
            host: host.as_str(),
            digest: [3; 32],
            name: "linux kernel headers",
        });
        let mut compiler = ShelfClang {
            hermetic: &hermetic,
            cx: &cx,
            clock: &clock,
            clang: must_some(clang_real.to_str(), "utf8"),
            shelf: Laid {
                guest: "/toolchain/clang",
                host: owned.shelf.as_str(),
                digest: [2; 32],
                name: "clang shelf",
            },
            sdk: Laid {
                guest: "/sdk",
                host: owned.sdk.as_str(),
                digest: [3; 32],
                name: "linux host sysroot",
            },
            sdk_extra,
            sysroot: owned.sysroot,
            target: "aarch64-unknown-linux-gnu",
            sources: &sources,
            roots: GuestRoots {
                package: "/package",
                out: "/out",
                builds: "/target/debug/build",
                deps: "/deps",
                sysroot: "/sdk",
            },
            task_out: must_some(task_real.to_str(), "utf8"),
            area: must_some(area_real.to_str(), "utf8"),
            facts: &facts,
            fs_root: &fs_root,
            deadline: core::time::Duration::from_secs(60),
        };
        let args = blaze_build_script::guarded::GuardedVec::from_slice_in(&["-O2", "-g"], alloc);
        let unit = Compile {
            request: 0,
            state: 0,
            driver: Driver::Clang,
            lang: Lang::C,
            source: "/package/src/test.c",
            output: "/out/test.o",
            args,
            searched: blaze_build_script::guarded::GuardedVec::new_in(alloc),
        };
        let compiled = must_ok(compiler.compile(&unit, alloc), "compile must not be refused by Landlock");
        let Compiled::Made { object, reads } = compiled else {
            panic!("expected Compiled::Made, got {compiled:?}");
        };
        assert!(object.len > 0);
        assert_eq!(reads.len(), 1);
        assert_eq!(reads[0].as_str(), "/package/src/test.c");

        let obj_bytes = with alloc = alloc {
            let mut bytes = guarded::Scratch::new();
            let area = FileArea { folder: must_some(area_real.to_str(), "utf8") };
            must_ok(area.read(object, &mut bytes), "read stored object");
            bytes
        };
        assert!(
            !obj_bytes.windows(owned.sdk.len()).any(|w| w == owned.sdk.as_bytes()),
            "host sysroot path `{}` leaked into compiled object",
            owned.sdk.as_str()
        );
        if let Some(extra) = owned.sdk_extra.as_ref() {
            assert!(
                !obj_bytes.windows(extra.len()).any(|w| w == extra.as_bytes()),
                "host kernel headers path `{}` leaked into compiled object",
                extra.as_str()
            );
        }
    }
}

#[cfg(test)]
mod async_sdk_tests {
    use crate::test_support::{must_err, must_ok, must_some};
    use core::sync::atomic::{AtomicU32, Ordering};
    use core::time::Duration;

    use blaze_core::wait::{Clock as _, Deadline, Monotonic, Parker};
    use blaze_own::Arc as OwnArc;
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::{Frame, TASK_FRAME};
    use bstd::test::BUDGET;

    use super::{
        Ask, AsyncSdk, BgAsMachine, BgMachine, COMMAND_LINE_TOOLS, Content, Durable, HomeRoot, Host, Kept, Path,
        SdkFrom, SdkHow, SdkRefused, Stat, Unread, Unseen, XcrunEnv, XcrunFailed, resolve_darwin_sdk_on,
    };

    struct TestBgMachine {
        xcrun_calls: OwnArc<AtomicU32, blaze_own::SharedAlloc<'static>>,
        gate: Option<OwnArc<Parker, blaze_own::SharedAlloc<'static>>>,
        panic_in_xcrun: bool,
    }

    impl TestBgMachine {
        fn clone_handle(&self) -> Self {
            Self {
                xcrun_calls: OwnArc::clone(&self.xcrun_calls),
                gate: self.gate.as_ref().map(OwnArc::clone),
                panic_in_xcrun: self.panic_in_xcrun,
            }
        }
    }

    impl BgMachine for TestBgMachine {
        fn stat(&self, path: &str, _follow: bool, _frame: &Frame) -> Result<Option<Stat>, Unseen> {
            let mode = if path.ends_with("/xcrun") { 0o100_755 } else { 0o040_755 };
            if path == "/usr/bin/xcrun" || path == "/sdk/MacOSX.sdk" || path == "/sdk" || path == COMMAND_LINE_TOOLS {
                Ok(Some(Stat { dev: 1, ino: 42, mode, mtime_ns: 100, ctime_ns: 100 }))
            } else {
                Ok(None)
            }
        }

        fn readlink<'f>(&self, _path: &str, _frame: &'f Frame) -> Result<Option<&'f str>, Unseen> {
            Ok(None)
        }

        fn xcrun_bg<'f>(&self, _env: &XcrunEnv<'_>, _frame: &'f Frame) -> Result<&'f str, XcrunFailed<'f>> {
            self.xcrun_calls.fetch_add(1, Ordering::SeqCst);
            if let Some(gate) = &self.gate {
                let clock = Monotonic::new();
                let _ = gate.park(
                    "test: hold background xcrun",
                    Some(Deadline::after(clock.now(), Duration::from_secs(5))),
                    &clock,
                );
            }
            if self.panic_in_xcrun {
                panic!("simulated xcrun worker crash");
            }
            Ok("/sdk/MacOSX.sdk\n")
        }

        fn settings<'f>(&self, _folder: &str, _frame: &'f Frame) -> Result<&'f str, Unread<'f>> {
            Ok(r#"{"Version":"27.2"}"#)
        }

        fn system_version<'f>(&self, _folder: &str, _frame: &'f Frame) -> Result<&'f str, Unread<'f>> {
            Ok("<key>ProductBuildVersion</key><string>26B118</string>")
        }

        fn wall_ns(&self) -> u64 {
            10_000
        }
    }

    #[test]
    fn async_sdk_cold_miss_overlaps_writes_record_and_warm_hit_spawns_no_thread() {
        let heap = blaze_own::testing::heap();
        let io = Io::simulated(SimWorld::new(101, Limits::USUAL));
        let cx = must_ok(io.cx(BUDGET, TASK_FRAME), "root cx");
        let fs = must_ok(io.need_fs(), "fs");
        let home = must_ok(blaze_tool_rt::home::HomeRoot::UserHome("/h").open_private(&cx, &fs), "home");
        let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
        let env = XcrunEnv { path: Some("/usr/bin"), developer_dir: None, home: Some("/h"), toolchains: None };

        let calls = OwnArc::new_in(AtomicU32::new(0), heap.shared());
        let machine = TestBgMachine { xcrun_calls: OwnArc::clone(&calls), gate: None, panic_in_xcrun: false };

        // 1. Cold miss spawns background thread, joins cleanly, writes `BSK2` record via `bstd`.
        let async_cold = AsyncSdk::start_on(
            &cx,
            Some(&home),
            machine.clone_handle(),
            None,
            env,
            SdkFrom::Recorded,
            Duration::from_secs(5),
            heap,
            &frame,
        );
        assert!(async_cold.is_background(), "cold miss must spawn background xcrun");
        let (sdk1, how1) = async_cold.wait_on(
            &cx,
            &fs,
            Some(&home),
            &BgAsMachine(&machine),
            None,
            &env,
            SdkFrom::Recorded,
            &frame,
        );
        let sdk1 = must_ok(sdk1, "cold async sdk resolves");
        assert_eq!(sdk1.folder(), "/sdk/MacOSX.sdk");
        assert_eq!(how1, SdkHow::Asked { why: Ask::NoRecord, kept: Kept::Kept });
        assert_eq!(calls.load(Ordering::SeqCst), 1);

        // Calling `wait_on` a second time is idempotent (no second xcrun, same result).
        let (sdk1_again, how1_again) = async_cold.wait_on(
            &cx,
            &fs,
            Some(&home),
            &BgAsMachine(&machine),
            None,
            &env,
            SdkFrom::Recorded,
            &frame,
        );
        assert_eq!(must_ok(sdk1_again, "idempotent wait"), sdk1);
        assert_eq!(how1_again, SdkHow::Asked { why: Ask::NoRecord, kept: Kept::Kept });
        assert_eq!(calls.load(Ordering::SeqCst), 1);

        // 2. Warm cache hit resolves inline (`< 0.1 ms`): ZERO thread spawn, ZERO xcrun calls!
        let async_warm = AsyncSdk::start_on(
            &cx,
            Some(&home),
            machine.clone_handle(),
            None,
            env,
            SdkFrom::Recorded,
            Duration::from_secs(5),
            heap,
            &frame,
        );
        assert!(!async_warm.is_background(), "warm sdk-answers hit must NOT spawn a thread");
        let (sdk2, how2) = async_warm.wait_on(
            &cx,
            &fs,
            Some(&home),
            &BgAsMachine(&machine),
            None,
            &env,
            SdkFrom::Recorded,
            &frame,
        );
        assert_eq!(must_ok(sdk2, "warm async sdk resolves"), sdk1);
        assert_eq!(how2, SdkHow::Recorded);
        assert_eq!(calls.load(Ordering::SeqCst), 1);

        // 3. Explicit `SDKROOT` also spawns ZERO threads.
        let async_sdkroot = AsyncSdk::start_on(
            &cx,
            Some(&home),
            machine.clone_handle(),
            Some("/sdk/MacOSX.sdk"),
            env,
            SdkFrom::Recorded,
            Duration::from_secs(5),
            heap,
            &frame,
        );
        assert!(!async_sdkroot.is_background(), "SDKROOT must NOT spawn a thread");
        let (sdk3, how3) = async_sdkroot.wait_on(
            &cx,
            &fs,
            Some(&home),
            &BgAsMachine(&machine),
            Some("/sdk/MacOSX.sdk"),
            &env,
            SdkFrom::Recorded,
            &frame,
        );
        assert_eq!(must_ok(sdk3, "SDKROOT resolves").folder(), "/sdk/MacOSX.sdk");
        assert_eq!(how3, SdkHow::SdkRoot);
        assert_eq!(calls.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn async_sdk_wait_respects_bounded_deadline() {
        let heap = blaze_own::testing::heap();
        let io = Io::simulated(SimWorld::new(102, Limits::USUAL));
        let cx = must_ok(io.cx(BUDGET, TASK_FRAME), "root cx");
        let fs = must_ok(io.need_fs(), "fs");
        let home = must_ok(blaze_tool_rt::home::HomeRoot::UserHome("/h").open_private(&cx, &fs), "home");
        let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
        let env = XcrunEnv { path: Some("/usr/bin"), developer_dir: None, home: Some("/h"), toolchains: None };

        let calls = OwnArc::new_in(AtomicU32::new(0), heap.shared());
        let gate = OwnArc::new_in(Parker::new(), heap.shared());
        let machine = TestBgMachine {
            xcrun_calls: OwnArc::clone(&calls),
            gate: Some(OwnArc::clone(&gate)),
            panic_in_xcrun: false,
        };

        let budget = Duration::from_millis(25);
        let async_sdk = AsyncSdk::start_on(
            &cx,
            Some(&home),
            machine.clone_handle(),
            None,
            env,
            SdkFrom::Recorded,
            budget,
            heap,
            &frame,
        );
        assert!(async_sdk.is_background());
        let (res, _how) = async_sdk.wait_on(
            &cx,
            &fs,
            Some(&home),
            &BgAsMachine(&machine),
            None,
            &env,
            SdkFrom::Recorded,
            &frame,
        );
        // Release the background thread gate so it terminates cleanly.
        gate.unpark();
        assert!(
            matches!(res, Err(SdkRefused::Neither { xcrun: XcrunFailed::Expired { after } }) if after == budget),
            "expected bounded Expired error, got {res:?}"
        );
    }

    #[test]
    fn async_sdk_worker_panic_wakes_waiter_with_typed_error() {
        let heap = blaze_own::testing::heap();
        let io = Io::simulated(SimWorld::new(103, Limits::USUAL));
        let cx = must_ok(io.cx(BUDGET, TASK_FRAME), "root cx");
        let fs = must_ok(io.need_fs(), "fs");
        let home = must_ok(blaze_tool_rt::home::HomeRoot::UserHome("/h").open_private(&cx, &fs), "home");
        let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
        let env = XcrunEnv { path: Some("/usr/bin"), developer_dir: None, home: Some("/h"), toolchains: None };

        let calls = OwnArc::new_in(AtomicU32::new(0), heap.shared());
        let machine = TestBgMachine { xcrun_calls: OwnArc::clone(&calls), gate: None, panic_in_xcrun: true };

        let async_sdk = AsyncSdk::start_on(
            &cx,
            Some(&home),
            machine.clone_handle(),
            None,
            env,
            SdkFrom::Recorded,
            Duration::from_secs(5),
            heap,
            &frame,
        );
        assert!(async_sdk.is_background());
        let (res, how) = async_sdk.wait_on(
            &cx,
            &fs,
            Some(&home),
            &BgAsMachine(&machine),
            None,
            &env,
            SdkFrom::Recorded,
            &frame,
        );
        match res {
            Err(SdkRefused::Neither { xcrun: XcrunFailed::Failed { why } }) => {
                assert!(why.contains("simulated xcrun worker crash"), "unexpected panic reason: {why}");
            }
            other => panic!("expected Failed panic error, got {other:?}"),
        }
        assert_eq!(how, SdkHow::Asked { why: Ask::NoRecord, kept: Kept::XcrunFailed });
    }

    /// Simulates a Linux host (`host_is_macos = false`) cross-compiling for `aarch64-apple-darwin`:
    /// verifies `resolve_darwin_sdk_on` resolves `BLAZE_SYSROOT_AARCH64_APPLE_DARWIN` (and
    /// `~/.blaze/sysroots/aarch64-apple-darwin`) WITHOUT ever invoking macOS `xcrun`, reads
    /// `SDKSettings.json` + `SystemVersion.plist`, feeds `.tbd` stubs directly from the sysroot
    /// folder, refuses missing sysroots loudly, and only falls back to native `SDKROOT`/`xcrun`
    /// when running natively on macOS with `BLAZE_SYSROOT_AARCH64_APPLE_DARWIN` unset.
    #[test]
    fn pinned_darwin_sdk_resolves_from_linux_host_and_feeds_tbd_stubs() {
        let frame = must_ok(Frame::with_reserve(1 << 20, bstd::mem::Tag::Other), "frame");
        let base = blaze_core::temp::TempDir::for_test("blaze-cross-darwin-sdk-");
        let io = must_ok(bstd::test::native(base.path()), "native io");
        let cx = must_ok(io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME), "io cx");
        let root_dir = must_ok(io.need_fs(), "fs").root();
        for dir_rel in [
            "sysroots",
            "sysroots/aarch64-apple-darwin",
            "sysroots/aarch64-apple-darwin/System",
            "sysroots/aarch64-apple-darwin/System/Library",
            "sysroots/aarch64-apple-darwin/System/Library/CoreServices",
            "sysroots/aarch64-apple-darwin/usr",
            "sysroots/aarch64-apple-darwin/usr/lib",
        ] {
            must_ok(root_dir.make_dir(&cx, &must_ok(Path::new(dir_rel), "dir"), Durable::No), "make dir");
        }
        must_ok(
            root_dir.publish(
                &cx,
                &must_ok(Path::new("sysroots/aarch64-apple-darwin/SDKSettings.json"), "p"),
                Content::bytes(br#"{"Version": "15.2"}"#),
                Durable::No,
            ),
            "settings",
        );
        must_ok(
            root_dir.publish(
                &cx,
                &must_ok(Path::new("sysroots/aarch64-apple-darwin/System/Library/CoreServices/SystemVersion.plist"), "p"),
                Content::bytes(b"<plist><dict><key>ProductBuildVersion</key><string>24C101</string></dict></plist>"),
                Durable::No,
            ),
            "system version",
        );
        must_ok(
            root_dir.publish(
                &cx,
                &must_ok(Path::new("sysroots/aarch64-apple-darwin/usr/lib/libSystem.B.tbd"), "p"),
                Content::bytes(
                    b"--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: '/usr/lib/libSystem.B.dylib'\n...\n",
                ),
                Durable::No,
            ),
            "libSystem.B.tbd",
        );

        let sdk_dir = base.join("sysroots/aarch64-apple-darwin");
        let sdk_s = must_some(sdk_dir.to_str(), "utf8 sdk");
        let host = Host { wall_ns: 1_000_000 };

        // 1. Linux host + explicit `BLAZE_SYSROOT_AARCH64_APPLE_DARWIN`: resolves without `xcrun` or auto-fetch.
        let mut native_called = false;
        let (res, phase) = resolve_darwin_sdk_on(
            false,
            Some(sdk_s),
            None,
            &host,
            &frame,
            |_| panic!("explicit BLAZE_SYSROOT_AARCH64_APPLE_DARWIN must not invoke auto-fetch"),
            || {
                native_called = true;
                (Err(SdkRefused::Neither { xcrun: XcrunFailed::NotMacos }), None)
            },
        );
        assert!(!native_called, "Linux host must NEVER invoke native macOS xcrun fallback");
        let sdk = must_ok(res, "pinned Darwin SDK must resolve on Linux host");
        assert!(
            sdk.folder().ends_with("/sysroots/aarch64-apple-darwin"),
            "resolved Darwin SDK folder must end with expected sysroot suffix, got `{}`",
            sdk.folder()
        );
        bstd::test::assert_eq!(sdk.version_text(), "15.2");
        assert!(phase.is_some_and(|p| p.contains("pinned Darwin sysroot")));

        // Verify `.tbd` stub is directly readable under `sdk.folder()` (same path `stubs_read` opens).
        let sdk_io = must_ok(bstd::test::native(sdk.folder().as_ref()), "sdk native io");
        let sdk_cx = must_ok(sdk_io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME), "sdk cx");
        let mut tbd_bytes = bstd::mem::Bytes::new_in(sdk_cx.frame(), "read tbd");
        let tbd_path = must_ok(Path::new("usr/lib/libSystem.B.tbd"), "tbd path");
        must_ok(
            must_ok(sdk_io.need_fs(), "sdk fs").root().read_all(&sdk_cx, &tbd_path, &mut tbd_bytes),
            "read tbd",
        );
        let tbd = must_ok(core::str::from_utf8(tbd_bytes.as_slice()), "utf8 tbd");
        assert!(tbd.contains("/usr/lib/libSystem.B.dylib"));

        // 2. Linux host + default `~/.blaze/sysroots/aarch64-apple-darwin` when env var unset.
        for dir_rel in [
            "fake-home",
            "fake-home/.blaze",
            "fake-home/.blaze/sysroots",
            "fake-home/.blaze/sysroots/aarch64-apple-darwin",
            "fake-home/.blaze/sysroots/aarch64-apple-darwin/System",
            "fake-home/.blaze/sysroots/aarch64-apple-darwin/System/Library",
            "fake-home/.blaze/sysroots/aarch64-apple-darwin/System/Library/CoreServices",
        ] {
            must_ok(root_dir.make_dir(&cx, &must_ok(Path::new(dir_rel), "dir"), Durable::No), "default sdk dir");
        }
        must_ok(
            root_dir.publish(
                &cx,
                &must_ok(Path::new("fake-home/.blaze/sysroots/aarch64-apple-darwin/SDKSettings.json"), "p"),
                Content::bytes(br#"{"Version": "15.1"}"#),
                Durable::No,
            ),
            "settings",
        );
        must_ok(
            root_dir.publish(
                &cx,
                &must_ok(Path::new("fake-home/.blaze/sysroots/aarch64-apple-darwin/System/Library/CoreServices/SystemVersion.plist"), "p"),
                Content::bytes(b"<plist><dict><key>ProductBuildVersion</key><string>24B91</string></dict></plist>"),
                Durable::No,
            ),
            "system version",
        );
        let home_root = base.join("fake-home");
        let mut ensured_called = false;
        let (res_home, _) = resolve_darwin_sdk_on(
            false,
            None,
            Some(HomeRoot::UserHome(must_some(home_root.to_str(), "utf8 home"))),
            &host,
            &frame,
            |sysroots_root| {
                assert!(sysroots_root.ends_with("/fake-home/.blaze/sysroots"), "{sysroots_root}");
                ensured_called = true;
                Ok(())
            },
            || panic!("Linux host must never invoke native fallback"),
        );
        assert!(ensured_called, "home-default resolution must invoke ensure_sysroot hook");
        let sdk_home = must_ok(res_home, "default ~/.blaze/sysroots/aarch64-apple-darwin must resolve");
        bstd::test::assert_eq!(sdk_home.version_text(), "15.1");

        let mut bh_ensured = false;
        let (res_bh, _) = resolve_darwin_sdk_on(
            false,
            None,
            Some(HomeRoot::BlazeHome(must_some(base.path().to_str(), "utf8 blaze home"))),
            &host,
            &frame,
            |sysroots_root| {
                assert!(sysroots_root.ends_with("/sysroots") && !sysroots_root.contains("/.blaze/"), "{sysroots_root}");
                bh_ensured = true;
                Ok(())
            },
            || panic!("Linux host must never invoke native fallback"),
        );
        assert!(bh_ensured, "BlazeHome resolution must invoke ensure_sysroot hook with <BLAZE_HOME>/sysroots");
        let sdk_bh = must_ok(res_bh, "BLAZE_HOME/sysroots/aarch64-apple-darwin must resolve");
        bstd::test::assert_eq!(sdk_bh.version_text(), "15.2");

        // 3. Linux host + missing sysroot: fails loudly naming `BLAZE_SYSROOT_AARCH64_APPLE_DARWIN`.
        let absent = base.join("absent-sdk");
        let (res_missing, _) = resolve_darwin_sdk_on(
            false,
            Some(must_some(absent.to_str(), "utf8")),
            None,
            &host,
            &frame,
            |_| panic!("explicit override must not invoke auto-fetch"),
            || panic!("Linux host must never invoke native fallback"),
        );
        let err_msg = format!("{}", must_err(res_missing, "missing Darwin sysroot must fail loudly"));
        assert!(err_msg.contains("BLAZE_SYSROOT_AARCH64_APPLE_DARWIN"), "{err_msg}");
        assert!(err_msg.contains("~/.blaze/sysroots/aarch64-apple-darwin"), "{err_msg}");

        // 4. Native macOS host + env unset: delegates to `native_fallback` (`SDKROOT`/`xcrun`).
        let mut fell_back = false;
        let _ = resolve_darwin_sdk_on(
            true,
            None,
            None,
            &host,
            &frame,
            |_| panic!("native macOS host without override must not invoke cross-sysroot fetch"),
            || {
                fell_back = true;
                (Err(SdkRefused::Neither { xcrun: XcrunFailed::NotMacos }), None)
            },
        );
        assert!(fell_back, "native macOS host without BLAZE_SYSROOT_AARCH64_APPLE_DARWIN must use native fallback");

        // 5. Linux host + empty home: `ensure_sysroot` populates `~/.blaze/sysroots/aarch64-apple-darwin`
        //    on demand and `resolve_darwin_sdk_on` immediately resolves it without `xcrun`.
        must_ok(root_dir.make_dir(&cx, &must_ok(Path::new("auto-home"), "auto home"), Durable::No), "auto home dir");
        let auto_home = base.join("auto-home");
        let (res_auto, _) = resolve_darwin_sdk_on(
            false,
            None,
            Some(HomeRoot::UserHome(must_some(auto_home.to_str(), "utf8 auto home"))),
            &host,
            &frame,
            |_sysroots_root| {
                for dir_rel in [
                    "auto-home/.blaze",
                    "auto-home/.blaze/sysroots",
                    "auto-home/.blaze/sysroots/aarch64-apple-darwin",
                    "auto-home/.blaze/sysroots/aarch64-apple-darwin/System",
                    "auto-home/.blaze/sysroots/aarch64-apple-darwin/System/Library",
                    "auto-home/.blaze/sysroots/aarch64-apple-darwin/System/Library/CoreServices",
                ] {
                    must_ok(root_dir.make_dir(&cx, &must_ok(Path::new(dir_rel), "dir"), Durable::No), "auto sdk dir");
                }
                must_ok(
                    root_dir.publish(
                        &cx,
                        &must_ok(Path::new("auto-home/.blaze/sysroots/aarch64-apple-darwin/SDKSettings.json"), "p"),
                        Content::bytes(br#"{"Version":"15.0"}"#),
                        Durable::No,
                    ),
                    "settings",
                );
                must_ok(
                    root_dir.publish(
                        &cx,
                        &must_ok(Path::new("auto-home/.blaze/sysroots/aarch64-apple-darwin/System/Library/CoreServices/SystemVersion.plist"), "p"),
                        Content::bytes(
                            b"<plist><dict><key>ProductBuildVersion</key><string>BlazePublic15</string></dict></plist>",
                        ),
                        Durable::No,
                    ),
                    "plist",
                );
                Ok(())
            },
            || panic!("Linux host must never invoke native fallback"),
        );
        let sdk_auto = must_ok(res_auto, "auto-fetched Darwin sysroot must resolve immediately");
        bstd::test::assert_eq!(sdk_auto.version_text(), "15.0");
    }
}
