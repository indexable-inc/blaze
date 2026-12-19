//! `blaze clean [dir] [--store]` (end-state.md D157: a user is never stuck on the store).
//!
//! With no flag it removes the checkout's own state, `<dir>/.blaze`, and the home's stores of
//! OTHER FORMS (D160: `<HOME>/.blaze/store/f<N>s<M>` of forms not this blaze's, and the
//! legacy layout's files directly in `store`: store/forms.rs), which this blaze never reads;
//! `--store` removes the home's whole store root, `<HOME>/.blaze/store`, every form in it.
//! `--all` is `--store` and every folder of layout.rs's `Scope::All` (the derived caches), and
//! says each folder of the home it keeps and why. Every folder it removes is a row of the one
//! layout table (layout.rs), found by that row's exact path ([`walk`]), and each is checked
//! before any is removed.
//! The cleanup after a command's answer removes a store of another form once it is unused for
//! forms.rs `EXPIRY_DAYS` ([`sweep_other_forms`]). Everything it removes is derived: the next
//! command makes it again. It removes only what it can show is blaze's, and refuses by name
//! otherwise (rule 3, rule 19):
//!
//! - the checkout's `.blaze` must be a folder, not a link, and must hold only names blaze writes
//!   there ([`CHECKOUT_ENTRIES`], or a legacy `v2/` folder holding only those): a folder that
//!   holds anything else (a checkout that is the home, whose `.blaze` holds the store and the
//!   toolchain shelf) is refused naming the entry, and nothing is removed;
//! - the store must be a folder, not a link, holding blaze's cache directory tag
//!   (blaze-cas `CACHEDIR_TAG`, its first two lines equal to `CACHEDIR_SIGNATURE`'s). Its
//!   siblings under the home's `.blaze` (the toolchain shelf, the sources, the old `own` and
//!   `shared`) are never looked at.
//!
//! Bounded (rule 18): a tree deeper than [`DEPTH_MOST`] is refused naming the folder, a listing
//! is blaze-core's (capped), the tag is read only when it is at most [`TAG_MOST`] bytes. No link
//! is followed: a link inside a removed folder is unlinked itself, never what it points at; a
//! FIFO, socket or device is refused by name.
//!
//! The store has no lock that says another command has it open: the plain store takes its `flip`
//! lock for the tens of microseconds of a commit only (blaze-cas plain.rs, "A commit, in
//! order"), and a reader maps segments without any lock. A command running while `--store`
//! removes keeps reading what it mapped; a commit of it that lands mid-removal leaves a file
//! the removal did not list, and the folder's removal then fails naming it.

use core::fmt;

use bstd::fs::{Dir, EntryKind, FsError, ReadWrite};
use bstd::mem::{Bytes, Frame};
use bstd::path::{Path, PathError};
use bstd::Cx;

use crate::home::HomeRoot;

/// Why clean.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// A cause said on stdout with what was left, the clean going on.
    SaidAndCleanGoesOn,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::SaidAndCleanGoesOn => "said-and-clean-goes-on: the cause is said on stdout with what it leaves (the checkout's answers left rooted, by name); a broken manifest is a reason to clean, so the clean goes on",
        }
    }
}

/// THE ONE LIST of what blaze writes under a checkout's `.blaze` ([`CHECKOUT_STATE`]). Each
/// writer names its file from here ([`CheckoutEntry::path`]: print.rs `PROFILE`, engine_start.rs
/// `START_PROFILE`, store.rs `OLD_CHECKOUT`), and `clean` accepts exactly these names
/// ([`CHECKOUT_ENTRIES`]), so a file a writer names is one `clean` knows: a new one is a new
/// variant, which the exhaustive `name` match makes the writer and `clean` agree on.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CheckoutEntry {
    /// `causal.parquet`: the latest non-certified check's causal provenance forest (engine_check.rs `CAUSAL`).
    Causal,
    /// `profile.txt`: the check's profile (print.rs `PROFILE`).
    Profile,
    /// `start.txt`: the start's profile, written after every `run` and `test` (engine_start.rs
    /// `START_PROFILE`).
    Start,
    /// `at`: the old pointer folder (blaze-drive pointers.rs `FOLDER`; store.rs `OLD_CHECKOUT`).
    At,
    /// `answer`: checkout answer marker.
    Answer,
    /// `packs`: the checkout store before the one store (store.rs `OLD_CHECKOUT`).
    Packs,
    /// `fsevents`: the file watch's cookies, `<pid>-<n>` (blaze-core fsevents.rs `COOKIE_AREA`,
    /// journal_ask.rs `OWN_TRAFFIC`). Before it was listed, a clean of any checkout a watch had
    /// run in was refused by this name.
    Cookies,
    /// `.gitignore`: keeps blaze's folder out of the checkout's git status.
    Ignore,
    /// `last`, `leaves`, `records`: older forms a checkout may still hold.
    Last,
    Leaves,
    Records,
}

impl CheckoutEntry {
    pub const ALL: [CheckoutEntry; 11] = [
        CheckoutEntry::Answer,
        CheckoutEntry::At,
        CheckoutEntry::Causal,
        CheckoutEntry::Cookies,
        CheckoutEntry::Ignore,
        CheckoutEntry::Last,
        CheckoutEntry::Leaves,
        CheckoutEntry::Packs,
        CheckoutEntry::Profile,
        CheckoutEntry::Records,
        CheckoutEntry::Start,
    ];

    /// Its name in `.blaze`.
    pub const fn name(self) -> &'static str {
        match self {
            CheckoutEntry::Causal => blaze_paths::checkout::names::CAUSAL,
            CheckoutEntry::Profile => blaze_paths::checkout::names::PROFILE,
            CheckoutEntry::Start => blaze_paths::checkout::names::START,
            CheckoutEntry::At => blaze_paths::checkout::names::AT,
            CheckoutEntry::Answer => blaze_paths::checkout::names::ANSWER,
            CheckoutEntry::Packs => blaze_paths::checkout::names::PACKS,
            CheckoutEntry::Cookies => blaze_paths::checkout::names::FSEVENTS,
            CheckoutEntry::Ignore => ".gitignore",
            CheckoutEntry::Last => blaze_paths::checkout::names::LAST,
            CheckoutEntry::Leaves => blaze_paths::checkout::names::LEAVES,
            CheckoutEntry::Records => blaze_paths::checkout::names::RECORDS,
        }
    }

    /// Its path beneath the checkout: [`CHECKOUT_STATE`], `/`, [`CheckoutEntry::name`] (a test
    /// holds every one so).
    pub const fn path(self) -> &'static str {
        match self {
            CheckoutEntry::Causal => blaze_paths::checkout::CAUSAL,
            CheckoutEntry::Profile => blaze_paths::checkout::PROFILE,
            CheckoutEntry::Start => blaze_paths::checkout::START,
            CheckoutEntry::At => blaze_paths::checkout::AT,
            CheckoutEntry::Answer => blaze_paths::checkout::ANSWER,
            CheckoutEntry::Packs => blaze_paths::checkout::PACKS,
            CheckoutEntry::Cookies => blaze_paths::checkout::FSEVENTS,
            CheckoutEntry::Ignore => crate::sweep::HOME_IGNORE,
            CheckoutEntry::Last => blaze_paths::checkout::LAST,
            CheckoutEntry::Leaves => blaze_paths::checkout::LEAVES,
            CheckoutEntry::Records => blaze_paths::checkout::RECORDS,
        }
    }
}

/// The names [`CheckoutEntry::ALL`] gives: any other name under a checkout's `.blaze` is not
/// blaze's, and the clean is refused.
pub const CHECKOUT_ENTRIES: [&str; CheckoutEntry::ALL.len()] = {
    let mut names = [""; CheckoutEntry::ALL.len()];
    let mut i = 0;
    while i < names.len() {
        names[i] = CheckoutEntry::ALL[i].name();
        i += 1;
    }
    names
};

/// Legacy pre-flatten checkout state subdirectory (`.blaze/v2`) written by older `blaze`
/// binaries. Accepted by [`checkout_state`] only when it is a real folder (never a link) and
/// every entry inside it is in [`CHECKOUT_ENTRIES`].
const LEGACY_V2_DIR: &str = "v2";

/// The checkout's state, beneath the checkout.
pub const CHECKOUT_STATE: &str = blaze_paths::checkout::STATE;

/// The store root, beneath the home: `.blaze/` and plain_place.rs `STORE_ROOT` (a test holds
/// them equal); this blaze's store is the folder of its forms in it (`STORE_DIR`).
pub const HOME_STORE: &str = blaze_paths::home::STORE;

// The derived per-user cache folders `--all` removes besides [`HOME_STORE`] are layout.rs's
// `Scope::All` rows (one table, rule 30); `toolchain` and `sources`, fetched upstream, are kept.

/// How deep a removed tree may go below the folder removed.
pub const DEPTH_MOST: u32 = 8;

/// The most bytes a cache directory tag is read at: blaze's is under 200.
pub const TAG_MOST: u64 = 4096;

/// Why `blaze clean` refused, naming the path (rule 19). Paths are the checkout's (beneath
/// it) or the home's (beneath its `.blaze`), as [`Place`] says.
#[derive(Debug)]
pub enum CleanError {
    /// `--store` with no `HOME`: the store is beneath it.
    NoHome,
    /// The home could not be opened.
    Home(bstd::fs::HomeError),
    /// A folder the clean would enter or remove is a link: never followed.
    Link { place: Place, path: Path },
    /// Something other than a folder where blaze keeps one.
    NotAFolder { place: Place, path: Path },
    /// A name under the checkout's `.blaze` that blaze does not write there.
    Unknown { path: Path },
    /// The store's folder does not hold blaze's cache directory tag (`why`).
    NotTheStore { path: Path, why: &'static str },
    /// A FIFO, socket, device or an entry the system says nothing of, inside a removed folder.
    Special { place: Place, path: Path },
    /// A folder past [`DEPTH_MOST`] below the one removed.
    TooDeep { place: Place, path: Path },
    /// A path could not be made (a name with a `\`).
    Path(PathError),
    /// The file system refused, naming the path.
    Fs(FsError),
}

/// Which tree a path is beneath.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    /// The checkout (the folder `blaze clean` was given, or the one it started in).
    Checkout,
    /// blaze's folder in the home, `<HOME>/.blaze`.
    Home,
}

impl fmt::Display for Place {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Place::Checkout => f.write_str("the checkout's "),
            Place::Home => f.write_str("the home's "),
        }
    }
}

impl fmt::Display for CleanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CleanError::NoHome => write!(f, "blaze clean --store: HOME is not set, and the store is under the home's {HOME_STORE}"),
            CleanError::Home(error) => write!(f, "blaze clean --store: the home: {error}"),
            CleanError::Link { place, path } => write!(f, "blaze clean: {place}{path} is a link; blaze never follows one out of its folder, so nothing was removed"),
            CleanError::NotAFolder { place, path } => write!(f, "blaze clean: {place}{path} is not a folder, so it is not blaze's; nothing was removed"),
            CleanError::Unknown { path } => {
                write!(f, "blaze clean: the checkout's {path} is not a name blaze writes under {CHECKOUT_STATE} (it writes")?;
                for (i, name) in CHECKOUT_ENTRIES.iter().enumerate() {
                    f.write_str(if i == 0 { " " } else { ", " })?;
                    f.write_str(name)?;
                }
                f.write_str(", or a legacy v2/ folder holding only those), so the folder is not blaze's alone; nothing was removed")
            }
            CleanError::NotTheStore { path, why } => write!(f, "blaze clean --store: the home's {path} {why}, so it is not blaze's store; nothing was removed"),
            CleanError::Special { place, path } => write!(f, "blaze clean: {place}{path} is a FIFO, socket, device or unknown entry, never one of blaze's files; removal stopped there"),
            CleanError::TooDeep { place, path } => write!(f, "blaze clean: {place}{path} is more than {DEPTH_MOST} folders deep, deeper than blaze writes; removal stopped there"),
            CleanError::Path(error) => write!(f, "blaze clean: {error}"),
            CleanError::Fs(error) => write!(f, "blaze clean: {error}"),
        }
    }
}

impl From<FsError> for CleanError {
    fn from(error: FsError) -> CleanError {
        CleanError::Fs(error)
    }
}

impl From<PathError> for CleanError {
    fn from(error: PathError) -> CleanError {
        CleanError::Path(error)
    }
}

/// A folder shown to be blaze's ([`checkout_state`], [`store`]): the one value [`remove`]
/// takes (rule 76), so nothing is removed that was not checked first.
#[derive(Debug)]
pub struct Found {
    pub place: Place,
    pub path: Path,
}

/// One folder removed: its path beneath its [`Place`], and what it held.
#[derive(Debug)]
pub struct Removed {
    pub place: Place,
    pub path: Path,
    /// Files and links unlinked.
    pub files: u64,
    /// Their lengths together.
    pub bytes: u64,
}

/// The line `blaze clean` prints for a folder removed: `lead` is what comes before the path
/// (the checkout as given and a `/`, or the home and `/.blaze/`).
pub struct Said<'a> {
    pub lead: &'a str,
    pub removed: &'a Removed,
}

impl fmt::Display for Said<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Removed { path, files, bytes, .. } = self.removed;
        let noun = if *files == 1 { "file" } else { "files" };
        write!(f, "removed {}{path}: {files} {noun}, {bytes} bytes freed", self.lead)
    }
}

/// The line `blaze clean` prints for a store of another form removed (D160): a folder's
/// "removed <lead>v2/store/f4s2, a store of another blaze's forms: <n> files, <bytes> bytes
/// freed"; the legacy layout's "removed the format 4 store's files directly in <lead>v2/store:
/// ...".
pub struct SaidOther<'a> {
    pub lead: &'a str,
    pub legacy: bool,
    pub removed: &'a Removed,
}

impl fmt::Display for SaidOther<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Removed { path, files, bytes, .. } = self.removed;
        let noun = if *files == 1 { "file" } else { "files" };
        match self.legacy {
            true => write!(f, "removed the format 4 store's files directly in {}{path}: {files} {noun}, {bytes} bytes freed", self.lead),
            false => write!(f, "removed {}{path}, a store of another blaze's forms: {files} {noun}, {bytes} bytes freed", self.lead),
        }
    }
}

/// The line `blaze clean` (no `--store`) prints when the home's store root is not shown
/// blaze's: the checkout was cleaned, the root was not looked into.
pub struct NotLooked<'a> {
    pub path: &'a Path,
    pub why: &'static str,
}

impl fmt::Display for NotLooked<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the home's {} {}, so it is not shown to be blaze's store: no store in it was looked at or removed", self.path, self.why)
    }
}

/// What `blaze clean` prints when no folder was there to remove.
pub const NOTHING: &str = "nothing to remove";

/// Capabilities for unrooting this checkout's cached answers from the home's shared store when
/// `blaze clean` runs without `--store` / `--all`.
pub(crate) struct StoreClean<'a> {
    pub(crate) host: &'a bstd::host::Host,
    pub(crate) rng: &'a mut bstd::rng::Rng,
    pub(crate) heap: &'static blaze_own::Heap,
}

/// `blaze clean [dir] [--store]`: each folder removed printed as it goes ("removed <path>: <n>
/// files, <bytes> bytes freed"), or "nothing to remove"; exit status 0. A refusal stops it
/// before anything more is removed.
#[expect(clippy::too_many_arguments, reason = "clean command edge: each argument one specific capability")]
pub fn run(
    cx: &Cx,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    args: &bstd::args::Args,
    host: &bstd::host::Host,
    rng: &mut bstd::rng::Rng,
    out: &bstd::out::Out,
    heap: &'static blaze_own::Heap,
) -> Result<bstd::entry::Status, crate::CliError> {
    // The home root, read here at the edge (rule 75): `$BLAZE_HOME` overrides `$HOME/.blaze`.
    let home = HomeRoot::from_env(env)?;
    run_with_store(cx, fs, args.each().skip(2), home, out, Some(StoreClean { host, rng, heap }))
}

/// [`run`] on the words after `clean` and the resolved `home` root (without opening the shared CAS
/// store, for directory-only fixture tests).
pub fn run_with<'w>(cx: &Cx, fs: &bstd::fs::Fs, words: impl Iterator<Item = &'w str>, home: Option<HomeRoot<'_>>, out: &bstd::out::Out) -> Result<bstd::entry::Status, crate::CliError> {
    run_with_store(cx, fs, words, home, out, None)
}

/// [`run`] on the words after `clean`, the resolved `home` root, and optional shared-store cleanup
/// capabilities so `blaze clean` without `--store` unroots this checkout's stored answers from
/// `<BLAZE_HOME>/store` or `<HOME>/.blaze/store` without disturbing other checkouts.
pub(crate) fn run_with_store<'w>(
    cx: &Cx,
    fs: &bstd::fs::Fs,
    words: impl Iterator<Item = &'w str>,
    home: Option<HomeRoot<'_>>,
    out: &bstd::out::Out,
    store_clean: Option<StoreClean<'_>>,
) -> Result<bstd::entry::Status, crate::CliError> {
    let mut dir = None;
    let mut with_store = false;
    let mut with_all = false;
    for arg in words {
        match arg {
            "--store" => with_store = true,
            "--all" => {
                with_store = true;
                with_all = true;
            }
            flag if flag.starts_with('-') => return Err(crate::CliError::Usage("`blaze clean` takes a folder and `--store` or `--all`")),
            _ if dir.is_some() => return Err(crate::CliError::Usage("`blaze clean` takes one folder")),
            folder => dir = Some(folder),
        }
    }
    let frame = cx.frame();
    let checkout = crate::checkout::checkout(dir, frame)?;
    let (root, lead) = match &checkout {
        crate::checkout::Checkout::Under(under) => (fs.open_dir(cx, under)?, blaze_own::text::format(frame, core::format_args!("{under}/"))),
        crate::checkout::Checkout::Here => (fs.root(), blaze_own::text::format(frame, core::format_args!(""))),
    };
    // Both folders are checked before either is removed: a refusal removes nothing.
    let state = checkout_state(cx, &root).map_err(crate::CliError::Clean)?;
    let mut not_blazes = None;
    let mut home_root_dir = None;
    let strip_blaze = matches!(home, Some(HomeRoot::BlazeHome(_)));
    let home_row_path = |row: &crate::layout::Row| if strip_blaze { row.short() } else { row.path };
    // The home's store root, when BLAZE_HOME/HOME names one and it is blaze's (its cache directory tag):
    // `--store` removes it whole; `--all` also removes derived caches under the home root;
    // without either, only stores of other forms go (D160).
    let held = match home {
        None if with_store => return Err(crate::CliError::Clean(CleanError::NoHome)),
        None => None,
        Some(home_root) => {
            let opened = match home_root {
                HomeRoot::UserHome(user_home) => {
                    let below = user_home.trim_matches('/');
                    let below_path = Path::new(below)?;
                    let dir = match fs.home(cx, "/", &below_path) {
                        Ok(dir) => Some(dir),
                        Err(bstd::fs::HomeError {
                            why: bstd::fs::HomeWhy::Fs(bstd::fs::FsError { kind: bstd::fs::FsKind::NotFound, .. }),
                            ..
                        }) => None,
                        Err(error) => return Err(crate::CliError::Clean(CleanError::Home(error))),
                    };
                    match dir {
                        None => None,
                        Some(dir) => {
                            // `Fs::open_dir` succeeds even when `below_path` does not exist yet on disk,
                            // so verify existence through `dir.world()` (rooted at `/` natively, or the
                            // simulation root in tests) rather than `fs.root()` (which is the checkout).
                            let exists = match dir.world().fs() {
                                Some(home_fs) => home_fs.root().stat(cx, &below_path)?.is_some(),
                                None => true,
                            };
                            exists.then(|| {
                                (
                                    dir,
                                    blaze_own::text::format(frame, core::format_args!("/{below}/")),
                                )
                            })
                        }
                    }
                }
                HomeRoot::BlazeHome(blaze_home) => {
                    let dir = match home_root.open_dir(cx, fs) {
                        Ok(dir) => Some(dir),
                        Err(bstd::fs::HomeError {
                            why: bstd::fs::HomeWhy::Fs(bstd::fs::FsError { kind: bstd::fs::FsKind::NotFound, .. }),
                            ..
                        }) => None,
                        Err(error) => return Err(crate::CliError::Clean(CleanError::Home(error))),
                    };
                    match dir {
                        None => None,
                        Some(dir) => {
                            let exists = match (dir.world().fs(), dir.name().name()) {
                                (Some(home_fs), Some(name)) => {
                                    home_fs.root().stat(cx, &Path::new(name.as_str())?)?.is_some()
                                }
                                (Some(_), None) | (None, Some(_)) | (None, None) => true,
                            };
                            exists.then(|| {
                                let trimmed = blaze_home.trim_end_matches('/');
                                (
                                    dir,
                                    blaze_own::text::format(frame, core::format_args!("{trimmed}/")),
                                )
                            })
                        }
                    }
                }
            };
            match opened {
                None => None,
                Some((dir, lead_str)) => {
                    if with_all {
                        home_root_dir = Some((dir.clone(), blaze_own::text::format(frame, core::format_args!("{}", lead_str.as_str()))));
                    }
                    let store_path = home_row_path(&crate::layout::STORE);
                    match store_at(cx, &dir, store_path, frame) {
                        Ok(found) => found.map(|found| (dir, lead_str, found)),
                        Err(refusal @ CleanError::NotTheStore { .. }) if !with_store => {
                            not_blazes = Some(refusal);
                            None
                        }
                        Err(refusal) => return Err(crate::CliError::Clean(refusal)),
                    }
                }
            }
        }
    };
    // `--all`: each of layout.rs's `All` folders checked (a folder, no link on its way) before
    // anything is removed, so a refusal removes nothing.
    if let Some((home_dir, _)) = &home_root_dir {
        for row in crate::layout::of(crate::layout::Scope::All) {
            walk_at(cx, home_dir, row.place, home_row_path(row)).map_err(crate::CliError::Clean)?;
        }
    }
    let mut any = false;
    if let Some(found) = state {
        let removed = remove(cx, &root, found).map_err(crate::CliError::Clean)?;
        out.line(cx, format_args!("{}", Said { lead: lead.as_str(), removed: &removed }))?;
        any = true;
    }
    if let Some((home_dir, lead, found)) = held {
        if with_store {
            let removed = remove(cx, &home_dir, found).map_err(crate::CliError::Clean)?;
            out.line(cx, format_args!("{}", Said { lead: lead.as_str(), removed: &removed }))?;
            any = true;
        } else {
            let at = found.path;
            for form in crate::store::plain_place::forms::list(cx, &home_dir, &at)?.iter() {
                let removed = remove_other(cx, &home_dir, &at, form, SweepPlant::None).map_err(crate::CliError::Clean)?;
                out.line(cx, format_args!("{}", SaidOther { lead: lead.as_str(), legacy: matches!(form.kind, crate::store::plain_place::forms::FormKind::Legacy), removed: &removed }))?;
                any = true;
            }
            if let Some(sc) = store_clean {
                let own_store = if strip_blaze {
                    blaze_own::text::format(frame, core::format_args!("{}", crate::store::plain_place::STORE_DIR))
                } else {
                    blaze_own::text::format(frame, core::format_args!(".blaze/{}", crate::store::plain_place::STORE_DIR))
                };
                if home_dir.stat(cx, &Path::new(own_store.as_str())?)?.is_some() {
                    let checkout_rel = match &checkout {
                        crate::checkout::Checkout::Under(under) => under.as_str(),
                        crate::checkout::Checkout::Here => "",
                    };
                    // The checkout's answers are keyed as `check` keys them (engine_check.rs `edge`:
                    // the located root, then its served root's text). Where either cannot be made
                    // the answers are left rooted and that is said with the cause: never unrooted
                    // under another key, which would clear nothing and say nothing (rule 3). The
                    // clean itself goes on: a broken manifest is a reason to clean.
                    let checkout_at = match crate::run_package::locate(cx, fs, &checkout, frame) {
                        Ok(located) => Some(located.at),
                        Err(why) => {
                            let said = out.line(cx, format_args!("cached answers for {checkout_rel:?} left rooted: its workspace root was not found: {why}"));
                            bstd::error::ignored(why, Ignore::SaidAndCleanGoesOn);
                            said?;
                            None
                        }
                    };
                    let checkout_key = match checkout_at.map(|at| (at, crate::engine_script_reads::Served::at_edge(cx.is_simulated(), at, frame))) {
                        Some((at, Ok(served))) => Some(served.root_text().unwrap_or(at)),
                        Some((at, Err(why))) => {
                            out.line(cx, format_args!("cached answers for {at:?} left rooted: the checkout's root was not resolved: {why}"))?;
                            None
                        }
                        None => None,
                    };
                    if let Some(checkout_key) = checkout_key {
                        let store_home = crate::store::Home::of(cx, fs, home)?;
                        let boot = crate::store::boot_or_said(cx, sc.host, out)?;
                        let facts = crate::store::Facts { boot, nonce: crate::store::nonce(sc.rng) };
                        let lent = store_home.open_store(&blaze_cas::plain::Settings::default(), facts, sc.heap.alloc())?;
                        let unrooted = crate::engine_answer::unroot_checkout(&lent, checkout_key, frame)?;
                        if unrooted > 0 {
                            let noun = if unrooted == 1 { "root" } else { "roots" };
                            out.line(cx, format_args!("cleared {unrooted} cached answer {noun} for this checkout in {}{}", lead.as_str(), own_store.as_str()))?;
                            any = true;
                        }
                    } else {
                        // Said above, with its cause: not "nothing to remove".
                        any = true;
                    }
                }
            }
        }
    }
    if let Some((home_dir, lead)) = home_root_dir {
        // Each row's folder by its exact path, never a name matched in a listing: a folder
        // beside them that no row names is never looked at.
        for row in crate::layout::of(crate::layout::Scope::All) {
            let Some(found) = walk_at(cx, &home_dir, row.place, home_row_path(row)).map_err(crate::CliError::Clean)? else { continue };
            let removed = remove(cx, &home_dir, found).map_err(crate::CliError::Clean)?;
            out.line(cx, format_args!("{} ({})", Said { lead: lead.as_str(), removed: &removed }, row.holds))?;
            any = true;
        }
        // What `--all` keeps of the home, each said with why (a look only: nothing is entered
        // or removed, so a link there is no refusal).
        for (row, why) in crate::layout::kept_at_home() {
            if home_dir.stat(cx, &Path::new(home_row_path(row))?)?.is_some() {
                out.line(cx, format_args!("kept: {}: {why}", row.short()))?;
            }
        }
    }
    if let Some(CleanError::NotTheStore { path, why }) = &not_blazes {
        out.line(cx, format_args!("{}", NotLooked { path, why }))?;
    }
    if !any {
        out.line(cx, format_args!("{NOTHING}"))?;
    }
    Ok(bstd::entry::Status::OK)
}

/// The folder `path` names beneath `dir` (the root of `place`), when it is there: each folder on
/// its way looked at in its parent's listing, which never follows a link, and refused by name when
/// it is not a folder.
fn walk_at(cx: &Cx, dir: &Dir<ReadWrite>, place: Place, path: &str) -> Result<Option<Found>, CleanError> {
    let mut listing = dir.own_entries(cx)?;
    let mut start = 0;
    // Bounded by the row's path: one listing a `/` in it.
    loop {
        let end = path[start..].find('/').map_or(path.len(), |at| start + at);
        let Some(at) = listing.find(&path[start..end]) else { return Ok(None) };
        folder(place, listing.kind(at), &path[..end])?;
        if end == path.len() {
            return Ok(Some(Found { place, path: Path::new(path)? }));
        }
        let Some(next) = dir.entries(cx, &Path::new(&path[..end])?)? else { return Ok(None) };
        listing = next;
        start = end + 1;
    }
}

/// The folder layout.rs's `row` names, beneath `dir` (the root of the row's place), when it is
/// there.
fn walk(cx: &Cx, dir: &Dir<ReadWrite>, row: &crate::layout::Row) -> Result<Option<Found>, CleanError> {
    walk_at(cx, dir, row.place, row.path)
}

/// The checkout's `.blaze` (layout.rs `CHECKOUT`), when it is there and blaze's: `root` is
/// the checkout. `None` when there is nothing to remove.
///
/// A legacy `v2` subdirectory written by pre-flatten `blaze` binaries is accepted only when it
/// is a real folder (never a link) and every entry inside it is in [`CHECKOUT_ENTRIES`].
pub fn checkout_state(cx: &Cx, root: &Dir<ReadWrite>) -> Result<Option<Found>, CleanError> {
    let Some(found) = walk(cx, root, &crate::layout::CHECKOUT)? else { return Ok(None) };
    let Some(entries) = root.entries(cx, &found.path)? else { return Ok(None) };
    for (i, (name, kind)) in entries.iter().enumerate() {
        if name == LEGACY_V2_DIR {
            let v2_path = entries.path(i)?;
            match kind {
                EntryKind::Dir => {
                    if let Some(v2_entries) = root.entries(cx, &v2_path)? {
                        for (j, (v2_name, _)) in v2_entries.iter().enumerate() {
                            if !CHECKOUT_ENTRIES.contains(&v2_name) {
                                return Err(CleanError::Unknown { path: v2_entries.path(j)? });
                            }
                        }
                    }
                    continue;
                }
                EntryKind::Link => return Err(CleanError::Link { place: Place::Checkout, path: v2_path }),
                EntryKind::File | EntryKind::Gone | EntryKind::Other | EntryKind::Unknown => {
                    return Err(CleanError::Unknown { path: v2_path });
                }
            }
        }
        if !CHECKOUT_ENTRIES.contains(&name) {
            return Err(CleanError::Unknown { path: entries.path(i)? });
        }
    }
    Ok(Some(found))
}

/// The home's store root (layout.rs `STORE`), when it is there and blaze's: `home` is the home
/// folder. `None` when there is nothing to remove.
pub fn store(cx: &Cx, home: &Dir<ReadWrite>, frame: &Frame) -> Result<Option<Found>, CleanError> {
    store_at(cx, home, crate::layout::STORE.path, frame)
}

fn store_at(cx: &Cx, home: &Dir<ReadWrite>, path: &str, frame: &Frame) -> Result<Option<Found>, CleanError> {
    let Some(found) = walk_at(cx, home, Place::Home, path)? else { return Ok(None) };
    let Some(entries) = home.entries(cx, &found.path)? else { return Ok(None) };
    let refused = |why| Err(CleanError::NotTheStore { path: found.path.clone(), why });
    let Some(tag) = entries.find(blaze_cas::plain::CACHEDIR_TAG) else { return refused("holds no CACHEDIR.TAG") };
    if entries.kind(tag) != EntryKind::File {
        return refused("holds a CACHEDIR.TAG that is not a file");
    }
    if entries.len_of(tag) > TAG_MOST {
        return refused("holds a CACHEDIR.TAG longer than blaze's");
    }
    let mut bytes = Bytes::new_in(frame, "the store's cache directory tag");
    home.read_all(cx, &entries.path(tag)?, &mut bytes)?;
    if !blazes_tag(bytes.as_slice()) {
        return refused("holds a CACHEDIR.TAG that blaze did not write");
    }
    Ok(Some(found))
}

/// The folder `found` names (beneath `dir`, the directory it was found in) removed with
/// everything beneath it.
pub fn remove(cx: &Cx, dir: &Dir<ReadWrite>, found: Found) -> Result<Removed, CleanError> {
    let mut removed = Removed { place: found.place, path: found.path, files: 0, bytes: 0 };
    // clone: one path, so the walk can count into `removed` while it reads the path.
    let path = removed.path.clone();
    tree(cx, dir, &path, 0, &mut removed)?;
    Ok(removed)
}

/// Whether `tag` begins with the first two lines of blaze's cache directory tag: the standard
/// signature, and the line saying blaze made it.
pub fn blazes_tag(tag: &[u8]) -> bool {
    let theirs = blaze_cas::plain::CACHEDIR_SIGNATURE;
    let two_lines = |bytes: &[u8]| bytes.iter().enumerate().filter(|(_, b)| **b == b'\n').nth(1).map(|(at, _)| at + 1);
    match two_lines(theirs) {
        Some(end) => tag.get(..end) == Some(&theirs[..end]),
        None => false,
    }
}

/// That the entry of `kind` at `path` is a folder: a link is refused by name, never followed.
fn folder(place: Place, kind: EntryKind, path: &str) -> Result<(), CleanError> {
    match kind {
        EntryKind::Dir => Ok(()),
        EntryKind::Link => Err(CleanError::Link { place, path: Path::new(path)? }),
        EntryKind::File | EntryKind::Gone | EntryKind::Other | EntryKind::Unknown => {
            Err(CleanError::NotAFolder { place, path: Path::new(path)? })
        }
    }
}

/// Everything beneath `path` (a folder beneath `dir`), then `path` itself, removed, counted in
/// `removed`. Derived data: nothing is synced (a crash may bring a file back, and the next
/// command reads it as any other or makes it again).
fn tree(cx: &Cx, dir: &Dir<ReadWrite>, path: &Path, depth: u32, removed: &mut Removed) -> Result<(), CleanError> {
    if depth > DEPTH_MOST {
        return Err(CleanError::TooDeep { place: removed.place, path: path.clone() });
    }
    let Some(entries) = dir.entries(cx, path)? else { return Ok(()) };
    for i in 0..entries.len() {
        let child = entries.path(i)?;
        match entries.kind(i) {
            // A link is unlinked itself: what it points at is never reached.
            EntryKind::File | EntryKind::Link => {
                dir.remove(cx, &child, bstd::fs::Durable::No)?;
                removed.files += 1;
                removed.bytes += entries.len_of(i);
            }
            EntryKind::Dir => tree(cx, dir, &child, depth + 1, removed)?,
            // Gone between the listing and its stamp: nothing to remove.
            EntryKind::Gone => {}
            EntryKind::Other | EntryKind::Unknown => return Err(CleanError::Special { place: removed.place, path: child }),
        }
    }
    dir.remove_dir(cx, path, bstd::fs::Durable::No)?;
    Ok(())
}

// ---- stores of other forms (D160): `blaze clean`'s, and the sweep's once unused ----

/// The store of another form `form` (as store/forms.rs `list` found it in `dir` under the
/// store root `root`) removed: a folder of another form whole; the legacy layout's own files
/// alone (`head`, `flip`, `seg-*`, `manifests-*` directly in the root: never this blaze's
/// folder beside them, nor the cache directory tag, nor a name of no store's shape).
pub(crate) fn remove_other(cx: &Cx, dir: &Dir<ReadWrite>, root: &Path, form: &crate::store::plain_place::forms::OtherForm, plant: SweepPlant) -> Result<Removed, CleanError> {
    use crate::store::plain_place::forms::FormKind;
    match form.kind {
        FormKind::Folder(name) => {
            let path = root.join(&Path::new(name.as_str())?);
            remove(cx, dir, Found { place: Place::Home, path })
        }
        FormKind::Legacy => {
            let blaze = dir;
            let mut removed = Removed { place: Place::Home, path: root.clone(), files: 0, bytes: 0 };
            let Some(entries) = blaze.entries(cx, root)? else { return Ok(removed) };
            for i in 0..entries.len() {
                let name = entries.name(i);
                let ours = blaze_cas::plain::store_leaf(name) || (plant == SweepPlant::LegacyTakesTheTag && name == blaze_cas::plain::CACHEDIR_TAG);
                if entries.kind(i) == EntryKind::File && ours {
                    blaze.remove(cx, &entries.path(i)?, bstd::fs::Durable::No)?;
                    removed.files += 1;
                    removed.bytes += entries.len_of(i);
                }
            }
            Ok(removed)
        }
    }
}

/// A planted bug of the sweep, for its controls (clean_tests.rs): `None` in every build.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SweepPlant {
    None,
    /// Takes this blaze's own folder for another form's.
    TakesItsOwn,
    /// Removes a store of another form whatever its last use.
    IgnoresUse,
    /// Takes the store root's cache directory tag for a legacy file.
    LegacyTakesTheTag,
}

/// THE SWEEP OF OTHER FORMS, run in the cleanup after a command's answer (never before it):
/// every store of another form under `blaze` (the home's `.blaze`; its store root
/// plain_place.rs `STORE_ROOT`) whose last use is more than store/forms.rs `EXPIRY_DAYS`
/// before `now_ns` removed (`expired`), each said on `err` with what it freed. This blaze's
/// folder is never one of them: `list` skips the folder of its own forms, and nothing of
/// another shape is listed. How many it removed.
pub(crate) fn sweep_other_forms(cx: &Cx, blaze: &Dir<ReadWrite>, now_ns: u64, err: &bstd::out::Out, plant: SweepPlant) -> Result<u32, crate::CliError> {
    use crate::store::plain_place::forms::{self, FormKind, OtherForm};
    let root = Path::new(crate::store::plain_place::STORE_ROOT)?;
    let mut found = forms::list(cx, blaze, &root)?;
    let own = blaze_cas::plain::PlaceName::THIS;
    let own_path = Path::new(crate::store::plain_place::STORE_DIR)?;
    if plant == SweepPlant::TakesItsOwn && blaze.stat(cx, &own_path).map_err(|error| crate::CliError::Clean(CleanError::Fs(error)))?.is_some() {
        found = forms::OtherForms::with(found, OtherForm { kind: FormKind::Folder(own), files: 0, bytes: 0, used_ns: 0 })?;
    }
    let mut removed = 0;
    for form in found.iter() {
        if !(forms::expired(form, now_ns) || plant == SweepPlant::IgnoresUse) {
            continue;
        }
        let gone = remove_other(cx, blaze, &root, form, plant).map_err(crate::CliError::Clean)?;
        err.line(
            cx,
            format_args!(
                "blaze: removed a store of another blaze's forms, unused for {} days: the home's .blaze/{}{}: {} files, {} bytes freed",
                forms::EXPIRY_DAYS,
                gone.path,
                if matches!(form.kind, FormKind::Legacy) { " (its format 4 files)" } else { "" },
                gone.files,
                gone.bytes
            ),
        )?;
        removed += 1;
    }
    Ok(removed)
}

#[cfg(test)]
#[path = "clean_tests.rs"]
mod tests;

#[cfg(all(test, unix))]
mod store_root_tests {
    use super::{Frame, HomeRoot, Path, run_with};
    use bstd::mem::TASK_FRAME;
    use bstd::test::BUDGET;

    /// Verifies `blaze clean --store` invoked from a subdirectory checkout (where `fs.root()` is
    /// the checkout directory, NOT `/`) actually removes `<HOME>/.blaze/store` instead of
    /// silently skipping it via `fs.root().stat(HOME)`.
    #[test]
    fn clean_store_from_subdirectory_checkout_removes_home_store() {
        let base = blaze_core::temp::TempDir::for_test("blaze-clean-store-subdir-");
        let setup_io = bstd::test::native(base.path()).expect("native setup world over temp dir");
        let setup_cx = setup_io.cx(BUDGET, TASK_FRAME).expect("setup cx");
        let setup_root = setup_io.need_fs().expect("setup fs").root();
        let write_file = |rel: &str, bytes: &[u8]| {
            for (at, _) in rel.match_indices('/') {
                let folder = Path::new(&rel[..at]).expect("folder path");
                if setup_root.stat(&setup_cx, &folder).expect("stat folder").is_none() {
                    setup_root
                        .make_dir(&setup_cx, &folder, bstd::fs::Durable::No)
                        .expect("make folder");
                }
            }
            setup_root
                .publish(
                    &setup_cx,
                    &Path::new(rel).expect("file path"),
                    bstd::fs::Content::bytes(bytes),
                    bstd::fs::Durable::No,
                )
                .expect("write file");
        };
        let frame = Frame::new(bstd::mem::Tag::Other).expect("frame");
        let own_head = blaze_own::text::format(&frame, core::format_args!("user_home/{}/{}/head", blaze_paths::ROOT, crate::store::plain_place::STORE_DIR));
        write_file("nested/checkout/Cargo.toml", b"[package]\n");
        let checkout_profile = blaze_own::text::format(&frame, core::format_args!("nested/checkout/{}", blaze_paths::checkout::PROFILE));
        write_file(checkout_profile.as_str(), b"profile\n");
        let store_tag = blaze_own::text::format(&frame, core::format_args!("user_home/{}/CACHEDIR.TAG", blaze_paths::home::STORE));
        write_file(store_tag.as_str(), blaze_cas::plain::CACHEDIR_SIGNATURE);
        write_file(own_head.as_str(), b"head");
        let tc_file = blaze_own::text::format(&frame, core::format_args!("user_home/{}/abc/lib.rlib", blaze_paths::home::TOOLCHAIN));
        write_file(tc_file.as_str(), b"toolchain");
        drop((setup_root, setup_cx, setup_io));

        let checkout = base.join("nested").join("checkout");
        let home = base.join("user_home");
        let checkout_state = checkout.join(blaze_paths::checkout::STATE);
        let home_store = home.join(blaze_paths::home::STORE);
        let home_toolchain = home.join(blaze_paths::home::TOOLCHAIN).join("abc");

        // Native world rooted at `checkout` (`fs.root() != "/"` and does NOT contain `home`).
        let io = bstd::test::native(&checkout).expect("native world over subdirectory checkout");
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
        let fs = io.need_fs().expect("fs");
        let out = io.need_out().expect("out");
        let home_str = home.to_str().expect("UTF-8 home path");

        // Confirm the old bug's precondition: `fs.root().stat(home.trim_matches('/'))` is `None`.
        assert!(
            fs.root()
                .stat(&cx, &Path::new(home_str.trim_matches('/')).expect("trimmed home path"))
                .expect("stat under checkout root")
                .is_none(),
            "checkout root must not contain HOME"
        );

        let status = run_with(&cx, &fs, ["--store"].into_iter(), Some(HomeRoot::UserHome(home_str)), &out)
            .expect("blaze clean --store from subdirectory checkout");
        assert!(matches!(status, bstd::entry::Status::OK), "expected Status::OK");
        assert!(!checkout_state.exists(), "checkout .blaze must be removed");
        assert!(
            !home_store.exists(),
            "<HOME>/.blaze/store must be removed when invoked from a subdirectory checkout"
        );
        assert!(home_toolchain.join("lib.rlib").exists(), "toolchain shelf must be kept");

        // A nonexistent HOME still succeeds cleanly as nothing to remove.
        let missing_home = base.join("does_not_exist");
        let missing_str = missing_home.to_str().expect("UTF-8 missing home path");
        let status_missing = run_with(&cx, &fs, ["--store"].into_iter(), Some(HomeRoot::UserHome(missing_str)), &out)
            .expect("blaze clean --store with nonexistent HOME");
        assert!(matches!(status_missing, bstd::entry::Status::OK), "expected Status::OK");

        drop((out, fs, cx, io));
        drop(base);
    }
}
