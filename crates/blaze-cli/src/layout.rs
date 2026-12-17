//! THE LAYOUT (rule 30): every folder blaze writes beneath a home's `.blaze` and a checkout's
//! `.blaze`, one typed row each, saying what it holds, whether a later command makes it again
//! when it is gone, and which `blaze clean` scope removes it, or why none does. Every scope of
//! `blaze clean` reads its folders from here ([`CHECKOUT`], [`STORE`], [`of`]`(Scope::All)`) and
//! removes only these rows' folders, each by its exact path beneath the home or checkout it was
//! given, never a name it matched (clean.rs `walk`). A test holds every writer's path constant
//! to a row, so a folder a writer names is one this table says something of.
//!
//! What stays a folder (claim B (b) of the 2026-11-21 lane, decided: no row below is folded
//! into the store): the sources, the toolchain shelf, the native work, `runs` and the test
//! folders are read by paths handed to other programs (a compiler, a build script, the viewer,
//! a test), which a store record is not; the expansions, the SDK answers and the roster are each
//! read by a reader of its own form, and moving one is that reader's change, not clean's.
//!
//! Bounds (rule 18) of the two rows that grow per command: none exists in the writer today,
//! said here rather than hidden; until one does, `blaze clean --all` removes each whole.
//! - `test/tmp`: each `blaze test` makes `<pid>-<ns>/<suite>` (test_drive.rs `TEMPS`) and does
//!   not remove it at its end. The writer's fix: the command removes its own `<pid>-<ns>`, by
//!   exact path, once every suite has ended.
//! - `native-work`: one folder a command name (`native-work/blaze`), with `pkg/<key>`,
//!   `out/<key>` and `deps/<key>` made for each native unit run (blaze-proc-macro
//!   native_unit.rs) and never removed, so it grows by one key a native unit's change. The
//!   writer's fix (blaze-proc-macro): a run's folders removed once its outputs are records.

use core::fmt;

use crate::clean::Place;

/// Which `blaze clean` removes a row's folder.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Scope {
    /// `blaze clean`: the checkout's `.blaze` whole, once each name in it is one of
    /// clean.rs `CheckoutEntry`.
    Checkout,
    /// `blaze clean --store` (and `--all`): the home's store root whole (with no flag, only its
    /// stores of other forms: clean.rs `remove_other`).
    Store,
    /// `blaze clean --all`: each of these folders whole, by its exact path. Rebuildable home
    /// folders only (the const check below).
    All,
    /// No clean removes it, for the reason said; `blaze clean --all` prints it beside each kept
    /// folder it finds.
    Kept(Why),
}

/// Why no clean removes a row's folder.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Why {
    /// Made by the bootstrap builder: no command makes it again.
    Bootstrap,
    /// Read by the store's collector to keep what the binaries that ran use.
    Collector,
    /// Live processes coordinate through it.
    LiveHelper,
    /// Fetched over the network: a clean never makes the next command fetch it again.
    Fetched,
    /// History no command makes again.
    History,
    /// The checkout's ignore file: not state.
    Ignore,
}

impl fmt::Display for Why {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Why::Bootstrap => "made by the bootstrap builder, no command rebuilds it",
            Why::Collector => "the store's collector reads it to keep what the binaries that ran use",
            Why::LiveHelper => "live processes coordinate through it",
            Why::Fetched => "fetched over the network; a clean never makes the next command fetch it again",
            Why::History => "each run's telemetry, history no command makes again",
            Why::Ignore => "keeps blaze's folder out of the checkout's git status; not state",
        })
    }
}

/// What a row names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    Folder,
    File,
}

/// One row of the layout.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Row {
    pub place: Place,
    /// Beneath the place's root; it begins `.blaze/`.
    pub path: &'static str,
    pub shape: Shape,
    /// What it holds, and its writer: printed by `blaze clean --all` beside each folder it
    /// removes.
    pub holds: &'static str,
    /// Whether a later command makes it again when it is gone (fetched again, or derived).
    pub rebuildable: bool,
    pub scope: Scope,
}

impl Row {
    /// The path beneath the home's `.blaze` (or the checkout's), as `clean` names a kept one.
    pub fn short(&self) -> &'static str {
        self.path.strip_prefix(".blaze/").unwrap_or(self.path)
    }
}

const fn home(path: &'static str, holds: &'static str, rebuildable: bool, scope: Scope) -> Row {
    Row { place: Place::Home, path, shape: Shape::Folder, holds, rebuildable, scope }
}

/// The checkout's state: `blaze clean`'s one folder (clean.rs `checkout_state`).
pub const CHECKOUT: Row = Row {
    place: Place::Checkout,
    path: crate::clean::CHECKOUT_STATE,
    shape: Shape::Folder,
    holds: "the checkout's own state: the profiles, causal provenance (`causal.parquet`), the old pointers, packs and forms, the file watch's cookies (clean.rs `CheckoutEntry`)",
    rebuildable: true,
    scope: Scope::Checkout,
};

/// The home's store root: `blaze clean --store`'s one folder (clean.rs `store`).
pub const STORE: Row = home(crate::clean::HOME_STORE, "the store root: this blaze's store and other forms' (store/plain_place.rs)", true, Scope::Store);

const RUNS_PATH: &blaze_paths::ConstPath = &blaze_paths::home::paths::ROOT.join("runs");
const PM_MODULES_PATH: &blaze_paths::ConstPath = &blaze_paths::home::paths::PROC_MACRO.join("modules");
const PM_COMPILED_PATH: &blaze_paths::ConstPath = &blaze_paths::home::paths::PROC_MACRO.join("compiled");
const PM_EXPANSIONS_PATH: &blaze_paths::ConstPath = &blaze_paths::home::paths::PROC_MACRO.join("expansions");
const BS_COMPILED_PATH: &blaze_paths::ConstPath = &blaze_paths::home::paths::BUILD_SCRIPT.join("compiled");
const BS_RECORDS_PATH: &blaze_paths::ConstPath = &blaze_paths::home::paths::BUILD_SCRIPT.join("records");
const BS_FILES_PATH: &blaze_paths::ConstPath = &blaze_paths::home::paths::BUILD_SCRIPT.join("files");
const ROSTER_PATH: &blaze_paths::ConstPath = &blaze_paths::home::paths::ROOT.join("roster");
const DAEMON_PATH: &blaze_paths::ConstPath = &blaze_paths::home::paths::ROOT.join("daemon");
const SHARED_PATH: &blaze_paths::ConstPath = &blaze_paths::home::paths::ROOT.join("shared");
const OWN_PATH: &blaze_paths::ConstPath = &blaze_paths::home::paths::ROOT.join("own");

/// THE TABLE. A row's path is its writer's constant where the writer names it whole, else the
/// writer's parts joined (the test below holds each equal to its writer's).
pub const LAYOUT: [Row; 26] = [
    CHECKOUT,
    STORE,
    home(blaze_paths::home::BINS, "immutable CAS blaze binary snapshots with atomic current/previous symlinks (bin_shelf.rs)", true, Scope::Kept(Why::Bootstrap)),
    home(blaze_paths::home::SLOTS, "kernel-locked CPU slot files `<0..N>.lock` shared across worktrees (blaze-core cpu_slots.rs)", true, Scope::Kept(Why::LiveHelper)),
    home(blaze_paths::home::INFLIGHT, "per-key compiler lock files (single_flight.rs)", true, Scope::Kept(Why::LiveHelper)),
    home(crate::toolchain::SHELF, "the toolchain shelf: the pinned std records and clang (toolchain.rs; blaze-proc-macro native_setting.rs `SHELF_DIR`)", true, Scope::Kept(Why::Fetched)),
    home(crate::fetch::SOURCES, "the locked dependency sources, one record a unit (fetch.rs)", true, Scope::Kept(Why::Fetched)),
    home(crate::remote_checkout::REMOTE_CHECKOUTS, "content-addressed remote GitHub checkouts, `<40-hex-sha>` (remote_checkout.rs)", true, Scope::Kept(Why::Fetched)),
    home(crate::sdk::ANSWERS, "xcrun's answers, one file a key (sdk.rs)", true, Scope::All),
    home(crate::run_parent::RECORDS, "the code records a run's launcher reads, and its native libraries (run_parent.rs `RecordsDir`)", true, Scope::All),
    home(RUNS_PATH.as_str(), "each run's telemetry and its viewer's files (own_process.rs, blaze-launch-rt viewer.rs)", false, Scope::Kept(Why::History)),
    home(crate::test_drive::TEMPS, "each `blaze test` command's test folders, `<pid>-<ns>/<suite>`, which it leaves behind (layout.rs)", true, Scope::All),
    home(blaze_proc_macro::native_setting::NATIVE_WORK_DIR, "native unit runs' work folders, `<command>/{pkg,out,deps}/<key>`, never removed by a run (layout.rs)", true, Scope::All),
    home(PM_MODULES_PATH.as_str(), "proc macros' native shared-library modules (macros.rs `MODULE_LISTING`)", false, Scope::Kept(Why::Bootstrap)),
    home(PM_COMPILED_PATH.as_str(), "compiled proc-macro module artifacts (blaze-proc-macro module.rs `COMPILED_DIR`)", true, Scope::All),
    home(PM_EXPANSIONS_PATH.as_str(), "proc-macro expansion records (proc_runner.rs `EXPANSIONS`)", true, Scope::All),
    home(blaze_paths::home::BUILD_SCRIPT_MODULES, "build scripts' native host binaries (scripts.rs `MODULE_LISTING`)", false, Scope::Kept(Why::Bootstrap)),
    home(BS_COMPILED_PATH.as_str(), "compiled build-script module artifacts (blaze-proc-macro script.rs)", true, Scope::All),
    home(BS_RECORDS_PATH.as_str(), "build-script run records (blaze-proc-macro record.rs)", true, Scope::All),
    home(BS_FILES_PATH.as_str(), "build scripts' output files (blaze-build-script outputs.rs `FILE_AREA`)", true, Scope::All),
    home(ROSTER_PATH.as_str(), "the binaries that ran in the store's window (roster.rs)", false, Scope::Kept(Why::Collector)),
    home(
        blaze_paths::home::JOURNAL,
        "the journal helpers' sockets, `<16 hex>.sock`, in a folder made the user's alone (mode 0700; journal_wire/helper.rs `SOCKET_FOLDER`)",
        true,
        Scope::Kept(Why::LiveHelper),
    ),
    home(
        blaze_paths::home::V2_LIVE,
        "stateless live-slot records `<pid>.slot` for running Blaze commands monitored by `blaze top` (blaze_tool_rt::monitor)",
        true,
        Scope::Kept(Why::LiveHelper),
    ),
    home(
        DAEMON_PATH.as_str(),
        "an old home's resident daemon sockets (retired; removed by `blaze clean --all`)",
        true,
        Scope::All,
    ),
    home(SHARED_PATH.as_str(), "an old home's store (store.rs `OLD_HOME`): reported, never read", true, Scope::All),
    home(OWN_PATH.as_str(), "an old home's store (store.rs `OLD_HOME`): reported, never read", true, Scope::All),
];

// The table's promises, checked when it compiles (rule 76): `--all` removes only rebuildable
// home folders; [`CHECKOUT`] and [`STORE`] are the one row of their scope; every path is
// `.blaze` or beneath `.blaze/`; rows for the same place never overlap.
const _: () = {
    let (mut checkouts, mut stores, mut i) = (0, 0, 0);
    while i < LAYOUT.len() {
        let row = &LAYOUT[i];
        if let Scope::All = row.scope {
            assert!(row.rebuildable && matches!(row.place, Place::Home) && matches!(row.shape, Shape::Folder), "an `--all` row must be a rebuildable home folder");
        }
        if let Scope::Checkout = row.scope {
            checkouts += 1;
        }
        if let Scope::Store = row.scope {
            stores += 1;
        }
        let path = row.path.as_bytes();
        let root = b".blaze";
        let is_root = path.len() == root.len() && starts_with(path, root);
        let under_root = path.len() > 7 && starts_with(path, b".blaze/");
        assert!(is_root || under_root, "a row's path is `.blaze` or beneath `.blaze/`");
        let mut j = 0;
        while j < i {
            let other = &LAYOUT[j];
            if matches!((row.place, other.place), (Place::Home, Place::Home) | (Place::Checkout, Place::Checkout)) {
                let other = other.path.as_bytes();
                assert!(!at_or_beneath(path, other) && !at_or_beneath(other, path), "layout rows of one place must not overlap");
            }
            j += 1;
        }
        i += 1;
    }
    assert!(checkouts == 1 && stores == 1, "one row of the checkout's scope, one of the store's");
};

const fn starts_with(path: &[u8], prefix: &[u8]) -> bool {
    if path.len() < prefix.len() {
        return false;
    }
    let mut i = 0;
    while i < prefix.len() {
        if path[i] != prefix[i] {
            return false;
        }
        i += 1;
    }
    true
}

const fn at_or_beneath(path: &[u8], parent: &[u8]) -> bool {
    starts_with(path, parent) && (path.len() == parent.len() || path[parent.len()] == b'/')
}

/// The rows `scope` names, in the table's order.
pub fn of(scope: Scope) -> impl Iterator<Item = &'static Row> {
    LAYOUT.iter().filter(move |row| row.scope == scope)
}

/// The home's rows no clean removes, each with why, in the table's order.
pub fn kept_at_home() -> impl Iterator<Item = (&'static Row, Why)> {
    LAYOUT.iter().filter_map(|row| match (row.place, row.scope) {
        (Place::Home, Scope::Kept(why)) => Some((row, why)),
        (Place::Checkout, _) | (Place::Home, Scope::Checkout | Scope::Store | Scope::All) => None,
    })
}

#[cfg(test)]
mod tests {
    use super::{
        LAYOUT, OWN_PATH, Place, ROSTER_PATH, Row, SHARED_PATH, Scope, Why, at_or_beneath, of,
    };

    /// The row `path` (beneath `place`'s root) is, or is beneath.
    fn row_of(place: Place, path: &str) -> Option<&'static Row> {
        LAYOUT.iter().find(|row| row.place == place && beneath(path, row.path))
    }

    fn beneath(path: &str, row: &str) -> bool {
        at_or_beneath(path.as_bytes(), row.as_bytes())
    }

    /// Every writer's path constant is a row (the shelf's clang beneath one); no two rows of
    /// one place are one path or one beneath another; the checkout's names are beneath its
    /// state's row; a live helper's socket is kept.
    #[test]
    fn every_writers_path_is_a_row() {
        let blaze = crate::store::HOME_FOLDER;
        let v2 = crate::scripts::STORE_UNDER_HOME;
        let home_paths = [
            std::string::String::from(crate::clean::HOME_STORE),
            std::string::String::from(blaze_paths::home::SLOTS),
            std::string::String::from(blaze_paths::home::INFLIGHT),
            std::format!("{blaze}/{}", crate::store::plain_place::STORE_ROOT),
            std::string::String::from(crate::toolchain::SHELF),
            std::string::String::from(crate::fetch::SOURCES),
            std::string::String::from(crate::remote_checkout::REMOTE_CHECKOUTS),
            std::string::String::from(crate::sdk::ANSWERS),
            std::string::String::from(crate::run_parent::RECORDS),
            std::string::String::from(crate::test_drive::TEMPS),
            std::string::String::from(blaze_proc_macro::native_setting::NATIVE_WORK_DIR),
            std::format!("{blaze}/{}", crate::macros::MODULE_LISTING),
            std::format!("{v2}/{}", blaze_proc_macro::module::COMPILED_DIR),
            std::format!("{v2}/{}", crate::proc_runner::EXPANSIONS),
            std::string::String::from(crate::proc_runner::ANSWERS_STORE.strip_prefix("<home>/").expect("the expansions' words begin `<home>/`")),
            std::format!("{blaze}/{}", crate::scripts::MODULE_LISTING),
            std::format!("{v2}/{}", blaze_build_script::outputs::FILE_AREA),
            std::format!("{blaze}/{}", crate::roster::ROSTER),
            std::format!("{blaze}/{}", crate::journal_wire::helper::SOCKET_FOLDER),
            std::format!("{blaze}/{}", crate::store::OLD_HOME[0]),
            std::format!("{blaze}/{}", crate::store::OLD_HOME[1]),
        ];
        for path in home_paths.iter() {
            let row = row_of(Place::Home, path).unwrap_or_else(|| panic!("the home's {path} is written and in no row"));
            assert_eq!(row.path, path.as_str(), "the home's {path} is beneath a row, not one");
        }
        for folder in [
            blaze_paths::home::names::INFLIGHT,
            crate::git_replay::REPLAY_ROOT,
            blaze_cli_core::native_cc_cache::CC_OBJECTS_ROOT,
        ] {
            let path = std::format!("{}/{folder}", crate::clean::HOME_STORE);
            assert_eq!(row_of(Place::Home, &path).map(|row| row.scope), Some(Scope::Store));
        }
        let clang = row_of(Place::Home, blaze_proc_macro::native_setting::SHELF_DIR).expect("the shelf's clang");
        assert_eq!(clang.path, crate::toolchain::SHELF, "the clang shelf is not beneath the toolchain shelf");
        assert_eq!(row_of(Place::Checkout, crate::clean::CHECKOUT_STATE).map(|row| row.path), Some(crate::clean::CHECKOUT_STATE));
        assert_eq!(row_of(Place::Checkout, crate::sweep::HOME_IGNORE).map(|row| row.scope), Some(Scope::Checkout));
        assert_eq!(row_of(Place::Checkout, crate::engine_check::CAUSAL).map(|row| row.scope), Some(Scope::Checkout));
        for entry in crate::clean::CheckoutEntry::ALL {
            assert_eq!(row_of(Place::Checkout, entry.path()).map(|row| row.scope), Some(Scope::Checkout), "{entry:?} is not beneath the checkout's state");
        }
        for (i, row) in LAYOUT.iter().enumerate() {
            for other in &LAYOUT[i + 1..] {
                let overlap = beneath(row.path, other.path) || beneath(other.path, row.path);
                assert!(row.place != other.place || !overlap, "{} and {} overlap", row.path, other.path);
            }
        }
        assert_eq!(of(Scope::Checkout).map(|row| row.path).collect::<std::vec::Vec<_>>(), [crate::clean::CHECKOUT_STATE]);
        assert_eq!(of(Scope::Store).map(|row| row.path).collect::<std::vec::Vec<_>>(), [crate::clean::HOME_STORE]);
        let journal = row_of(Place::Home, &std::format!("{blaze}/{}/0123456789abcdef.sock", crate::journal_wire::helper::SOCKET_FOLDER)).expect("the journal's socket");
        assert_eq!(journal.scope, Scope::Kept(Why::LiveHelper), "a live helper's socket would be removed");
        for row in LAYOUT.iter() {
            std::println!("{:?} {} {:?} rebuildable={}: {}", row.place, row.path, row.scope, row.rebuildable, row.holds);
        }
    }

    /// A home written by a previous layout (with or without `.blaze/daemon`) still has every
    /// pre-existing row accounted for, and `.blaze/daemon` is cleaned by `--all`.
    #[test]
    fn previous_layout_without_daemon_folder_is_handled() {
        let blaze = crate::store::HOME_FOLDER;
        let daemon = row_of(Place::Home, &std::format!("{blaze}/daemon/0123456789abcdef.sock")).expect("the retired daemon's socket row");
        assert_eq!(daemon.scope, Scope::All);
        let journal_sock = std::format!("{}/0123456789abcdef.sock", blaze_paths::home::JOURNAL);
        for prev in [
            journal_sock.as_str(),
            SHARED_PATH.as_str(),
            OWN_PATH.as_str(),
            ROSTER_PATH.as_str(),
            blaze_paths::home::BINS,
        ] {
            assert!(row_of(Place::Home, prev).is_some(), "layout path {prev} must stay recognized");
        }
    }
}
