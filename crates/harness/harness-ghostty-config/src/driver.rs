//! Driver over std's file system, environment, threads and clock, and CoreFoundation's
//! preferences: it reads the files [`crate::load::Load`] asks for, stats what a config watched,
//! reads `$HOME` and friends into [`Places`], runs the watch thread and asks macOS for its
//! appearance. It decides nothing: what to read, in what order, and what changed are the core's.
//!
//! The environment comes from the caller's `bstd::env::Env` grant ([`places_from`],
//! [`Live::from_env`], [`watch_from`], [`Appearance::from_grant`]). The forms that read std's
//! environment in place ([`EnvPlaces::read`], [`Live::new`], [`watch`], [`Appearance::from_env`])
//! stay for the callers outside this crate until they hand the grant down
//! (`tools/switches.txt`), then go.
//!
//! The file system, the watch thread and its clock stay on std: bstd's `Fs` has no
//! canonicalisation and no modification time of a host path (its `Meta::stamp` compares
//! versions of one name under a granted root), and no thread is spawned through bstd from a
//! caller with no `Cx` (the report lists them as signatures).

use blaze_own::{Alloc, AllocFailure, HostPath, SharedAlloc};
use blaze_text::{Put, PutDisplay, Show, Shown, Writes};
use bstd::env::{Env, EnvVar};

use crate::OwnedVec;
use crate::config::{Cadence, Config, Forced, Places, Sources};
use crate::load::{Event, Load, LoadError, Loaded, Need};

/// A variable of the environment this crate reads.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Var {
    Home,
    XdgConfigHome,
    HarnessHome,
    GhosttyResourcesDir,
    /// `HARNESS_NATIVE_APPEARANCE`: `light` or `dark` forces the appearance.
    NativeAppearance,
}

impl Var {
    const fn env_var(self) -> EnvVar<'static> {
        const HOME: EnvVar<'static> = EnvVar::const_new("HOME");
        const XDG_CONFIG_HOME: EnvVar<'static> = EnvVar::const_new("XDG_CONFIG_HOME");
        const HARNESS_HOME: EnvVar<'static> = EnvVar::const_new("HARNESS_HOME");
        const GHOSTTY_RESOURCES_DIR: EnvVar<'static> = EnvVar::const_new("GHOSTTY_RESOURCES_DIR");
        const HARNESS_NATIVE_APPEARANCE: EnvVar<'static> = EnvVar::const_new("HARNESS_NATIVE_APPEARANCE");

        match self {
            Var::Home => HOME,
            Var::XdgConfigHome => XDG_CONFIG_HOME,
            Var::HarnessHome => HARNESS_HOME,
            Var::GhosttyResourcesDir => GHOSTTY_RESOURCES_DIR,
            Var::NativeAppearance => HARNESS_NATIVE_APPEARANCE,
        }
    }

    /// The variable's name in the environment.
    #[must_use]
    pub const fn name(self) -> &'static str {
        self.env_var().as_str()
    }

    /// Its value in `env` as the host spells it, `None` when unset; [`EnvError::NotAllowed`]
    /// when `env` was narrowed away from it.
    fn read(self, env: &Env) -> Result<Option<&[u8]>, EnvError> {
        let name = self.env_var().to_var_name();
        match env.get_os(&name) {
            Ok(value) => Ok(value.map(blaze_own::OsStr::as_bytes)),
            Err(_) => Err(EnvError::NotAllowed { var: self }),
        }
    }
}

/// Why the environment gave no places.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum EnvError {
    /// `$HOME` is not set: `~/` and Ghostty's places have no meaning.
    NoHome,
    /// The caller's `Env` grant may not read `var`.
    NotAllowed { var: Var },
}

/// [`Places`] from the caller's `Env` grant: `$HOME` (not empty), `$XDG_CONFIG_HOME` (when not
/// empty), `$HARNESS_HOME`, `$GHOSTTY_RESOURCES_DIR`, each borrowed from `env`.
pub fn places_from(env: &Env) -> Result<Places<'_>, EnvError> {
    let home = Var::Home.read(env)?.filter(|h| !h.is_empty()).ok_or(EnvError::NoHome)?;
    Ok(Places {
        home,
        xdg_config_home: Var::XdgConfigHome.read(env)?.filter(|v| !v.is_empty()),
        harness_home: Var::HarnessHome.read(env)?,
        ghostty_resources_dir: Var::GhosttyResourcesDir.read(env)?,
    })
}

/// Ghostty's own places on this machine, from the caller's `Env` grant.
pub fn standard_sources_from<'a>(env: &Env, alloc: Alloc<'a>) -> Result<Sources<'a>, LiveError> {
    let places = places_from(env).map_err(LiveError::Env)?;
    Ok(Sources::standard(&places, alloc)?)
}

/// Why the live config stopped.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LiveError {
    Env(EnvError),
    Load(LoadError),
    Alloc(AllocFailure),
}

impl From<LoadError> for LiveError {
    fn from(e: LoadError) -> LiveError {
        LiveError::Load(e)
    }
}

impl From<AllocFailure> for LiveError {
    fn from(f: AllocFailure) -> LiveError {
        LiveError::Alloc(f)
    }
}

impl Show for LiveError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            LiveError::Env(EnvError::NoHome) => {
                out.str("harness-ghostty-config: $HOME is not set, so Ghostty's config has no place");
            }
            LiveError::Env(EnvError::NotAllowed { var }) => {
                out.str("harness-ghostty-config: the environment grant may not read $").str(var.name());
            }
            LiveError::Load(e) => {
                out.show(e);
            }
            LiveError::Alloc(f) => {
                out.str("harness-ghostty-config: the allocator refused: ").debug(f);
            }
        }
    }
}

/// The environment's values [`Places`] borrows, read once.
pub struct EnvPlaces {
    home: std::ffi::OsString,
    xdg_config_home: Option<std::ffi::OsString>,
    harness_home: Option<std::ffi::OsString>,
    ghostty_resources_dir: Option<std::ffi::OsString>,
}

impl EnvPlaces {
    /// `$HOME`, `$XDG_CONFIG_HOME` (when not empty), `$HARNESS_HOME`, `$GHOSTTY_RESOURCES_DIR`.
    pub fn read() -> Result<EnvPlaces, EnvError> {
        let home = std::env::var_os(Var::Home.name()).filter(|h| !h.is_empty()).ok_or(EnvError::NoHome)?;
        Ok(EnvPlaces {
            home,
            xdg_config_home: std::env::var_os(Var::XdgConfigHome.name()).filter(|v| !v.is_empty()),
            harness_home: std::env::var_os(Var::HarnessHome.name()),
            ghostty_resources_dir: std::env::var_os(Var::GhosttyResourcesDir.name()),
        })
    }

    #[must_use]
    pub fn places(&self) -> Places<'_> {
        fn b(v: &std::ffi::OsStr) -> &[u8] {
            v.as_encoded_bytes()
        }
        Places {
            home: b(&self.home),
            xdg_config_home: self.xdg_config_home.as_deref().map(b),
            harness_home: self.harness_home.as_deref().map(b),
            ghostty_resources_dir: self.ghostty_resources_dir.as_deref().map(b),
        }
    }
}

/// Ghostty's own places on this machine, from the environment.
pub fn standard_sources(alloc: Alloc<'_>) -> Result<Sources<'_>, LiveError> {
    let env = EnvPlaces::read().map_err(LiveError::Env)?;
    Ok(Sources::standard(&env.places(), alloc)?)
}

fn host(path: &HostPath) -> &std::path::Path {
    use std::os::unix::ffi::OsStrExt;
    std::path::Path::new(std::ffi::OsStr::from_bytes(path.as_bytes()))
}

/// Reads every file `src` names and its includes and themes; prints each warning to stderr.
pub fn load<'a>(src: &Sources<'a>, alloc: Alloc<'a>) -> Result<Config<'a>, LiveError> {
    use std::io::{Read, Write};

    let mut machine = Load::new(src, alloc);
    let max = u64::from(crate::load::MAX_CONFIG_BYTES);
    while let Some(Need::Read(path)) = machine.next_effect()? {
        // Missing candidates are routine. Preserve Ghostty's skip semantics for
        // unreadable files, but report why an existing layer was skipped.
        // One extra byte lets the machine reject an oversized file without parsing a prefix.
        let bytes = match std::fs::File::open(host(path)).and_then(|file| {
            let mut data = std::vec::Vec::new();
            file.take(max + 1).read_to_end(&mut data)?;
            Ok(data)
        }) {
            Ok(bytes) => Some(bytes),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => {
                // A closed stderr must not prevent loading the remaining layers.
                let _ = writeln!(std::io::stderr(), "harness-ghostty-config: cannot read {}: {e}", host(path).display());
                None
            }
        };
        machine.step(Event::Read(bytes.as_deref()))?;
    }
    let Loaded { config, warnings } = machine.finish()?;
    for w in warnings.as_slice() {
        let _ = writeln!(std::io::stderr(), "{}", Shown(w));
    }
    Ok(config)
}

/// What a watched file looked like: where its links led, when it changed and how long it was.
#[derive(PartialEq, Eq)]
pub struct Stat<'a> {
    real: OwnedVec<'a, u8>,
    modified: std::time::SystemTime,
    len: u64,
}

/// Each watched file's [`Stat`], `None` where it is not there.
type Prints<'a> = OwnedVec<'a, Option<Stat<'a>>>;

fn prints<'a>(config: &Config<'a>, alloc: Alloc<'a>) -> Result<Prints<'a>, AllocFailure> {
    use std::os::unix::ffi::OsStrExt;
    let mut out = OwnedVec::new(alloc);
    with alloc = alloc { out.values.try_reserve_exact(config.watched.as_slice().len().min(1024)) }?;
    for p in config.watched() {
        let stat = match std::fs::canonicalize(host(p)) {
            Ok(real) => match std::fs::metadata(&real).and_then(|m| Ok((m.modified()?, m.len()))) {
                Ok((modified, len)) => {
                    let real = OwnedVec::try_from_bytes(real.as_os_str().as_bytes(), alloc)?;
                    Some(Stat { real, modified, len })
                }
                Err(_) => None,
            },
            Err(_) => None,
        };
        out.try_push(stat)?;
    }
    Ok(out)
}

/// The config, re-read when a file it read (or looked for) changed. Checks at most every
/// [`Cadence::CONFIG`].
pub struct Live<'a> {
    config: Config<'a>,
    src: Sources<'a>,
    prints: Prints<'a>,
    cadence: Cadence,
}

impl<'a> Live<'a> {
    /// The config from Ghostty's standard places, read from std's environment in place. The
    /// old form of [`Live::from_env`]: goes when its callers hand down their `Env` grant.
    pub fn new(alloc: Alloc<'a>) -> Result<Live<'a>, LiveError> {
        Live::with(standard_sources(alloc)?, alloc)
    }

    /// The config from Ghostty's standard places, found through the caller's `Env` grant.
    pub fn from_env(env: &Env, alloc: Alloc<'a>) -> Result<Live<'a>, LiveError> {
        Live::with(standard_sources_from(env, alloc)?, alloc)
    }

    pub fn with(src: Sources<'a>, alloc: Alloc<'a>) -> Result<Live<'a>, LiveError> {
        let config = load(&src, alloc)?;
        let prints = prints(&config, alloc)?;
        Ok(Live { config, src, prints, cadence: Cadence::CONFIG })
    }

    #[must_use]
    pub fn config(&self) -> &Config<'a> {
        &self.config
    }

    /// Re-read when a watched file changed since the last read; true when the config is now
    /// different. `now_ns`: the caller's clock, for the cadence.
    pub fn poll(&mut self, now_ns: u64) -> Result<bool, LiveError> {
        if !self.cadence.due(now_ns) {
            return Ok(false);
        }
        let alloc = self.prints.alloc;
        if prints(&self.config, alloc)? == self.prints {
            return Ok(false);
        }
        let config = load(&self.src, alloc)?;
        self.prints = prints(&config, alloc)?;
        let changed = config != self.config;
        self.config = config;
        Ok(changed)
    }
}

/// What the watch thread says.
pub enum Watched {
    /// The config read from Ghostty's places changed.
    Changed,
    /// The thread stopped: it could not read the environment, or a load failed.
    Stopped(LiveError),
}

/// Why the watch thread did not start.
pub enum WatchError {
    Spawn(std::io::Error),
}

impl Show for WatchError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            WatchError::Spawn(e) => {
                out.str("harness-ghostty-config: the watch thread did not start: ").put_display(e);
            }
        }
    }
}

/// Calls `on` (on a thread of its own, checking once a second) whenever the config read from
/// Ghostty's places changes: an idle window wakes to re-read it. The thread's config lives in
/// `alloc`, which may cross threads.
///
/// Reads std's environment in place: the old form of [`watch_from`], which goes when its
/// callers hand down their `Env` grant.
pub fn watch(alloc: SharedAlloc<'static>, on: impl FnMut(Watched) + Send + 'static) -> Result<(), WatchError> {
    watch_live(alloc, Live::new, on)
}

/// [`watch`], with Ghostty's places found through the caller's `Env` grant, which the thread
/// takes.
pub fn watch_from(env: Env, alloc: SharedAlloc<'static>, on: impl FnMut(Watched) + Send + 'static) -> Result<(), WatchError> {
    watch_live(alloc, move |alloc| Live::from_env(&env, alloc), on)
}

/// The watch thread: `make` reads the first config on it, in the thread's `alloc`.
fn watch_live(
    alloc: SharedAlloc<'static>,
    make: impl FnOnce(Alloc<'static>) -> Result<Live<'static>, LiveError> + Send + 'static,
    mut on: impl FnMut(Watched) + Send + 'static,
) -> Result<(), WatchError> {
    let spawned = std::thread::Builder::new().name("ghostty-config-watch".into()).spawn(move || {
        let alloc = alloc.local();
        let origin = std::time::Instant::now();
        let mut live = match make(alloc) {
            Ok(live) => live,
            Err(e) => return on(Watched::Stopped(e)),
        };
        loop {
            std::thread::sleep(core::time::Duration::from_secs(1));
            let now_ns = u64::try_from(origin.elapsed().as_nanos()).unwrap_or(u64::MAX);
            match live.poll(now_ns) {
                Ok(true) => on(Watched::Changed),
                Ok(false) => {}
                Err(e) => return on(Watched::Stopped(e)),
            }
        }
    });
    spawned.map(drop).map_err(WatchError::Spawn)
}

/// Why the system appearance could not be read.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum AppearanceError {
    /// Only macOS provides the system preference this driver reads.
    #[cfg(not(target_os = "macos"))]
    Unsupported,
    /// The global preferences domain could not be synchronized.
    Synchronize,
    /// CoreFoundation would not make the `AppleInterfaceStyle` key string.
    KeyString,
}

impl Show for AppearanceError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            #[cfg(not(target_os = "macos"))]
            AppearanceError::Unsupported => {
                out.str("system appearance requires macOS. Set HARNESS_NATIVE_APPEARANCE to light or dark");
            }
            AppearanceError::Synchronize => {
                out.str("the system appearance: CoreFoundation could not synchronize global preferences");
            }
            AppearanceError::KeyString => {
                out.str("the system appearance: CoreFoundation would not make the AppleInterfaceStyle key string");
            }
        }
    }
}

/// The system appearance, asked at most every [`Cadence::APPEARANCE`]:
/// `HARNESS_NATIVE_APPEARANCE=light|dark` when set, else macOS's `AppleInterfaceStyle` (read
/// through CFPreferences, synchronised).
pub struct Appearance {
    forced: Forced,
    cadence: Cadence,
    last: Result<bool, AppearanceError>,
}

impl Appearance {
    /// Reads `HARNESS_NATIVE_APPEARANCE` once, from std's environment in place: the old form of
    /// [`Appearance::from_grant`], which goes when its callers hand down their `Env` grant.
    #[must_use]
    pub fn from_env() -> Appearance {
        let v = std::env::var_os(Var::NativeAppearance.name());
        Appearance::new(Forced::from_var(v.as_deref().map(std::ffi::OsStr::as_encoded_bytes)))
    }

    /// Reads `HARNESS_NATIVE_APPEARANCE` once, through the caller's `Env` grant.
    pub fn from_grant(env: &Env) -> Result<Appearance, EnvError> {
        Ok(Appearance::new(Forced::from_var(Var::NativeAppearance.read(env)?)))
    }

    #[must_use]
    pub fn new(forced: Forced) -> Appearance {
        Appearance { forced, cadence: Cadence::APPEARANCE, last: Ok(true) }
    }

    /// Whether the appearance is dark at `now_ns` (the caller's clock).
    pub fn dark(&mut self, now_ns: u64) -> Result<bool, AppearanceError> {
        match self.forced {
            Forced::Light => return Ok(false),
            Forced::Dark => return Ok(true),
            Forced::System => {}
        }
        if self.cadence.due(now_ns) {
            #[cfg(target_os = "macos")]
            {
                self.last = mac::interface_style_dark();
            }
            #[cfg(not(target_os = "macos"))]
            {
                self.last = Err(AppearanceError::Unsupported);
            }
        }
        self.last
    }
}

/// Driver over CoreFoundation's preferences.
#[cfg(target_os = "macos")]
mod mac {
    use core::ffi::{c_char, c_void};

    use super::AppearanceError;

    type CFStringRef = *const c_void;
    // SAFETY: CFPreferences.h and CFString.h use opaque object pointers, pointer-sized
    // CFIndex/CFTypeID, UInt32 string encodings and unsigned-byte Boolean on macOS.
    #[link(name = "CoreFoundation", kind = "framework")]
    unsafe extern "C" {
        static kCFPreferencesAnyApplication: CFStringRef;
        static kCFPreferencesCurrentUser: CFStringRef;
        static kCFPreferencesAnyHost: CFStringRef;
        fn CFStringCreateWithCString(alloc: *const c_void, s: *const c_char, enc: u32) -> CFStringRef;
        fn CFStringGetCString(s: CFStringRef, buf: *mut c_char, len: isize, enc: u32) -> u8;
        fn CFStringGetLength(s: CFStringRef) -> isize;
        fn CFGetTypeID(v: *const c_void) -> usize;
        fn CFStringGetTypeID() -> usize;
        fn CFPreferencesCopyValue(key: CFStringRef, app: CFStringRef, user: CFStringRef, host: CFStringRef) -> *const c_void;
        fn CFPreferencesSynchronize(app: CFStringRef, user: CFStringRef, host: CFStringRef) -> u8;
        fn CFRelease(v: *const c_void);
    }
    const UTF8: u32 = 0x0800_0100;

    use bstd::safety::ScopeGuard;

    /// True when the global `AppleInterfaceStyle` is "Dark", false when it is unset (light) or
    /// anything else.
    pub fn interface_style_dark() -> Result<bool, AppearanceError> {
        // SAFETY: CoreFoundation exports non-null, immortal domain constants. Only
        // the explicit-domain APIs accept AnyApplication (CFPreferences.h).
        // The key uses the default allocator and a static NUL-terminated C string.
        // Both guards outlive all uses. Short-circuiting checks the copied object's
        // type before string operations and conversion success before comparing
        // bytes. The exclusive buffer's capacity includes the terminating NUL.
        unsafe {
            let any = kCFPreferencesAnyApplication;
            let user = kCFPreferencesCurrentUser;
            let host = kCFPreferencesAnyHost;
            if CFPreferencesSynchronize(any, user, host) == 0 {
                return Err(AppearanceError::Synchronize);
            }
            let key = CFStringCreateWithCString(core::ptr::null(), c"AppleInterfaceStyle".as_ptr(), UTF8);
            if key.is_null() {
                return Err(AppearanceError::KeyString);
            }
            // Each non-null Create/Copy result owns one reference until scope exit.
            let key = ScopeGuard::new(key, |p| CFRelease(p));
            let v = CFPreferencesCopyValue(*key, any, user, host);
            if v.is_null() {
                return Ok(false);
            }
            let value = ScopeGuard::new(v, |p| CFRelease(p));
            let mut buf = [0u8; 5];
            let capacity = isize::try_from(buf.len()).unwrap_or(0);
            Ok(CFGetTypeID(*value) == CFStringGetTypeID()
                && CFStringGetLength(*value) == 4
                && CFStringGetCString(*value, buf.as_mut_ptr().cast(), capacity, UTF8) != 0
                && &buf == b"Dark\0")
        }
    }
}
