//! Thin OS host driver over the `#![no_std]` sans-IO [`blaze_shell_config`] crate:
//! resolves `$XDG_CONFIG_HOME/blaze-shell/config.toml` (or `~/.config/blaze-shell/config.toml`),
//! writes the starter config on first launch, and hot-reloads changed files.

use core::cell::RefCell;
use std::collections::HashMap;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::SystemTime;

use blaze_own::Alloc;
pub use blaze_shell_config::{
    AltScreenPlacement, CompletionSpecOverride, NamedDesc, STARTER_CONFIG, SymbolRule, UserConfig,
    symbol_cluster_count,
};

/// Resolve the user config directory (`$XDG_CONFIG_HOME/blaze-shell` or `<home>/.config/blaze-shell`).
pub fn config_dir(home: &str) -> PathBuf {
    config_dir_from(home, std::env::var_os("XDG_CONFIG_HOME").as_deref().map(Path::new))
}

fn config_dir_from(home: &str, xdg: Option<&Path>) -> PathBuf {
    if let Some(base) = xdg.filter(|p| p.is_absolute()) {
        return base.join("blaze-shell");
    }
    PathBuf::from(home).join(".config").join("blaze-shell")
}

/// Resolve the user config file path (`<config_dir>/config.toml`).
pub fn config_path(home: &str) -> PathBuf {
    config_dir(home).join("config.toml")
}

/// Ensure `~/.config/blaze-shell/config.toml` exists on first run (never overwrites existing config).
pub fn ensure_default_config(home: &str) -> PathBuf {
    let path = config_path(home);
    if path.is_absolute() {
        if let Err(err) = write_starter(&path) {
            eprintln!("blaze-shell: cannot initialize {}: {err}", path.display());
        }
    }
    path
}

fn write_starter(path: &Path) -> io::Result<()> {
    match fs::symlink_metadata(path) {
        Ok(_) => return Ok(()),
        Err(err) if err.kind() == io::ErrorKind::NotFound => {}
        Err(err) => return Err(err),
    }
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    publish_starter(path, |file| file.write_all(STARTER_CONFIG.as_bytes()))
}

fn publish_starter(
    path: &Path,
    write: impl FnOnce(&mut fs::File) -> io::Result<()>,
) -> io::Result<()> {
    // Leave a concurrent creator's entry intact.
    publish_file(path, Publication::Create, |file| {
        write(file)?;
        file.sync_all()
    })
}

pub(crate) fn replace_cache(path: &Path, bytes: &[u8]) -> io::Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    publish_file(path, Publication::Replace, |file| file.write_all(bytes))
}

enum Publication {
    Create,
    Replace,
}

fn publish_file(
    path: &Path,
    mode: Publication,
    write: impl FnOnce(&mut fs::File) -> io::Result<()>,
) -> io::Result<()> {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let (temp, mut file) = loop {
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let temp = path.with_file_name(format!(".blaze-shell.{}.{id}.tmp", std::process::id()));
        match fs::OpenOptions::new().write(true).create_new(true).open(&temp) {
            Ok(file) => break (temp, file),
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {}
            Err(err) => return Err(err),
        }
    };
    let written = write(&mut file);
    drop(file);
    let published = match (written, mode) {
        (Err(err), Publication::Create | Publication::Replace) => Err(err),
        (Ok(()), Publication::Create) => match fs::hard_link(&temp, path) {
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => Ok(()),
            result => result,
        },
        (Ok(()), Publication::Replace) => match fs::rename(&temp, path) {
            Ok(()) => return Ok(()),
            Err(err) => Err(err),
        },
    };
    match (published, fs::remove_file(&temp)) {
        (Err(err), Err(cleanup)) => Err(io::Error::new(
            err.kind(),
            format!("{err}; cannot remove {}: {cleanup}", temp.display()),
        )),
        (result, Ok(())) => result,
        (Ok(()), Err(cleanup)) => Err(cleanup),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct ConfigStamp {
    modified: SystemTime,
    len: u64,
    #[cfg(unix)]
    identity: (u64, u64, i64, i64),
}

fn config_stamp(path: &Path) -> io::Result<Option<ConfigStamp>> {
    #[cfg(unix)]
    use std::os::unix::fs::MetadataExt;

    let m = match fs::metadata(path) {
        Ok(m) => m,
        Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(err),
    };
    if !m.is_file() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "not a regular file"));
    }
    Ok(Some(ConfigStamp {
        modified: m.modified()?,
        len: m.len(),
        // Atomic saves can preserve both the modification time and length.
        #[cfg(unix)]
        identity: (m.dev(), m.ino(), m.ctime(), m.ctime_nsec()),
    }))
}

/// Cache each config thread-locally, retaining the last valid settings across failed edits.
pub fn load_cached(home: &str) -> Rc<UserConfig<'static>> {
    load_path(config_path(home))
}

fn load_path(path: PathBuf) -> Rc<UserConfig<'static>> {
    struct CacheEntry {
        stamp: Option<ConfigStamp>,
        cfg: Rc<UserConfig<'static>>,
    }
    thread_local! {
        static CACHE: RefCell<HashMap<PathBuf, CacheEntry>> = RefCell::new(HashMap::new());
    }

    // A missing or relative HOME must never source command abbreviations from the cwd.
    if !path.is_absolute() {
        return Rc::new(UserConfig::empty_in(Alloc::global()));
    }
    let alloc = Alloc::global();
    let last_valid = || {
        CACHE.with(|c| c.borrow().get(&path)
            .map(|entry| Rc::clone(&entry.cfg))
            .unwrap_or_else(|| Rc::new(UserConfig::empty_in(alloc))))
    };
    let read_failed = |err: io::Error| {
        let _ = writeln!(io::stderr(), "blaze-shell: cannot load {}: {err}", path.display());
        last_valid()
    };
    let stamp = match config_stamp(&path) {
        Ok(stamp) => stamp,
        Err(err) => return read_failed(err),
    };

    if let Some(hit) = CACHE.with(|c| {
        c.borrow()
            .get(&path)
            .filter(|e| e.stamp == stamp)
            .map(|e| Rc::clone(&e.cfg))
    }) {
        return hit;
    }

    const MAX_CONFIG_BYTES: u64 = 4 * 1024 * 1024;
    let rc = match stamp {
        None => Rc::new(UserConfig::empty_in(alloc)),
        Some(before) => {
            let s = match crate::prompt::read_text_limited(&path, MAX_CONFIG_BYTES) {
                Ok(s) => s,
                Err(err) => return read_failed(err),
            };
            // Retry on the next redraw if a concurrent save invalidated this read.
            match config_stamp(&path) {
                Ok(after) if after == stamp && u64::try_from(s.len()) == Ok(before.len) => {}
                Ok(_) => return read_failed(io::Error::new(
                    io::ErrorKind::Interrupted, "config changed while reading",
                )),
                Err(err) => return read_failed(err),
            }
            match UserConfig::parse_in(&s, alloc) {
                Ok(cfg) => Rc::new(cfg),
                Err(error) => {
                    let _ = writeln!(io::stderr(), "blaze-shell: cannot parse {}: {}", path.display(), error.display(&s));
                    // A refused allocation may succeed on the next redraw without
                    // a file edit. Only cache failures tied to the file contents.
                    if let blaze_shell_config::ParseFailure::Memory(blaze_own::AllocFailure::Refused { .. }) = error.what {
                        return last_valid();
                    }
                    last_valid()
                }
            }
        }
    };
    CACHE.with(|c| {
        let mut map = c.borrow_mut();
        if map.len() > 8 {
            map.clear();
        }
        map.insert(path, CacheEntry { stamp, cfg: Rc::clone(&rc) });
    });
    rc
}

#[cfg(test)]
mod tests {
    use super::{
        Alloc, Path, STARTER_CONFIG, SystemTime, UserConfig, Write, config_dir_from, fs, io,
        publish_starter, write_starter,
    };
    #[cfg(unix)]
    use super::{Publication, Rc, load_path, publish_file};
    use std::time::UNIX_EPOCH;

    #[cfg(unix)]
    #[test]
    fn reload_recovers_from_bad_edit_with_same_size_and_mtime() -> io::Result<()> {
        let nanos = SystemTime::now().duration_since(UNIX_EPOCH).map_err(io::Error::other)?.as_nanos();
        let dir = std::env::temp_dir().join(format!("blaze-reload-{}-{nanos}", std::process::id()));
        fs::create_dir(&dir)?;
        let path = dir.join("config.toml");
        fs::write(&path, "[editor]\nauto_popup = true\n")?;
        let original = load_path(path.clone());
        assert!(original.auto_popup);
        // Use a whole second so setting the same mtime survives Unix timestamp rounding.
        let mtime = UNIX_EPOCH + std::time::Duration::from_secs(1_700_000_000);
        let mut file = fs::File::create(&path)?;
        file.write_all(b"[editor]\nauto_popup = [oops\n")?;
        file.set_modified(mtime)?;
        drop(file);
        let bad = fs::metadata(&path)?;
        assert!(Rc::ptr_eq(&load_path(path.clone()), &original));
        publish_file(&path, Publication::Replace, |file| {
            file.write_all(b"[editor]\nauto_popup = false\n")?;
            file.set_modified(mtime)
        })?;
        let saved = fs::metadata(&path)?;
        assert_eq!(saved.len(), bad.len());
        assert_eq!(saved.modified()?, bad.modified()?);
        assert!(!load_path(path.clone()).auto_popup);
        fs::remove_file(path)?;
        fs::remove_dir(dir)
    }

    #[test]
    fn only_absolute_xdg_config_overrides_home() -> io::Result<()> {
        let home = "/home/user";
        let xdg = std::env::current_dir()?.join("xdg");
        assert_eq!(config_dir_from(home, Some(&xdg)), xdg.join("blaze-shell"));
        assert_eq!(config_dir_from(home, Some(Path::new("."))), config_dir_from(home, None));
        assert!(!config_dir_from("", Some(Path::new("."))).is_absolute());
        Ok(())
    }

    #[test]
    fn starter_publishes_only_complete_bytes_and_loses_races_cleanly() -> io::Result<()> {
        let nanos = SystemTime::now().duration_since(UNIX_EPOCH).map_err(io::Error::other)?.as_nanos();
        let dir = std::env::temp_dir().join(format!("blaze-publish-{}-{nanos}", std::process::id()));
        fs::create_dir(&dir)?;
        let path = dir.join("config.toml");
        let failed = publish_starter(&path, |file| {
            file.write_all(b"partial")?;
            assert!(!path.try_exists()?);
            Err(io::Error::from(io::ErrorKind::WriteZero))
        });
        let Err(error) = failed else { panic!("partial config write succeeded") };
        assert_eq!(error.kind(), io::ErrorKind::WriteZero);
        assert!(fs::read_dir(&dir)?.next().is_none());
        publish_starter(&path, |file| {
            file.write_all(STARTER_CONFIG.as_bytes())?;
            fs::File::create_new(&path)?.write_all(b"# concurrent edit")
        })?;
        assert_eq!(fs::read_to_string(&path)?, "# concurrent edit");
        fs::remove_file(path)?;
        fs::remove_dir(dir)
    }

    #[test]
    fn starter_never_replaces_a_user_config() -> io::Result<()> {
        let nanos = SystemTime::now().duration_since(UNIX_EPOCH).map_err(io::Error::other)?.as_nanos();
        let dir = std::env::temp_dir().join(format!("blaze-starter-{}-{nanos}", std::process::id()));
        fs::create_dir(&dir)?;
        let path = dir.join("config.toml");
        write_starter(&path)?;
        assert_eq!(fs::read_to_string(&path)?, STARTER_CONFIG);
        fs::write(&path, "[editor]\nauto_popup = true\n")?;
        write_starter(&path)?;
        assert!(UserConfig::parse_in(&fs::read_to_string(&path)?, Alloc::global())
            .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?.auto_popup);
        fs::remove_file(&path)?;
        #[cfg(unix)]
        {
            // A dangling config link passes an exists() check but is still an existing entry.
            let target = std::env::current_dir()?.join(&dir).join("missing.toml");
            std::os::unix::fs::symlink(&target, &path)?;
            write_starter(&path)?;
            assert!(!target.try_exists()?);
            fs::remove_file(&path)?;
        }
        fs::remove_dir(dir)
    }
}
