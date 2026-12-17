//! Thin OS host driver over the `#![no_std]` sans-IO [`blaze_shell_config`] crate:
//! resolves `$XDG_CONFIG_HOME/blaze-shell/config.toml` (or `~/.config/blaze-shell/config.toml`),
//! writes the starter config on first launch, and hot-reloads on `(mtime, len)` change.

use core::cell::RefCell;
use std::collections::HashMap;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::UNIX_EPOCH;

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
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let (temp, mut file) = loop {
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let temp = path.with_file_name(format!(".config.toml.{}.{id}.tmp", std::process::id()));
        match fs::File::create_new(&temp) {
            Ok(file) => break (temp, file),
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {}
            Err(err) => return Err(err),
        }
    };
    let written = write(&mut file).and_then(|()| file.sync_all());
    drop(file);
    // Publish complete bytes in one step, leaving a concurrent creator's entry intact.
    let published = written.and_then(|()| match fs::hard_link(&temp, path) {
        Ok(()) => Ok(()),
        Err(err) if err.kind() == io::ErrorKind::AlreadyExists => Ok(()),
        Err(err) => Err(err),
    });
    match (published, fs::remove_file(&temp)) {
        (Err(err), Err(cleanup)) => Err(io::Error::new(
            err.kind(),
            format!("{err}; cannot remove {}: {cleanup}", temp.display()),
        )),
        (result, Ok(())) => result,
        (Ok(()), Err(cleanup)) => Err(cleanup),
    }
}

/// Load `~/.config/blaze-shell/config.toml` into `Alloc::global()`, cached thread-locally by
/// `(path, mtime, len)` so edits hot-reload immediately with zero lock contention.
pub fn load_cached(home: &str) -> Rc<UserConfig<'static>> {
    struct CacheEntry {
        mtime_ns: u128,
        len: u64,
        cfg: Rc<UserConfig<'static>>,
    }
    thread_local! {
        static CACHE: RefCell<HashMap<PathBuf, CacheEntry>> = RefCell::new(HashMap::new());
    }

    let path = config_path(home);
    // A missing or relative HOME must never source command abbreviations from the cwd.
    if !path.is_absolute() {
        return Rc::new(UserConfig::empty_in(Alloc::global()));
    }
    let (mtime_ns, len) = match fs::metadata(&path).ok() {
        Some(m) => {
            let mt = m
                .modified()
                .ok()
                .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
                .map_or(0, |d| d.as_nanos());
            (mt, m.len())
        }
        None => (0, 0),
    };

    if let Some(hit) = CACHE.with(|c| {
        c.borrow()
            .get(&path)
            .filter(|e| e.mtime_ns == mtime_ns && e.len == len)
            .map(|e| Rc::clone(&e.cfg))
    }) {
        return hit;
    }

    let alloc = Alloc::global();
    const MAX_CONFIG_BYTES: u64 = 4 * 1024 * 1024;
    let parsed = match crate::prompt::read_text_limited(&path, MAX_CONFIG_BYTES) {
        Ok(s) => UserConfig::parse_in(&s, alloc),
        Err(err) => {
            if err.kind() != io::ErrorKind::NotFound {
                eprintln!("blaze-shell: cannot load {}: {err}", path.display());
            }
            UserConfig::empty_in(alloc)
        }
    };
    let rc = Rc::new(parsed);
    CACHE.with(|c| {
        let mut map = c.borrow_mut();
        if map.len() > 8 {
            map.clear();
        }
        map.insert(path, CacheEntry { mtime_ns, len, cfg: Rc::clone(&rc) });
    });
    rc
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_absolute_xdg_config_overrides_home() {
        let home = "/home/user";
        let xdg = std::env::current_dir().unwrap().join("xdg");
        assert_eq!(config_dir_from(home, Some(&xdg)), xdg.join("blaze-shell"));
        assert_eq!(config_dir_from(home, Some(Path::new("."))), config_dir_from(home, None));
        assert!(!config_dir_from("", Some(Path::new("."))).is_absolute());
    }

    #[test]
    fn starter_publishes_only_complete_bytes_and_loses_races_cleanly() -> io::Result<()> {
        let nanos = std::time::SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
        let dir = std::env::temp_dir().join(format!("blaze-publish-{}-{nanos}", std::process::id()));
        fs::create_dir(&dir)?;
        let path = dir.join("config.toml");
        let failed = publish_starter(&path, |file| {
            file.write_all(b"partial")?;
            assert!(!path.try_exists()?);
            Err(io::Error::from(io::ErrorKind::WriteZero))
        });
        assert_eq!(failed.unwrap_err().kind(), io::ErrorKind::WriteZero);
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
        let nanos = std::time::SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
        let dir = std::env::temp_dir().join(format!("blaze-starter-{}-{nanos}", std::process::id()));
        fs::create_dir(&dir)?;
        let path = dir.join("config.toml");
        write_starter(&path)?;
        assert_eq!(fs::read_to_string(&path)?, STARTER_CONFIG);
        fs::write(&path, "[editor]\nauto_popup = true\n")?;
        write_starter(&path)?;
        assert!(UserConfig::parse_in(&fs::read_to_string(&path)?, Alloc::global()).auto_popup);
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
