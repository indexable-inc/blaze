//! One app at a time: the running app listens on `$HARNESS_HOME/native.sock`; a second launch hands it one line (`focus`
//! or `select <session id>`) and exits.
//!
//! The asks ([`Ask`]: their line and its reading) are a core; [`claim`], [`serve`] and [`release`] are a driver over
//! Unix sockets and a thread (std's `os::unix::net` and `thread` until bstd's `Net` and `Scope` reach the app: a stated
//! gap).
use blaze_own::FixedString;
use blaze_text::{Put, Show, Writes};
use core::time::Duration;
use std::io::{ErrorKind, Read, Write};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::PathBuf;

/// The socket under the daemon's home `harness_home` (`Config::harness_home`).
#[must_use]
pub fn path(harness_home: &str) -> PathBuf {
    PathBuf::from(harness_home).join("native.sock")
}

/// What a launch asks of the running app.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Ask {
    Focus,
    Select(u64),
}

/// The longest line an ask is (`select ` and a `u64`, and the newline), and the most a reader takes of one.
const LINE_MOST: usize = 32;

impl Ask {
    /// The ask's one line, newline included.
    fn line(self) -> FixedString<LINE_MOST> {
        let mut out = FixedString::new();
        match self {
            Ask::Focus => out.str("focus\n"),
            Ask::Select(id) => out.str("select ").int(id).byte(b'\n'),
        };
        out
    }

    fn parse(s: &str) -> Option<Self> {
        let s = s.trim();
        if s == "focus" {
            return Some(Ask::Focus);
        }
        s.strip_prefix("select ").and_then(|id| id.trim().parse().ok()).map(Ask::Select)
    }
}

/// `HARNESS_NATIVE_SELECT` (`s12` or `12`) as the config read it: the session to show.
#[must_use]
pub fn select(config: &crate::config::Config) -> Option<u64> {
    let v = config.get(crate::config::Var::Select)?.trim();
    v.strip_prefix('s').unwrap_or(v).parse().ok()
}

/// What [`claim`] could not do, and at which path.
pub enum SingleError {
    /// The daemon's home could not be made.
    Home { at: PathBuf, why: std::io::Error },
    /// The socket could not be bound (anything but another app holding it).
    Bind { at: PathBuf, why: std::io::Error },
    /// A socket no app listens on could not be removed to take its place.
    Stale { at: PathBuf, why: std::io::Error },
}

impl Show for SingleError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let (what, at, why) = match self {
            SingleError::Home { at, why } => ("making the home ", at, why),
            SingleError::Bind { at, why } => ("binding ", at, why),
            SingleError::Stale { at, why } => ("removing the stale socket ", at, why),
        };
        out.str("single instance: ").str(what).str(&at.to_string_lossy()).str(": ");
        blaze_text::PutDisplay::put_display(out, why);
    }
}

impl core::fmt::Display for SingleError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

/// Become the one app under `harness_home`: the listener, or `None` when another app took `ask`.
pub fn claim(harness_home: &str, ask: Ask) -> Result<Option<UnixListener>, SingleError> {
    let p = path(harness_home);
    std::fs::create_dir_all(harness_home)
        .map_err(|why| SingleError::Home { at: PathBuf::from(harness_home), why })?;
    match UnixListener::bind(&p) {
        Ok(l) => return Ok(Some(l)),
        Err(e) if e.kind() == ErrorKind::AddrInUse => {}
        Err(why) => return Err(SingleError::Bind { at: p, why }),
    }
    if let Ok(mut s) = UnixStream::connect(&p) {
        let _ = s.set_write_timeout(Some(Duration::from_secs(2)));
        if s.write_all(ask.line().as_str().as_bytes()).is_ok() {
            return Ok(None);
        }
    }
    // Nobody listens: a socket left by an app that died. Take its place.
    if let Err(why) = std::fs::remove_file(&p) {
        return Err(SingleError::Stale { at: p, why });
    }
    UnixListener::bind(&p).map(Some).map_err(|why| SingleError::Bind { at: p, why })
}

/// Hand each launch's ask to `on` (called on the listener's thread).
pub fn serve(l: UnixListener, on: impl Fn(Ask) + Send + 'static) {
    if let Err(e) = std::thread::Builder::new()
        .name("harness-single".into())
        .spawn(move || {
            for s in l.incoming().flatten() {
                let mut s = s;
                let _ = s.set_read_timeout(Some(Duration::from_secs(2)));
                // One line, read into a fixed buffer: an ask is at most `LINE_MOST` bytes.
                let mut buf = [0u8; LINE_MOST];
                let mut got = 0;
                while got < buf.len() {
                    match s.read(&mut buf[got..]) {
                        Ok(0) | Err(_) => break,
                        Ok(n) => got += n,
                    }
                }
                if let Some(a) = core::str::from_utf8(&buf[..got]).ok().and_then(Ask::parse) {
                    on(a);
                }
            }
        })
    {
        eprintln!("harness-native: starting the single-instance listener: {e}");
    }
}

/// The socket under `harness_home` goes with the app.
pub fn release(harness_home: &str) {
    let _ = std::fs::remove_file(path(harness_home));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_ask_reads_back_from_its_line() {
        for ask in [Ask::Focus, Ask::Select(0), Ask::Select(u64::MAX)] {
            assert!(Ask::parse(ask.line().as_str()) == Some(ask));
        }
        assert!(Ask::parse("select s12").is_none());
    }
}
