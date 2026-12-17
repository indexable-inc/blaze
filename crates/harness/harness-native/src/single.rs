//! One app at a time: the running app listens on `$HARNESS_HOME/native.sock`; a second launch hands it one line (`focus`
//! or `select <session id>`) and exits.
//!
//! The asks ([`Ask`]: their line and its reading) are a core; [`claim`], [`serve`] and [`Socket`] are a driver over
//! Unix sockets and a thread (std's `os::unix::net` and `thread` until bstd's `Net` and `Scope` reach the app: a stated
//! gap).
use blaze_own::FixedString;
use blaze_text::{Put, Show, Writes};
use core::time::Duration;
use std::io::{ErrorKind, Read, Write};
use std::os::unix::fs::{FileTypeExt, MetadataExt};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};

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
    /// The existing app could not receive the ask.
    Relay { at: PathBuf, why: std::io::Error },
    /// A socket no app listens on could not be removed to take its place.
    Stale { at: PathBuf, why: std::io::Error },
}

impl Show for SingleError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let (what, at, why) = match self {
            SingleError::Home { at, why } => ("making the home ", at, why),
            SingleError::Bind { at, why } => ("binding ", at, why),
            SingleError::Relay { at, why } => ("contacting the app at ", at, why),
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

/// Capture the name at bind time, before daemon startup can delay the listener thread.
pub struct Listener(UnixListener, Socket);

/// Become the one app under `harness_home`: the listener, or `None` when another app took `ask`.
pub fn claim(harness_home: &str, ask: Ask) -> Result<Option<Listener>, SingleError> {
    let p = path(harness_home);
    std::fs::create_dir_all(harness_home)
        .map_err(|why| SingleError::Home { at: PathBuf::from(harness_home), why })?;
    let listener = match UnixListener::bind(&p) {
        Ok(l) => l,
        Err(e) if e.kind() == ErrorKind::AddrInUse => {
            let identity = socket_id(&p).map_err(|why| SingleError::Bind { at: p.clone(), why })?;
            match UnixStream::connect(&p) {
                Ok(mut s) => {
                    s.set_write_timeout(Some(Duration::from_secs(2)))
                        .and_then(|()| s.write_all(ask.line().as_str().as_bytes()))
                        .map_err(|why| SingleError::Relay { at: p, why })?;
                    return Ok(None);
                }
                Err(e) if e.kind() == ErrorKind::ConnectionRefused => {}
                Err(why) => return Err(SingleError::Relay { at: p, why }),
            }
            remove_socket(&p, identity).map_err(|why| SingleError::Stale { at: p.clone(), why })?;
            UnixListener::bind(&p).map_err(|why| SingleError::Bind { at: p.clone(), why })?
        }
        Err(why) => return Err(SingleError::Bind { at: p, why }),
    };
    let identity = socket_id(&p).map_err(|why| SingleError::Bind { at: p.clone(), why })?;
    Ok(Some(Listener(listener, Socket { path: p, identity })))
}

/// Only the app that started the listener gets a cleanup guard.
pub struct Socket {
    path: PathBuf,
    identity: (u64, u64),
}

fn socket_id(path: &Path) -> std::io::Result<(u64, u64)> {
    let m = std::fs::symlink_metadata(path)?;
    if !m.file_type().is_socket() {
        return Err(std::io::Error::other("native.sock is not a Unix socket"));
    }
    Ok((m.dev(), m.ino()))
}

fn remove_socket(path: &Path, identity: (u64, u64)) -> std::io::Result<()> {
    if socket_id(path)? != identity {
        return Err(std::io::Error::other("native.sock changed ownership"));
    }
    std::fs::remove_file(path)
}

impl Drop for Socket {
    fn drop(&mut self) {
        if let Err(e) = remove_socket(&self.path, self.identity) {
            eprintln!("harness-native: releasing {}: {e}", self.path.display());
        }
    }
}

/// Hand each launch's ask to `on` (called on the listener's thread).
pub fn serve(Listener(l, socket): Listener, on: impl Fn(Ask) + Send + 'static) -> Option<Socket> {
    if let Err(e) = std::thread::Builder::new()
        .name("harness-single".into())
        .spawn(move || {
            'clients: for next in l.incoming() {
                let mut s = match next {
                    Ok(s) => s,
                    Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                    Err(e) => {
                        eprintln!("harness-native: accepting a launch request: {e}");
                        std::thread::sleep(Duration::from_millis(100));
                        continue;
                    }
                };
                if let Err(e) = s.set_read_timeout(Some(Duration::from_secs(2))) {
                    eprintln!("harness-native: setting the launch request timeout: {e}");
                    continue;
                }
                // One line, read into a fixed buffer: an ask is at most `LINE_MOST` bytes.
                let mut buf = [0u8; LINE_MOST];
                let mut got = 0;
                while got < buf.len() {
                    let Some(tail) = buf.get_mut(got..) else {
                        eprintln!("harness-native: launch request exceeded its buffer");
                        continue 'clients;
                    };
                    match s.read(tail) {
                        Ok(0) => continue 'clients,
                        Ok(n) => got += n,
                        Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                        Err(e) => {
                            eprintln!("harness-native: reading a launch request: {e}");
                            continue 'clients;
                        }
                    }
                    if buf.get(..got).is_some_and(|line| line.contains(&b'\n')) {
                        break;
                    }
                }
                let Some(line) = buf.get(..got).filter(|line| line.ends_with(b"\n")) else {
                    eprintln!("harness-native: incomplete launch request");
                    continue;
                };
                match core::str::from_utf8(line) {
                    Ok(text) => match Ask::parse(text) {
                        Some(a) => on(a),
                        None => eprintln!("harness-native: invalid launch request"),
                    },
                    Err(e) => eprintln!("harness-native: invalid launch request encoding: {e}"),
                }
            }
        })
    {
        eprintln!("harness-native: starting the single-instance listener: {e}");
        return None;
    }
    Some(socket)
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
