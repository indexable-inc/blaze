//! The folders above the start folder (std.md, "Folders above the start folder"):
//! [`Fs::ancestors`] hands out an [`Ancestor`] per folder, nearest first, up to the granted
//! top. An ancestor is read-only by its type: it has `stat`, `read_all` and `list`, and the
//! name it reads by, blaze-core's [`blaze_core::Above`], is taken by `Effect::Above` alone, which
//! reads. No `Dir`, `File` or write effect can name a file above the start, and the only way to
//! make an `Above` is [`blaze_core::Ancestors::above`] on the driver's own answer, which refuses a
//! step past the granted top and a name that walks back down into the start.

use alloc::{string::String, vec::Vec};
use core::fmt;

use blaze_core::{Above, AboveOp, AboveRefused, Ancestors, Done, Effect, FileName};
use blaze_mem::Frame;
use blaze_own::Vec as OwnVec;

use super::{Fs, Meta};
use crate::{Plant, Stopped, cx::Cx, io::Io, mem::Bytes, path::Path};

/// One folder above the start folder, from [`Fs::ancestors`]: read-only.
#[derive(Clone)] // clone: authority held, refcounts
pub struct Ancestor {
    io: Io,
    ancestors: Ancestors,
    up: u8,
}

/// How a call on the folders above the start failed: what it read and why.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub struct AncestorError {
    /// The folder or file, as `..` steps from the start folder (`../../Cargo.toml`); no steps
    /// and no path for the ask of the folders themselves.
    pub path: AboveShown,
    pub kind: AncestorKind,
}

/// A name above the start folder as `..` steps from it: `up` steps, then `path` beneath that
/// folder. Shown as `../../Cargo.toml`; spelled when shown, so an error holds no text.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error's name, a refcount
pub struct AboveShown {
    pub up: u8,
    pub path: Option<Path>,
}

impl AboveShown {
    /// The folders above, asked of all at once.
    pub const FOLDERS: AboveShown = AboveShown { up: 0, path: None };

    fn is_folders(&self) -> bool {
        self.up == 0 && self.path.is_none()
    }
}

impl fmt::Display for AboveShown {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for at in 0..self.up {
            f.write_str(if at == 0 { ".." } else { "/.." })?;
        }
        if let Some(path) = &self.path {
            write!(f, "/{}", path.as_str())?;
        }
        Ok(())
    }
}

#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub enum AncestorKind {
    /// No such name: a step past the granted top, or one back down into the start.
    Refused(AboveRefused),
    /// Not there.
    NotFound,
    /// A file was asked to be listed, or a folder read.
    NotADirectory,
    IsADirectory,
    Stopped(Stopped),
    /// The driver said this (blaze-core's `IoError` text, the Effect/Done boundary).
    Driver(String),
    /// The driver answered `asked` with another kind of answer.
    Answered { asked: &'static str },
    /// The driver listed a name that is no relative path.
    NotAPath { name: FileName },
    /// The frame refused room for `asked` entries.
    OutOfMemory { asked: usize },
}

impl fmt::Display for AncestorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.path.is_folders() {
            f.write_str("the folders above the start folder")?;
        } else {
            write!(f, "{}", self.path)?;
        }
        match &self.kind {
            AncestorKind::Refused(why) => write!(f, ": {why}"),
            AncestorKind::NotFound => f.write_str(": not there"),
            AncestorKind::NotADirectory => f.write_str(": not a folder"),
            AncestorKind::IsADirectory => f.write_str(": a folder, not a file"),
            AncestorKind::Stopped(stopped) => write!(f, ": {stopped}"),
            AncestorKind::Driver(said) => write!(f, ": {said}"),
            AncestorKind::Answered { asked } => write!(f, ": the driver answered {asked} with another kind of answer"),
            AncestorKind::NotAPath { name } => write!(f, ": the driver listed {name:?}, which is no relative path"),
            AncestorKind::OutOfMemory { asked } => write!(f, ": the frame refused room for {asked} entries"),
        }
    }
}

impl core::error::Error for AncestorError {}

impl Fs {
    /// The folders above the start folder, nearest first, up to the granted top (std.md,
    /// "Folders above the start folder"): the filesystem's root for a command, none for a
    /// program launched with a run spec. Asked of the driver here, once per call; nothing of
    /// it is read at start.
    pub fn ancestors(&self, cx: &Cx) -> Result<Vec<Ancestor>, AncestorError> {
        let ancestors = self.asked(cx)?;
        // clone: authority held, refcounts.
        Ok((1..=ancestors.depth()).map(|up| Ancestor { io: self.io.clone(), ancestors: ancestors.clone(), up }).collect())
    }

    /// [`Fs::ancestors`] in `frame`: the folders above, nearest first, up to the granted top.
    pub fn ancestors_in<'a>(&self, cx: &Cx, frame: &'a Frame) -> Result<OwnVec<Ancestor, &'a Frame>, AncestorError> {
        let ancestors = self.asked(cx)?;
        let depth = usize::from(ancestors.depth());
        let mut found = OwnVec::new_in(frame);
        found
            .try_reserve_exact(depth)
            .map_err(|_| AncestorError { path: AboveShown::FOLDERS, kind: AncestorKind::OutOfMemory { asked: depth } })?;
        for up in 1..=ancestors.depth() {
            // clone: authority held, refcounts.
            found.push(Ancestor { io: self.io.clone(), ancestors: ancestors.clone(), up });
        }
        Ok(found)
    }

    /// The one folder `up` above the start folder: [`AboveRefused::PastTop`] past the granted
    /// top, [`AboveRefused::Root`] for 0.
    pub fn ancestor(&self, cx: &Cx, up: u8) -> Result<Ancestor, AncestorError> {
        let ancestors = self.asked(cx)?;
        ancestors
            .above(up, None)
            .map_err(|why| AncestorError { path: AboveShown { up, path: None }, kind: AncestorKind::Refused(why) })?;
        // clone: authority held, a refcount.
        Ok(Ancestor { io: self.io.clone(), ancestors, up })
    }

    /// The driver's answer: the folders above, cut to the granted top.
    fn asked(&self, cx: &Cx) -> Result<Ancestors, AncestorError> {
        let io = &self.io;
        let most = match io.plant() {
            Plant::AncestorsUnbounded => u8::MAX,
            _ => io.above_most(),
        };
        let failed = |kind| AncestorError { path: AboveShown::FOLDERS, kind };
        match io.call(cx, |tag| Effect::Ancestors { most, tag }).map_err(|it| failed(AncestorKind::Stopped(it)))? {
            Done::Ancestors(ancestors) => Ok(ancestors),
            Done::Failed(error) => Err(failed(AncestorKind::Driver(error.0))),
            _ => Err(failed(AncestorKind::Answered { asked: "Ancestors" })),
        }
    }
}

impl Ancestor {
    /// How many folders above the start folder.
    pub fn up(&self) -> u8 {
        self.up
    }

    /// The name, in this folder, of the folder on the way down to the start.
    pub fn toward(&self) -> &str {
        let up = core::num::NonZeroU8::new(self.up).expect("an ancestor is at least one up");
        self.ancestors.toward(up).expect("made within the answered depth")
    }

    /// The name of `path` beneath this folder, or of the folder itself.
    fn name(&self, path: Option<&Path>) -> Result<Above, AncestorError> {
        // clone: the name, a refcount.
        self.ancestors.above(self.up, path.map(|it| it.name().clone())).map_err(|why| AncestorError {
            path: self.shown(path),
            kind: AncestorKind::Refused(why),
        })
    }

    fn shown(&self, path: Option<&Path>) -> AboveShown {
        // clone: the path, a refcount.
        AboveShown { up: self.up, path: path.cloned() }
    }

    fn read(&self, cx: &Cx, op: AboveOp, path: Option<&Path>) -> Result<Done, AncestorError> {
        let name = self.name(path)?;
        let failed = |kind| AncestorError { path: self.shown(path), kind };
        match self.io.call(cx, |tag| Effect::Above { op, name, tag }).map_err(|it| failed(AncestorKind::Stopped(it)))? {
            Done::Failed(error) => Err(failed(AncestorKind::Driver(error.0))),
            done => Ok(done),
        }
    }

    /// What is at `path` beneath this folder, or `None`.
    pub fn stat(&self, cx: &Cx, path: &Path) -> Result<Option<Meta>, AncestorError> {
        match self.read(cx, AboveOp::Stat, Some(path))? {
            Done::Stat(meta) => Ok(meta.as_ref().map(Meta::of)),
            _ => Err(AncestorError { path: self.shown(Some(path)), kind: AncestorKind::Answered { asked: "Above Stat" } }),
        }
    }

    /// The whole file at `path` beneath this folder added to `into`; how many bytes it added.
    pub fn read_all(&self, cx: &Cx, path: &Path, into: &mut Bytes<'_>) -> Result<usize, AncestorError> {
        let failed = |kind| AncestorError { path: self.shown(Some(path)), kind };
        match self.stat(cx, path)? {
            None => return Err(failed(AncestorKind::NotFound)),
            Some(Meta { dir: true, .. }) => return Err(failed(AncestorKind::IsADirectory)),
            Some(_) => {}
        }
        match self.read(cx, AboveOp::Read, Some(path))? {
            Done::Read(bytes) => {
                into.try_extend(&bytes).map_err(|it| failed(AncestorKind::Stopped(it)))?;
                Ok(bytes.len())
            }
            _ => Err(failed(AncestorKind::Answered { asked: "Above Read" })),
        }
    }

    /// The names directly in this folder, sorted, each with its [`Meta`]. The folder on the
    /// way down to the start is among them, as a folder; reading beneath it is refused.
    pub fn list<'a>(&self, cx: &Cx, frame: &'a Frame) -> Result<OwnVec<(Path, Meta), &'a Frame>, AncestorError> {
        let failed = |kind| AncestorError { path: self.shown(None), kind };
        let listed = match self.read(cx, AboveOp::List, None)? {
            Done::Listed(listed) => listed,
            _ => return Err(failed(AncestorKind::Answered { asked: "Above List" })),
        };
        let mut found = OwnVec::new_in(frame);
        found
            .try_reserve_exact(listed.len())
            .map_err(|_| failed(AncestorKind::OutOfMemory { asked: listed.len() }))?;
        for (name, meta) in &listed {
            // clone: the name, a refcount.
            let path = Path::new(name.as_str()).map_err(|_| failed(AncestorKind::NotAPath { name: name.clone() }))?;
            found.push((path, Meta::of(meta)));
        }
        Ok(found)
    }
}

impl fmt::Debug for Ancestor {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Ancestor({})", self.shown(None))
    }
}
