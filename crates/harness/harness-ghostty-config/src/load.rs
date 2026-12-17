//! Reading a config as a machine over bytes: [`Load::next_effect`] names the file it wants,
//! the driver reads it and hands the bytes (or that it is not there) to [`Load::step`], and
//! [`Load::finish`] gives the [`Config`] and what was wrong with it.
//!
//! The order is Ghostty's: the config files in turn (every one that exists, later winning),
//! each file's `config-file` includes after its own lines (`?path` optional), then the
//! override files as a second layer; then for each layer, its theme's colours (`theme =
//! dark:X,light:Y` or one name: a rooted or `~/` path, or a name looked up in each theme
//! directory in turn) go down first and the layer's own colour keys over them. Later lines win.
#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, HostPath};
use blaze_text::{Put, Show, Writes};
use bstd::safety::IntNarrowExt;

use crate::OwnedVec;
use crate::config::{Colors, Config, Layer, Name, PathBytes, Sources, expand, join_in};

/// Includes nest at most this deep (a file including itself stops here).
pub const MAX_INCLUDE_DEPTH: u8 = 8;
// Depth alone permits exponential fan-out when a file includes itself repeatedly.
const MAX_INCLUDES: usize = 1024;
pub(crate) const MAX_CONFIG_BYTES: u32 = 8 * 1024 * 1024;

/// What the machine asks the driver for.
pub enum Need<'l> {
    /// The whole file at this path, or that it is not there (or cannot be read).
    Read(&'l HostPath),
}

/// The driver's answer to [`Need::Read`].
pub enum Event<'b> {
    /// The file's bytes; `None`: it is not there or could not be read.
    Read(Option<&'b [u8]>),
}

/// What was wrong with the config: reading goes on past each, and the driver shows them.
pub enum Warning<'a> {
    /// A `config-file` (not `?optional`) that is not there.
    MissingInclude { from: PathBytes<'a>, path: PathBytes<'a> },
    /// An include past [`MAX_INCLUDE_DEPTH`], not read.
    IncludeTooDeep { from: PathBytes<'a>, path: PathBytes<'a> },
    /// A file that is not UTF-8, read as if it were not there.
    NotText { path: PathBytes<'a> },
    /// A theme name found in none of the places looked.
    ThemeNotFound { name: Name<'a> },
}

impl Show for Warning<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        // A fn, not a closure: a closure's inferred return cannot borrow from its argument.
        fn path<'p>(p: &'p PathBytes<'_>) -> &'p HostPath {
            HostPath::from_bytes(p.as_slice())
        }
        match self {
            Warning::MissingInclude { from, path: p } => {
                out.str("harness-ghostty-config: ").show(path(from)).str(": config-file ").show(path(p)).str(" not found");
            }
            Warning::IncludeTooDeep { from, path: p } => {
                out.str("harness-ghostty-config: ")
                    .show(path(from))
                    .str(": config-file ")
                    .show(path(p))
                    .str(" not read: includes nest deeper than ")
                    .int(MAX_INCLUDE_DEPTH);
            }
            Warning::NotText { path: p } => {
                out.str("harness-ghostty-config: ").show(path(p)).str(" is not UTF-8 text; not read");
            }
            Warning::ThemeNotFound { name } => {
                out.str("harness-ghostty-config: theme ").str(name.as_str()).str(" not found");
            }
        }
    }
}

/// Why loading stopped.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LoadError {
    TooManyIncludes,
    TooManyBytes,
    /// The allocator refused.
    Alloc(AllocFailure),
    /// [`Load::step`] was given a file nobody asked for.
    Unasked,
    /// [`Load::finish`] before [`Load::next_effect`] said there was nothing more to read.
    Unfinished,
}

impl From<AllocFailure> for LoadError {
    fn from(f: AllocFailure) -> LoadError {
        LoadError::Alloc(f)
    }
}

impl Show for LoadError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            LoadError::TooManyIncludes => {
                out.str("harness-ghostty-config: more than ").int(MAX_INCLUDES).str(" config-file directives");
            }
            LoadError::TooManyBytes => {
                out.str("harness-ghostty-config: config and themes exceed ").int(MAX_CONFIG_BYTES).str(" bytes");
            }
            LoadError::Alloc(f) => {
                out.str("harness-ghostty-config: the allocator refused while reading the config: ").debug(f);
            }
            LoadError::Unasked => {
                out.str("harness-ghostty-config: Load::step was handed a file it did not ask for");
            }
            LoadError::Unfinished => {
                out.str("harness-ghostty-config: Load::finish before every file was read");
            }
        }
    }
}

/// A loaded config and its warnings.
pub struct Loaded<'a> {
    pub config: Config<'a>,
    pub warnings: OwnedVec<'a, Warning<'a>>,
}

/// Why a file is read.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Why {
    /// One of a layer's own files.
    Layer,
    /// A `config-file` line's file.
    Include { optional: bool },
    /// One place a theme name may be.
    ThemeCandidate,
}

/// A file to read.
struct Wanted<'a> {
    path: PathBytes<'a>,
    depth: u8,
    why: Why,
    /// The file whose `config-file` line named it (empty for the others).
    from: PathBytes<'a>,
}

/// Where the machine is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    /// Reading layer `layer`'s files (0: the configs, 1: the overrides); `next` is the next one.
    Layers { layer: u8, next: usize },
    /// Layer `layer`'s theme half `half` (0: dark, 1: light), place `place` of its candidates.
    Themes { layer: u8, half: u8, place: usize },
    Done,
}

/// Reading a config, file by file.
pub struct Load<'s, 'a> {
    src: &'s Sources<'a>,
    state: State,
    /// Includes still to read, the next last.
    stack: OwnedVec<'a, Wanted<'a>>,
    includes_left: usize,
    bytes_left: u32,
    /// The file asked for and not yet answered.
    asked: Option<Wanted<'a>>,
    /// Whether any of the current layer's own files was there.
    layer_found: bool,
    layers: [Layer<'a>; 2],
    /// The theme being read, and whether its file was found.
    theme: Colors,
    theme_found: bool,
    config: Config<'a>,
    warnings: OwnedVec<'a, Warning<'a>>,
}

impl<'s, 'a> Load<'s, 'a> {
    #[must_use]
    pub fn new(src: &'s Sources<'a>, alloc: Alloc<'a>) -> Load<'s, 'a> {
        Load {
            src,
            state: State::Layers { layer: 0, next: 0 },
            stack: OwnedVec::new(alloc),
            includes_left: MAX_INCLUDES,
            bytes_left: MAX_CONFIG_BYTES,
            asked: None,
            layer_found: false,
            layers: [Layer::EMPTY, Layer::EMPTY],
            theme: Colors::UNSET,
            theme_found: false,
            config: Config::new_in(alloc),
            warnings: OwnedVec::new(alloc),
        }
    }

    /// The file to read next, `None` when everything is read ([`Load::finish`]).
    pub fn next_effect(&mut self) -> Result<Option<Need<'_>>, LoadError> {
        if self.asked.is_none() {
            self.advance()?;
        }
        Ok(self.asked.as_ref().map(|w| Need::Read(HostPath::from_bytes(w.path.as_slice()))))
    }

    /// The answer to the last [`Need::Read`].
    pub fn step(&mut self, event: Event<'_>) -> Result<(), LoadError> {
        let alloc = self.stack.alloc;
        let Event::Read(bytes) = event;
        let wanted = self.asked.take().ok_or(LoadError::Unasked)?;
        if let Some(data) = bytes {
            let len = data.len().try_u32().ok_or(LoadError::TooManyBytes)?;
            self.bytes_left = self.bytes_left.checked_sub(len).ok_or(LoadError::TooManyBytes)?;
        }
        let text = match bytes.map(core::str::from_utf8) {
            Some(Ok(text)) => Some(text),
            Some(Err(_)) => {
                let path = PathBytes::try_from_bytes(wanted.path.as_slice(), alloc)?;
                self.warn(Warning::NotText { path })?;
                None
            }
            None => None,
        };
        let Some(text) = text else {
            if wanted.why == (Why::Include { optional: false }) {
                let path = PathBytes::try_from_bytes(wanted.path.as_slice(), alloc)?;
                self.warn(Warning::MissingInclude { from: wanted.from, path })?;
            }
            return self.watch(wanted.path);
        };
        match wanted.why {
            Why::Layer => self.layer_found = true,
            Why::ThemeCandidate => self.theme_found = true,
            Why::Include { .. } => {}
        }
        // Includes load after the file that names them, in order: pushed last-first.
        let mut includes = OwnedVec::new(alloc);
        for line in text.lines() {
            let line = line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let Some((k, v)) = line.split_once('=') else { continue };
            let (k, v) = (k.trim(), v.trim());
            let v = v.strip_prefix('"').and_then(|s| s.strip_suffix('"')).unwrap_or(v);
            if k == "config-file" {
                self.includes_left = self.includes_left.checked_sub(1).ok_or(LoadError::TooManyIncludes)?;
                let (optional, p) = v.strip_prefix('?').map_or((false, v), |p| (true, p));
                let parent = HostPath::from_bytes(wanted.path.as_slice()).parent();
                let path = expand(p, parent, self.src.home.as_slice(), alloc)?;
                let from = PathBytes::try_from_bytes(wanted.path.as_slice(), alloc)?;
                includes.try_push(Wanted { path, depth: wanted.depth + 1, why: Why::Include { optional }, from })?;
            } else {
                self.line(k, v)?;
            }
        }
        while let Some(inc) = includes.values.pop() {
            if inc.depth > MAX_INCLUDE_DEPTH {
                self.warn(Warning::IncludeTooDeep { from: inc.from, path: inc.path })?;
                continue;
            }
            self.stack.try_push(inc)?;
        }
        self.watch(wanted.path)
    }

    /// The config, once [`Load::next_effect`] has said there is nothing more to read.
    pub fn finish(self) -> Result<Loaded<'a>, LoadError> {
        if self.state != State::Done || self.asked.is_some() {
            return Err(LoadError::Unfinished);
        }
        Ok(Loaded { config: self.config, warnings: self.warnings })
    }

    fn warn(&mut self, w: Warning<'a>) -> Result<(), LoadError> {
        self.warnings.try_push(w).map_err(LoadError::Alloc)
    }

    fn watch(&mut self, path: PathBytes<'a>) -> Result<(), LoadError> {
        self.config.watched.try_push(path).map_err(LoadError::Alloc)
    }

    /// One `key = value` line of the file being read.
    fn line(&mut self, k: &str, v: &str) -> Result<(), LoadError> {
        match self.state {
            State::Layers { layer, .. } => {
                let layer = self.layers.get_mut(usize::from(layer)).ok_or(LoadError::Unasked)?;
                self.config.apply(layer, k, v, self.stack.alloc)?;
            }
            State::Themes { .. } => {
                self.theme.set(k, v);
            }
            State::Done => return Err(LoadError::Unasked),
        }
        Ok(())
    }

    /// Picks the next file to ask for, or reaches [`State::Done`].
    fn advance(&mut self) -> Result<(), LoadError> {
        let alloc = self.stack.alloc;
        loop {
            if let Some(next) = self.stack.values.pop() {
                self.asked = Some(next);
                return Ok(());
            }
            match self.state {
                State::Layers { layer, next } => {
                    let files = if layer == 0 { &self.src.configs } else { &self.src.overrides };
                    if let Some(path) = files.as_slice().get(next) {
                        let path = PathBytes::try_from_bytes(path.as_slice(), alloc)?;
                        self.asked = Some(Wanted { path, depth: 0, why: Why::Layer, from: OwnedVec::new(alloc) });
                        self.state = State::Layers { layer, next: next + 1 };
                        return Ok(());
                    }
                    self.config.found |= self.layer_found;
                    self.layer_found = false;
                    self.state = if layer == 0 { State::Layers { layer: 1, next: 0 } } else { State::Themes { layer: 0, half: 0, place: 0 } };
                }
                State::Themes { layer, half, place } => {
                    if self.theme_found {
                        let out = if half == 0 { &mut self.config.dark } else { &mut self.config.light };
                        out.overlay(&self.theme);
                        self.theme = Colors::UNSET;
                        self.theme_found = false;
                        self.state = State::Themes { layer, half: half + 1, place: 0 };
                        continue;
                    }
                    let current = self.layers.get(usize::from(layer)).ok_or(LoadError::Unfinished)?;
                    if half == 2 {
                        let colors = current.colors;
                        self.config.dark.overlay(&colors);
                        self.config.light.overlay(&colors);
                        self.state = if layer == 0 { State::Themes { layer: 1, half: 0, place: 0 } } else { State::Done };
                        continue;
                    }
                    let name = match &current.theme {
                        Some((dark, light)) => if half == 0 { dark.as_ref() } else { light.as_ref() },
                        None => None,
                    };
                    let Some(name) = name else {
                        self.state = State::Themes { layer, half: half + 1, place: 0 };
                        continue;
                    };
                    let path = if name.as_str().starts_with('/') || name.as_str().starts_with("~/") {
                        if place == 0 { Some(expand(name.as_str(), None, self.src.home.as_slice(), alloc)?) } else { None }
                    } else {
                        match self.src.theme_dirs.as_slice().get(place) {
                            Some(dir) => Some(join_in(dir.as_slice(), name.as_str().as_bytes(), alloc)?),
                            None => None,
                        }
                    };
                    match path {
                        Some(path) => {
                            self.asked = Some(Wanted { path, depth: 0, why: Why::ThemeCandidate, from: OwnedVec::new(alloc) });
                            self.state = State::Themes { layer, half, place: place + 1 };
                            return Ok(());
                        }
                        None => {
                            let name = Name::try_new(name.as_str(), alloc)?;
                            self.warn(Warning::ThemeNotFound { name })?;
                            self.state = State::Themes { layer, half: half + 1, place: 0 };
                        }
                    }
                }
                State::Done => return Ok(()),
            }
        }
    }
}
