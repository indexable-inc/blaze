//! The import: a machine over a [`CFrontEnd`] that answers its asks by probing each search
//! folder in turn (each probe a read of the list, present or absent), then writes the record,
//! seals the read list and keys both; and [`import`], the one function the expansion side calls.
//!
//! The expansion side's whole use (step 3):
//! 1. Parse the call ([`crate::grammar::parse`]) and compute its [`RequestKey`].
//! 2. Look the request key up in the store: a read list there whose [`ReadsView::first_change`]
//!    is `None` names the record under its [`ImportKey`]; no front end runs.
//!    (The store and that lookup are the expansion side's; this crate opens no store.)
//! 3. Otherwise call [`import`] with the pinned front end and the expansion's [`Files`] (its
//!    recorder of reads, which keeps the expansion's own read cells too), and store the record
//!    and the read list under their keys.
//! 4. [`crate::render::render`] the record for the request: Rust text for the expansion to lex,
//!    and the findings to report at the call.
//!
//! [`ReadsView::first_change`]: crate::key::ReadsView::first_change

use blaze_own::planted::NoPlant;
use blaze_own::{Alloc, DropWith, replace_linear, take_option};
use blaze_own::cap::{String, Vec};

use crate::canon::encode;
use crate::front::{CFrontEnd, FileNo, FrontEffect, FrontError, FrontFault, FrontInput, FrontState};
use crate::grammar::Request;
use crate::key::{CDialect, CTarget, ImportKey, KeyInputs, ReadList, ReadsBuilder, ReadsError, RequestKey};
use crate::model::{FloatKind, ModelError, TypeId, tag};
use crate::place::{Place, RelPath, Root};
use crate::render::{RenderError, Rendered, render};
use crate::{at, narrow};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ImportState {
    /// A probe of one place is out ([`ImportEffect::Read`]).
    Probing,
    /// The front end is working with no ask out: step with [`ImportEvent::Tick`].
    Waiting,
    Done,
    Failed,
}

/// What the import asks its driver for: the bytes at one place, or that nothing is there.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ImportEffect<'m> {
    Read { place: Place<'m> },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ImportEvent<'e> {
    /// The probed place holds `text`.
    Present { text: &'e [u8] },
    /// Nothing is at the probed place.
    Absent,
    /// Time passed (for a front end that works between asks, and for deadlines).
    Tick,
}

/// Why an import stopped.
pub enum ImportError<'a> {
    /// The front end stopped: in the header at `place` (`None`: before any, or the request as a
    /// whole), at byte `at`, for `fault`.
    Front { place: Option<(Root, String)>, at: u32, fault: FrontFault, alloc: Alloc<'a> },
    /// A place answered two ways in one import.
    Reads(ReadsError),
    /// The front end's model is not one the record takes.
    Model(ModelError),
    /// Stepped in a state that takes no event.
    OutOfState { state: ImportState },
    /// The driver's deadline for the front end passed (rule 18).
    Deadline,
    /// The rendering refused the record.
    Render(RenderError),
}

impl core::fmt::Debug for ImportError<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Front { place, at, fault, .. } => f
                .debug_struct("Front")
                .field("place", &place.as_ref().map(|(root, path)| (root, path.as_str())))
                .field("at", at)
                .field("fault", fault)
                .finish(),
            Self::Reads(error) => f.debug_tuple("Reads").field(error).finish(),
            Self::Model(error) => f.debug_tuple("Model").field(error).finish(),
            Self::OutOfState { state } => f.debug_struct("OutOfState").field("state", state).finish(),
            Self::Deadline => f.write_str("Deadline"),
            Self::Render(error) => f.debug_tuple("Render").field(error).finish(),
        }
    }
}

impl Drop for ImportError<'_> {
    fn drop(&mut self) {
        if let Self::Front { place, alloc, .. } = self {
            if let Some((_, path)) = take_option(place) {
                path.drop_with(*alloc);
            }
        }
    }
}

/// What an import is made from.
#[blaze::args]
pub struct ImportOpts<'r, F> {
    pub front: F,
    pub request: &'r Request<'r>,
    pub target: CTarget<'r>,
    pub dialect: CDialect,
    /// The digest of the toolchain the front end is.
    pub toolchain: blaze_ids::ContentId,
    pub now: u64,
    pub alloc: Alloc<'r>,
}

/// What an import makes: the declaration record and its read list (handed back together, rule
/// 76), and both keys.
pub struct Imported<'a> {
    pub request_key: RequestKey,
    pub key: ImportKey,
    pub record: crate::RecordBytes<'a>,
    pub reads: ReadList<'a>,
}

/// The import machine (D170 C5).
pub struct Import<'a, F> {
    state: ImportState,
    front: Option<F>,
    request_key: RequestKey,
    abi: crate::CAbi,
    reads: Option<ReadsBuilder<'a>>,
    /// The probe out: its place's text, its root, and which folder of the ask's search it is.
    probe: String,
    probe_root: Root,
    dir: usize,
    /// The places of the files answered, by [`FileNo`]: their roots and text ranges in `opened`.
    opened: String,
    opened_at: Vec<(Root, u32, u32)>,
    done: Option<Imported<'a>>,
    alloc: Alloc<'a>,
}

impl<F> Drop for Import<'_, F> {
    fn drop(&mut self) {
        replace_linear(&mut self.probe, String::new()).drop_with(self.alloc);
        replace_linear(&mut self.opened, String::new()).drop_with(self.alloc);
        with alloc = self.alloc {
            self.opened_at.clear_and_free();
        }
    }
}

impl<'a, #[blaze::linear] F: CFrontEnd<'a>> Import<'a, F> {
    pub fn new(opts: ImportOpts<'a, F>) -> Result<Import<'a, F>, ImportError<'a>> {
        if !opts.target.abi.is_valid() {
            return Err(ImportError::Model(ModelError::TargetMismatch { ty: None }));
        }
        let request_key = RequestKey::of(KeyInputs {
            request: opts.request,
            target: opts.target,
            dialect: opts.dialect,
            toolchain: opts.toolchain,
        });
        let mut front = opts.front;
        let begun = front.step(opts.now, FrontInput::Begin { request: opts.request, target: opts.target, dialect: opts.dialect });
        let mut import = Import {
            state: ImportState::Waiting,
            front: Some(front),
            request_key,
            abi: opts.target.abi,
            reads: Some(ReadsBuilder::new(opts.alloc)),
            probe: String::new(),
            probe_root: Root::Package,
            dir: 0,
            opened: String::new(),
            opened_at: Vec::new(),
            done: None,
            alloc: opts.alloc,
        };
        if let Err(e) = begun {
            return Err(import.front_error(e));
        }
        import.after_front()?;
        Ok(import)
    }

    pub fn state(&self) -> ImportState {
        self.state
    }

    pub fn next_effect(&self) -> Option<ImportEffect<'_>> {
        match self.state {
            ImportState::Probing => {
                let Ok(path) = RelPath::new(self.probe.as_str()) else { return None };
                Some(ImportEffect::Read { place: Place { root: self.probe_root, path } })
            }
            ImportState::Waiting | ImportState::Done | ImportState::Failed => None,
        }
    }

    pub fn next_deadline(&self) -> Option<u64> {
        self.front.as_ref().and_then(|f| f.next_deadline())
    }

    pub fn step(&mut self, now: u64, event: ImportEvent<'_>) -> Result<(), ImportError<'a>> {
        let result = self.advance(now, event);
        if result.is_err() {
            self.state = ImportState::Failed;
        }
        result
    }

    fn advance(&mut self, now: u64, event: ImportEvent<'_>) -> Result<(), ImportError<'a>> {
        match (self.state, event) {
            (ImportState::Probing, ImportEvent::Present { text }) => {
                let path = RelPath::new(self.probe.as_str()).map_err(|error| ImportError::Front {
                    place: None, at: 0, fault: FrontFault::Path(error), alloc: self.alloc,
                })?;
                let place = Place { root: self.probe_root, path };
                self.reads.as_mut().ok_or(ImportError::OutOfState { state: self.state })?
                    .push(place, Some(text)).map_err(ImportError::Reads)?;
                let file = FileNo(narrow(self.opened_at.len()).ok_or(ImportError::Reads(ReadsError::TooMany))?);
                let start = narrow(self.opened.len()).ok_or(ImportError::Reads(ReadsError::TooMany))?;
                let end = self.opened.len().checked_add(path.as_str().len()).and_then(narrow)
                    .ok_or(ImportError::Reads(ReadsError::TooMany))?;
                with alloc = self.alloc { self.opened.push_str(path.as_str()); }
                with alloc = self.alloc { self.opened_at.push((place.root, start, end)); }
                // The field, not `front_mut`: `place` borrows the probe's text beside it.
                let stepped = self.front.as_mut().ok_or(ImportError::OutOfState { state: self.state })?
                    .step(now, FrontInput::File { file, place, text });
                self.stepped(stepped)
            }
            (ImportState::Probing, ImportEvent::Absent) => {
                let path = RelPath::new(self.probe.as_str()).map_err(|error| ImportError::Front {
                    place: None, at: 0, fault: FrontFault::Path(error), alloc: self.alloc,
                })?;
                let place = Place { root: self.probe_root, path };
                self.reads.as_mut().ok_or(ImportError::OutOfState { state: self.state })?
                    .push(place, None).map_err(ImportError::Reads)?;
                self.dir = self.dir.checked_add(1).ok_or(ImportError::Reads(ReadsError::TooMany))?;
                if self.probe_next()? {
                    return Ok(());
                }
                let stepped = self.front_mut()?.step(now, FrontInput::Missing);
                self.stepped(stepped)
            }
            (ImportState::Waiting | ImportState::Probing, ImportEvent::Tick) => {
                if self.next_deadline().is_some_and(|d| now >= d) || self.state == ImportState::Waiting {
                    // Empty searches yield to the driver between Missing replies.
                    let waiting = self.state == ImportState::Waiting;
                    let front = self.front_mut()?;
                    let input = if front.state() == FrontState::Reading && waiting {
                        FrontInput::Missing
                    } else {
                        FrontInput::Tick
                    };
                    let stepped = front.step(now, input);
                    return self.stepped(stepped);
                }
                Ok(())
            }
            (ImportState::Done | ImportState::Failed, ImportEvent::Tick | ImportEvent::Present { .. } | ImportEvent::Absent)
            | (ImportState::Waiting, ImportEvent::Present { .. } | ImportEvent::Absent) => {
                Err(ImportError::OutOfState { state: self.state })
            }
        }
    }

    /// What the import made, once [`ImportState::Done`].
    pub fn finish(mut self) -> Result<Imported<'a>, ImportError<'a>> {
        if self.state != ImportState::Done {
            return Err(ImportError::OutOfState { state: self.state });
        }
        take_option(&mut self.done).ok_or(ImportError::OutOfState { state: self.state })
    }

    fn front_mut(&mut self) -> Result<&mut F, ImportError<'a>> {
        self.front.as_mut().ok_or(ImportError::OutOfState { state: self.state })
    }

    fn stepped(&mut self, stepped: Result<(), FrontError>) -> Result<(), ImportError<'a>> {
        if let Err(e) = stepped {
            return Err(self.front_error(e));
        }
        self.after_front()
    }

    fn front_error(&mut self, e: FrontError) -> ImportError<'a> {
        self.state = ImportState::Failed;
        let place = e.file.and_then(|f| self.opened_at.get(at(f.0))).and_then(|&(root, start, end)| {
            let path = self.opened.as_str().get(at(start)..at(end))?;
            let text = with alloc = self.alloc { String::from_str(path) };
            Some((root, text))
        });
        ImportError::Front { alloc: self.alloc, place, at: e.at, fault: e.fault }
    }

    /// Starts the probe of folder `self.dir` of the front end's ask; `false` when the search has
    /// no such folder.
    fn probe_next(&mut self) -> Result<bool, ImportError<'a>> {
        let front = self.front.as_ref().ok_or(ImportError::OutOfState { state: self.state })?;
        let Some(FrontEffect::Read { name, search }) = front.next_effect() else {
            return Err(self.front_error(FrontError {
                file: None, at: 0, fault: FrontFault::OutOfState { state: FrontState::Reading },
            }));
        };
        let Some(dir) = search.get(self.dir) else {
            return Ok(false);
        };
        with alloc = self.alloc { dir.join(name, &mut self.probe); }
        if let Err(error) = RelPath::new(self.probe.as_str()) {
            return Err(self.front_error(FrontError { file: None, at: 0, fault: FrontFault::Path(error) }));
        }
        self.probe_root = dir.root;
        self.state = ImportState::Probing;
        Ok(true)
    }

    /// After the front end was stepped: probe its new ask, wait for it, or finish.
    fn after_front(&mut self) -> Result<(), ImportError<'a>> {
        let state = self.front.as_ref().ok_or(ImportError::OutOfState { state: self.state })?.state();
        match state {
            FrontState::Reading => {
                self.dir = 0;
                if !self.probe_next()? {
                    // Return control even for an unbounded sequence of empty
                    // searches. The next drive step can enforce its deadline.
                    self.state = ImportState::Waiting;
                }
                Ok(())
            }
            FrontState::Working => {
                self.state = ImportState::Waiting;
                Ok(())
            }
            FrontState::Failed | FrontState::Begin => {
                Err(self.front_error(FrontError { file: None, at: 0, fault: FrontFault::OutOfState { state } }))
            }
            FrontState::Done => {
                let front = take_option(&mut self.front).ok_or(ImportError::OutOfState { state: self.state })?;
                let decls = match front.finish() {
                    Ok(decls) => decls,
                    Err(e) => return Err(self.front_error(e)),
                };
                validate_target(&decls, &self.abi).map_err(ImportError::Model)?;
                let record = with alloc = self.alloc { encode(&decls, NoPlant) }.map_err(|e| {
                    self.state = ImportState::Failed;
                    ImportError::Model(e)
                })?;
                let reads = take_option(&mut self.reads).ok_or(ImportError::OutOfState { state: self.state })?.seal().map_err(|e| {
                    self.state = ImportState::Failed;
                    ImportError::Reads(e)
                })?;
                let key = ImportKey::of(self.request_key, &reads);
                let imported = Imported { request_key: self.request_key, key, record, reads };
                if self.done.is_some() {
                    return Err(ImportError::OutOfState { state: self.state });
                }
                self.done = Some(imported);
                self.state = ImportState::Done;
                Ok(())
            }
        }
    }
}

/// Bind the provider's layout to the ABI in the request key before publishing any bytes.
fn validate_target(decls: &crate::DeclsBuilder<'_>, abi: &crate::CAbi) -> Result<(), ModelError> {
    if decls.abi() != crate::abi_row(abi) {
        return Err(ModelError::TargetMismatch { ty: None });
    }
    for (index, row) in decls.types.iter().enumerate() {
        let valid = match row.kind {
            tag::BOOL => row.scalar() == Some(abi.bool_),
            tag::INT => row.integer_kind(abi.char_signed).and_then(|kind| abi.integer(kind))
                .is_some_and(|scalar| row.scalar() == Some(scalar)),
            tag::FLOAT => match FloatKind::from_byte(row.extra) {
                Some(FloatKind::Float) => row.scalar() == Some(abi.float),
                Some(FloatKind::Double) => row.scalar() == Some(abi.double),
                Some(FloatKind::LongDouble) => row.scalar() == Some(abi.long_double),
                Some(FloatKind::Float16) => row.scalar().is_some_and(|s| s.size == 2),
                Some(FloatKind::Float128) => row.scalar().is_some_and(|s| s.size == 16),
                None => false,
            },
            _ => true, // Other type tags carry no target scalar dimensions.
        };
        if !valid {
            return Err(ModelError::TargetMismatch { ty: narrow(index).map(TypeId) });
        }
    }
    Ok(())
}

/// The driver's side of an import: the bytes at a place (`None` for nothing there), and the
/// time. The expansion's implementation is its recorder of reads over the package and the
/// toolchain's shelf; a test's is a map.
pub trait Files {
    fn read(&mut self, place: Place<'_>) -> Option<&[u8]>;
    fn now(&mut self) -> u64;
}

/// An import rendered: what the expansion side takes.
pub struct Expansion<'a> {
    pub imported: Imported<'a>,
    pub rendered: Rendered<'a>,
}

/// The import of `request` by `front`, its reads answered by `files`, rendered: the one function
/// the expansion side calls when no stored record holds (see the module's text). `deadline` is
/// the latest `files.now()` the front end may run to.
pub fn import<'a, #[blaze::linear] F: CFrontEnd<'a>>(
    opts: ImportOpts<'a, F>,
    files: &mut impl Files,
    deadline: u64,
) -> Result<Expansion<'a>, ImportError<'a>> {
    let (request, alloc) = (opts.request, opts.alloc);
    let mut machine = Import::new(opts)?;
    loop {
        let now = files.now();
        if now > deadline {
            return Err(ImportError::Deadline);
        }
        match machine.state() {
            ImportState::Done => break,
            ImportState::Failed => return Err(ImportError::OutOfState { state: ImportState::Failed }),
            ImportState::Waiting => machine.step(now, ImportEvent::Tick)?,
            ImportState::Probing => {
                let Some(ImportEffect::Read { place }) = machine.next_effect() else {
                    return Err(ImportError::OutOfState { state: ImportState::Probing });
                };
                // The answer borrows `files`, not the machine, so it can step it.
                match files.read(place) {
                    Some(bytes) => machine.step(now, ImportEvent::Present { text: bytes })?,
                    None => machine.step(now, ImportEvent::Absent)?,
                }
            }
        }
    }
    let imported = machine.finish()?;
    // No unit yet: the expansion side does not hand the import its site, so `UnitKey::of` has
    // no input to be computed from here; bodies and header-local variables are findings.
    let rendered = with alloc = alloc { render(imported.record.as_slice(), request, None) }.map_err(ImportError::Render)?;
    Ok(Expansion { imported, rendered })
}
