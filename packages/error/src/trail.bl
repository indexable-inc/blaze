//! Append-only context. Every edge points backwards, so a reverse scan visits
//! each reachable frame once, even when many failures share a cause.

use core::panic::Location;

use super::{FieldValue, TrailField};

/// Local to one trail. Carry the ID across suspension, keep its arena alive.
/// Never combine IDs from different arenas.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct TrailId(pub(super) u32);

impl TrailId {
    pub const NONE: Self = Self(0);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TrailError {
    FramesFull,
    FieldsFull,
    ChildrenFull,
    IdExhausted,
    InvalidId(TrailId),
    InvalidCheckpoint,
}

/// A prefix local to the [`ErrorTrail`] that issued it. Rewinding invalidates
/// all later IDs and checkpoints.
///
/// Passing a checkpoint between distinct trails with the same tag violates
/// this contract. Use [`ErrorTrail::with_tag`] with distinct tags when multiple
/// trails coexist so [`ErrorTrail::rewind`] can reject foreign checkpoints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TrailCheckpoint {
    tag: u64,
    len: u32,
    last: TrailId,
}

/// A parent is the preceding cause on one path. Children are independent
/// failures with recorded context. Missing context never occupies a link.
#[derive(Clone, Copy, Debug)]
pub struct TrailFrame<'a> {
    pub parent: TrailId,
    pub children: &'a [TrailId],
    pub location: &'static Location<'static>,
    pub operation: &'static str,
    pub fields: &'a [TrailField],
}

#[derive(Clone, Copy)]
struct Entry {
    id: TrailId,
    parent: TrailId,
    location: &'static Location<'static>,
    operation: &'static str,
    fields_end: usize,
    children_end: usize,
}

/// Inline bump storage for N frames, N fields and N child links in total.
/// Use `ErrorTrail::<N>::default()` to size the budget explicitly. No allocation
/// capability or teardown is needed. IDs are never reused, even after rewind.
pub struct ErrorTrail<const N: usize = 64> {
    top: TrailCheckpoint,
    issued: u32,
    entries: [Option<Entry>; N],
    fields: [TrailField; N],
    children: [TrailId; N],
}

impl<const N: usize> Default for ErrorTrail<N> {
    fn default() -> Self {
        Self::with_tag(0)
    }
}

impl ErrorTrail {
    /// Creates a trail with the default capacity and checkpoint tag zero.
    pub fn new() -> Self {
        Self::default()
    }
}

impl<const N: usize> ErrorTrail<N> {
    /// Creates a trail with a caller-supplied checkpoint tag. Avoid reusing
    /// a tag while checkpoints from its previous trail could still be used.
    /// The default tag is zero. Tags do not apply to [`TrailId`]s.
    pub fn with_tag(tag: u64) -> Self {
        Self {
            top: TrailCheckpoint { tag, len: 0, last: TrailId::NONE },
            issued: 0,
            entries: [None; N],
            fields: [TrailField { key: "", value: FieldValue::Redacted }; N],
            children: [TrailId::NONE; N],
        }
    }

    #[inline]
    pub fn checkpoint(&self) -> TrailCheckpoint {
        self.top
    }

    fn prefix(&self, top: TrailCheckpoint) -> Option<&[Option<Entry>]> {
        let Ok(len) = usize::try_from(top.len) else { return None };
        self.entries.get(..len)
    }

    /// The last live entry owns both bump offsets. Restoring the prefix
    /// restores them together, without scanning or clearing Copy storage.
    pub fn rewind(&mut self, cp: TrailCheckpoint) -> Result<(), TrailError> {
        if cp.tag != self.top.tag || cp.len > self.top.len {
            return Err(TrailError::InvalidCheckpoint);
        }
        let rows = self.prefix(cp).ok_or(TrailError::InvalidCheckpoint)?;
        let last = rows.last().copied().flatten().map_or(TrailId::NONE, |entry| entry.id);
        if cp.last != last {
            return Err(TrailError::InvalidCheckpoint);
        }
        self.top = cp;
        Ok(())
    }

    fn index(&self, id: TrailId) -> Option<usize> {
        let rows = self.prefix(self.top)?;
        let index = rows.partition_point(|row| row.is_some_and(|entry| entry.id.0 < id.0));
        (rows.get(index)?.as_ref()?.id == id).then_some(index)
    }

    fn ends(rows: &[Option<Entry>]) -> (usize, usize) {
        rows.last().copied().flatten().map_or((0, 0), |entry| (entry.fields_end, entry.children_end))
    }

    fn at(&self, index: usize) -> Option<(TrailId, TrailFrame<'_>)> {
        let rows = self.prefix(self.top)?;
        let entry = rows.get(index)?.as_ref()?;
        let (fields, children) = Self::ends(rows.get(..index)?);
        Some((entry.id, TrailFrame {
            parent: entry.parent,
            children: self.children.get(children..entry.children_end)?,
            location: entry.location,
            operation: entry.operation,
            fields: self.fields.get(fields..entry.fields_end)?,
        }))
    }

    pub fn frame(&self, id: TrailId) -> Option<TrailFrame<'_>> {
        self.at(self.index(id)?).map(|(_, frame)| frame)
    }

    /// Ignore absent children and commit only after validating every link.
    #[track_caller]
    pub fn push(
        &mut self,
        parent: TrailId,
        operation: &'static str,
        fields: &[TrailField],
        children: &[TrailId],
    ) -> Result<TrailId, TrailError> {
        self.push_links(parent, operation, fields, children.iter().copied())
    }

    #[track_caller]
    pub(super) fn push_links(
        &mut self,
        parent: TrailId,
        operation: &'static str,
        fields: &[TrailField],
        children: impl Iterator<Item = TrailId>,
    ) -> Result<TrailId, TrailError> {
        if parent != TrailId::NONE && self.index(parent).is_none() {
            return Err(TrailError::InvalidId(parent));
        }
        let rows = self.prefix(self.top).ok_or(TrailError::FramesFull)?;
        let index = rows.len();
        let (f, mut children_end) = Self::ends(rows);
        // Stage links beyond the live prefix. Validate even excess links so
        // invalid IDs still take precedence over arena capacity errors.
        for child in children.filter(|&id| id != TrailId::NONE) {
            if self.index(child).is_none() {
                return Err(TrailError::InvalidId(child));
            }
            if let Some(link) = self.children.get_mut(children_end) {
                *link = child;
            }
            children_end = children_end.checked_add(1).ok_or(TrailError::ChildrenFull)?;
        }
        let fields_end = f.checked_add(fields.len()).ok_or(TrailError::FieldsFull)?;
        let len = self.top.len.checked_add(1).ok_or(TrailError::FramesFull)?;
        let id = TrailId(self.issued.checked_add(1).ok_or(TrailError::IdExhausted)?);
        let slot = self.entries.get_mut(index).ok_or(TrailError::FramesFull)?;
        let values = self.fields.get_mut(f..fields_end).ok_or(TrailError::FieldsFull)?;
        if children_end > self.children.len() {
            return Err(TrailError::ChildrenFull);
        }
        values.copy_from_slice(fields);
        *slot = Some(Entry {
            id, parent, location: Location::caller(), operation, fields_end, children_end,
        });
        self.issued = id.0;
        self.top = TrailCheckpoint { len, last: id, ..self.top };
        Ok(id)
    }

    /// A stale root returns None before visiting anything. Only the visitor
    /// can produce an error. Every live link points into the retained prefix.
    pub(super) fn walk<E>(
        &self,
        root: TrailId,
        mut visit: impl FnMut(TrailId, TrailFrame<'_>) -> Result<(), E>,
    ) -> Option<Result<(), E>> {
        if root == TrailId::NONE {
            return Some(Ok(()));
        }
        let start = self.index(root)?;
        let mut pending = [false; N];
        *pending.get_mut(start)? = true;
        for index in (0..=start).rev() {
            if *pending.get(index)? {
                let (id, frame) = self.at(index)?;
                if let Err(error) = visit(id, frame) {
                    return Some(Err(error));
                }
                for &link in core::iter::once(&frame.parent).chain(frame.children) {
                    if link != TrailId::NONE {
                        *pending.get_mut(self.index(link)?)? = true;
                    }
                }
            }
        }
        Some(Ok(()))
    }
}
