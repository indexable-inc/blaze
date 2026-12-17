//! The `UnitGraph` record's payload: the unit graph record, then the crate list (blaze-world
//! crate_list.rs: one row a crate of the world, sorted by key, read in place), then a trailer
//! (the graph's length, `u64` little endian, and [`MAGIC`]). The world is made ONCE, by the
//! `UnitGraph` task that already makes it to name the `CrateScope` parts (work.rs); every other
//! reader of the crates opens the list (D114 rule 1, the coordinator's ruling 2026-11-16
//! 21:1x), and a reader of the units takes [`Sections::graph`].

#[cfg(any(test, feature = "test-support"))]
use blaze_own::Alloc;
use blaze_own::Vec;
use blaze_world::crate_list::{CrateList, ListError};

/// The trailer's mark: a payload without it is of another form (an older binary's, which its
/// producer id already keeps apart: this is a check of the form, not a migration).
/// `BZG3`: host-native graph + crate list (`graph | list | graph_len(u64) | BZG3`).
pub const MAGIC: &[u8; 4] = b"BZG3";
const TRAILER: usize = 12;

/// A `UnitGraph` payload's two parts, borrowed from its bytes.
#[derive(Clone, Copy)]
pub struct Sections<'b> {
    /// The unit graph record (blaze-unit-graph `record::decode`'s input).
    pub graph: &'b [u8],
    /// The crate list's bytes; empty when the world could not be made (the record's finding
    /// says why), so no crate has a row.
    pub list: &'b [u8],
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Sections<'_>>() == 32);

/// Why a payload is not of this form.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PayloadError {
    /// No trailer: what was wrong, by name.
    Form(&'static str),
    GraphLength { bytes: u64, why: core::num::TryFromIntError },
    /// The list's own check refused it.
    List(ListError),
}

impl core::fmt::Display for PayloadError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            PayloadError::Form(what) => write!(f, "a `UnitGraph` payload not of this form (graph_payload.rs): {what}"),
            PayloadError::GraphLength { bytes, why } => write!(f, "a `UnitGraph` graph length of {bytes} exceeds the address space: {why}"),
            PayloadError::List(error) => write!(f, "the `UnitGraph` payload's crate list (graph_payload.rs): {error}"),
        }
    }
}

/// `graph` then `list` then the trailer, into `alloc` (the producer seals its record in place:
/// [`seal`]).
#[cfg(any(test, feature = "test-support"))]
pub fn join<'a>(graph: &[u8], list: &[u8], alloc: Alloc<'a>) -> Vec<u8, Alloc<'a>> {
    let mut out = Vec::with_capacity_in(graph.len(), alloc);
    out.extend_from_slice(graph);
    let sealed = seal(&mut out, list);
    assert!(sealed.is_ok(), "sealing test graph payload failed: {sealed:?}");
    out
}

/// The domain of a `UnitGraph` record's out: the digest of its whole payload, so a reader of
/// the crate list is moved when any section moves, not only when the host graph does (rule 21).
const OUT_DOMAIN: &str = "blaze-cli unit graph payload out 3";

/// Appends `list` and the trailer to `payload`, which holds the graph record alone: [`join`] in
/// place, in the record's own allocator. Returns the record's out ([`OUT_DOMAIN`]) or
/// leaves the graph bytes unchanged on a size or allocation error.
pub fn seal<A: core::alloc::Allocator>(payload: &mut Vec<u8, A>, list: &[u8]) -> Result<blaze_ids::ContentId, &'static str> {
    let graph = u64::try_from(payload.len()).map_err(|_| "UnitGraph graph length exceeds the 64-bit trailer field")?;
    let additional = list.len().checked_add(TRAILER).ok_or("UnitGraph crate list and trailer length overflow")?;
    payload.try_reserve(additional).map_err(|_| "cannot reserve space for the UnitGraph crate list and trailer")?;
    payload.extend_from_slice(list);
    payload.extend_from_slice(&graph.to_le_bytes());
    payload.extend_from_slice(MAGIC);
    Ok(blaze_ids::ContentId::of(OUT_DOMAIN, payload.as_slice()))
}

/// The two parts of `payload`.
pub fn sections(payload: &[u8]) -> Result<Sections<'_>, PayloadError> {
    let Some(at) = payload.len().checked_sub(TRAILER) else { return Err(PayloadError::Form("shorter than its trailer")) };
    if payload.get(at + 8..) != Some(MAGIC.as_slice()) {
        return Err(PayloadError::Form("no trailer mark"));
    }
    let mut g = [0; 8];
    let Some(g_bytes) = payload.get(at..at + 8) else {
        return Err(PayloadError::Form("shorter than its trailer"));
    };
    g.copy_from_slice(g_bytes);
    let bytes = u64::from_le_bytes(g);
    let graph = usize::try_from(bytes).map_err(|why| PayloadError::GraphLength { bytes, why })?;
    if graph > at {
        return Err(PayloadError::Form("a graph length past the payload"));
    }
    let (Some(graph_slice), Some(list_slice)) = (payload.get(..graph), payload.get(graph..at)) else {
        return Err(PayloadError::Form("a graph length past the payload"));
    };
    Ok(Sections { graph: graph_slice, list: list_slice })
}

impl<'b> Sections<'b> {
    /// The crate list, checked whole once; `None` when the payload holds none.
    pub fn crates(&self) -> Result<Option<CrateList<'b>>, PayloadError> {
        if self.list.is_empty() {
            return Ok(None);
        }
        CrateList::open(self.list).map(Some).map_err(PayloadError::List)
    }
}

#[cfg(test)]
mod tests {
    use super::{MAGIC, PayloadError, join, sections};

    /// The two parts read back as written, and a payload of the older form (no trailer) is
    /// refused by name, never read as a graph with a list. Prints `graph payload: <g> + <l>
    /// bytes read back; the older form refused: <error>`.
    #[test]
    fn a_payload_reads_back_its_graph_and_list() {
        let (graph, list) = (b"graph bytes".as_slice(), b"list".as_slice());
        // The test's one frame, made at its top: its memory is the OS's, not the global heap.
        let frame = bstd::mem::Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).unwrap_or_else(|e| panic!("test frame: {e:?}"));
        let erased = blaze_own::Erased::new(&frame);
        let joined = join(graph, list, erased.handle());
        let read = sections(&joined).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!((read.graph, read.list), (graph, list));
        let Err(older) = sections(graph) else { panic!("the older form was accepted") };
        std::println!("graph payload: {} + {} bytes read back; the older form refused: {older}", graph.len(), list.len());
    }

    /// A payload carrying the previous `BZG2` trailer mark is refused with
    /// [`PayloadError::Form`] (rule persisted-state-round-trips).
    #[test]
    fn rejects_previous_magic() {
        let (graph, list) = (b"graph bytes".as_slice(), b"list".as_slice());
        let frame = bstd::mem::Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).unwrap_or_else(|e| panic!("test frame: {e:?}"));
        let erased = blaze_own::Erased::new(&frame);
        let mut joined = join(graph, list, erased.handle());
        assert!(sections(&joined).is_ok(), "control: current BZG3 payload opens");

        let mark_at = joined.len() - MAGIC.len();
        assert_eq!(&joined[mark_at..], b"BZG3".as_slice());
        joined[mark_at..].copy_from_slice(b"BZG2");
        assert_eq!(sections(&joined).err(), Some(PayloadError::Form("no trailer mark")));
    }
}
