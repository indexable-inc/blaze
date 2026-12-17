//! Proofs: the result of a check as a value only its checker makes (decision 18, "Verify once,
//! by construction"). Code that needs a checked thing takes its proof, so a second check cannot
//! be written and a skipped one cannot either.
//!
//! - [`Snapshot`]: one request's view of the tree and the store. Every proof carries its
//!   lifetime `'s`, which [`scope`] makes generative (the closure is universal over `'s`), so a
//!   proof never outlives its request and never mixes with another request's.
//! - [`Holds<K>`]: a record of kind `K` filed at its key is valid in this snapshot. Made only by
//!   [`hit`]: the head checked against the key it was asked by. A read-addressed record is asked
//!   by its address, which names the answers its work saw, and those answers are this
//!   snapshot's (the driver answered the shape before it asked), so the one check is the same
//!   check; an outside value is asked by its address after its answers
//!   ([`crate::outside::Lookup`]); a record a mark names is held by the mark's proof
//!   ([`Holds::named_by`]): no lookup each.
//! - [`Certified`]: the request's certificate held; nothing below it is checked. Made only from a
//!   [`Holds`] of the certificate.
//! - Bytes: the store's proof that a segment was checked once is its own type, bound by
//!   [`crate::store::SegmentProof`].
//!
//! What a proof costs at run time: the brand is zero-sized; [`Certified`] is zero-sized;
//! [`Holds`] carries the key and the two keys a mark can prove. [`AnyHolds`] preserves
//! the concrete kind as well as the wire tag.
//!
//! A detached byte slice must still be matched to its proof.

#![blaze::sans_io]

use core::{any::{Any, TypeId}, fmt, marker::PhantomData};

use blaze_ids::ContentId;

use crate::{
    kind::{Certificate, Key, Kind, Mark, Surface, Tag, UnitManifest},
    record::{self, HasPayload, MarkRoot, RecordError},
};

/// Invariant in `'s`: two snapshots' brands never unify.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Brand<'s>(PhantomData<fn(&'s ()) -> &'s ()>);

/// One request's snapshot: the brand every proof of the request carries.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Snapshot<'s> {
    brand: Brand<'s>,
}

impl fmt::Debug for Snapshot<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Snapshot")
    }
}

/// Runs `f` in a fresh snapshot: one request, start to outcome. Nothing branded with it leaves.
pub fn scope<R>(f: impl for<'s> FnOnce(Snapshot<'s>) -> R) -> R {
    f(Snapshot { brand: Brand(PhantomData) })
}

/// What the checks of one request cost, counted where each happens. The edit loop is judged by
/// it; `rechecks` must be zero (the simulation's oracle holds the driver to it).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Checks {
    /// Reads by key or address, of the memo or the store: a mark, a manifest root, a chunk, a
    /// shape node, a record's address, a certificate slot.
    pub key_lookups: u32,
    /// Lists of asks answered now: a dictionary's rows, a candidate shape, an outside shape.
    pub read_lists: u32,
    /// Facts answered in those lists.
    pub facts_compared: u32,
    /// Tasks run to make a record.
    pub records_run: u32,
    /// Checks of an item already settled in this snapshot: a bug, always zero.
    pub rechecks: u32,
    /// Shape nodes another run filed first ([`crate::store::Put::Other`] on a node): a hint
    /// lost, never a failure.
    pub shape_races: u32,
    /// Shape walks that reached [`crate::driver::WALK_MOST`] nodes and ran the work instead.
    pub walks_capped: u32,
    /// Hits redone under [`crate::memo::Audit`], their bytes compared.
    pub audits: u32,
}

/// A record of kind `K` filed at `key()` is valid in snapshot `'s`.
pub struct Holds<'s, K> {
    key: Key<K>,
    brand: Brand<'s>,
    named: Option<(ContentId, ContentId)>,
}

impl<'s, K> Holds<'s, K> {
    pub fn key(&self) -> Key<K> {
        self.key
    }
}

impl<K> Clone for Holds<'_, K> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K> Copy for Holds<'_, K> {}

impl<K> PartialEq for Holds<'_, K> {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key && self.named == other.named
    }
}

impl<K> Eq for Holds<'_, K> {}

impl<K: Kind> fmt::Debug for Holds<'_, K> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Holds({:?})", self.key)
    }
}

impl<'s> Holds<'s, Certificate> {
    /// The certificate held: the request is answered and nothing below is checked.
    pub fn certified(self) -> Certified<'s> {
        Certified { brand: self.brand }
    }
}

impl<'s, K: Kind> Holds<'s, K> {
    /// The record at `key` a held mark names (its manifest root, its surface): the mark was
    /// filed after every record it names, so they are in the store, and the mark's key covers
    /// every input of them. Returns `None` unless both the kind and key match.
    pub fn named_by(mark: &Holds<'s, Mark>, key: Key<K>) -> Option<Holds<'s, K>> {
        let (manifest, surface) = mark.named?;
        let kind = TypeId::of::<K>();
        let matches = (kind == TypeId::of::<UnitManifest>() && key.id() == manifest)
            || (kind == TypeId::of::<Surface>() && key.id() == surface);
        matches.then_some(Holds { key, brand: mark.brand, named: None })
    }
}

/// A proof whose kind is a value: what a driver keeps per item of a unit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AnyHolds<'s> {
    tag: Tag,
    kind: TypeId,
    named: Option<(ContentId, ContentId)>,
    key: ContentId,
    brand: Brand<'s>,
}

impl<'s> AnyHolds<'s> {
    pub fn tag(&self) -> Tag {
        self.tag
    }

    pub fn key_id(&self) -> ContentId {
        self.key
    }

    /// The typed proof, when it is of kind `K`.
    pub fn get<K: Kind>(self) -> Option<Holds<'s, K>> {
        (self.kind == TypeId::of::<K>()).then_some(Holds { key: Key::from_id(self.key), brand: self.brand, named: self.named })
    }
}

impl<'s, K: Kind> From<Holds<'s, K>> for AnyHolds<'s> {
    fn from(holds: Holds<'s, K>) -> AnyHolds<'s> {
        AnyHolds { tag: K::TAG, kind: TypeId::of::<K>(), named: holds.named, key: holds.key.id(), brand: holds.brand }
    }
}

/// The request's certificate held in snapshot `'s`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Certified<'s> {
    brand: Brand<'s>,
}

/// A record found at the key asked, its head checked: the proof with the bytes it is of.
pub struct Hit<'s, 'b, K: Kind> {
    holds: Holds<'s, K>,
    root: &'b K::Root,
    bytes: &'b [u8],
}

/// The one key check: `bytes` open as a record of kind `K` whose head is `key` (schema, kind,
/// version, the full key). An equal key is not followed by any other check.
pub fn hit<'s, 'b, K: Kind>(snap: Snapshot<'s>, key: Key<K>, bytes: &'b [u8]) -> Result<Hit<'s, 'b, K>, RecordError> {
    let root = record::open::<K>(bytes, &key)?;
    let any: &dyn Any = root;
    let named = any.downcast_ref::<MarkRoot>().map(|mark| (mark.manifest, mark.surface));
    Ok(Hit { holds: Holds { key, brand: snap.brand, named }, root, bytes })
}

impl<'s, 'b, K: Kind> Hit<'s, 'b, K> {
    pub fn holds(&self) -> Holds<'s, K> {
        self.holds
    }

    pub fn root(&self) -> &'b K::Root {
        self.root
    }

    pub fn bytes(&self) -> &'b [u8] {
        self.bytes
    }
}

impl<'s, 'b, K: Kind> Hit<'s, 'b, K>
where
    K::Root: HasPayload,
{
    /// The payload of the record the hit opened: nothing is opened or checked again.
    pub fn payload(&self) -> Result<&'b [u8], RecordError> {
        self.root.payload().follow(self.bytes).map_err(RecordError::Format)
    }
}

/// The payload of `record`, the bytes the store holds under `holds`'s key, by the proof: the one
/// reader of an [`Opaque`](crate::record::Opaque) or [`Traced`](crate::record::Traced) record's
/// payload for code that holds a proof but not the [`Hit`] that made it (a record a mark names,
/// an outside value found by address, an action's input).
///
/// Unlike a `Hit`, an independently supplied buffer has no type-level link to the proof.
/// Bind it to the proved kind, version and full key before returning its bytes.
pub fn payload<'b, K: Kind>(holds: &Holds<'_, K>, record: &'b [u8]) -> Result<&'b [u8], RecordError>
where
    K::Root: HasPayload,
{
    let root = record::open(record, &holds.key())?;
    root.payload().follow(record).map_err(RecordError::Format)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kind::Body;
    use blaze_format::Aligned;
    use alloc::alloc::Global;

    #[test]
    fn a_matching_tag_alone_cannot_certify_a_body() {
        let key = Key::<Body>::from_id(ContentId([1; 32]));
        let bytes = Aligned::copy_from(&record::write_traced(&key, &[], &[], b"body", Global));
        scope(|snap| {
            let mut any = AnyHolds::from(hit(snap, key, &bytes).unwrap().holds());
            // Simulate another Kind implementation reusing the certificate wire tag.
            any.tag = Certificate::TAG;
            assert!(any.get::<Certificate>().is_none());
        });
    }

    #[test]
    fn a_mark_only_proves_its_own_surface() {
        let key = Key::<Mark>::from_id(ContentId([1; 32]));
        let manifest = ContentId([2; 32]);
        let surface = ContentId([3; 32]);
        let bytes = Aligned::copy_from(&record::write_mark(&key, manifest, surface, ContentId([4; 32]), Global));
        scope(|snap| {
            let any = AnyHolds::from(hit(snap, key, &bytes).unwrap().holds());
            let mark = any.get::<Mark>().unwrap();
            let held = Holds::<Surface>::named_by(&mark, Key::from_id(surface)).unwrap();
            assert_eq!(held.key().id(), surface);
            assert!(Holds::<Surface>::named_by(&mark, Key::from_id(manifest)).is_none());
            assert!(Holds::<Body>::named_by(&mark, Key::from_id(surface)).is_none());
            let missing = Holds { named: None, ..mark };
            assert!(Holds::<Surface>::named_by(&missing, Key::from_id(surface)).is_none());
        });
    }

    #[test]
    fn detached_payload_requires_the_proved_key() {
        let key = Key::<Body>::from_id(ContentId([1; 32]));
        let other = Key::<Body>::from_id(ContentId([2; 32]));
        let bytes = Aligned::copy_from(&record::write_traced(&key, &[], &[], b"right", Global));
        let wrong = Aligned::copy_from(&record::write_traced(&other, &[], &[], b"wrong", Global));
        scope(|snap| {
            let holds = hit(snap, key, &bytes).unwrap().holds();
            assert_eq!(payload(&holds, &bytes).unwrap(), b"right");
            assert!(matches!(payload(&holds, &wrong), Err(RecordError::Key { .. })));
        });
    }
}
