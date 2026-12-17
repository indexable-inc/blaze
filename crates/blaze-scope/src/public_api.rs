//! The exports BZCS is the public slice. Its existing module, enum and macro
//! indexes answer name lookups directly. A final section holds the reachable
//! declarations, their signatures, and the impls on those definitions.

#![blaze::sans_io]

use blaze_hash::HashSet;
use blaze_id::{ContentId, ItemKey};
use blaze_own::Alloc;
use blaze_own::cap::Vec;
use blaze_surface::{BuildError, ImplFlags, ItemKind, WrittenVis};

use crate::crate_scope::{CrateScope, RecordRead};
use crate::guarded::{GuardedVec, guard};
use crate::resolve::{At, Built, CrateNames};
use crate::scope_record::{self, Verified};

mod items;
mod paths;

/// A borrowed public interface, with no reference to the producer's private tables.
#[derive(Clone, Copy, Debug)]
pub struct PublicApiSlice<'a> {
    bytes: &'a [u8],
    rows: &'a [u8],
}

impl CrateScope<'_> {
    /// Borrow the writer's result without decoding it or walking the crate again.
    /// If the public record was replaced, an invalid layout yields no declarations
    /// and iteration stops at the first malformed row. Use [`PublicApiSlice::read`]
    /// to validate externally supplied bytes and obtain the precise error.
    pub fn public_api(&self) -> PublicApiSlice<'_> {
        let rows = match scope_record::declarations(&self.record) {
            Ok(rows) => rows,
            Err(_) => &[],
        };
        PublicApiSlice { bytes: &self.record, rows }
    }

    pub fn api_digest(&self) -> ContentId {
        self.public_api().api_digest()
    }
}

impl<'a> PublicApiSlice<'a> {
    /// Check a persisted, 16-aligned export record, including all declaration rows.
    pub fn read(bytes: &'a [u8]) -> Result<Self, RecordRead> {
        Verified::check(bytes)?;
        Ok(Self { bytes, rows: scope_record::declarations(bytes)? })
    }

    pub fn as_bytes(self) -> &'a [u8] {
        self.bytes
    }

    pub fn api_digest(self) -> ContentId {
        ContentId::of("blaze scope public api 1", self.bytes)
    }

    pub fn declarations(self) -> impl Iterator<Item = Declaration<'a>> {
        let mut rows = Cursor(self.rows);
        core::iter::from_fn(move || rows.declaration()).fuse()
    }
}

/// A trait has only a trait key. Other named items have only a self key.
/// An impl can have both, or just a trait key for blanket or structural types.
/// The header retains paths, generic arguments and bounds, even for structural types.
#[derive(Clone, Copy, Debug)]
pub struct Declaration<'a> {
    pub kind: ItemKind,
    pub self_key: Option<ItemKey>,
    pub trait_key: Option<ItemKey>,
    pub header: &'a str,
    pub flags: ImplFlags,
    pub blanket: bool,
    members: &'a [u8],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct MemberView<'a> {
    pub kind: ItemKind,
    pub name: &'a str,
    pub signature: &'a str,
    /// A default function body or constant value supplied by the trait.
    pub provided: bool,
}

impl<'a> Declaration<'a> {
    pub fn members(self) -> impl Iterator<Item = MemberView<'a>> {
        let mut members = Cursor(self.members);
        core::iter::from_fn(move || members.member()).fuse()
    }
}

// Little-endian u32 lengths delimit strings and the member run. Presence bits
// save a key for each absent head. Neither owner nor member ordinals are stored.
const SELF: u8 = 1;
const TRAIT: u8 = 2;
const BLANKET: u8 = 4;
const PROVIDED: u8 = 0x80;
const TABLE: &str = "public declarations";

struct Cursor<'a>(&'a [u8]);

impl<'a> Cursor<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let head = self.0.get(..n)?;
        self.0 = self.0.get(n..)?;
        Some(head)
    }

    fn word(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }

    fn bytes(&mut self) -> Option<&'a [u8]> {
        let len = self.word()?;
        self.take(usize::try_from(len).ok()?)
    }

    fn text(&mut self) -> Option<&'a str> {
        core::str::from_utf8(self.bytes()?).ok()
    }

    fn key(&mut self) -> Option<ItemKey> {
        Some(ItemKey(ContentId(self.take(32)?.try_into().ok()?)))
    }

    fn member(&mut self) -> Option<MemberView<'a>> {
        let tag = *self.take(1)?.first()?;
        let kind = ItemKind::from_byte(tag & !PROVIDED)?;
        if !matches!(kind, ItemKind::Function | ItemKind::TypeAlias | ItemKind::Const | ItemKind::Field | ItemKind::Variant) {
            return None;
        }
        Some(MemberView { kind, name: self.text()?, signature: self.text()?, provided: tag & PROVIDED != 0 })
    }

    fn declaration(&mut self) -> Option<Declaration<'a>> {
        let kind = ItemKind::from_byte(*self.take(1)?.first()?)?;
        let bits = *self.take(1)?.first()?;
        if bits & !(SELF | TRAIT | BLANKET) != 0 {
            return None;
        }
        let flags = ImplFlags::from_bits(self.word()?).ok()?;
        let valid = match kind {
            ItemKind::Trait => bits == TRAIT && flags.is_empty(),
            ItemKind::Impl => {
                let allowed = ImplFlags::HEADER.union(ImplFlags::TRAIT_UNREAD);
                bits & (SELF | TRAIT) != 0
                    && flags.intersect(allowed) == flags
                    && !(bits & TRAIT != 0 && flags.contains(ImplFlags::TRAIT_UNREAD))
            }
            ItemKind::Function | ItemKind::Struct | ItemKind::Union | ItemKind::Enum
            | ItemKind::Const | ItemKind::Static | ItemKind::TypeAlias | ItemKind::TraitAlias => {
                bits == SELF && flags.is_empty()
            }
            ItemKind::Module | ItemKind::Field | ItemKind::Variant | ItemKind::Use
            | ItemKind::MacroRules | ItemKind::Macro2 | ItemKind::MacroCall
            | ItemKind::ExternCrate | ItemKind::ExternBlock | ItemKind::Error | ItemKind::Unhandled => false,
        };
        if !valid {
            return None;
        }
        let self_key = if bits & SELF != 0 { Some(self.key()?) } else { None };
        let trait_key = if bits & TRAIT != 0 { Some(self.key()?) } else { None };
        let blanket = bits & BLANKET != 0;
        if blanket && self_key.is_some() {
            return None;
        }
        let header = self.text()?;
        let members = self.bytes()?;
        Some(Declaration { kind, self_key, trait_key, blanket, flags, header, members })
    }
}

pub(crate) fn validate(bytes: &[u8], base: usize) -> Result<(), RecordRead> {
    let end = base.checked_add(bytes.len()).ok_or(RecordRead::Past { table: TABLE, at: base })?;
    let mut rows = Cursor(bytes);
    let mut previous: Option<&[u8]> = None;
    while !rows.0.is_empty() {
        let start = rows.0;
        let at = end - start.len();
        let row = rows.declaration().ok_or(RecordRead::BadByte { at, what: TABLE })?;
        let encoded = &start[..start.len() - rows.0.len()];
        if previous.map_or(false, |p| p > encoded) {
            return Err(RecordRead::OutOfOrder { table: TABLE, at });
        }
        previous = Some(encoded);
        let mut members = Cursor(row.members);
        let members_end = end - rows.0.len();
        let mut last = None;
        while !members.0.is_empty() {
            let at = members_end - members.0.len();
            let member = members.member().ok_or(RecordRead::BadByte { at, what: "public member" })?;
            let valid = match row.kind {
                ItemKind::Trait | ItemKind::Impl => matches!(member.kind, ItemKind::Function | ItemKind::TypeAlias | ItemKind::Const),
                ItemKind::Struct | ItemKind::Union => member.kind == ItemKind::Field,
                ItemKind::Enum => member.kind == ItemKind::Variant,
                ItemKind::Function | ItemKind::Const | ItemKind::Static | ItemKind::TypeAlias
                | ItemKind::TraitAlias | ItemKind::Module | ItemKind::Field | ItemKind::Variant
                | ItemKind::Use | ItemKind::MacroRules | ItemKind::Macro2 | ItemKind::MacroCall
                | ItemKind::ExternCrate | ItemKind::ExternBlock | ItemKind::Error | ItemKind::Unhandled => false,
            };
            let can_provide = row.kind == ItemKind::Trait && matches!(member.kind, ItemKind::Function | ItemKind::Const);
            if !valid || member.provided && !can_provide {
                return Err(RecordRead::BadByte { at, what: "public member kind" });
            }
            // Field position and variant order carry meaning. Only associated
            // items are ordered by their signatures.
            if matches!(row.kind, ItemKind::Trait | ItemKind::Impl) && last.map_or(false, |p| p > member) {
                return Err(RecordRead::OutOfOrder { table: "public members", at });
            }
            last = Some(member);
        }
    }
    Ok(())
}

fn length(n: usize) -> Result<[u8; 4], BuildError> {
    Ok(u32::try_from(n).map_err(|_| BuildError::TooLarge { table: TABLE })?.to_le_bytes())
}

fn text(out: &mut GuardedVec<'_, u8>, s: &str) -> Result<(), BuildError> {
    out.extend_from_slice(&length(s.len())?);
    out.extend_from_slice(s.as_bytes());
    Ok(())
}

fn encode<'b>(row: Declaration<'_>, members: &[MemberView<'_>]) -> Result<GuardedVec<'b, u8>, BuildError> using alloc: Alloc<'b> {
    let mut out = GuardedVec::new_in(alloc);
    out.push(row.kind.byte());
    out.push(u8::from(row.self_key.is_some()) * SELF | u8::from(row.trait_key.is_some()) * TRAIT | u8::from(row.blanket) * BLANKET);
    out.extend_from_slice(&row.flags.bits().to_le_bytes());
    if let Some(key) = row.self_key {
        out.extend_from_slice(&key.0.0);
    }
    if let Some(key) = row.trait_key {
        out.extend_from_slice(&key.0.0);
    }
    text(&mut out, row.header)?;
    let pos = out.len();
    out.extend_from_slice(&[0; 4]);
    for m in members {
        out.push(m.kind.byte() | if m.provided { PROVIDED } else { 0 });
        text(&mut out, m.name)?;
        text(&mut out, m.signature)?;
    }
    let size = length(out.len() - pos - 4)?;
    out[pos..pos + 4].copy_from_slice(&size);
    Ok(out)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Owner {
    Trait,
    TraitImpl,
    Inherent,
}

/// The outline already classified visibility and separated the signature from the
/// body. A member written by an associated macro has its own expansion outline.
fn members<'a>(
    names: &CrateNames<'a>,
    owner: ItemKey,
    context: Owner,
    out: &mut Vec<MemberView<'a>>,
) -> Result<(), BuildError> using alloc: Alloc<'_> {
    out.clear();
    let Some(list) = names.tables.members.get(&owner) else { return Ok(()) };
    for m in list.iter() {
        let Some(name) = m.name else { continue };
        let kind = m.detail.kind();
        if !matches!(kind, ItemKind::Function | ItemKind::Const | ItemKind::TypeAlias) {
            continue;
        }
        let at = m.written_by.map(At::Expansion).or_else(|| names.tables.texts.get(&owner).map(|t| t.1));
        let missing = BuildError::BadIndex { table: "public member outline", index: m.item.0 };
        let (whole, outline) = at.and_then(|at| names.outline_at(at)).ok_or(missing)?;
        let item = outline.items().get(m.item.at()).ok_or(missing)?;
        if context == Owner::Inherent && !matches!(item.visibility, WrittenVis::Pub) {
            continue;
        }
        let provided = context == Owner::Trait && matches!(kind, ItemKind::Function | ItemKind::Const) && item.body.is_some();
        out.push(MemberView { name, kind, signature: item.text(whole, item.signature).trim(), provided });
    }
    out.sort_unstable();
    Ok(())
}

pub(crate) fn project<'a, 'b>(
    names: &CrateNames<'a>,
    built: &Built<'_, 'a>,
    public: &HashSet<ItemKey, Alloc<'b>>,
    traits: &[ItemKey],
    mut reach: impl FnMut(ItemKey),
) -> Result<GuardedVec<'b, u8>, BuildError> using alloc: Alloc<'b> {
    let mut rows = guard(Vec::new(), alloc);
    items::project(names, public, &mut rows.0)?;
    let mut associated = guard(Vec::new(), alloc);
    for &key in traits {
        let (item, _) = names.tables.texts.get(&key).ok_or(BuildError::Unknown { table: "public trait", key: key.0 })?;
        members(names, key, Owner::Trait, &mut associated.0)?;
        let row = Declaration {
            kind: ItemKind::Trait, self_key: None, trait_key: Some(key),
            header: blaze_zir::nested::trait_head(item.text).trim(),
            flags: ImplFlags::NONE, blanket: false, members: &[],
        };
        rows.0.push(encode(row, &associated.0)?);
    }

    let reachable = |key: ItemKey| key.crate_prefix() != names.key.prefix() || public.contains(&key);
    for source in names.tables.impls.iter() {
        // Without a readable header we cannot decide whether emitting the
        // row would expose a private impl or dropping it would hide an API.
        let header = blaze_zir::impl_header(source.header, names.edition)
            .map_err(|why| BuildError::Disagrees {
                table: TABLE,
                what: match why {
                    blaze_zir::HeaderError::Lex => "impl outline and unlexable header",
                    blaze_zir::HeaderError::NoImpl => "impl outline and header without impl",
                    blaze_zir::HeaderError::Unclosed => "impl outline and unclosed header",
                    blaze_zir::HeaderError::NoSelfType => "impl outline and header without self type",
                },
            })?;
        let Some(paths::Heads { self_key, trait_key, blanket }) = paths::heads(names, built, source, &header, &reachable)? else {
            continue;
        };
        if self_key.is_none() && trait_key.is_none() {
            continue;
        }
        let inherent = header.trait_.is_none();
        let context = if inherent { Owner::Inherent } else { Owner::TraitImpl };
        members(names, source.key, context, &mut associated.0)?;
        if inherent && associated.0.is_empty() {
            continue;
        }
        if let Some(key) = self_key {
            reach(key);
        }
        if let Some(key) = trait_key {
            reach(key);
        }
        let mut flags = header.flags;
        if !inherent && trait_key.is_none() {
            flags = flags.union(ImplFlags::TRAIT_UNREAD);
        }
        let row = Declaration {
            kind: ItemKind::Impl, self_key, trait_key, header: source.header.trim(),
            flags, blanket, members: &[],
        };
        rows.0.push(encode(row, &associated.0)?);
    }
    rows.0.sort_unstable_by(|a, b| a.as_slice().cmp(b.as_slice()));
    let mut bytes = GuardedVec::new_in(alloc);
    for row in rows.0.iter() {
        bytes.extend_from_slice(row);
    }
    Ok(bytes)
}
