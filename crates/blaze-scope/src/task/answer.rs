//! Replay of name reads against dependency records.

#![blaze::sans_io]

use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_own::blaze_int::idx;
use blaze_own::Alloc;
use blaze_own::cap::Vec;
use blaze_surface::{
    BindingState, Def, DefKind, Globs, Namespace, Origin, Visibility,
    globs_digest, textual_digest,
};

use crate::facts::Name;
use crate::guarded::{GuardedVec, guard};
use crate::read::{NameAnswer, Read};
use crate::scope_record::ScopeOf;

/// One variant of an enum: what a path through the enum reads. A record variant (`V { .. }`)
/// has no value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Variant<N> {
    pub name: N,
    pub key: ItemKey,
    pub record: bool,
}

/// What the records hold of one key.
pub enum Held<'h, N> {
    /// A module's finished scope; `chain` is the module and each parent up to its crate's
    /// root (`None`: the module alone). A working form's scope or a dependency's exports
    /// record's, read in place (crate::scope_record).
    Scope { scope: ScopeOf<'h, N>, krate: CrateItemKey, chain: Option<&'h [ItemKey]> },
    /// An enum's variants.
    Variants { variants: GuardedVec<'h, Variant<N>>, krate: CrateItemKey },
    /// A module whose resolution failed, read as empty.
    Failed { krate: CrateItemKey, chain: Option<&'h [ItemKey]> },
    /// A key of no crate the records know, read as empty.
    Unknown,
}

/// The records used to replay a dependency read.
pub trait Records<N> {
    fn held(&self, key: ItemKey) -> Held<'_, N>;

    /// `Some(parent)` for a known module. `None` if its place is unavailable.
    fn parent(&self, module: ItemKey) -> Option<Option<ItemKey>>;
}

/// A binding answer or the digest of a glob or textual answer.
#[derive(Debug)]
pub enum Own {
    Name(NameAnswer),
    Digest(ContentId),
}

/// Why a read has no answer now.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Lack {
    /// The module the read waits on: its scope is not finished.
    Wait(ItemKey),
}

/// Answer a read using the records held today. An unknown key is answered under `here`.
pub fn answer<N: Name, R: Records<N>>(
    read: Read<N>,
    records: &R,
    here: CrateItemKey,
    alloc: Alloc<'_>,
) -> Result<Own, Lack> {
    if let Read::TextualEntry { module } = read {
        return entry(module, records, alloc).map(Own::Digest);
    }
    let own = match records.held(read.module()) {
        Held::Scope { scope, krate, chain } => match read {
            Read::Name { ns, name, .. } => Own::Name(NameAnswer::from(scope.get(ns, name))),
            Read::Globs { module } => with alloc = alloc { globs(scope.globs(), krate, chain, module) },
            Read::TextualEntry { .. } | Read::TextualOut { .. } => Own::Digest(textual_digest(scope.textual(), alloc)),
        },
        Held::Variants { variants, krate } => match read {
            Read::Name { ns, name, .. } => Own::Name(variant_answer(&variants, ns, name)),
            Read::Globs { .. } | Read::TextualEntry { .. } | Read::TextualOut { .. } => empty(read, krate, None, alloc),
        },
        Held::Failed { krate, chain } => empty(read, krate, chain, alloc),
        Held::Unknown => empty(read, here, None, alloc),
    };
    Ok(own)
}

fn empty<N: Name>(read: Read<N>, krate: CrateItemKey, chain: Option<&[ItemKey]>, alloc: Alloc<'_>) -> Own {
    match read {
        Read::Name { .. } => Own::Name(NameAnswer::Absent),
        Read::Globs { module } => with alloc = alloc { globs(Globs::of(&[]), krate, chain, module) },
        Read::TextualEntry { .. } | Read::TextualOut { .. } => Own::Digest(textual_digest::<N>(&[], alloc)),
    }
}

/// A `Globs` answer's digest covers the edges, crate and chain to the crate root.
fn globs(edges: Globs<'_>, krate: CrateItemKey, chain: Option<&[ItemKey]>, module: ItemKey) -> Own using alloc: Alloc<'_> {
    let mut edges_buf = guard(Vec::new(), alloc);
    edges_buf.0.extend_from_iter(edges.iter());
    Own::Digest(globs_digest(&edges_buf.0, krate, chain.unwrap_or(&[module]), alloc))
}

/// A `Name` read of an enum: its variant of the name (a record variant has no value).
fn variant_answer<N: Name>(variants: &[Variant<N>], ns: Namespace, name: N) -> NameAnswer {
    let hit = variants.iter().find(|v| v.name == name && (ns == Namespace::Types || (ns == Namespace::Values && !v.record)));
    match hit {
        Some(v) => NameAnswer::Found {
            def: Def { key: v.key, kind: DefKind::Other },
            vis: Visibility::Public,
            state: BindingState::Determined,
            origin: Origin::Declared,
        },
        None => NameAnswer::Absent,
    }
}

/// The parent's own macros visible just before the child's `mod` declaration.
fn entry<N: Name, R: Records<N>>(module: ItemKey, records: &R, alloc: Alloc<'_>) -> Result<ContentId, Lack> {
    let Some(Some(parent)) = records.parent(module) else {
        return Ok(textual_digest::<N>(&[], alloc));
    };
    match records.held(parent) {
        Held::Scope { scope, .. } => {
            let len = idx(scope.mark(module).unwrap_or(0));
            let textual = scope.textual();
            Ok(textual_digest(textual.get(..len).unwrap_or(textual), alloc))
        }
        Held::Failed { .. } => Ok(textual_digest::<N>(&[], alloc)),
        Held::Variants { .. } | Held::Unknown => Err(Lack::Wait(parent)),
    }
}
