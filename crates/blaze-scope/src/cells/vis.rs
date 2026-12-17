//! Written visibilities (R4): `pub`, `pub(crate)`, `pub(super)`, `pub(self)` and `pub(in path)`.
//!
//! Reference `vis.scoped.in` requires every segment to name a module directly.
//! Declarations, imports and extern crates all walk the same ancestor chain.
//! A `use` alias cannot stand in for an ancestor, even if it names that module.
//!
//! A visibility naming no ancestor (`pub(in path)` resolving elsewhere or nowhere, `pub(super)`
//! at the root, a `super` above it, a path from no module, `pub(path)` without `in`) is an
//! error AT THAT ITEM (`ScopeError::RestrictedNotAncestor` in its module's scope), never a
//! refusal of the crate's load: the rest of the crate still resolves and reports its own
//! errors. The item is then taken as private to its module (Reference `vis.private`: "visible
//! within the current module and its descendants"): every written visibility contains its
//! own module, so this is the one visibility no reading of the bad path can be narrower than;
//! no other module is shown a name through a restriction nobody checked, and the scope's error
//! keeps any program from being built on the choice.

use blaze_id::ItemKey;
use blaze_own::{Alloc, blaze_int::idx};
use blaze_own::cap::Vec;
use blaze_surface::{ScopeBuilder, ScopeError};

use super::{CellError, CellPlant, Cells, FragId, ModId};
use crate::guarded::{GuardedVec, guard};
use crate::{Def, Edition, Namespace, Origin, Path, PathKind, Visibility, WrittenVis};

/// Where a visibility is written: its module, its fragment, and its
/// place among the fragment's declarations (a kind tag, then the index): the order its errors
/// are written in, the same on every schedule.
#[derive(Clone, Copy)]
pub(super) struct VisAt {
    pub(super) module: ModId,
    pub(super) frag: FragId,
    pub(super) ord: (u8, u32),
}

/// The kind tags of [`VisAt::ord`], in the order a fragment's declarations are read.
pub(super) const ORD_ITEM: u8 = 0;
pub(super) const ORD_MOD: u8 = 1;
pub(super) const ORD_EXTERN_CRATE: u8 = 2;
pub(super) const ORD_USE: u8 = 3;

/// A refused visibility: the written path (`super` alone for `pub(super)`) for its error.
pub(super) struct BadVisAt<'a, N> {
    pub(super) at: VisAt,
    pub(super) kind: PathKind,
    pub(super) segments: GuardedVec<'a, N>,
}

/// What a written visibility's walk down the chain gave.
enum VisOf {
    Known(Visibility),
    Bad,
}

/// The written path of a visibility, for its error: `super` alone for `pub(super)`.
fn written_path<'v, N>(v: &'v WrittenVis<Path<'_, N>>) -> (PathKind, &'v [N]) {
    match v {
        WrittenVis::In(p) | WrittenVis::WithoutIn(p) => (p.kind, &p.segments[..]),
        WrittenVis::Super => (PathKind::Super(1), &[]),
        // Never refused: these name the crate, the module itself or nothing.
        WrittenVis::Pub | WrittenVis::Crate | WrittenVis::Private | WrittenVis::SelfOnly => (PathKind::SelfMod, &[]),
    }
}

impl<'a, N: crate::Name> Cells<'a, N> {
    /// Visible within module `at` and its descendants: the crate at the root.
    pub(super) fn vis_at(&self, at: ModId) -> Visibility {
        if at == self.root { Visibility::Crate(self.krate) } else { Visibility::Restricted(self.modules[idx(at)].key) }
    }

    /// Private to module `m`: to the nearest module around it that is no block's (a block is
    /// no privacy boundary: `vis.scoped`, the Reference "Block expressions").
    fn private_to(&self, m: ModId) -> Visibility {
        self.vis_at(self.normal(m))
    }

    /// The walk of `v` down module `m`'s own chain by the modules' names (Reference
    /// `vis.scoped.in`): it reads no entries.
    fn walk_written(&self, m: ModId, v: &WrittenVis<Path<'_, N>>) -> VisOf {
        let at = match v {
            WrittenVis::Pub => return VisOf::Known(Visibility::Public),
            WrittenVis::Crate => return VisOf::Known(Visibility::Crate(self.krate)),
            // `self` and `super` pass over blocks' modules ([`Cells::up`]).
            WrittenVis::Private | WrittenVis::SelfOnly => self.normal(m),
            WrittenVis::Super => match self.up(m, 1) {
                Some(p) => p,
                None => return VisOf::Bad,
            },
            WrittenVis::WithoutIn(_) => return VisOf::Bad,
            WrittenVis::In(p) => {
                let mut at = match p.kind {
                    PathKind::Crate => self.root,
                    // A macro's `$crate` can only name an ancestor in its defining crate.
                    PathKind::DollarCrate(key) if key == self.krate => self.root,
                    PathKind::SelfMod => self.normal(m),
                    PathKind::Super(n) => match self.up(m, n) {
                        Some(a) => a,
                        None => return VisOf::Bad,
                    },
                    // Reference `vis.scoped.edition2018`: "The 2015 edition may also use paths
                    // starting with `::` or modules from the crate root."
                    PathKind::Plain | PathKind::Abs if self.edition == Edition::E2015 && self.plant != CellPlant::Use2015Lexical => self.root,
                    PathKind::Plain | PathKind::Abs | PathKind::DollarCrate(_) => return VisOf::Bad,
                };
                // The start is the module itself or one of its ancestors: on the chain.
                if !self.is_ancestor(at, m) {
                    return VisOf::Bad;
                }
                for s in p.segments.iter() {
                    let down = self.ancestor_at(m, self.modules[idx(at)].depth + 1);
                    match down {
                        Some(d) if self.modules[idx(d)].name == Some(*s) => at = d,
                        Some(_) | None => return VisOf::Bad,
                    }
                }
                at
            }
        };
        VisOf::Known(self.vis_at(at))
    }

    fn record_bad(&mut self, at: VisAt, v: &WrittenVis<Path<'_, N>>) {
        let (kind, segments) = written_path(v);
        let segments = GuardedVec::from_slice_in(segments, self.alloc);
        self.bad_vis.push(BadVisAt { at, kind, segments });
    }

    /// An item or `mod` of fragment `fid` of module `m` with written visibility `v`, added as
    /// an explicit entry. A visibility naming no ancestor is the item's error and recovers as private.
    pub(super) fn add_declared(
        &mut self,
        m: ModId,
        ns: Namespace,
        name: N,
        def: Def,
        v: &WrittenVis<Path<'_, N>>,
        fid: FragId,
        ord: (u8, u32),
    ) -> Result<(), CellError> {
        let at = VisAt { module: m, frag: fid, ord };
        let vis = self.written_vis(at, v);
        self.add_explicit(m, ns, name, (def, vis, Origin::Declared, fid))
    }

    pub(super) fn written_vis(&mut self, at: VisAt, v: &WrittenVis<Path<'_, N>>) -> Visibility {
        let m = at.module;
        match self.walk_written(m, v) {
            VisOf::Known(vis) => vis,
            VisOf::Bad => {
                self.record_bad(at, v);
                self.private_to(m)
            }
        }
    }

    /// The module's `RestrictedNotAncestor` errors, ordered by the call each was written by
    /// (`call_of`: each fragment's, `None` for a module's text) and then by their place in its
    /// declarations: the same on every schedule.
    pub(super) fn vis_errors<'o>(
        &self,
        bad_vis: &[usize],
        call_of: &[Option<ItemKey>],
        out: &mut ScopeBuilder<'o, N>,
    ) using alloc: Alloc<'o> {
        let mut storage = guard(Vec::<(Option<ItemKey>, (u8, u32), PathKind, &[N])>::new(), alloc);
        let found = &mut storage.0;
        for &i in bad_vis {
            let b = &self.bad_vis[i];
            found.push((call_of[idx(b.at.frag)], b.at.ord, b.kind, &b.segments[..]));
        }
        // (call, place) is one declaration's own: no two rows share it.
        found.as_mut_slice().sort_unstable_by(|x, y| (x.0, x.1).cmp(&(y.0, y.1)));
        for &(_, _, kind, segments) in found.as_slice() {
            out.errors.push(ScopeError::RestrictedNotAncestor { path: Path::from_segments(kind, segments.iter().copied()) });
        }
    }
}
