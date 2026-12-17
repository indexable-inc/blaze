//! A trait fn's `impl Trait` (an `async fn`'s future in a trait) at a call whose `Self` is
//! concrete: the type the impl's fn returns, as Rust gives it.
//!
//! The rule (RFC 3425, "Return position `impl Trait` in traits"): each return-position `impl
//! Trait` of a trait fn is an associated type of the trait, `<Self as Tr>::{synthetic}`, whose
//! value in an impl is the impl fn's return type at that place. A call through a generic `T:
//! Tr` sees the projection rigid (the trait's bounds only); a call on a concrete type sees the
//! impl's type. rustc documents it with the lint `refining_impl_trait_reachable` ("Callers of
//! methods for types where the implementation is known are able to observe the types written in
//! the impl signature"), whose example compiles `let _x: &str = "".as_display();` for `fn
//! as_display(&self) -> impl Display` implemented as `fn as_display(&self) -> Self` on `&str`.
//!
//! Here a trait fn's signature keeps the opaque `Opaque(o, ident)` (front2 rpitit.rs: the world's
//! hidden type of `o` is the projection, which auto traits read). At a call that instantiates
//! the signature at a concrete `Self`, [`Machine::with_rpitit_rows`] names each such opaque with its
//! trait and synthetic name (the trait's `TraitDef::assoc_types` row whose item is `o`), and
//! `lower` makes it the projection (machine.rs `lowered_projection`): a fresh variable that the
//! impl's associated-type row normalizes. Before, the opaque stayed rigid and `let a: [u8; 3] =
//! S.k::<3>()` was E0308 (tests/front2_reveal_trait_fn.rs `const_own`).
//!
//! `Self` is concrete when it is not a parameter, an alias, an opaque, a trait object, an error
//! or an inference variable. A generic receiver keeps the opaque, whose own bounds answer as
//! before (blaze-solve structural.rs `assemble_auto`). NOT YET: a `Self` still an inference
//! variable when the signature is instantiated (`K::k(&s)`, `Self` found from the argument
//! later) keeps the opaque too: rustc sees the impl's type there; here it is the opaque, so a
//! use that needs the impl's type is E0308 (a deferred obligation that projects once `Self` is
//! known would close it).

use blaze_own::cap::Vec;
use crate::error::{Stop, table_alloc};
use crate::ids::ItemKey;
use crate::machine::Machine;
use crate::portable::{PNode, PTy, PTys};
use crate::ty::{Ty, TyList, TyView, TypeCtx};
use crate::world::World;
use crate::zir::Guarded;

pub(crate) enum RpititSite {
    Impl(ItemKey),
    Call { method: ItemKey, args: TyList },
}

impl<W: World, C: TypeCtx> Machine<'_, '_, '_, '_, W, C> {
    /// Lower one output with its synthetic projections. Restore any enclosing
    /// signature's rows before returning, including when lowering fails.
    pub(crate) fn with_rpitit_rows(
        &mut self,
        site: RpititSite,
        types: PTys<'_>,
        output: PTy,
        lower: impl FnOnce(&mut Self) -> Result<Ty, Stop>,
    ) -> Result<Ty, Stop> {
        let alloc = self.alloc;
        let mut rows = Guarded::new(Vec::new(), alloc);
        let mut opaques = Guarded::new(blaze_hash::cap::Set::<ItemKey>::new(), alloc);
        let mut work = crate::selected::TypeStack::new(&[output], alloc)?;
        while let Some(t) = work.pop() {
            let node = types.node(t)?;
            if let PNode::Opaque(o, _) = node {
                let _ = with alloc = alloc { opaques.value_mut().try_insert(o) }.map_err(|r| table_alloc(r.why))?;
            }
            work.children(types, t, node)?;
        }
        // Avoid reading any trait metadata for ordinary results.
        if !opaques.is_empty() {
            let trait_ = match site {
                RpititSite::Impl(key) => Some(key),
                RpititSite::Call { method, args } => {
                    if self.ty.list_len(args) == 0 {
                        None
                    } else {
                        let receiver = self.ty.list_get(args, 0);
                        let receiver = self.ty.shallow_resolve(receiver);
                        if matches!(self.ty.view(receiver),
                            TyView::Param(_) | TyView::Alias { .. } | TyView::Opaque(..)
                            | TyView::Infer(_) | TyView::Dynamic(_) | TyView::ExTrait(..)
                            | TyView::ExProj { .. } | TyView::ExAuto(_) | TyView::Error
                        ) {
                            None
                        } else {
                            self.reads.assoc_parent(method)?.map(|parent| parent.container)
                        }
                    }
                }
            };
            if let Some(key) = trait_ {
                if let Some(def) = self.reads.trait_def(key)? {
                    for a in def.assoc_types.iter().filter(|a| opaques.contains(&a.item)) {
                        with alloc = alloc { rows.value_mut().try_push((a.item, key, a.name)) }
                            .map_err(|r| table_alloc(r.why))?;
                    }
                }
            }
        }
        drop(work);
        drop(opaques);
        let saved = core::mem::replace(&mut self.rpitit, rows);
        let result = lower(self);
        self.rpitit = saved;
        result
    }
}
