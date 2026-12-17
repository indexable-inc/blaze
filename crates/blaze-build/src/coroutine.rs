//! Coroutines, the builder's side (docs/plan/design/coroutines.md, "The builder's two emit
//! points"; decision D73): coroutine identity and layout facts.
//!
//! The Reference, "Async blocks": "An async block is a variant of a block expression which
//! evaluates to a future." "The future type that rustc generates is roughly equivalent to an
//! enum with one variant per await point, where each variant stores the data needed to resume
//! from its corresponding point." Here that type is the STATE the LIR pass lays out
//! (`blaze_lir::coroutine::StateLayout`): the upvars first (closure.rs's environment tuple),
//! then what the pass keeps across a suspend, then the tag.
//!
//! IDENTITY, as a closure's (typeck.md, "A closure's identity"): the owner item whose body
//! holds the `async` block, the block's ORDINAL among that body's async blocks in expression
//! order ([`coroutines_in`]), and the owner's generic arguments. The checker spells it
//! `PNode::Coroutine { owner, ordinal, args }` (blaze-typeck coroutine_id.rs) for a future of
//! another body, and that node is the ONE ground form (coroutine-identity-1): [`identity`] is
//! the one place the builder makes it, [`coroutine_of`] the one that reads it, and `ground`
//! maps its arguments as a closure's. Its output, upvars and state are facts of the identity
//! (`LayoutFacts::coroutine`, `coroutine_state`), never parts of the type. In its OWN body the
//! checker still names a block by its expression, `PNode::Future(expression, output,
//! interior)`. Lowering converts it to the coroutine identity before it reaches a key or a
//! ground type.
//!
//! FACTS of that identity, as a closure's: [`CoroutineFacts`] (the upvars' tuple and the
//! output, in the owner's generic parameters: `LayoutFacts::coroutine`), and one fact a closure
//! has no like of, [`StateShape`]: the state's size, alignment and tag, which the pass decides
//! from the BUILT body of one instance (`LayoutFacts::coroutine_state`, at the owner's ground
//! arguments). So a coroutine's body is built and split before any body that holds its state by
//! value is laid out; a state not made yet is `Missing`, which caches nothing, and the build is
//! asked again once the record exists (as an enum's explicit discriminant is).

use core::alloc::Allocator;

use crate::lower_lir::{CoroutinePlan, CoroutineRegionPlan, StageBError};
use blaze_typeck::coroutine_id::CLOSURE_BASE;
use blaze_typeck::typed_body::Local;
use blaze_lir::builder::{MemAttrs, Param, Variadic};
use blaze_lir::coroutine::{CoroutineError, StateLayout};
use blaze_lir::func::{Conv, RefKind, SlotKind};
use blaze_lir::{BlockKind, Builder, Flags, Op, Ty};
use blaze_own::{Alloc, AllocFailure, Erased};
use blaze_own::cap::Vec as CapVec;
use blaze_typeck::borrow_air::identity::{Identity, Role};
use blaze_typeck::{
    BodyView, Checked, Expr, ExprId, FnSig, ItemKey, List, PNode, PTy, PTys, PortableTys,
};

use crate::abi::{self, Pass};
use crate::body_lower::{ReadyCoroutine, lower_ready_coroutine};
use crate::body_layout::{CoroutineSlotMap, DirectStage, build_from_stage_b};
use crate::coroutine_state::{StatePlan, StatePlant, UNNAMED_ACROSS};
use crate::guarded::{guard, scratch as scratch_vec};
use crate::layout::{LayoutCx, LayoutError, Layouts};
use crate::{
    Adts, AirCoroutine, AsyncItems, BuildError, Built, BuiltCoroutine, Instance, Subst,
    build_do_machine_body, niche_of,
};

/// blaze-typeck writes a witness for every checked Expr::AsyncBlock and a
/// closure row for every closure. Erasure remaps both columns. Trust that
/// coverage and validate only the recorded ids, so empty columns cost O(1).
fn valid_coroutine_columns(exprs: &[Expr], checked: &Checked<'_>) -> bool {
    let witnesses = &checked.coroutine_witnesses;
    let closures = checked.closures.column::<0>();
    witnesses.iter().zip(witnesses.iter().skip(1)).all(|(a, b)| a.0 < b.0)
        && witnesses.iter().all(|row| {
            matches!(
                exprs.get(row.0.ix()),
                Some(Expr::AsyncBlock { .. } | Expr::Closure { is_async: true, .. })
            )
        })
        && closures.iter().zip(closures.iter().skip(1)).all(|(a, b)| a < b)
        && closures.iter().all(|e| matches!(exprs.get(e.ix()), Some(Expr::Closure { .. })))
}

/// Async closures take their ordinal from the closure column even when
/// writeback also emitted a witness for them.
fn witnessed_blocks<'b>(
    exprs: &'b [Expr],
    checked: &'b Checked<'_>,
) -> impl Iterator<Item = ExprId> + 'b {
    checked.coroutine_witnesses.iter()
        .map(|row| row.0)
        .filter(move |e| matches!(exprs.get(e.ix()), Some(Expr::AsyncBlock { .. })))
}

/// Merge block witnesses and all closure rows in expression order. Recover
/// from invalid kinds, indices or ordering by scanning the runtime body.
pub fn coroutines_in<'b>(
    exec: &'b blaze_typeck::CheckedExecBody<'_>,
) -> impl Iterator<Item = (u32, ExprId)> + 'b {
    let exprs = exec.body().exprs;
    let checked = exec.checked();
    let indexed = valid_coroutine_columns(exprs, checked);
    let mut blocks = witnessed_blocks(exprs, checked).peekable();
    let mut closures = checked.closures.column::<0>().iter().copied().peekable();
    let mut scan = (0u32..).zip(exprs).filter_map(|(i, node)| {
        matches!(node, Expr::AsyncBlock { .. } | Expr::Closure { .. }).then_some(ExprId(i))
    });
    let ids = core::iter::from_fn(move || {
        if !indexed {
            return scan.next();
        }
        match (blocks.peek(), closures.peek()) {
            (Some(b), Some(c)) if b < c => blocks.next(),
            (Some(_), None) => blocks.next(),
            (Some(_), Some(_)) | (None, Some(_)) => closures.next(),
            (None, None) => None,
        }
    });
    let mut block = 0u32;
    let mut closure = 0u32;
    ids.filter_map(move |e| {
        if let Expr::Closure { is_async, .. } = exprs.get(e.ix())? {
            let row = closure;
            closure = closure.checked_add(1)?;
            return is_async.then_some((CLOSURE_BASE.checked_add(row)?, e));
        }
        let ordinal = block;
        block = block.checked_add(1)?;
        (ordinal < CLOSURE_BASE).then_some((ordinal, e))
    })
}

/// Resolve exactly the identities enumerated for this runtime body.
pub(crate) fn coroutine_expr(
    exec: &blaze_typeck::CheckedExecBody<'_>,
    ordinal: u32,
) -> Option<ExprId> {
    let exprs = exec.body().exprs;
    let checked = exec.checked();
    if !valid_coroutine_columns(exprs, checked) {
        return coroutines_in(exec).find_map(|(o, e)| (o == ordinal).then_some(e));
    }
    if let Some(row) = ordinal.checked_sub(CLOSURE_BASE) {
        let Ok(row) = usize::try_from(row) else { return None };
        let &e = checked.closures.column::<0>().get(row)?;
        return matches!(exprs.get(e.ix()), Some(Expr::Closure { is_async: true, .. }))
            .then_some(e);
    }
    let Ok(index) = usize::try_from(ordinal) else { return None };
    witnessed_blocks(exprs, checked).nth(index)
}

/// A coroutine's identity, read from its ground type: what names its state, its `Future::poll`
/// instance and its drop across bodies.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CoroutineOf {
    /// The owner fn item whose body the `async` block is written in.
    pub owner: ItemKey,
    /// The owner's instance: its ground generic arguments.
    pub owner_args: List,
    /// Its block ordinal or `CLOSURE_BASE` plus its closure ordinal ([`coroutines_in`]).
    pub ordinal: u32,
}

/// The ground type of coroutine `ordinal` of `owner` at `owner_args`, interned in `out`:
/// `PNode::Coroutine`, the checker's own identity node (the module doc). The one constructor:
/// lowering uses it for the body's blocks. Its output is a fact of the identity
/// (`LayoutFacts::coroutine`), not a part of the type.
pub fn identity(
    out: &mut PortableTys<'_>,
    owner: ItemKey,
    ordinal: u32,
    owner_args: List,
) -> Result<PTy, BuildError> {
    out.intern(PNode::Coroutine { owner, ordinal, args: owner_args })
        .map_err(BuildError::Erasure)
}

/// Ground type `ty` as a coroutine, or `None`: another type. (A future still named by its
/// expression never reaches a ground table: `ground` refuses it.)
pub fn coroutine_of(ground: PTys<'_>, ty: PTy) -> Option<CoroutineOf> {
    let PNode::Coroutine { owner, ordinal, args } = ground.get(ty).copied()? else { return None };
    Some(CoroutineOf { owner, owner_args: args, ordinal })
}

pub(crate) enum Stage {
    Direct,
    #[cfg(all(test, target_arch = "aarch64"))]
    Owned,
}

pub(crate) fn build_ready<A: Allocator + Copy>(
    exec: &blaze_typeck::CheckedExecBody<'_>,
    expr: ExprId,
    ordinal: u32,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    planned: Option<StatePlan<'_>>,
    alloc: A,
    stage: Stage,
) -> Result<BuiltCoroutine<A>, BuildError> {
    let body = &exec.body();
    let checked = exec.checked();
    let Some(Expr::AsyncBlock { body: root, .. }) = body.exprs.get(expr.ix()).copied() else {
        return Err(BuildError::Unsupported { expr, what: "an async closure frame in AIR" });
    };
    let items = adts
        .async_items()
        .ok_or(BuildError::NoLangFn { expr: Some(expr), name: "Poll and Pin" })?;
    let ty = checked.expr_ty.get(expr.ix()).ok_or(BuildError::Malformed {
        what: "an async block missing its checked type",
    })?;
    let PNode::Future(_, output, _) = checked.types.view().node(*ty).map_err(BuildError::Erasure)? else {
        return Err(BuildError::Unsupported {
            expr,
            what: "an AIR coroutine without its checked future output type",
        });
    };
    let owner_args = subst.ground.intern_list(subst.args).map_err(BuildError::Erasure)?;
    let coro_ty = identity(subst.ground, body.owner, ordinal, owner_args)?;
    let ReadyCoroutine {
        air,
        state_pointer,
        env_ty,
        unresumed,
        panic_returned,
        panic_panicked,
        poll: poll_ty,
        local_identities,
        local_exprs,
        upvar_identities,
    } = lower_ready_coroutine(
        exec,
        expr,
        root,
        output,
        items,
        planned.map_or(StatePlant::None, |plan| plan.plant),
        subst,
        adts,
        alloc,
    )?;
    let erased = Erased::new(alloc);
    let scratch = erased.handle();
    let local_identities = scratch_vec(local_identities, scratch);
    let local_exprs = scratch_vec(local_exprs, scratch);
    let upvar_identities = scratch_vec(upvar_identities, scratch);
    let mut air = guard(air, scratch);
    let direct = DirectStage::verify(&mut air.0, None, scratch, alloc)?;
    let air_view = direct.body.view();
    let (prefix_size, prefix_align, local_offsets, flag_offsets, rest_bases) = {
        let mut layouts = Layouts::with_target_layout_in(adts.target_layout(), alloc);
        let mut cx = LayoutCx { ground: subst.ground, facts: adts.facts(), scratch: subst.scratch };
        let env_id = layouts.of(env_ty, &mut cx).map_err(crate::shims::layout_error)?;
        let env_layout = layouts.get(env_id);
        let prefix_size = u32::try_from(env_layout.size).map_err(|_| BuildError::Malformed {
            what: "a coroutine environment larger than u32 bytes",
        })?;
        let prefix_align = env_layout.align;

        let mut local_offsets = scratch_vec(CapVec::<Option<u32>>::new(), scratch);
        let mut flag_offsets = scratch_vec(CapVec::<Option<u32>>::new(), scratch);
        let mut rest_bases = scratch_vec(CapVec::<Option<u32>>::new(), scratch);
        if let Some(plan) = planned {
            let ty = air_view.locals.first().ok_or(BuildError::Malformed {
                what: "a coroutine without a return local",
            })?.ty;
            let refused = |cause| BuildError::AirStageB(StageBError::LayoutAllocation { ty, cause });
            with alloc = scratch {
                local_offsets.try_resize(air_view.locals.len(), None).map_err(refused)?;
                flag_offsets.try_resize(air_view.places.len(), None).map_err(refused)?;
                rest_bases.try_resize(air_view.places.len(), None).map_err(refused)?;
            }
            // local_gate creates one root per local. All projections have a parent.
            let root_places = &direct.air.facts.root_places;
            // Distinct flow locals may share storage. Claim each identity once and
            // leave byte overlap validation to the LIR split's lifetime check.
            let mut claimed = with alloc = scratch {
                scratch_vec(CapVec::try_from_elem(false, plan.names.len()).map_err(refused)?, scratch)
            };
            for (i, local) in air_view.locals.iter().enumerate() {
                let Some(id) = local_identities.get(i).copied().flatten() else {
                    continue;
                };
                let pty = *direct.air.ground_types.get(local.ty.index()).ok_or(BuildError::Malformed {
                    what: "a coroutine local without a ground type",
                })?;
                let lid = layouts.of(pty, &mut cx).map_err(crate::shims::layout_error)?;
                let layout = layouts.get(lid);
                let Ok(size) = u32::try_from(layout.size) else {
                    continue;
                };
                let align_bytes = 1u64.checked_shl(u32::from(layout.align)).unwrap_or(0);
                if align_bytes == 0 {
                    continue;
                }
                let mut claim = |identity| {
                    let (index, row) = plan.names.indexed(identity)?;
                    if row.size != size || (size != 0 && u64::from(row.offset) % align_bytes != 0) {
                        return None;
                    }
                    let used = claimed.get_mut(index)?;
                    if *used {
                        return None;
                    }
                    *used = true;
                    Some(row)
                };
                let matched = match id {
                    Identity::Temp(e, Role::Value) => [Role::Value, Role::Result, Role::Borrow]
                        .into_iter()
                        .find_map(|role| claim(Identity::Temp(e, role))),
                    Identity::Return | Identity::Arg(_) | Identity::Binding(_)
                    | Identity::Temp(_, Role::Borrow | Role::Result | Role::Awaitee | Role::Pin) => {
                        claim(id)
                    }
                };
                if let Some(row) = matched {
                    if size > 0 {
                        *local_offsets.get_mut(i).ok_or(BuildError::Malformed {
                            what: "a coroutine local outside its offset table",
                        })? = Some(row.offset);
                    }
                    let bad = || BuildError::Malformed { what: "a coroutine root outside the place table" };
                    if let Some(root) = *root_places.get(i).ok_or_else(bad)? {
                        *flag_offsets.get_mut(root.index()).ok_or_else(bad)? = row.flag;
                        *rest_bases.get_mut(root.index()).ok_or_else(bad)? = row.rest;
                    }
                }
            }
            for &(place, id) in upvar_identities.iter() {
                if let Some(row) = plan.names.get(id) {
                    let bad = || BuildError::Malformed { what: "a coroutine upvar outside the place table" };
                    if let Some(flag) = row.flag {
                        *flag_offsets.get_mut(place.index()).ok_or_else(bad)? = Some(flag);
                    }
                    if let Some(rest) = row.rest {
                        *rest_bases.get_mut(place.index()).ok_or_else(bad)? = Some(rest);
                    }
                }
            }
            for (pid, place) in air_view.places.iter().enumerate() {
                if let Some(parent) = place.parent {
                    let bad = || BuildError::Malformed { what: "a coroutine place outside the rest-base table" };
                    let inherited = *rest_bases.get(parent.index()).ok_or_else(bad)?;
                    let slot = rest_bases.get_mut(pid).ok_or_else(bad)?;
                    if slot.is_none() {
                        *slot = inherited;
                    }
                }
            }
        }
        (prefix_size, prefix_align, local_offsets, flag_offsets, rest_bases)
    };
    let region = planned.map(|plan| CoroutineRegionPlan {
        start: plan.laid.region.start,
        end: plan.laid.region.end,
        tag_offset: plan.laid.shape.tag_offset,
        tag_ty: plan.laid.shape.tag_ty,
        size: plan.laid.shape.size,
        align: plan.laid.shape.align,
    });
    let plan = CoroutinePlan {
        state_param: 1,
        prefix_size,
        prefix_align,
        unresumed,
        panic_returned,
        panic_panicked,
        do_machine: None,
        pending_bits: 0,
        expected_tag: planned.map(|plan| (plan.laid.shape.tag_offset, plan.laid.shape.tag_ty)),
        region,
    };
    let slot_map = planned.map(|_| CoroutineSlotMap {
        local_offsets: &local_offsets,
        flag_offsets: &flag_offsets,
        rest_bases: &rest_bases,
    });
    let mut slot_locals = scratch_vec(CapVec::<(u32, Local)>::new(), scratch);
    let coroutine = AirCoroutine { ty: state_pointer, plan };
    let result = match stage {
        Stage::Direct => direct.build(
            subst, adts, Some(coroutine), slot_map, Some(&mut slot_locals), scratch, alloc,
        ),
        #[cfg(all(test, target_arch = "aarch64"))]
        Stage::Owned => {
            core::mem::drop(direct);
            let (air, _) = blaze_own::LinearGuard::dismiss(air);
            let owned = guard(air.into_owned(scratch)?, scratch);
            crate::body_layout::build_owned_coroutine(
                &owned.0, subst, adts, coroutine, slot_map, &mut slot_locals, scratch, alloc,
            )
        }
    };
    let lowered = match result {
        Ok(lowered) => lowered,
        Err(BuildError::AirStageB(StageBError::Coroutine(
            CoroutineError::UnnamedAcrossSuspend { slot },
        ))) => {
            let err_expr = slot_locals
                .iter()
                .find(|&&(s, _)| s == slot)
                .and_then(|&(_, local)| local_exprs.get(local.index()).copied().flatten())
                .unwrap_or(expr);
            return Err(BuildError::Unsupported { expr: err_expr, what: UNNAMED_ACROSS });
        }
        Err(error) => return Err(error),
    };
    let state_layout = lowered
        .lir
        .state_layout()
        .ok_or(BuildError::Malformed { what: "Stage B returned no coroutine state layout" })?;
    let state = StateShape::of(state_layout);
    let niche = niche_of(state_layout);
    if matches!(planned, Some(plan) if (plan.laid.shape, plan.laid.niche) != (state, niche)) {
        return Err(BuildError::Unsupported {
            expr,
            what: "an AIR coroutine whose split state differs from its pre-laid state",
        });
    }
    let (resume, coroutine) = lowered.lir.into_parts();
    let drop_glue = coroutine
        .ok_or(BuildError::Malformed { what: "Stage B returned no coroutine drop entry" })?;
    let drop = build_from_stage_b(
        drop_glue,
        lowered.refs.clone(),
        lowered.statics.clone(),
        lowered.vtables.clone(),
        alloc,
    );
    let resume = build_from_stage_b(resume, lowered.refs, lowered.statics, lowered.vtables, alloc);
    let poll = build_poll_entry(coro_ty, poll_ty, items, subst, adts, alloc)?;
    Ok(BuiltCoroutine {
        poll, resume, drop, state, niche,
        #[cfg(all(test, target_arch = "aarch64"))]
        slot_locals: slot_locals.as_slice().to_vec_in(alloc).into_boxed_slice(),
    })
}

fn build_poll_entry<A: Allocator + Copy>(
    coroutine: PTy,
    poll: PTy,
    items: AsyncItems,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    let receiver = subst
        .ground
        .intern(PNode::Ref(blaze_typeck::Mutbl::Mut, coroutine))
        .map_err(BuildError::Erasure)?;
    let args = subst.ground.intern_list(&[receiver]).map_err(BuildError::Erasure)?;
    let pin = subst.ground.intern(PNode::Adt(items.pin, args)).map_err(BuildError::Erasure)?;
    let target = adts.target_layout();
    let mut layouts = Layouts::with_target_layout_in(target, alloc);
    let mut cx = LayoutCx { ground: subst.ground, facts: adts.facts(), scratch: subst.scratch };
    let pin_id = layouts.of(pin, &mut cx).map_err(crate::shims::layout_error)?;
    let poll_id = layouts.of(poll, &mut cx).map_err(crate::shims::layout_error)?;
    let pin_pass = layouts
        .get(pin_id)
        .rust_pass(cx.ground.view())
        .map_err(|why| crate::shims::layout_error(LayoutError { ty: pin, why }))?;
    let poll_layout = layouts.get(poll_id);
    let poll_pass = poll_layout
        .rust_pass(cx.ground.view())
        .map_err(|why| crate::shims::layout_error(LayoutError { ty: poll, why }))?;
    let offset =
        layouts.field_offset(pin_id, 0).and_then(|offset| i32::try_from(offset).ok()).ok_or(
            BuildError::UnsupportedSig { what: "a Pin receiver without its state pointer field" },
        )?;
    let context = Pass::Scalar { ty: Ty::PTR, ext: blaze_lir::func::Ext::None, agg: false };
    let (params, returns) = abi::sig_scratch(&[pin_pass, context], &[], poll_pass, cx.scratch);
    let mut builder = Builder::new_in(target.ptr_bits(), alloc);
    let sig = builder.sig(Conv::C, Variadic::No, &params.0, &returns.0);
    builder.set_signature(sig);
    let entry = builder.create_block(BlockKind::Normal);
    builder.begin(entry);
    let passed_result = (poll_pass == Pass::Ref).then(|| builder.param(Ty::PTR));
    let receiver = builder.param(Ty::PTR);
    let context = builder.param(Ty::PTR);
    let result = if let Some(result) = passed_result {
        result
    } else {
        let size = u32::try_from(poll_layout.size).map_err(|_| BuildError::UnsupportedSig {
            what: "a coroutine Poll result larger than u32 bytes",
        })?;
        let slot = builder.slot(size.max(1), poll_layout.align, SlotKind::Temp);
        builder.slot_addr(slot)
    };
    let state = match pin_pass {
        Pass::Scalar { ty: Ty::PTR, .. } if offset == 0 => receiver,
        Pass::Ref => builder.load(Ty::PTR, Flags::NONE, receiver, offset, MemAttrs::default()),
        Pass::Scalar { .. } | Pass::Ignore | Pass::Wide { .. } | Pass::Memory { .. } | Pass::Words { .. } | Pass::Hfa { .. } => {
            return Err(BuildError::UnsupportedSig {
                what: "a Pin receiver outside the thin Rust poll ABI",
            });
        }
    };
    let call_sig = builder.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 3], &[]);
    let resume = builder.reference(RefKind::Func, 0);
    builder.call(Flags::NONE, resume, call_sig, &[result, state, context]);
    match poll_pass {
        Pass::Ref | Pass::Ignore => builder.ret(&[]),
        Pass::Scalar { ty: Ty::I1, .. } => {
            let byte = builder.load(Ty::I8, Flags::NONE, result, 0, MemAttrs::default());
            let value = builder.convert(Op::Trunc, Flags::NONE, Ty::I1, byte);
            builder.ret(&[value]);
        }
        Pass::Scalar { ty, .. } => {
            let value = builder.load(ty, Flags::NONE, result, 0, MemAttrs::default());
            builder.ret(&[value]);
        }
        Pass::Wide { metadata } => {
            let ptr_bytes = i32::from(layouts.ptr_bytes());
            let data = builder.load(Ty::PTR, Flags::NONE, result, 0, MemAttrs::default());
            let meta = builder.load(metadata, Flags::NONE, result, ptr_bytes, MemAttrs::default());
            builder.ret(&[data, meta]);
        }
        Pass::Memory { .. } | Pass::Words { .. } | Pass::Hfa { .. } => {
            return Err(BuildError::UnsupportedSig {
                what: "a Poll result outside the scalar, wide, and indirect Rust ABI",
            });
        }
    }
    let args = cx.ground.intern_list(&[coroutine]).map_err(BuildError::Erasure)?;
    let mut refs = alloc::vec::Vec::new_in(alloc);
    refs.push(Instance { item: items.resume, args });
    Ok(Built {
        func: builder.finish_verified().map_err(BuildError::Lir)?,
        refs,
        statics: alloc::vec::Vec::new_in(alloc),
        thread_locals: alloc::vec::Vec::new_in(alloc),
        vtables: alloc::vec::Vec::new_in(alloc),
        traps: alloc::vec::Vec::new_in(alloc),
        copy_insts: 0,
    })
}

/// A coroutine's facts, of its owner's generic parameters (`Param(i)`) in `types`: the answer
/// of `LayoutFacts::coroutine`.
#[derive(Clone, Copy)]
pub struct CoroutineFacts<'a> {
    pub types: PTys<'a>,
    /// Its UPVARS: a tuple with one field per capture in the checker's order, as a closure's
    /// environment is (closure.rs): `&T` for `ByRef`, `&mut T` for `ByMutRef`, `T` for
    /// `ByValue`. The first bytes of the state.
    pub env: PTy,
    /// Its output (`Future::Output`).
    pub output: PTy,
}

/// The state of one coroutine INSTANCE, as the pass laid it out: the answer of
/// `LayoutFacts::coroutine_state`, kept by whoever ran `blaze_lir::coroutine::split` on the
/// built body. Machine-independent: sizes of the target, no address.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StateShape {
    pub size: u32,
    /// The log2 of its alignment.
    pub align: u8,
    /// Where the tag is; a state never polled holds 0 there
    /// (`blaze_lir::coroutine::UNRESUMED`).
    pub tag_offset: u32,
    /// The tag's type: `i8`, `i16` or `i32`.
    pub tag_ty: Ty,
}

impl StateShape {
    /// The shape of the layout the pass returned.
    pub fn of(layout: &StateLayout) -> StateShape {
        StateShape {
            size: layout.size,
            align: layout.align,
            tag_offset: layout.tag_offset,
            tag_ty: layout.tag_ty,
        }
    }
}

/// The facts of coroutine `ordinal` of `body`, whose record is `checked`, written into `out`
/// (the seam's own table; `generics` the owner's parameter count, parents first): its upvars'
/// tuple and its output, `(env, output)`. The answer of `LayoutFacts::coroutine`; it holds no
/// expression id of the body.
///
/// The upvars are the rows of `Checked::captures` whose first column is the block (the table a
/// closure's captures are in). The Reference, "Async blocks": "Async blocks capture variables
/// from their environment using the same capture modes as closures."
pub fn coroutine_facts(
    exec: &blaze_typeck::CheckedExecBody<'_>,
    ordinal: u32,
    generics: u32,
    out: &mut PortableTys<'_>,
    scratch: Alloc<'_>,
) -> Result<(PTy, PTy), BuildError> {
    let body = &exec.body();
    let checked = exec.checked();
    let e = coroutine_expr(exec, ordinal).ok_or(BuildError::Malformed {
        what: "a coroutine ordinal missing from its owner body",
    })?;
    let count = usize::try_from(generics).map_err(|_| BuildError::Malformed {
        what: "a coroutine generic count outside the address space",
    })?;
    let mut params = scratch_vec(CapVec::<PTy>::new(), scratch);
    with alloc = scratch { params.try_reserve_exact(count) }.map_err(|cause| BuildError::Malformed {
        what: match cause {
            AllocFailure::CapacityOverflow { .. } => "a coroutine generic table exceeding host capacity",
            AllocFailure::Refused { .. } => "allocation refused for the coroutine generic table",
        },
    })?;
    for i in 0..generics {
        with alloc = scratch { params.push(out.intern(PNode::Param(i)).map_err(BuildError::Erasure)?); }
    }
    let from = checked.types.view();
    if let Some(row) = ordinal.checked_sub(CLOSURE_BASE) {
        // Expression-order recovery can restore an identity, but a misplaced
        // signature must never be attributed to another closure.
        let row = usize::try_from(row).map_err(|_| BuildError::Malformed {
            what: "an async closure row outside the address space",
        })?;
        if checked.closures.column::<0>().get(row) != Some(&e) {
            return Err(BuildError::Malformed { what: "an async closure without its closure row" });
        }
        let sig = *checked
            .closures
            .column::<2>()
            .get(row)
            .ok_or(BuildError::Malformed { what: "an async closure without a signature" })?;
        let PNode::FnPtr(sig_l, _) = from.node(sig).map_err(BuildError::Erasure)? else {
            return Err(BuildError::Malformed {
                what: "an async closure whose signature is not a fn pointer",
            });
        };
        let all = from.list(sig_l).map_err(BuildError::Erasure)?;
        let (&ret, inputs) = all
            .split_last()
            .ok_or(BuildError::Malformed { what: "an async closure signature with no output" })?;
        let out_ty = if let PNode::Future(_, out, _) = from.node(ret).map_err(BuildError::Erasure)? { out } else { ret };
        let output = crate::copy_written(from, out_ty, &params, body, out, scratch)?;
        let cap_env = crate::layout::environment(body, checked, e, &params, out, scratch)?;
        let env = if inputs.is_empty() {
            cap_env
        } else {
            let PNode::Tuple(cap_list) = out.view().node(cap_env).map_err(BuildError::Erasure)? else {
                return Err(BuildError::Malformed {
                    what: "a closure environment that is not a tuple",
                });
            };
            let cap_elems = out
                .view()
                .list(cap_list)
                .map_err(BuildError::Erasure)?;
            let count = cap_elems.len().checked_add(inputs.len()).ok_or(BuildError::Malformed {
                what: "a coroutine environment field count outside the address space",
            })?;
            let mut fields = scratch_vec(CapVec::<PTy>::new(), scratch);
            with alloc = scratch { fields.try_reserve_exact(count) }.map_err(|cause| BuildError::Malformed {
                what: match cause {
                    AllocFailure::CapacityOverflow { .. } => "a coroutine environment exceeding host capacity",
                    AllocFailure::Refused { .. } => "allocation refused for the coroutine environment",
                },
            })?;
            with alloc = scratch { fields.extend_from_slice(cap_elems); }
            for &inp in inputs {
                with alloc = scratch { fields.push(crate::copy_written(from, inp, &params, body, out, scratch)?); }
            }
            let list = out.intern_list(&fields).map_err(BuildError::Erasure)?;
            out.intern(PNode::Tuple(list)).map_err(BuildError::Erasure)?
        };
        return Ok((env, output));
    }
    let t = *checked
        .expr_ty
        .get(e.ix())
        .ok_or(BuildError::Malformed { what: "an async block without a type" })?;
    let PNode::Future(_, output, _) = from.node(t).map_err(BuildError::Erasure)? else {
        return Err(BuildError::Malformed { what: "an async block whose type is not a future" });
    };
    // As written (`copy_written`): an output or an upvar of `impl Trait`, projection or
    // another block's future type is settled where an instance grounds it.
    let output = crate::copy_written(from, output, &params, body, out, scratch)?;
    let env = crate::layout::environment(body, checked, e, &params, out, scratch)?;
    Ok((env, output))
}

/// Machine step status returned in result 0 when a `.do` body suspends at a point (`Ask`).
/// Result 1 carries the suspend point ordinal (`u32` zero-extended to `i64`).
pub const DO_STATUS_ASK: u64 = 0;
/// Machine step status returned in result 0 when a `.do` body completes (`Done`).
pub const DO_STATUS_DONE: u64 = 1;

/// Why a `.do` machine body failed to build or lower to the zero-`Pin` Machine ABI.
#[derive(Debug)]
pub enum DoMachineError {
    /// Building the body to pre-split LIR failed.
    Build(BuildError),
    /// The zero-`Pin` machine splitter (`blaze_lir::coroutine_machine::split_machine`) refused
    /// the built body.
    Machine(blaze_lir::coroutine_machine::MachineError),
}

impl From<BuildError> for DoMachineError {
    fn from(error: BuildError) -> Self {
        DoMachineError::Build(error)
    }
}

impl From<blaze_lir::coroutine_machine::MachineError> for DoMachineError {
    fn from(error: blaze_lir::coroutine_machine::MachineError) -> Self {
        DoMachineError::Machine(error)
    }
}

impl core::fmt::Display for DoMachineError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            DoMachineError::Build(error) => core::fmt::Display::fmt(error, f),
            DoMachineError::Machine(error) => core::fmt::Display::fmt(error, f),
        }
    }
}

impl core::error::Error for DoMachineError {}

/// Returns `true` if `body` contains at least one postfix `.do` suspension expression
/// (`Expr::Do`).
pub fn has_do_exprs(body: &BodyView<'_>) -> bool {
    body.exprs.iter().any(|e| matches!(e, Expr::Do(_)))
}

/// Builds a type-checked one-shot lexical `.do` body and feeds it directly into
/// [`blaze_lir::coroutine_machine::split_machine`], returning a verified zero-`Pin` sans-IO
/// machine (`step`, `on_cancel`, `layout`, and `graph`).
pub fn split_do_machine_body<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    grace_max_steps: u32,
    alloc: A,
) -> Result<blaze_lir::coroutine_machine::MachineSplit<A>, DoMachineError> {
    let (func, shape) =
        build_do_machine_body(body, checked, sig, subst, adts, grace_max_steps, alloc)?;
    let split = blaze_lir::coroutine_machine::split_machine(func.view(), shape, alloc)?;
    Ok(split)
}

/// Builds a type-checked one-shot lexical `.do` body and feeds it directly into
/// [`blaze_lir::coroutine_machine::split_machine_bounded`], enforcing `budget` on the lowered
/// zero-`Pin` machine's suspended state size (`#[blaze::max_state_bytes]`).
pub fn split_do_machine_body_bounded<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    grace_max_steps: u32,
    budget: blaze_lir::coroutine_machine::MachineBudget,
    alloc: A,
) -> Result<blaze_lir::coroutine_machine::MachineSplit<A>, DoMachineError> {
    let (func, shape) =
        build_do_machine_body(body, checked, sig, subst, adts, grace_max_steps, alloc)?;
    let split = blaze_lir::coroutine_machine::split_machine_bounded(
        func.view(),
        shape,
        budget,
        blaze_lir::coroutine_machine::MachinePlant::None,
        alloc,
    )?;
    Ok(split)
}
