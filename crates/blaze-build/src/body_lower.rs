//! Lowering from checked Rust into portable, item-relative AIR.

use core::alloc::Allocator;

use blaze_typeck::typed_body::{
    AggregateKind, AirBody, AirBodyBuilder, AirTy, Block, BlockDecl, BlockKind, BorrowKind, Callee, CalleeId,
    ConstDecl, ConstId, ConstKind, DropContext, LoanDecl, Local, LocalKind, LoweringHints, LoweringView, Operand,
    Place, PlaceId, PortableTys, Proj, Range, Span, Statement, StmtKind, SuspendKind, Unwind, Value,
};
use blaze_own::{Alloc, DropWith, Erased, LinearGuard, Vec, blaze_int::idx, cap::Vec as CapVec};
use blaze_typeck::borrow_air::identity::{Identity, Role};
use blaze_typeck::{
    BodyView, CaptureKind, Checked, Expr, ExprId, FnSig, ItemKey, List, Mutbl, PNode, PTy, Pat, PatId,
};

// Stage A host boundary. Keep build-owned inputs here so the lowering modules
// only depend on their parent and the external AIR, type and allocator APIs.
use crate::{
    Abi, Adts, AsyncItems, BecomeRefusal, BuildError, FmtPiece, FnTrait, Intrinsic, Panic, Subst,
    WitnessBuiltin, exec_body, exec_mode,
};
use crate::body_layout::{AllocLookup, ContextualDrop, cached_drop_answer, contextual_drop, mark_array_ty};
use crate::checked_lookup::{Adjustments, adjustments, expr_def};
use crate::coroutine_state::StatePlant;
use crate::drop_facts::needs_drop;
use crate::guarded::{Guarded, guard, scratch};
use crate::instance::{
    IndexSlots, Instance, MonoOutlineTarget, PtyMap, closure_method_instance, ground, ground_own,
    hash_item_key, mono_outline_instance,
};
use crate::intrinsics::{Which, simd::SimdOp};
use crate::layout::{IntRepr, LayoutCx, Layouts, Missing, PTR_BYTES};
use crate::mono_outline::{
    MonoOutlinePlan, MonoRegionKind, OutlineOpts, outline_available, plan_mono_outlines,
    visit_extended_place, visit_extended_temps,
};
use crate::shims::{layout_error, needs_drop_error};
use crate::using_cap::{UsingCapList, UsingCapQuery};

mod asm;
mod call_origin;
mod closure;
mod control;
mod epochs;
mod expr;
mod outline;
pub(crate) mod place;
mod provenance;
mod types;

pub use crate::body_layout::build_air_stage_b;

/// How a lowered AIR callee row resolves at Stage B.
///
/// Separates statically grounded Rust callees (`Direct`), runtime function pointers (`Indirect`),
/// and synthetic erased trait-method witness slots (`WitnessSlot`) at the type level so a witness
/// slot can never enter trait/instance resolution or ABI queries meant for normal Rust receivers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CalleeTarget {
    /// A statically grounded Rust function, method, or intrinsic instance.
    Direct(Instance),
    /// An indirect call through a runtime function pointer (`Callee::Value`).
    Indirect,
    /// An erased trait-method slot dispatched through a synthetic witness parameter (`Callee::WitnessMethod`).
    WitnessSlot { table: u32, slot: u32 },
}

/// AIR with the world-specific type and item identities the native builder uses.
pub struct LoweredAir<A: Allocator> {
    pub body: AirBody,
    /// Source owner for item-relative positions, including bodies with synthetic ABIs.
    pub owner: ItemKey,
    /// The callable instance, when its entry ABI is described by an instance.
    pub entry: Option<Instance>,
    /// Hidden capability operands appended to the ordinary AIR entry parameters.
    pub using_caps: UsingCapList,
    /// One ground type in `Subst::ground` per portable AIR type.
    pub ground_types: Vec<PTy, A>,
    /// One identity per AIR reference directory row.
    pub refs: Vec<ItemKey, A>,
    /// One resolved target per AIR callee row (`Direct`, `Indirect`, or erased `WitnessSlot`).
    pub callees: Vec<CalleeTarget, A>,
}

impl<A: Allocator> DropWith<Alloc<'_>> for LoweredAir<A> {
    fn drop_with(self, alloc: Alloc<'_>) {
        // Keep `A` concrete under bootstrap compilers that do not propagate transitive Drop through `LoweredAir<A>`.
        let _ = core::any::type_name::<A>();
        self.body.drop_with(alloc);
        core::mem::drop(self.ground_types);
        core::mem::drop(self.refs);
        core::mem::drop(self.callees);
    }
}

pub(crate) struct LowerFacts {
    pub(crate) has_drop: bool,
    pub(crate) has_landing: bool,
    pub(crate) has_suspend: bool,
    pub(crate) first_suspend_span: Option<Span>,
    pub(crate) first_do_span: Option<Span>,
    pub(crate) root_places: CapVec<Option<PlaceId>>,
}

impl DropWith<Alloc<'_>> for LowerFacts {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.root_places.drop_with(alloc);
    }
}

impl LowerFacts {
    pub(crate) fn hints(&self) -> LoweringHints<'_> {
        LoweringHints {
            has_drop: Some(self.has_drop),
            has_landing: Some(self.has_landing),
            has_suspend: Some(self.has_suspend),
            first_suspend_span: self.first_suspend_span,
            root_places: Some(&self.root_places),
        }
    }
}

/// Builder columns remain in emission order. Only the owned API needs to
/// move statements into logical block order.
pub(crate) struct DirectAirLowering<A: Allocator> {
    pub(crate) builder: AirBodyBuilder,
    pub(crate) stmt_order: Option<CapVec<u32>>,
    pub(crate) facts: LowerFacts,
    pub(crate) air_types: PtyMap<AirTy, A>,
    pub(crate) drop_answers: PtyMap<bool, A>,
    pub(crate) array_tys: CapVec<u64>,
    pub(crate) owner: ItemKey,
    pub(crate) entry: Option<Instance>,
    pub(crate) using_caps: UsingCapList,
    pub(crate) ground_types: Vec<PTy, A>,
    pub(crate) refs: Vec<ItemKey, A>,
    pub(crate) callees: Vec<CalleeTarget, A>,
}

impl<A: Allocator> DropWith<Alloc<'_>> for DirectAirLowering<A> {
    fn drop_with(self, alloc: Alloc<'_>) {
        // As for LoweredAir, keep the allocator and owned columns visible to bootstrap.
        let _ = core::any::type_name::<A>();
        self.builder.drop_with(alloc);
        self.stmt_order.drop_with(alloc);
        self.facts.drop_with(alloc);
        core::mem::drop(self.air_types);
        core::mem::drop(self.drop_answers);
        self.array_tys.drop_with(alloc);
        core::mem::drop(self.ground_types);
        core::mem::drop(self.refs);
        core::mem::drop(self.callees);
    }
}

impl<A: Allocator> DirectAirLowering<A> {
    pub(crate) fn view(&self) -> LoweringView<'_> {
        self.builder.as_lowering(self.stmt_order.as_deref())
    }

    pub(crate) fn into_owned(self, alloc: Alloc<'_>) -> Result<LoweredAir<A>, BuildError> {
        #[cfg(test)]
        crate::lowering_counts::materialize();
        let mut builder = guard(self.builder, alloc);
        self.facts.drop_with(alloc);
        self.array_tys.drop_with(alloc);
        if let Some(order) = self.stmt_order {
            let mut order = scratch(order, alloc);
            if order.len() != builder.0.statements.len() {
                return Err(malformed("an AIR statement order with the wrong length"));
            }
            // For each permutation cycle, move the next physical row into
            // the current logical position and mark that position complete.
            for start in 0..order.len() {
                let mut at = start;
                loop {
                    let slot = order.get_mut(at).ok_or(malformed("an AIR statement order index"))?;
                    let next = idx(core::mem::replace(slot, ix(at)?));
                    if next == start {
                        break;
                    }
                    if next >= order.len() || next == at {
                        return Err(malformed("an invalid AIR statement permutation"));
                    }
                    builder.0.statements.swap(at, next);
                    #[cfg(test)]
                    crate::lowering_counts::copy_rows(2);
                    at = next;
                }
            }
        }
        let (builder, _) = LinearGuard::dismiss(builder);
        let mut air = guard(builder.finish(), alloc);
        air.0.check().map_err(BuildError::AirBody)?;
        let (body, _) = LinearGuard::dismiss(air);
        Ok(LoweredAir {
            body,
            owner: self.owner,
            entry: self.entry,
            using_caps: self.using_caps,
            ground_types: self.ground_types,
            refs: self.refs,
            callees: self.callees,
        })
    }
}

/// Lower an executable function into Stage A AIR. Verification clauses stay in typeck.
pub fn lower_checked_to_air<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<LoweredAir<A>, BuildError> {
    let exec = exec_body(body, checked, subst.scratch)?;
    let erased = Erased::new(&alloc);
    lower_checked_direct(
        &exec, sig, subst, adts, alloc, LowerEntry::Owned { source_entry: true },
    )?.into_owned(erased.handle())
}

/// The ordinary build entry rejects bad instance arguments before querying the ABI.
/// Owned AIR has historically reported those together with parameter count errors.
pub(crate) enum LowerEntry {
    Build,
    Owned { source_entry: bool },
}

pub(crate) fn lower_checked_direct<A: Allocator + Copy>(
    exec: &blaze_typeck::CheckedExecBody<'_>,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
    entry: LowerEntry,
) -> Result<DirectAirLowering<A>, BuildError> {
    let body = &exec.body();
    let checked = exec.checked();
    exec_mode(sig.fn_mode)?;
    let generics = sig.parent_count.checked_add(sig.own_count);
    let (source_entry, wrong_args) = match entry {
        LowerEntry::Build => {
            let count = generics.ok_or(malformed("a generic count past u32"))?;
            if subst.args.len() != idx(count) {
                return Err(malformed("an instance whose argument count is not its fn's generic count"));
            }
            (true, false)
        }
        LowerEntry::Owned { source_entry } => {
            let count = generics.ok_or(malformed("generic count"))?;
            (source_entry, subst.args.len() != idx(count))
        }
    };
    let variadic = adts.c_variadic(body.owner);
    let input_count = sig.call_inputs().count();
    if wrong_args
        || sig.c_variadic != variadic.is_some()
        || input_count.checked_add(usize::from(variadic.is_some())) != Some(body.params.len())
        || variadic.map_or(false, |fixed| idx(fixed) != input_count)
    {
        return Err(malformed("checked AIR function parameter count"));
    }
    let erased = Erased::new(&alloc);
    let arena = erased.handle();
    let backing = alloc;
    with alloc = arena
    {
        let mut cx = Lower::new(body, checked, subst, adts, backing, arena);
        #[cfg(test)]
        crate::lowering_counts::visit();
        cx.function(exec, sig)?;
        cx.finish_direct(source_entry)
    }
}

/// Lower a closure's principal implementation using its checked environment and call trait.
pub fn lower_closure_to_air<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    closure: ExprId,
    which: FnTrait,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<LoweredAir<A>, BuildError> {
    let erased = Erased::new(&alloc);
    exec_mode(adts.fn_sig_meta(body.owner).fn_mode)?;
    let exec = exec_body(body, checked, subst.scratch)?;
    let closure = exec.expr(closure).ok_or(malformed("a verification closure reached AIR"))?;
    // This entry has only the checked owner body, just like coroutine lowering.
    lower_closure_direct(&exec, closure, which, None, subst, adts, alloc)?.into_owned(erased.handle())
}

fn allocator_parameter(sig: &FnSig<'_>) -> Result<Option<usize>, BuildError> {
    let Some(cap) = sig.using_params.iter().find(|p| p.cap() == crate::UsingCap::Alloc) else {
        return Ok(None);
    };
    let skipped = sig.caller_location_param().is_some_and(|p| p.param_index < cap.param_index);
    idx(cap.param_index).checked_sub(usize::from(skipped)).map(Some)
        .ok_or(malformed("an invalid allocator parameter index"))
}

pub(crate) fn lower_closure_direct<A: Allocator + Copy>(
    exec: &blaze_typeck::CheckedExecBody<'_>,
    closure: ExprId,
    which: FnTrait,
    owner_sig: Option<&FnSig<'_>>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<DirectAirLowering<A>, BuildError> {
    let body = &exec.body();
    let checked = exec.checked();
    let erased = Erased::new(&alloc);
    let arena = erased.handle();
    let backing = alloc;
    with alloc = arena
    {
        let mut cx = Lower::new(body, checked, subst, adts, backing, arena);
        #[cfg(test)]
        crate::lowering_counts::visit();
        let provider = match owner_sig.map(allocator_parameter).transpose()? {
            Some(Some(slot)) => closure::OwnerAlloc::Signature(*body.params.get(slot)
                .ok_or(malformed("a missing owner allocator parameter"))?),
            Some(None) => closure::OwnerAlloc::None,
            None => closure::OwnerAlloc::CheckedParams,
        };
        cx.closure(closure, which, provider)?;
        cx.finish_direct(false)
    }
}

pub(crate) struct ReadyCoroutine<A: Allocator> {
    pub air: DirectAirLowering<A>,
    pub state_pointer: AirTy,
    pub env_ty: PTy,
    pub unresumed: Block,
    pub panic_returned: Option<Block>,
    pub panic_panicked: Option<Block>,
    pub poll: PTy,
    pub local_identities: CapVec<Option<Identity>>,
    pub local_exprs: CapVec<Option<ExprId>>,
    pub upvar_identities: CapVec<(PlaceId, Identity)>,
}

#[derive(Clone, Copy)]
pub(super) struct CoroLower {
    state: Local,
    unresumed: Block,
    pub(super) cx: PlaceId,
    pub(super) result: PlaceId,
    pub(super) poll_ty: AirTy,
    pub(super) items: AsyncItems,
    pub(super) plant: StatePlant,
}

#[expect(clippy::too_many_arguments, reason = "explicit coroutine lowering inputs avoid ambient state")]
pub(crate) fn lower_ready_coroutine<A: Allocator + Copy>(
    exec: &blaze_typeck::CheckedExecBody<'_>,
    expr: ExprId,
    root: ExprId,
    output: PTy,
    items: AsyncItems,
    plant: StatePlant,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    backing: A,
) -> Result<ReadyCoroutine<A>, BuildError> {
    let body = &exec.body();
    let checked = exec.checked();
    let erased = Erased::new(backing);
    let arena = erased.handle();
    with alloc = arena
    {
        let mut cx = Lower::new(body, checked, subst, adts, backing, arena);
        cx.track_identities = true;
        let entry = cx.block(BlockKind::Normal)?;
        cx.begin(entry)?;
        let unit = cx.new_type(PNode::Tuple(List::EMPTY))?;
        cx.local(unit, NonParamLocalKind::Return, true)?;
        let unit_ground = cx.ground_row(unit)?;
        let cx_pointer = cx.new_type(PNode::Ptr(Mutbl::Mut, unit_ground))?;

        let mut stored = scratch(CapVec::new(), arena);
        let mut referents = scratch(CapVec::new(), arena);
        for field in checked.env_fields_by::<blaze_typeck::Places>(expr) {
            let ty =
                field.place_ty(checked).ok_or(malformed("a coroutine's captured place type"))?;
            let referent = cx.check_type(ty)?;
            let wrapped = cx.capture_type(field, referent)?;
            stored.push(cx.ground_row(wrapped)?);
            referents.push((field, wrapped, referent));
        }
        let env_list = cx
            .subst
            .ground
            .intern_list(&stored)
            .map_err(BuildError::Erasure)?;
        let env_ty = cx.new_type(PNode::Tuple(env_list))?;
        let env_ground = cx.ground_row(env_ty)?;
        let state_pointer = cx.new_type(PNode::Ptr(Mutbl::Mut, env_ground))?;

        let output = cx.check_type(output)?;
        let output_ground = cx.ground_row(output)?;
        let args = cx
            .subst
            .ground
            .intern_list(&[output_ground])
            .map_err(BuildError::Erasure)?;
        let poll = cx.new_type(PNode::Adt(items.poll, args))?;
        let poll_ground = cx.ground_row(poll)?;
        let result_ptr = cx.new_type(PNode::Ptr(Mutbl::Mut, poll_ground))?;
        let result = cx.declare_param(AbiParamTy::from_synthetic(result_ptr), 0, false)?;
        let state = cx.declare_param(AbiParamTy::from_synthetic(state_pointer), 1, false)?;
        let cx_param = cx.declare_param(AbiParamTy::from_synthetic(cx_pointer), 2, false)?;
        let dest = cx.project(result, Proj::Deref, poll)?;
        let env_place = cx.project(state, Proj::Deref, env_ty)?;

        let span = cx.span(expr);
        for (i, &(capture, field_ty, referent_ty)) in referents.iter().enumerate() {
            let field = cx.project(env_place, Proj::Field(ix(i)?), field_ty)?;
            let referent = if capture.how == CaptureKind::ByValue {
                field
            } else {
                cx.project(field, Proj::Deref, referent_ty)?
            };
            if capture.is_whole() {
                cx.bind(capture.base, referent)?;
            }
            if capture.how == CaptureKind::ByValue && capture.is_whole() {
                cx.work.0.upvar_identities.push((field, Identity::Binding(capture.base)));
            }
            cx.work.0.capture_fields.push(capture);
            cx.work.0.captures.push(closure::CapturePlace { field, referent });
        }
        cx.prepare_captures(expr, closure::CaptureReceiver::Coroutine, closure::OwnerAlloc::CheckedParams)?;
        let resume_entry = cx.current.take();
        let unresumed = cx.block(BlockKind::Normal)?;
        cx.begin(unresumed)?;
        for i in (0..cx.work.0.live.len()).rev() {
            let live = *cx.work.0.live.get(i).ok_or(malformed("a coroutine capture drop"))?;
            if live.drop != DropAction::None {
                let next = cx.block(BlockKind::Normal)?;
                let resolved = cx.resolve_drop_for_site(live.place, live.drop, Some(i))?;
                cx.emit_drop(resolved, live.place, next, Unwind::Terminate, span)?;
                cx.begin(next)?;
            }
        }
        cx.emit(StmtKind::Cancelled, cx.span(root))?;
        cx.current = resume_entry;

        let ret = cx.local_with_identity(
            output,
            NonParamLocalKind::Temp(root.0),
            true,
            None,
            Some(root),
        )?;
        cx.ret = Some(ret);
        cx.ready = Some((dest, poll, items.ready));
        cx.coro = Some(CoroLower {
            state: cx.place_row(state)?.local,
            unresumed,
            cx: cx_param,
            result: dest,
            poll_ty: poll,
            items,
            plant,
        });
        #[cfg(test)]
        crate::lowering_counts::visit();
        cx.lower_into(root, ret)?;
        if cx.current.is_some() {
            cx.return_now(cx.span(root))?;
        }
        let panic_returned = cx.coroutine_panic_block("panic_const_async_fn_resumed", span)?;
        let panic_panicked = cx.coroutine_panic_block("panic_const_async_fn_resumed_panic", span)?;

        let local_identities = scratch(blaze_own::replace_linear(&mut cx.work.0.local_identities, CapVec::new()), arena);
        let local_exprs = scratch(blaze_own::replace_linear(&mut cx.work.0.local_exprs, CapVec::new()), arena);
        let upvar_identities = scratch(blaze_own::replace_linear(&mut cx.work.0.upvar_identities, CapVec::new()), arena);
        Ok(ReadyCoroutine {
            air: cx.finish_direct(false)?,
            state_pointer,
            env_ty: env_ground,
            unresumed,
            panic_returned,
            panic_panicked,
            poll: poll_ground,
            local_identities: LinearGuard::dismiss(local_identities),
            local_exprs: LinearGuard::dismiss(local_exprs),
            upvar_identities: LinearGuard::dismiss(upvar_identities),
        })
    }
}

mod local_gate {
    use blaze_typeck::typed_body::{AirBodyBuilder, AirTy, Local, LocalDecl, LocalKind, Place, PlaceId};
    use blaze_own::{Alloc, cap::Vec};

    use super::{BuildError, NonParamLocalKind, ix};

    /// Wire/caller ABI type of an AIR entry parameter (from `FnSig`, a closure's checked `FnPtr`
    /// signature, a synthetic receiver/coroutine ABI, or a C-variadic `...` slot).
    ///
    /// Kept distinct from [`super::BindingTy`] so peeled match-ergonomics pattern types
    /// (`checked.pat_ty` / `checked.local_ty`) cannot be passed to [`super::Lower::declare_param`]
    /// by construction.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    #[repr(transparent)]
    pub(super) struct AbiParamTy(AirTy);

    impl AbiParamTy {
        pub(super) const fn from_sig(ty: AirTy) -> Self {
            Self(ty)
        }

        pub(super) const fn from_synthetic(ty: AirTy) -> Self {
            Self(ty)
        }

        /// Trailing C-variadic `...` (`VaListImpl`) parameter slot, which has no `FnSig::inputs`
        /// entry and never participates in reference-peeling match ergonomics.
        pub(super) const fn from_variadic_pat(ty: AirTy) -> Self {
            Self(ty)
        }

        pub(super) const fn air_ty(self) -> AirTy {
            self.0
        }
    }

    fn push(
        air: &mut AirBodyBuilder,
        roots: &mut Vec<Option<PlaceId>>,
        ty: AirTy,
        kind: LocalKind,
        mutable: bool,
    ) -> Result<PlaceId, BuildError> using alloc: Alloc<'_> {
        let local = Local(ix(air.locals.len())?);
        let place = PlaceId(ix(air.places.len())?);
        air.locals.push(LocalDecl {
            ty,
            kind,
            mutable,
            drop_context: None,
            region_alloc: false,
        });
        air.places.push(Place { local, parent: None, projection: None, ty });
        roots.push(Some(place));
        Ok(place)
    }

    pub(super) fn param(
        air: &mut AirBodyBuilder,
        roots: &mut Vec<Option<PlaceId>>,
        ty: AbiParamTy,
        index: u32,
        mutable: bool,
    ) -> Result<PlaceId, BuildError> using alloc: Alloc<'_> {
        push(air, roots, ty.air_ty(), LocalKind::Param(index), mutable)
    }

    pub(super) fn non_param(
        air: &mut AirBodyBuilder,
        roots: &mut Vec<Option<PlaceId>>,
        ty: AirTy,
        kind: NonParamLocalKind,
        mutable: bool,
    ) -> Result<PlaceId, BuildError> using alloc: Alloc<'_> {
        let kind = match kind {
            NonParamLocalKind::Return => LocalKind::Return,
            NonParamLocalKind::Var(pat) => LocalKind::Var(pat),
            NonParamLocalKind::Temp(expr) => LocalKind::Temp(expr),
        };
        push(air, roots, ty, kind, mutable)
    }
}

use local_gate::AbiParamTy;

/// Checked pattern or binding type from `checked.pat_ty` / `checked.local_ty` (after match
/// ergonomics reference peeling). Refused by [`Lower::declare_param`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(transparent)]
pub(super) struct BindingTy(AirTy);

impl BindingTy {
    pub(super) const fn from_checked(ty: AirTy) -> Self {
        Self(ty)
    }

    pub(super) const fn air_ty(self) -> AirTy {
        self.0
    }
}

/// Non-parameter local kinds accepted by [`Lower::local`]; entry parameters must go through
/// [`Lower::declare_param`] with an [`AbiParamTy`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum NonParamLocalKind {
    Return,
    Var(u32),
    Temp(u32),
}

#[derive(Clone, Copy)]
struct PendingBlock {
    kind: BlockKind,
    first: Option<u32>,
    last: Option<u32>,
    incoming: bool,
    incoming_goto: bool,
}

const NO_STMT: u32 = u32::MAX;

/// Identity of a lexical allocator binding or an opaque result within one lowered body.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AllocRegionId(pub u32);

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CallAlloc {
    None,
    Active { region: AllocRegionId, ordinal: usize },
    Foreign,
}

/// Witness for an owner that cannot be destroyed with the available binding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WrongAllocatorDrop {
    pub local: Local,
    pub origin_region: AllocRegionId,
    pub active_region: Option<AllocRegionId>,
}

#[derive(Clone, Copy)]
struct AllocScope {
    region: AllocRegionId,
    // Lexical binding used by calls. A captured field may need a separate
    // AIR local in `place` for DropWith teardown.
    source: PlaceId,
    place: PlaceId,
    live_index: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OriginRegion {
    Unwritten,
    Exact(AllocRegionId),
    Conflict(WrongAllocatorDrop),
}

impl OriginRegion {
    fn join(self, incoming: Self, local: Local) -> Self {
        match (self, incoming) {
            (Self::Conflict(_), _) | (_, Self::Unwritten) => self,
            (_, Self::Conflict(wrong)) => Self::Conflict(WrongAllocatorDrop { local, ..wrong }),
            (Self::Unwritten, Self::Exact(_)) => incoming,
            (Self::Exact(a), Self::Exact(b)) if a == b => self,
            (Self::Exact(a), Self::Exact(b)) => Self::Conflict(WrongAllocatorDrop {
                local, origin_region: b, active_region: Some(a),
            }),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RefTarget {
    Place(PlaceId),
    External(Option<AllocRegionId>),
    Ambiguous,
}

impl RefTarget {
    fn join(self, other: Self) -> Self {
        if self == other { self } else { Self::Ambiguous }
    }
}

#[derive(Clone, Copy)]
struct OriginEdge {
    src: PlaceId,
    src_epoch: u32,
    dest: PlaceId,
    dest_epoch: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CallCheckKind {
    Owner,
    NoConflict,
    Ref,
    Provider,
}

#[derive(Clone, Copy)]
struct CheckedCall {
    loop_id: u32,
    place: PlaceId,
    epoch: u32,
    expected_region: AllocRegionId,
    kind: CallCheckKind,
}

#[derive(Clone, Copy)]
struct CheckedCapture {
    loop_id: u32,
    expr: ExprId,
    place: PlaceId,
    epoch: u32,
    expected_region: Option<AllocRegionId>,
    is_ref: bool,
}

#[derive(Clone, Copy)]
struct CheckedReturn {
    loop_id: u32,
    place: PlaceId,
    epoch: u32,
    entry_region: AllocRegionId,
}

#[derive(Clone, Copy)]
struct LoopWrite {
    loop_id: u32,
    block: Block,
    place: PlaceId,
}

#[derive(Clone, Copy)]
struct IndirectRefWrite {
    base: PlaceId,
    epoch: u32,
    loop_id: u32,
    block: Block,
}

#[derive(Clone, Copy)]
struct EmittedDrop {
    stmt_index: u32,
    place: PlaceId,
    region: AllocRegionId,
    epoch: u32,
}

pub(crate) const WRONG_ALLOC_DROP: &str = "wrong using alloc region to drop local across `with alloc` boundary";
pub(crate) const MISSING_DROP_ALLOC: &str = "missing using alloc: Alloc<'_> to drop local";
pub(crate) const INCOMPATIBLE_DROP_ALLOC: &str = "incompatible using alloc provider to drop local";

#[derive(Clone, Copy)]
struct Live {
    place: PlaceId,
    drop: DropAction,
    storage: bool,
    cleanup: Option<Block>,
    super_block: Option<ExprId>,
}

#[derive(Clone, Copy)]
enum DropRefusal {
    WrongAllocator(WrongAllocatorDrop),
    Provider(&'static str),
    Aggregate(&'static str),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DropAction {
    None,
    Ordinary,
    Fields { start: usize, end: usize },
    // A DropPlace used only to prove the value was moved on every exit.
    Unresolved,
    Context { region: Option<AllocRegionId>, binding: Local, needs_drop: bool, is_bump_alloc: bool },
}

impl DropAction {
    fn statement(self, place: PlaceId, next: Block, unwind: Unwind) -> Option<StmtKind> {
        Some(match self {
            Self::None | Self::Fields { .. } => return None,
            Self::Ordinary | Self::Unresolved => StmtKind::DropPlace { place, next, unwind },
            Self::Context { binding, needs_drop, is_bump_alloc, .. } => StmtKind::DropWith {
                place,
                ctx: binding,
                is_bump_alloc,
                needs_drop,
                next,
                unwind,
            },
        })
    }
}

#[derive(Clone, Copy)]
struct Target {
    loop_id: u32,
    expr: ExprId,
    dest: PlaceId,
    head: Option<Block>,
    backedge: bool,
    local_mark: usize,
    alloc_scope_mark: usize,
    exit: Block,
    mark: usize,
    defer_mark: usize,
}

// One teardown obligation for the whole lowering pass, including early returns.
#[blaze::linear]
struct LowerScratch {
    blocks: CapVec<PendingBlock>,
    stmt_next: CapVec<u32>,
    type_children: CapVec<AirTy>,
    pending_types: CapVec<types::PendingType>,
    proj_places: CapVec<PlaceId>,
    field_expanded_words: CapVec<u64>,
    bindings: CapVec<Option<PlaceId>>,
    capture_fields: CapVec<blaze_typeck::EnvField>,
    captures: CapVec<closure::CapturePlace>,
    coroutine_provider: Option<(Local, PlaceId)>,
    alloc_scopes: CapVec<AllocScope>,
    // Append-only in region order, including scopes already popped at loop exit.
    scoped_regions: CapVec<AllocRegionId>,
    provider_regions: CapVec<Option<AllocRegionId>>,
    provider_writes: CapVec<Option<PlaceId>>,
    origin_regions: CapVec<OriginRegion>,
    referents: CapVec<Option<RefTarget>>,
    place_epochs: CapVec<u32>,
    emitted_drops: CapVec<EmittedDrop>,
    origin_edges: CapVec<OriginEdge>,
    reference_edges: CapVec<(OriginEdge, bool)>,
    checked_calls: CapVec<CheckedCall>,
    checked_captures: CapVec<CheckedCapture>,
    checked_returns: CapVec<CheckedReturn>,
    loop_writes: CapVec<LoopWrite>,
    indirect_ref_writes: CapVec<IndirectRefWrite>,
    emitted_drop_locals: CapVec<bool>,
    // Each root heads a list of projected reference fields on that local.
    reference_fields: CapVec<Option<PlaceId>>,
    local_decl_regions: CapVec<Option<AllocRegionId>>,
    live: CapVec<Live>,
    drop_fields: CapVec<(PlaceId, DropAction)>,
    scheduled: CapVec<Option<DropAction>>,
    unresolved: CapVec<(PlaceId, DropRefusal)>,
    // Places borrowed by the current let initializer, including through branch results.
    active_extended: CapVec<ExprId>,
    defers: CapVec<ExprId>,
    targets: CapVec<Target>,
    local_identities: CapVec<Option<Identity>>,
    local_exprs: CapVec<Option<ExprId>>,
    upvar_identities: CapVec<(PlaceId, Identity)>,
}

impl DropWith<Alloc<'_>> for LowerScratch {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.blocks.drop_with(alloc);
        self.stmt_next.drop_with(alloc);
        self.type_children.drop_with(alloc);
        self.pending_types.drop_with(alloc);
        self.proj_places.drop_with(alloc);
        self.field_expanded_words.drop_with(alloc);
        self.bindings.drop_with(alloc);
        self.capture_fields.drop_with(alloc);
        self.captures.drop_with(alloc);
        self.alloc_scopes.drop_with(alloc);
        self.scoped_regions.drop_with(alloc);
        self.provider_regions.drop_with(alloc);
        self.provider_writes.drop_with(alloc);
        self.origin_regions.drop_with(alloc);
        self.referents.drop_with(alloc);
        self.place_epochs.drop_with(alloc);
        self.emitted_drops.drop_with(alloc);
        self.origin_edges.drop_with(alloc);
        self.reference_edges.drop_with(alloc);
        self.checked_calls.drop_with(alloc);
        self.checked_captures.drop_with(alloc);
        self.checked_returns.drop_with(alloc);
        self.loop_writes.drop_with(alloc);
        self.indirect_ref_writes.drop_with(alloc);
        self.emitted_drop_locals.drop_with(alloc);
        self.reference_fields.drop_with(alloc);
        self.local_decl_regions.drop_with(alloc);
        self.live.drop_with(alloc);
        self.drop_fields.drop_with(alloc);
        self.scheduled.drop_with(alloc);
        self.unresolved.drop_with(alloc);
        self.active_extended.drop_with(alloc);
        self.defers.drop_with(alloc);
        self.targets.drop_with(alloc);
        self.local_identities.drop_with(alloc);
        self.local_exprs.drop_with(alloc);
        self.upvar_identities.drop_with(alloc);
    }
}

struct Lower<'a, 'b, 'v, 'c, 'g, 's, 't, A: Allocator + Copy> {
    body: &'b BodyView<'v>,
    checked: &'b Checked<'c>,
    subst: &'g mut Subst<'s, 't>,
    adts: &'b dyn Adts,
    air: Guarded<'a, AirBodyBuilder>,
    current: Option<Block>,
    facts: Guarded<'a, LowerFacts>,
    first_suspend_block: u32,
    first_do_block: u32,
    drop_answers: PtyMap<bool, A>,
    array_tys: Guarded<'a, CapVec<u64>>,
    work: Guarded<'a, LowerScratch>,
    expr_scratch: Guarded<'a, expr::ExprScratch>,
    ground_types: Vec<PTy, A>,
    air_types: PtyMap<AirTy, A>,
    refs: Vec<ItemKey, A>,
    ref_slots: IndexSlots<A>,
    proj_slots: IndexSlots<A>,
    callees: Vec<CalleeTarget, A>,
    in_defer: bool,
    using_caps: UsingCapList,
    own_alloc_ordinal: Option<(usize, Mutbl)>,
    next_alloc_region: u32,
    entry_alloc_region: Option<AllocRegionId>,
    entry_unmapped_region: Option<AllocRegionId>,
    control_depth: u32,
    next_loop_id: u32,
    allocator: AllocLookup,
    outline_plan: MonoOutlinePlan<'a>,
    resume: Option<Block>,
    ret: Option<PlaceId>,
    ready: Option<(PlaceId, AirTy, u32)>,
    coro: Option<CoroLower>,
    track_identities: bool,
    depth: u32,
    backing: A,
}

fn missing_record(missing: Missing) -> BuildError {
    BuildError::MissingRecord { item: missing.item }
}

fn malformed(what: &'static str) -> BuildError {
    BuildError::Malformed { what }
}

fn list_range(list: List) -> Result<core::ops::Range<usize>, BuildError> {
    let end = list.start.checked_add(list.len).ok_or(malformed("a typed-body list past u32"))?;
    let index = |n: u32| usize::try_from(n).map_err(|_| malformed("a typed-body list past usize"));
    Ok(index(list.start)?..index(end)?)
}

fn ix(len: usize) -> Result<u32, BuildError> {
    u32::try_from(len).map_err(|_| malformed("an AIR column past u32"))
}

#[inline]
#[blaze::max_complexity(O(1))]
fn hash_proj_key(parent: PlaceId, projection: Proj) -> u64 {
    let p_hash = match projection {
        Proj::Field(index) => 1u64 ^ (u64::from(index) << 8),
        Proj::Fields(mask) => {
            let [a, b, c, d] = mask.0;
            2u64 ^ a ^ b.rotate_left(13) ^ c.rotate_left(29) ^ d.rotate_left(47)
        }
        Proj::Deref => 3u64,
        Proj::DerefBox => 4u64,
        Proj::Index(local) => 5u64 ^ (u64::from(local.0) << 8),
        Proj::ConstIndex { offset, min_length, from_end } => {
            6u64
                ^ (u64::from(offset) << 8)
                ^ (u64::from(min_length) << 36)
                ^ (u64::from(from_end) << 4)
        }
        Proj::Subslice { from, to, from_end } => {
            7u64
                ^ (u64::from(from) << 8)
                ^ (u64::from(to) << 36)
                ^ (u64::from(from_end) << 4)
        }
        Proj::Downcast(variant) => 8u64 ^ (u64::from(variant) << 8),
    };
    u64::from(parent.0).wrapping_mul(0x9e37_79b9_7f4a_7c15)
        ^ p_hash.wrapping_mul(0xbf58_476d_1ce4_e5b9)
}

impl<'a, 'b, 'v, 'c, 'g, 's, 't, A: Allocator + Copy> Lower<'a, 'b, 'v, 'c, 'g, 's, 't, A> {
    fn new(
        body: &'b BodyView<'v>,
        checked: &'b Checked<'c>,
        subst: &'g mut Subst<'s, 't>,
        adts: &'b dyn Adts,
        backing: A,
        arena: Alloc<'a>,
    ) -> Self {
        let bindings = with alloc = arena {
            CapVec::from_elem(None, body.pats.len())
        };
        Self {
            body,
            checked,
            subst,
            adts,
            air: guard(AirBodyBuilder::new(PortableTys::new()), arena),
            current: None,
            first_suspend_block: u32::MAX,
            first_do_block: u32::MAX,
            facts: guard(LowerFacts {
                has_drop: false,
                has_landing: false,
                has_suspend: false,
                first_suspend_span: None,
                first_do_span: None,
                root_places: CapVec::new(),
            }, arena),
            drop_answers: PtyMap::new_in(backing),
            array_tys: guard(CapVec::new(), arena),
            work: guard(LowerScratch {
                blocks: CapVec::new(),
                stmt_next: CapVec::new(),
                type_children: CapVec::new(),
                pending_types: CapVec::new(),
                proj_places: CapVec::new(),
                field_expanded_words: CapVec::new(),
                bindings,
                capture_fields: CapVec::new(),
                captures: CapVec::new(),
                coroutine_provider: None,
                alloc_scopes: CapVec::new(),
                scoped_regions: CapVec::new(),
                provider_regions: CapVec::new(),
                provider_writes: CapVec::new(),
                origin_regions: CapVec::new(),
                referents: CapVec::new(),
                place_epochs: CapVec::new(),
                emitted_drops: CapVec::new(),
                origin_edges: CapVec::new(),
                reference_edges: CapVec::new(),
                checked_calls: CapVec::new(),
                checked_captures: CapVec::new(),
                checked_returns: CapVec::new(),
                loop_writes: CapVec::new(),
                indirect_ref_writes: CapVec::new(),
                emitted_drop_locals: CapVec::new(),
                reference_fields: CapVec::new(),
                local_decl_regions: CapVec::new(),
                live: CapVec::new(),
                drop_fields: CapVec::new(),
                scheduled: CapVec::new(),
                unresolved: CapVec::new(),
                active_extended: CapVec::new(),
                defers: CapVec::new(),
                targets: CapVec::new(),
                local_identities: CapVec::new(),
                local_exprs: CapVec::new(),
                upvar_identities: CapVec::new(),
            }, arena),
            expr_scratch: guard(expr::ExprScratch::new(), arena),
            ground_types: Vec::new_in(backing),
            air_types: PtyMap::new_in(backing),
            refs: Vec::new_in(backing),
            ref_slots: IndexSlots::new_in(backing),
            proj_slots: IndexSlots::new_in(backing),
            callees: Vec::new_in(backing),
            in_defer: false,
            using_caps: UsingCapList::EMPTY,
            own_alloc_ordinal: None,
            next_alloc_region: 0,
            entry_alloc_region: None,
            entry_unmapped_region: None,
            control_depth: 0,
            next_loop_id: 0,
            allocator: AllocLookup::default(),
            outline_plan: MonoOutlinePlan::empty_in(arena),
            resume: None,
            ret: None,
            ready: None,
            coro: None,
            track_identities: false,
            depth: 0,
            backing,
        }
    }

    fn coroutine_panic_block(
        &mut self,
        lang_name: &str,
        span: Span,
    ) -> Result<Option<Block>, BuildError> using alloc: Alloc<'a> {
        let Some(item) = self.adts.lang_fn(lang_name) else {
            return Ok(None);
        };
        let block = self.block(BlockKind::Normal)?;
        self.begin(block)?;
        let callee = self.direct_callee(item, List::EMPTY, false)?;
        let unwind = if self.adts.panic() == Panic::Unwind {
            Unwind::Continue
        } else {
            Unwind::Unreachable
        };
        self.emit(
            StmtKind::CallPoly {
                callee,
                witness_args: Range::EMPTY,
                using_args: Range::EMPTY,
                args: Range::EMPTY,
                dest: None,
                next: None,
                unwind,
            },
            span,
        )?;
        Ok(Some(block))
    }

    fn function(
        &mut self,
        exec: &blaze_typeck::CheckedExecBody<'_>,
        sig: &FnSig<'_>,
    ) -> Result<(), BuildError> using alloc: Alloc<'a>
    {
        self.using_caps = UsingCapList::from_sig(sig);
        self.own_alloc_ordinal = sig.using_params.iter()
            .enumerate().find(|(_, p)| p.cap() == crate::UsingCap::Alloc)
            .map(|(i, p)| (i, p.mutbl));
        let entry = self.block(BlockKind::Normal)?;
        self.begin(entry)?;
        let output = self.sig_type(sig, sig.output)?;
        let ret = self.local(output, NonParamLocalKind::Return, true)?;
        self.ret = Some(ret);
        let naked = self.adts.fn_attrs(self.body.owner).0 & blaze_lir::func::FnAttrs::NAKED != 0;
        let spread = if self.adts.abi(self.body.owner) == Some(Abi::RustCall) {
            Some(sig.explicit_input_count().checked_sub(1)
                .ok_or(malformed("a rust-call entry without a tuple parameter"))?)
        } else {
            None
        };
        let mut parameters = scratch(CapVec::with_capacity(self.body.params.len()), alloc);
        let mut tuple = None;
        let mut param = 0u32;
        for (i, ty) in sig.call_inputs().enumerate() {
            let param_ty = self.sig_param_type(sig, ty)?;
            if spread == Some(i) {
                let ty = param_ty.air_ty();
                let PNode::Tuple(fields) = self.node(ty)? else {
                    return Err(malformed("a rust-call entry with a non-tuple final argument"));
                };
                let mark = self.expr_scratch.0.operands.len();
                let bad_tuple = |_| malformed("a rust-call entry tuple outside the ground table");
                let count = self.subst.ground.view().list(fields).map_err(bad_tuple)?.len();
                for index in 0..count {
                    let field = *self.subst.ground.view().list(fields).map_err(bad_tuple)?
                        .get(index).ok_or(malformed("a rust-call tuple field"))?;
                    let field_ty = AbiParamTy::from_sig(self.air_type(field)?);
                    let place = self.declare_param(field_ty, param, false)?;
                    param = param.checked_add(1).ok_or(malformed("an AIR parameter index past u32"))?;
                    if !naked {
                        let value = self.consume(place)?;
                        self.expr_scratch.0.operands.push(value);
                    }
                }
                if !naked {
                    tuple = Some((i, ty, self.commit_operands(mark)?));
                }
                parameters.push(None);
            } else {
                parameters.push(Some(self.declare_param(param_ty, param, true)?));
                param = param.checked_add(1).ok_or(malformed("an AIR parameter index past u32"))?;
            }
        }
        if let Some(&pat) = self.body.params.get(parameters.len()) {
            let ty = *self.checked.pat_ty.get(pat.ix()).ok_or(malformed("a variadic parameter type"))?;
            let ty = AbiParamTy::from_variadic_pat(self.check_type(ty)?);
            parameters.push(Some(self.declare_param(ty, param, true)?));
        }
        if naked {
            return self.lower_into(self.body.root, ret);
        }
        // Resolve the ABI slot before scheduling even the first value parameter.
        // call_inputs skips the hidden caller location, and a rust-call tuple
        // may have expanded into multiple AIR locals.
        if let Some(index) = allocator_parameter(sig)? {
            let place = parameters.get(index).copied().flatten()
                .ok_or(malformed("a using alloc parameter without an AIR place"))?;
            self.set_entry_alloc_scope((place, place))?;
        }
        if let Some((index, ty, operands)) = tuple {
            let place = self.local(ty, NonParamLocalKind::Temp(self.body.root.0), true)?;
            let value = Value::Aggregate { kind: AggregateKind::Tuple, ty, operands };
            let pat = *self.body.params.get(index).ok_or(malformed("a missing rust-call tuple pattern"))?;
            self.assign(place, value, self.pat_span(pat))?;
            *parameters.get_mut(index).ok_or(malformed("a rust-call tuple parameter"))? = Some(place);
        }
        for (i, &pat) in self.body.params.iter().enumerate() {
            let place = parameters.get(i).copied().flatten().ok_or(malformed("a source parameter without an AIR place"))?;
            self.schedule(place, false, self.pat_span(pat))?;
            self.seed_entry_origin(place)?;
            if matches!(self.pat(pat)?, Pat::Bind { ann, sub: None, .. } if ann.by_ref.is_none())
                && self.binding_type(pat)?.air_ty() == self.place_row(place)?.ty
            {
                self.bind(pat, place)?;
            } else {
                self.bind_pattern(pat, place)?;
            }
        }
        self.plan_outlines(exec, sig)?;
        self.lower_into(self.body.root, ret)?;
        if self.current.is_some() {
            self.return_now(self.span(self.body.root))?;
        }
        Ok(())
    }

    fn finish_direct(mut self, source_entry: bool) -> Result<DirectAirLowering<A>, BuildError> using alloc: Alloc<'a>
    {
        self.finish_origin_flows()?;
        self.finish_refs()?;
        let entry = if source_entry {
            let args = self
                .subst
                .ground
                .intern_list(self.subst.args)
                .map_err(BuildError::Erasure)?;
            Some(Instance { item: self.body.owner, args })
        } else {
            None
        };
        let mut stmt_order = None;
        let mut end = 0u32;
        // Recheck backedges while statement indices still refer to emission order.
        self.verify_emitted_drops()?;
        let work = &mut self.work.0;
        for (index, block) in work.blocks.iter().copied().enumerate() {
            let start = end;
            let mut at = if let Some(first) = block.first {
                first
            } else {
                if index == 0 || block.incoming {
                    return Err(malformed(
                        "an AIR control-flow edge targeting an unfinished block",
                    ));
                }
                let at = ix(self.air.0.statements.len())?;
                if at == NO_STMT {
                    return Err(malformed("an AIR statement column past u32"));
                }
                self.air.0.statements.push(Statement { kind: StmtKind::Unreachable, span: Span::default() });
                work.stmt_next.push(NO_STMT);
                at
            };
            while at != NO_STMT {
                if at != end && stmt_order.is_none() {
                    let mut order = scratch(CapVec::with_capacity(work.stmt_next.len()), alloc);
                    for previous in 0..end {
                        order.push(previous);
                    }
                    stmt_order = Some(order);
                }
                if let Some(order) = &mut stmt_order {
                    order.push(at);
                }
                // Loan declarations refer to the logical statement position.
                let pos = usize::try_from(at).map_err(|_| malformed("an AIR statement index"))?;
                if !self.air.0.loans.is_empty() {
                    let stmt = self.air.0.statements.get(pos).ok_or(malformed("an AIR loan statement"))?;
                    if let StmtKind::BorrowPlace { loan, .. } = stmt.kind {
                        let loan = usize::try_from(loan).map_err(|_| malformed("an AIR loan index"))?;
                        self.air.0.loans.get_mut(loan).ok_or(malformed("an AIR loan declaration"))?.statement = end;
                    }
                }
                end = end.checked_add(1).ok_or(malformed("an AIR statement count past u32"))?;
                if idx(end) > work.stmt_next.len() {
                    return Err(malformed("a cycle in AIR statement links"));
                }
                at = *work.stmt_next.get(pos).ok_or(malformed("an AIR statement link"))?;
            }
            self.air.0.blocks.push(BlockDecl { stmts: Range { start, end }, kind: block.kind });
        }
        if idx(end) != work.stmt_next.len() {
            return Err(malformed("unlinked AIR statements"));
        }
        self.air.0.origins = ix(self.air.0.loans.len())?;
        if !work.unresolved.is_empty() {
            let order = stmt_order.as_ref().map(|rows| rows.as_slice());
            let view = self.air.0.as_lowering(order);
            let verified = blaze_typeck::typed_body::verify_lowering_in(view, alloc)
                .map_err(BuildError::AirBody)?;
            if let Some(place) = crate::drop_lower::live_unresolved_drop(
                verified.view(), work.unresolved.iter().map(|row| row.0),
                self.coro.map(|c| (c.state, c.unresumed)), self.backing,
            )? {
                // The driver maps these IDs back to item-relative source spans.
                let what = match work.unresolved.iter().rev().find(|row| row.0 == place).map(|row| row.1) {
                    Some(DropRefusal::WrongAllocator(_wrong)) => WRONG_ALLOC_DROP,
                    Some(DropRefusal::Provider(what)) => what,
                    Some(DropRefusal::Aggregate(what)) => return Err(BuildError::UnsupportedSig { what }),
                    None => return Err(malformed("an unresolved drop without a diagnostic")),
                };
                let local = self.place_row(place)?.local;
                let decl = self.air.0.locals.get(local.index()).ok_or(malformed("an AIR drop local"))?;
                return Err(match decl.kind {
                    LocalKind::Var(id) => BuildError::UnsupportedPat { pat: PatId(id), what },
                    LocalKind::Param(i) => self.body.params.get(idx(i)).copied()
                        .map_or(BuildError::UnsupportedSig { what }, |pat| BuildError::UnsupportedPat { pat, what }),
                    LocalKind::Temp(id) => BuildError::Unsupported { expr: ExprId(id), what },
                    LocalKind::DropFlag(_) | LocalKind::Return => BuildError::UnsupportedSig { what },
                });
            }
        }
        let (builder, _) = LinearGuard::dismiss(self.air);
        Ok(DirectAirLowering {
            builder,
            stmt_order: stmt_order.map(LinearGuard::dismiss),
            facts: LinearGuard::dismiss(self.facts).0,
            array_tys: LinearGuard::dismiss(self.array_tys).0,
            drop_answers: self.drop_answers,
            air_types: self.air_types,
            owner: self.body.owner,
            entry,
            using_caps: self.using_caps,
            ground_types: self.ground_types,
            refs: self.refs,
            callees: self.callees,
        })
    }

    fn record_statement(&mut self, block: Block, stmt: StmtKind, span: Span) -> Result<(), BuildError> {
        let blocks = &mut self.work.0.blocks;
        let invalid = || malformed("an AIR control-flow target outside the block table");
        match stmt {
            StmtKind::Goto(next) => {
                let target = blocks.get_mut(next.index()).ok_or_else(invalid)?;
                target.incoming = true;
                target.incoming_goto = true;
            }
            StmtKind::Defer(next) => blocks.get_mut(next.index()).ok_or_else(invalid)?.incoming = true,
            StmtKind::SwitchInt { cases, otherwise, .. } => {
                blocks.get_mut(otherwise.index()).ok_or_else(invalid)?.incoming = true;
                for case in self.air.0.cases.get(cases.range()).ok_or(malformed("AIR switch cases"))? {
                    blocks.get_mut(case.target.index()).ok_or_else(invalid)?.incoming = true;
                }
            }
            StmtKind::Suspend { .. } | StmtKind::Cancelled => {
                // Each suspension terminates its block, so the lowest block
                // number wins even if we emit a later block first.
                self.facts.0.has_suspend = true;
                if block.0 < self.first_suspend_block {
                    self.first_suspend_block = block.0;
                    self.facts.0.first_suspend_span = Some(span);
                }
                if let StmtKind::Suspend { kind, resume, drop } = stmt {
                    blocks.get_mut(resume.index()).ok_or_else(invalid)?.incoming = true;
                    blocks.get_mut(drop.index()).ok_or_else(invalid)?.incoming = true;
                    if matches!(kind, SuspendKind::Do { .. }) && block.0 < self.first_do_block {
                        self.first_do_block = block.0;
                        self.facts.0.first_do_span = Some(span);
                    }
                }
            }
            StmtKind::DropPlace { next, unwind, .. }
            | StmtKind::DropWith { next, unwind, .. }
            | StmtKind::Assert { next, unwind, .. }
            | StmtKind::RefineCheck { next, unwind, .. } => {
                self.facts.0.has_drop |= matches!(stmt, StmtKind::DropPlace { .. } | StmtKind::DropWith { .. });
                blocks.get_mut(next.index()).ok_or_else(invalid)?.incoming = true;
                if let Unwind::Cleanup(target) = unwind {
                    blocks.get_mut(target.index()).ok_or_else(invalid)?.incoming = true;
                }
            }
            StmtKind::CallPoly { next, unwind, .. }
            | StmtKind::Intrinsic { next, unwind, .. }
            | StmtKind::InlineAsm { next, unwind, .. } => {
                if let Some(target) = next {
                    blocks.get_mut(target.index()).ok_or_else(invalid)?.incoming = true;
                }
                if let Unwind::Cleanup(target) = unwind {
                    blocks.get_mut(target.index()).ok_or_else(invalid)?.incoming = true;
                }
            }
            StmtKind::Assign { value, .. } => {
                if let Value::Aggregate { kind: AggregateKind::Array, ty, .. } = value {
                    with alloc = self.array_tys.1 {
                        mark_array_ty(&mut self.array_tys.0, ty);
                    }
                }
            }
            StmtKind::Nop
            | StmtKind::BorrowPlace { .. }
            | StmtKind::TwoPhaseActivate(_)
            | StmtKind::LoadPlace { .. }
            | StmtKind::StorePlace { .. }
            | StmtKind::MovePlace { .. }
            | StmtKind::StorageLive(_)
            | StmtKind::StorageDead(_)
            | StmtKind::MakeClosure { .. }
            | StmtKind::Return
            | StmtKind::Resume
            | StmtKind::Unreachable
            | StmtKind::Assume(_)
            | StmtKind::SetDiscriminant { .. }
            | StmtKind::Terminate
            | StmtKind::FakeRead(_)
            | StmtKind::Deinit(_)
            | StmtKind::TailCall { .. } => {}
        }
        Ok(())
    }

    fn sig_type(&mut self, sig: &FnSig<'_>, ty: PTy) -> Result<AirTy, BuildError>
using alloc: Alloc<'a> {
        let ground = ground(
            sig.types,
            ty,
            self.subst.args,
            self.subst.ground,
            self.subst.scratch,
            self.adts.facts(),
        )?;
        self.air_type(ground)
    }

    fn sig_param_type(&mut self, sig: &FnSig<'_>, ty: PTy) -> Result<AbiParamTy, BuildError>
using alloc: Alloc<'a> {
        self.sig_type(sig, ty).map(AbiParamTy::from_sig)
    }

    pub(super) fn ground_param_type(&mut self, ty: PTy) -> Result<AbiParamTy, BuildError>
using alloc: Alloc<'a> {
        self.air_type(ty).map(AbiParamTy::from_sig)
    }

    fn check_type(&mut self, ty: PTy) -> Result<AirTy, BuildError> using alloc: Alloc<'a>
    {
        let ty = self.ground_type(ty)?;
        self.air_type(ty)
    }

    fn ground_type(&mut self, ty: PTy) -> Result<PTy, BuildError> {
        ground_own(
            self.checked.types.view(),
            ty,
            self.subst.args,
            self.body,
            self.subst.ground,
            self.subst.scratch,
            self.adts.facts(),
        )
    }

    fn place_row(&self, place: PlaceId) -> Result<Place, BuildError> {
        self.air.0.places.get(place.index()).copied().ok_or(malformed("an AIR place index"))
    }

    fn ground_row(&self, ty: AirTy) -> Result<PTy, BuildError> {
        self.ground_types.get(ty.index()).copied().ok_or(malformed("an AIR ground type index"))
    }

    fn node(&self, ty: AirTy) -> Result<PNode, BuildError> {
        self.subst
            .ground
            .view()
            .node(self.ground_row(ty)?)
            .map_err(BuildError::Erasure)
    }

    fn new_type(&mut self, node: PNode) -> Result<AirTy, BuildError> using alloc: Alloc<'a>
    {
        let ty =
            self.subst.ground.intern(node).map_err(BuildError::Erasure)?;
        self.air_type(ty)
    }

    fn raw_ty(&self, expr: ExprId) -> Result<PTy, BuildError> {
        self.checked
            .expr_ty
            .get(expr.ix())
            .copied()
            .ok_or(malformed("an expression's checked type"))
    }

    fn expr(&self, expr: ExprId) -> Result<Expr, BuildError> {
        self.body.exprs.get(expr.ix()).copied().ok_or(malformed("an expression index"))
    }

    fn pat(&self, pat: PatId) -> Result<Pat, BuildError> {
        self.body.pats.get(pat.ix()).copied().ok_or(malformed("a pattern index"))
    }

    fn binding_type(&mut self, pat: PatId) -> Result<BindingTy, BuildError> using alloc: Alloc<'a>
    {
        let ty = self.checked.local_ty.get(pat.ix()).copied().ok_or(malformed("a binding type"))?;
        self.check_type(ty).map(BindingTy::from_checked)
    }

    fn span(&self, expr: ExprId) -> Span {
        self.body
            .expr_ranges
            .get(expr.ix())
            .map_or(Span::default(), |r| Span { lo: r.start, hi: r.end })
    }

    fn pat_span(&self, pat: PatId) -> Span {
        self.body
            .pat_ranges
            .get(pat.ix())
            .map_or(Span::default(), |r| Span { lo: r.start, hi: r.end })
    }

    fn unsupported(&self, expr: ExprId, what: &'static str) -> BuildError {
        BuildError::Unsupported { expr, what }
    }

    pub(super) fn declare_param(
        &mut self,
        ty: AbiParamTy,
        index: u32,
        mutable: bool,
    ) -> Result<PlaceId, BuildError> using alloc: Alloc<'a> {
        let place = local_gate::param(&mut self.air.0, &mut self.facts.0.root_places, ty, index, mutable)?;
        self.work.0.provider_writes.push(Some(place));
        let region = self.active_alloc_region();
        self.work.0.local_decl_regions.push(region);
        if self.is_reference(place)? {
            self.set_referent(place, RefTarget::External(self.entry_alloc_region))?;
        }
        if self.track_identities {
            self.work.0.local_identities.push(None);
            self.work.0.local_exprs.push(None);
        }
        Ok(place)
    }

    fn root_place(&self, local: Local) -> Result<PlaceId, BuildError> {
        self.facts.0.root_places.get(local.index()).copied().flatten()
            .ok_or(malformed("an AIR local without a root place"))
    }

    pub(super) fn declare_var(
        &mut self,
        ty: BindingTy,
        pat: PatId,
        mutable: bool,
    ) -> Result<PlaceId, BuildError> using alloc: Alloc<'a> {
        self.local(ty.air_ty(), NonParamLocalKind::Var(pat.0), mutable)
    }

    fn local(
        &mut self,
        ty: AirTy,
        kind: NonParamLocalKind,
        mutable: bool,
    ) -> Result<PlaceId, BuildError> using alloc: Alloc<'a> {
        let (identity, expr_id) = match kind {
            NonParamLocalKind::Return => (Some(Identity::Return), None),
            NonParamLocalKind::Var(pat) => (Some(Identity::Binding(PatId(pat))), None),
            NonParamLocalKind::Temp(expr) => {
                (Some(Identity::Temp(ExprId(expr), Role::Value)), Some(ExprId(expr)))
            }
        };
        self.local_with_identity(ty, kind, mutable, identity, expr_id)
    }

    pub(super) fn local_with_identity(
        &mut self,
        ty: AirTy,
        kind: NonParamLocalKind,
        mutable: bool,
        identity: Option<Identity>,
        expr_id: Option<ExprId>,
    ) -> Result<PlaceId, BuildError> using alloc: Alloc<'a> {
        let place = local_gate::non_param(&mut self.air.0, &mut self.facts.0.root_places, ty, kind, mutable)?;
        self.work.0.provider_writes.push(None);
        let region = self.active_alloc_region();
        self.work.0.local_decl_regions.push(region);
        if self.track_identities {
            self.work.0.local_identities.push(identity);
            self.work.0.local_exprs.push(expr_id);
        }
        Ok(place)
    }

    fn project(
        &mut self,
        base: PlaceId,
        projection: Proj,
        ty: AirTy,
    ) -> Result<PlaceId, BuildError> using alloc: Alloc<'a> {
        // Partial drops need all fields of the product or selected enum variant.
        if matches!(projection, Proj::Field(_)) && !self.has_field_child(base) {
            let base_row = self.place_row(base)?;
            let base_ty = base_row.ty;
            let variant = if let Some(Proj::Downcast(variant)) = base_row.projection {
                Some(variant)
            } else {
                None
            };
            let node = self.node(base_ty)?;
            let count = if let PNode::Tuple(fields) | PNode::Record(_, fields) = node {
                fields.len
            } else if matches!(node, PNode::Union(_)) && variant.is_some() {
                1
            } else if let PNode::Adt(item, _) = node {
                let adt = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
                match (adt.kind, variant) {
                    (blaze_typeck::AdtKind::Struct, None)
                    | (blaze_typeck::AdtKind::Enum, Some(_)) => adt.variants
                        .get(usize::try_from(variant.unwrap_or(0)).map_err(|_| malformed("an ADT variant index"))?)
                        .ok_or(malformed("an ADT variant index for sibling fields"))?
                        .fields.len,
                    (blaze_typeck::AdtKind::Struct, Some(_))
                    | (blaze_typeck::AdtKind::Enum, None)
                    | (blaze_typeck::AdtKind::Union, _) => 0,
                }
            } else {
                0
            };
            for index in 0..count {
                let field_ty = self.field_type(base_ty, variant.unwrap_or(0), index)?;
                self.intern_projection(base, Proj::Field(index), field_ty)?;
            }
        }
        self.intern_projection(base, projection, ty)
    }

    #[inline]
    #[blaze::max_complexity(O(1))]
    fn has_field_child(&self, base: PlaceId) -> bool {
        let idx = base.index();
        let word = idx / 64;
        let bit = idx % 64;
        self.work.0.field_expanded_words.get(word).map_or(false, |&w| (w & (1u64 << bit)) != 0)
    }

    #[inline]
    fn mark_field_child(&mut self, base: PlaceId) -> Result<(), BuildError> {
        let idx = base.index();
        let word = idx / 64;
        let bit = idx % 64;
        if word >= self.work.0.field_expanded_words.len() {
            with alloc = self.air.1 {
                self.work.0.field_expanded_words.resize(word + 1, 0);
            }
        }
        let slot = self.work.0.field_expanded_words.get_mut(word)
            .ok_or(malformed("a missing AIR field expansion word"))?;
        *slot |= 1u64 << bit;
        Ok(())
    }

    fn find_projection(&self, base: PlaceId, projection: Proj, ty: AirTy) -> Option<PlaceId> {
        let places = &self.air.0.places;
        let rows = &self.work.0.proj_places;
        let i = self.proj_slots.find_by(rows, hash_proj_key(base, projection), |&pid| {
            places.get(pid.index()).is_some_and(|p| {
                p.parent == Some(base) && p.projection == Some(projection) && p.ty == ty
            })
        })?;
        rows.get(i).copied()
    }

    fn intern_projection(
        &mut self,
        base: PlaceId,
        projection: Proj,
        ty: AirTy,
    ) -> Result<PlaceId, BuildError> using alloc: Alloc<'a> {
        // Only IDs freshly appended to the append-only places column enter
        // proj_places. The table callbacks never index with a source body ID.
        let hash = hash_proj_key(base, projection);
        if let Some(place) = self.find_projection(base, projection, ty) {
            return Ok(place);
        }
        let local = self.place_row(base)?.local;
        let place = PlaceId(ix(self.air.0.places.len())?);
        self.air.0.places.push(Place {
            local,
            parent: Some(base),
            projection: Some(projection),
            ty,
        });
        let proj_idx = self.work.0.proj_places.len();
        self.work.0.proj_places.push(place);
        let places = &self.air.0.places;
        self.proj_slots.record_push(&self.work.0.proj_places, proj_idx, hash, |&pid| {
            match places.get(pid.index()).and_then(|p| p.parent.zip(p.projection)) {
                Some((parent, proj)) => hash_proj_key(parent, proj),
                None => 0,
            }
        });
        if matches!(projection, Proj::Field(_)) {
            self.mark_field_child(base)?;
        }
        if self.is_reference(place)? {
            let root = self.root_place(local)?;
            // Indexed slots invalidate the existing list. Link only after
            // this slot has storage for its own ambiguous target.
            self.set_referent(place, RefTarget::Ambiguous)?;
            let fields = &mut self.work.0.reference_fields;
            fields.resize(place.index(), None);
            let head = fields.get_mut(root.index()).ok_or(malformed("an AIR reference field root"))?;
            let previous = head.replace(place);
            fields.push(previous);
        }
        Ok(place)
    }

    fn place_needs_drop(&mut self, place: PlaceId) -> Result<bool, BuildError> {
        let air_ty = self.place_row(place)?.ty;
        if self.adts.symbolic_air() {
            place::symbolic_needs_drop(
                self.subst.ground.view(),
                self.ground_row(air_ty)?,
                self.backing,
            )
        } else {
            self.concrete_needs_drop(self.ground_row(air_ty)?)
        }
    }

    fn concrete_needs_drop(&mut self, ty: PTy) -> Result<bool, BuildError> {
        let adts = self.adts;
        let subst = &mut *self.subst;
        cached_drop_answer(&mut self.drop_answers, ty, || {
            needs_drop(
                ty,
                subst.ground,
                adts.facts(),
                adts.lang_adt(blaze_typeck::LangItem::ManuallyDrop),
                &mut |ty, ground| adts.drop_impl(ty, ground),
                subst.scratch,
            )
            .map_err(needs_drop_error)
        })
    }

    fn active_alloc_scope(&self) -> Option<AllocScope> {
        self.work.0.alloc_scopes.last().copied()
    }

    fn active_alloc(&self) -> Option<PlaceId> {
        self.active_alloc_scope().map(|scope| scope.source)
    }

    fn active_alloc_region(&self) -> Option<AllocRegionId> {
        self.active_alloc_scope().map(|scope| scope.region)
    }

    fn provider_region(&self, place: PlaceId) -> Option<AllocRegionId> {
        let region = self.work.0.provider_regions.get(place.index()).copied().flatten()?;
        // A later reassignment on a backedge may precede this read at run
        // time. Only immutable bindings, fresh temporaries and the protected
        // providers themselves can establish identity inside control flow.
        if self.control_depth != 0 {
            let row = self.air.0.places.get(place.index())?;
            let decl = self.air.0.locals.get(row.local.index())?;
            if decl.mutable && matches!(decl.kind, LocalKind::Var(_) | LocalKind::Param(_))
                && !self.work.0.alloc_scopes.iter().any(|s| s.source == place || s.place == place)
            {
                return None;
            }
        }
        Some(region)
    }

    fn is_active_provider(&self, place: PlaceId) -> bool {
        self.active_alloc_region().is_some_and(|region| self.provider_region(place) == Some(region))
    }

    fn record_loop_write(&mut self, place: PlaceId) {
        let Some(block) = self.current else { return };
        let Some(target) = self.active_loop() else { return };
        let writes = &mut self.work.0.loop_writes;
        // One assignment can update several provenance tables for the same place.
        if writes.last().is_some_and(|last| last.block == block && last.place == place) {
            return;
        }
        with alloc = self.air.1 {
            writes.push(LoopWrite { loop_id: target.loop_id, block, place });
        }
    }

    fn set_provider_region(
        &mut self, place: PlaceId, region: Option<AllocRegionId>,
    ) -> Result<(), BuildError> {
        self.record_loop_write(place);
        let regions = &mut self.work.0.provider_regions;
        if regions.len() <= place.index() {
            if region.is_none() {
                return Ok(());
            }
            let len = place.index().checked_add(1).ok_or(malformed("an AIR provider index overflow"))?;
            with alloc = self.air.1 { regions.resize(len, None); }
        }
        *regions.get_mut(place.index()).ok_or(malformed("a missing AIR provider"))? = region;
        Ok(())
    }

    // Parents precede their children in the append-only place table. Climb
    // the newer parent chain, retaining both children at the common parent.
    fn places_overlap(&self, mut a: PlaceId, mut b: PlaceId) -> Result<bool, BuildError> {
        if self.place_row(a)?.local != self.place_row(b)?.local {
            return Ok(false);
        }
        while a != b {
            let left = self.place_row(a)?;
            let right = self.place_row(b)?;
            let (Some(parent_a), Some(parent_b)) = (left.parent, right.parent) else {
                return Ok(true);
            };
            if parent_a == parent_b {
                let (pa, pb) = left.projection.zip(right.projection)
                    .ok_or(malformed("AIR siblings without projections"))?;
                return Ok(match (pa, pb) {
                    (Proj::Field(i), Proj::Field(j)) => i == j,
                    (Proj::Downcast(v1), Proj::Downcast(v2)) => v1 == v2,
                    (Proj::Field(_) | Proj::Downcast(_) | Proj::Fields(_) | Proj::Deref
                    | Proj::DerefBox | Proj::Index(_) | Proj::ConstIndex { .. }
                    | Proj::Subslice { .. }, _) => true,
                });
            }
            if parent_a.index() > parent_b.index() {
                a = parent_a;
            } else {
                b = parent_b;
            }
        }
        Ok(true)
    }

    // Guard both the written projection and any known owner behind a dereference.
    fn forbid_active_provider_mutation(&mut self, dest: PlaceId) -> Result<Option<PlaceId>, BuildError> {
        if self.work.0.alloc_scopes.is_empty() {
            return Ok(Some(dest));
        }
        let row = self.place_row(dest)?;
        let target = self.deref_target(dest)?;
        let owner = match target {
            Some(RefTarget::Place(owner)) => Some(owner),
            Some(RefTarget::Ambiguous | RefTarget::External(_)) => None,
            None => Some(dest),
        };
        for scope in self.work.0.alloc_scopes.iter() {
            for target in [Some(dest), owner.filter(|&p| p != dest)].into_iter().flatten() {
                if self.places_overlap(target, scope.source)? || self.places_overlap(target, scope.place)? {
                    return Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP });
                }
            }
            // The overlap checks already proved sibling fields of the same
            // dereference disjoint, even when both store the same allocator type.
            if owner.is_none() && self.deref_base(dest)? != self.deref_base(scope.source)? {
                let ty = self.ground_row(row.ty)?;
                if ty == self.ground_row(self.place_row(scope.source)?.ty)?
                    || ty == self.ground_row(self.place_row(scope.place)?.ty)?
                {
                    return Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP });
                }
            }
        }
        Ok(owner)
    }

    // Scope entry can brand a projection independently of the last write.
    fn clear_provider_tree(&mut self, owner: PlaceId) -> Result<(), BuildError> {
        let target = self.forbid_active_provider_mutation(owner)?.filter(|&p| p != owner);
        for root in [Some(owner), target].into_iter().flatten() {
            for i in 0..self.work.0.provider_regions.len() {
                let place = PlaceId(ix(i)?);
                if self.work.0.provider_regions.get(i).is_some_and(Option::is_some)
                    && self.places_overlap(root, place)?
                {
                    self.set_provider_region(place, None)?;
                }
            }
        }
        Ok(())
    }

    // Retain at most one verified copy per local. A write to any projection
    // can overlap that copy. Distinguish the first initialization of a fresh
    // freeze temp from a control-flow join with an unknown incoming value.
    fn record_provider_write(
        &mut self, dest: PlaceId, mut region: Option<AllocRegionId>,
    ) -> Result<(), BuildError> {
        let row = self.place_row(dest)?;
        let previous = self.work.0.provider_writes.get_mut(row.local.index())
            .ok_or(malformed("a missing AIR provider write slot"))?.replace(dest);
        if let Some(old) = previous {
            if self.control_depth != 0 && (old != dest || self.provider_region(old) != region) {
                region = None;
            }
            if old != dest {
                self.set_provider_region(old, None)?;
            }
        }
        self.set_provider_region(dest, region)
    }

    fn asm_output(&self, index: usize) -> Result<Option<PlaceId>, BuildError> {
        self.air.0.asm_outputs.get(index).copied().ok_or(malformed("an AIR assembly output"))
    }

    fn provider_write(
        &mut self, kind: StmtKind,
    ) -> Result<Option<(PlaceId, Option<AllocRegionId>)>, BuildError> {
        if let StmtKind::Assign { value: Value::RawAddress { place, mutable: true }, .. } = kind {
            self.clear_provider_tree(place)?;
        } else if let StmtKind::BorrowPlace {
            place, kind: BorrowKind::Mut | BorrowKind::TwoPhase | BorrowKind::Out, ..
        } = kind
            && let Some(owner) = self.forbid_active_provider_mutation(place)?
        {
            self.record_provider_write(owner, None)?;
        }
        let (dest, region) = match kind {
            StmtKind::InlineAsm { outputs, .. } => {
                // Check all owners before output writes can obscure a dereference.
                for i in outputs.range() {
                    if let Some(dest) = self.asm_output(i)? {
                        let owner = self.forbid_active_provider_mutation(dest)?;
                        self.set_provider_region(dest, None)?;
                        if let Some(owner) = owner {
                            self.record_provider_write(owner, None)?;
                        }
                    }
                }
                return Ok(None);
            }
            StmtKind::Assign { dest, value: Value::Use(Operand::Copy(src) | Operand::Move(src)) }
            | StmtKind::LoadPlace { dest, place: src }
            | StmtKind::MovePlace { dest, place: src } => (dest, self.provider_region(src)),
            StmtKind::Assign { dest, .. } | StmtKind::BorrowPlace { dest, .. }
            | StmtKind::StorePlace { place: dest, .. }
            | StmtKind::CallPoly { dest: Some(dest), .. } | StmtKind::Intrinsic { dest: Some(dest), .. }
            | StmtKind::MakeClosure { dest, .. }
            | StmtKind::Suspend { kind: SuspendKind::Do { dest, .. }, .. } => (dest, None),
            StmtKind::CallPoly { dest: None, .. } | StmtKind::Intrinsic { dest: None, .. }
            | StmtKind::Suspend { kind: SuspendKind::Await, .. }
            | StmtKind::Nop | StmtKind::TwoPhaseActivate(_)
            | StmtKind::DropPlace { .. } | StmtKind::DropWith { .. }
            | StmtKind::StorageLive(_) | StmtKind::StorageDead(_) | StmtKind::Goto(_) | StmtKind::Return
            | StmtKind::Resume | StmtKind::Unreachable | StmtKind::SetDiscriminant { .. }
            | StmtKind::Cancelled | StmtKind::Terminate | StmtKind::FakeRead(_)
            | StmtKind::Deinit(_) | StmtKind::Defer(_) | StmtKind::SwitchInt { .. }
            | StmtKind::Assert { .. } | StmtKind::Assume(_) | StmtKind::RefineCheck { .. }
            | StmtKind::TailCall { .. } => return Ok(None),
        };
        // A dereference may denote a different slot on the next use. Kill
        // the owner's old fact without branding the pointer or its projection.
        let Some(owner) = self.forbid_active_provider_mutation(dest)? else { return Ok(None) };
        let mut base = dest;
        if region.is_some() {
            while let Some(parent) = self.place_row(base)?.parent {
                if matches!(self.place_row(base)?.projection, Some(Proj::Index(_))) {
                    return Ok(Some((owner, None)));
                }
                base = parent;
            }
        }
        Ok(Some((owner, if owner == dest { region } else { None })))
    }

    fn alloc_scope_for_region(&self, region: AllocRegionId) -> Option<AllocScope> {
        self.work.0.alloc_scopes.iter().rev().find(|scope| scope.region == region).copied()
    }

    fn alloc_scope_live_for_entry(&self, region: AllocRegionId, live_index: usize) -> Option<AllocScope> {
        self.alloc_scope_for_region(region).filter(|scope| {
            // Extended temporaries and super lets can reorder the live stack.
            // Never trust an old mark if the provider moved past this entry.
            live_index >= scope.live_index && match scope.live_index.checked_sub(1) {
                None => true,
                Some(i) => self.work.0.live.get(i).is_some_and(|entry| entry.place == scope.place)
                    || self.work.0.live.get(..live_index).is_some_and(|prefix| {
                        prefix.iter().any(|entry| entry.place == scope.place)
                    }),
            }
        })
    }

    fn fresh_alloc_region(&mut self) -> Result<AllocRegionId, BuildError> {
        let region = AllocRegionId(self.next_alloc_region);
        self.next_alloc_region = self.next_alloc_region.checked_add(1)
            .ok_or(malformed("an allocator region index past u32"))?;
        Ok(region)
    }

    fn push_alloc_scope(
        &mut self, (source, place): (PlaceId, PlaceId), live_index: usize,
    ) -> Result<AllocRegionId, BuildError> {
        let region = self.fresh_alloc_region()?;
        self.set_provider_region(source, Some(region))?;
        self.set_provider_region(place, Some(region))?;
        with alloc = self.air.1 {
            self.work.0.scoped_regions.push(region);
            self.work.0.alloc_scopes.push(AllocScope { region, source, place, live_index });
        }
        Ok(region)
    }

    fn set_entry_alloc_scope(&mut self, provider: (PlaceId, PlaceId)) -> Result<(), BuildError> {
        let region = self.push_alloc_scope(provider, 0)?;
        self.entry_alloc_region = Some(region);
        // The ABI locals precede discovery of the parameter or captured provider.
        self.work.0.local_decl_regions.as_mut_slice().fill(Some(region));
        for target in self.work.0.referents.as_mut_slice() {
            if *target == Some(RefTarget::External(None)) {
                *target = Some(RefTarget::External(Some(region)));
            }
        }
        Ok(())
    }

    fn origin_region(&self, place: PlaceId) -> OriginRegion {
        self.work.0.origin_regions.get(place.index()).copied().unwrap_or(OriginRegion::Unwritten)
    }

    fn declaration_region(&self, local: Local) -> Result<Option<AllocRegionId>, BuildError> {
        self.work.0.local_decl_regions.get(local.index()).copied()
            .ok_or(malformed("an AIR local without a declaration region"))
    }

    fn record_origin(&mut self, place: PlaceId, incoming: OriginRegion) -> Result<(), BuildError> {
        self.record_loop_write(place);
        self.record_owner_origin(place, incoming)?;
        self.join_origin(place, incoming)
    }

    fn join_origin(&mut self, place: PlaceId, incoming: OriginRegion) -> Result<(), BuildError> {
        let local = self.place_row(place)?.local;
        let old = self.origin_region(place);
        let joined = old.join(incoming, local);
        if joined == old {
            return Ok(());
        }
        let origins = &mut self.work.0.origin_regions;
        if origins.len() <= place.index() {
            let len = place.index().checked_add(1).ok_or(malformed("an AIR origin index overflow"))?;
            with alloc = self.air.1 {
                origins.resize(len, OriginRegion::Unwritten);
            }
        }
        *origins.get_mut(place.index()).ok_or(malformed("a missing AIR origin"))? = joined;
        self.invalidate_cleanup(place)
    }

    fn invalidate_cleanup(&mut self, place: PlaceId) -> Result<(), BuildError> {
        if self.adts.panic() == Panic::Abort {
            return Ok(());
        }
        let local = self.place_row(place)?.local;
        // A field shares its owner's cleanup. Every later cached block links
        // to this prefix, even if its own binding is unchanged.
        let root = self.root_place(local)?;
        let mut owner = if self.work.0.scheduled.get(root.index()).is_some_and(Option::is_some) {
            root
        } else {
            place
        };
        loop {
            if let Some(i) = self.work.0.live.iter().rposition(|entry| entry.place == owner) {
                for entry in self.work.0.live.get_mut(i..).ok_or(malformed("an AIR cleanup suffix"))? {
                    entry.cleanup = None;
                }
                break;
            }
            let Some(parent) = self.place_row(owner)?.parent else { break };
            owner = parent;
        }
        Ok(())
    }

    fn seed_entry_origin(&mut self, place: PlaceId) -> Result<(), BuildError> {
        // Captured fields arrive initialized outside the ABI parameter list.
        if self.place_row(place)?.parent.is_some() && self.is_reference(place)? {
            self.set_referent(place, RefTarget::External(self.entry_alloc_region))?;
        }
        let action = self.plan_in_scope(place, self.active_alloc_scope())?;
        if !matches!(action, DropAction::Fields { .. } | DropAction::Context { region: Some(_), .. }
            | DropAction::Unresolved)
        {
            return Ok(());
        }
        // Without an entry provider, all parameters share a caller region
        // that no local allocator scope can discharge.
        let region = match self.entry_alloc_region.or(self.entry_unmapped_region) {
            Some(region) => region,
            None => {
                let region = self.fresh_alloc_region()?;
                self.entry_unmapped_region = Some(region);
                region
            }
        };
        if let DropAction::Fields { start, end } = action {
            for i in start..end {
                let &(field, drop) = self.work.0.drop_fields.get(i).ok_or(malformed("an AIR entry field"))?;
                if matches!(drop, DropAction::Context { region: Some(_), .. } | DropAction::Unresolved) {
                    self.join_origin(field, OriginRegion::Exact(region))?;
                }
            }
            if self.entry_alloc_region.is_some() {
                return Ok(());
            }
        }
        self.join_origin(place, OriginRegion::Exact(region))
    }

    fn unresolved_drop(&mut self, place: PlaceId, reason: DropRefusal) -> DropAction {
        with alloc = self.air.1 {
            self.work.0.unresolved.push((place, reason));
        }
        DropAction::Unresolved
    }

    fn scheduled_drop(&mut self, place: PlaceId) -> Result<DropAction, BuildError> {
        self.scheduled_drop_in_scope(place, self.active_alloc_scope())
    }

    fn scheduled_drop_in_scope(
        &mut self, place: PlaceId, scope: Option<AllocScope>,
    ) -> Result<DropAction, BuildError> {
        let provider = scope.map(|s| s.place);
        let row = self.place_row(place)?;
        let local = row.local;
        let needs_drop = self.place_needs_drop(place)?;
        let kind = self.air.0.locals.get(local.index()).ok_or(malformed("an AIR local index"))?.kind;
        let value = self.ground_row(row.ty)?;
        let explicit = if let (None, LocalKind::Var(source)) = (row.parent, kind) {
            let pat = PatId(source);
            self.checked.local_region_owner_of(pat).map(|owner| (pat, owner))
        } else {
            None
        };
        let context = if let Some((_, owner)) = explicit {
            Some(self.binding(owner)?)
        } else if provider == Some(place) {
            None
        } else {
            let ty = provider.map(|p| self.ground_row(self.place_row(p)?.ty)).transpose()?;
            match contextual_drop(self.adts, value, ty, self.subst.ground, &mut self.allocator)? {
                ContextualDrop::None => None,
                ContextualDrop::Bound => Some(provider.ok_or(malformed("a bound drop without a provider"))?),
                ContextualDrop::Missing => {
                    return Ok(self.unresolved_drop(place, DropRefusal::Provider(MISSING_DROP_ALLOC)));
                }
                ContextualDrop::Incompatible => {
                    return Ok(self.unresolved_drop(place, DropRefusal::Provider(INCOMPATIBLE_DROP_ALLOC)));
                }
            }
        };
        let drop = if let Some(context) = context {
            let context = self.place_row(context)?;
            // A non-Copy projected provider cannot be materialized as a
            // context local. As for any mismatch, a move discharges the owner.
            if context.parent.is_some() {
                return Ok(self.unresolved_drop(place, DropRefusal::Provider(INCOMPATIBLE_DROP_ALLOC)));
            }
            let binding = context.local;
            let context_ty = self.ground_row(context.ty)?;
            let is_bump_alloc = self.adts.is_bump_alloc(context_ty, self.subst.ground);
            let needs_drop = needs_drop
                || (is_bump_alloc && self.bump_payload_needs_drop(value, context_ty, explicit, row, context)?);
            let region = if explicit.is_some() { None } else { scope.map(|s| s.region) };
            if explicit.is_some() || is_bump_alloc {
                self.air.0.locals.get_mut(binding.index()).ok_or(malformed("an AIR region binding"))?.region_alloc = true;
            }
            DropAction::Context { region, binding, needs_drop, is_bump_alloc }
        } else if needs_drop {
            DropAction::Ordinary
        } else {
            DropAction::None
        };
        Ok(drop)
    }

    fn plan_in_scope(
        &mut self, place: PlaceId, scope: Option<AllocScope>,
    ) -> Result<DropAction, BuildError> {
        if let Some(action) = self.work.0.scheduled.get(place.index()).copied().flatten() {
            return Ok(action);
        }
        let action = self.scheduled_drop_in_scope(place, scope)?;
        let action = self.product_drop_in_scope(place, action, scope)?;
        self.remember_drop(place, action)?;
        Ok(action)
    }

    fn write_action(&mut self, place: PlaceId) -> Result<DropAction, BuildError> {
        if self.has_deref(place)? {
            return self.pointee_plan(place);
        }
        if let Some(action) = self.work.0.scheduled.get(place.index()).copied().flatten() {
            return Ok(action);
        }
        if self.active_alloc_scope().is_some_and(|scope| scope.source == place || scope.place == place) {
            return Ok(DropAction::None);
        }
        if self.ret == Some(place) {
            let Some(entry) = self.entry_alloc_region else { return Ok(DropAction::None) };
            return self.plan_in_scope(place, self.alloc_scope_for_region(entry));
        }
        if self.enclosing_contextual_ancestor(place).is_some() {
            return self.assignment_drop(place);
        }
        Ok(DropAction::None)
    }

    fn resolve_drop_for_site(
        &mut self, place: PlaceId, scheduled: DropAction, live_index: Option<usize>,
    ) -> Result<DropAction, BuildError> {
        let resolved = self.resolve_drop_origin(place, scheduled, live_index)?;
        let DropAction::Context { binding, region, .. } = resolved else { return Ok(resolved) };
        let row = self.place_row(place)?;
        if row.parent.is_none() {
            // Stage B reads one binding per root local, across all its drop sites.
            let decl = self.air.0.locals.get_mut(row.local.index()).ok_or(malformed("an AIR drop local"))?;
            if decl.drop_context.is_some_and(|old| old.binding != binding) {
                let Some(origin_region) = region else {
                    return Err(BuildError::UnsupportedSig { what: WRONG_ALLOC_DROP });
                };
                let wrong = WrongAllocatorDrop {
                    local: row.local, origin_region, active_region: self.active_alloc_region(),
                };
                return Ok(self.unresolved_drop(place, DropRefusal::WrongAllocator(wrong)));
            }
            decl.drop_context = Some(DropContext { binding, slot: binding.0 });
        }
        Ok(resolved)
    }

    fn resolve_drop_origin(
        &mut self, place: PlaceId, scheduled: DropAction, live_index: Option<usize>,
    ) -> Result<DropAction, BuildError> {
        let declared = match scheduled {
            DropAction::None | DropAction::Ordinary | DropAction::Context { region: None, .. } => {
                return Ok(scheduled);
            }
            DropAction::Fields { start, end } => return self.resolve_field_drops(start, end, live_index),
            DropAction::Context { region: Some(region), .. } => Some(region),
            DropAction::Unresolved => None,
        };
        let origin_region = match self.origin_region(place) {
            OriginRegion::Unwritten => {
                let Some(region) = declared else { return Ok(scheduled) };
                region
            }
            OriginRegion::Exact(region) if scheduled == DropAction::Unresolved
                && self.entry_unmapped_region == Some(region)
                && self.active_alloc_region().is_none() =>
            {
                // Scheduling already recorded the missing entry provider.
                return Ok(DropAction::Unresolved);
            }
            OriginRegion::Exact(region) => region,
            OriginRegion::Conflict(wrong) => {
                return Ok(self.unresolved_drop(place, DropRefusal::WrongAllocator(wrong)));
            }
        };
        let scope = match live_index {
            Some(i) => self.alloc_scope_live_for_entry(origin_region, i),
            None => self.alloc_scope_for_region(origin_region),
        };
        let Some(scope) = scope else {
            let wrong = WrongAllocatorDrop {
                local: self.place_row(place)?.local, origin_region, active_region: self.active_alloc_region(),
            };
            return Ok(self.unresolved_drop(place, DropRefusal::WrongAllocator(wrong)));
        };
        if declared == Some(origin_region) {
            return Ok(scheduled);
        }
        // Provider selection cannot discharge unsupported array or variant glue.
        let resolved = self.scheduled_drop_in_scope(place, Some(scope))?;
        if matches!(resolved, DropAction::None | DropAction::Ordinary) {
            if scheduled == DropAction::Unresolved {
                return Ok(scheduled);
            }
            return Ok(self.unresolved_drop(place, DropRefusal::Provider(INCOMPATIBLE_DROP_ALLOC)));
        }
        Ok(resolved)
    }

    fn schedule(&mut self, place: PlaceId, storage: bool, span: Span) -> Result<(), BuildError> {
        let drop = self.scheduled_drop(place)?;
        let drop = self.product_drop(place, drop)?;
        if storage {
            self.emit(StmtKind::StorageLive(self.place_row(place)?.local), span)?;
        }
        self.remember_drop(place, drop)?;
        with alloc = self.air.1 {
            self.work.0.live.push(Live { place, drop, storage, cleanup: None, super_block: None });
        }
        Ok(())
    }

    fn remember_drop(&mut self, place: PlaceId, drop: DropAction) -> Result<(), BuildError> {
        with alloc = self.air.1 {
            let actions = &mut self.work.0.scheduled;
            if actions.len() <= place.index() {
                actions.resize(place.index().checked_add(1).ok_or(malformed("an AIR place index overflow"))?, None);
            }
            *actions.get_mut(place.index()).ok_or(malformed("a scheduled AIR place"))? = Some(drop);
        }
        Ok(())
    }

    fn temp(&mut self, ty: AirTy, expr: ExprId) -> Result<PlaceId, BuildError> using alloc: Alloc<'a>
    {
        let temp = self.local(ty, NonParamLocalKind::Temp(expr.0), true)?;
        self.schedule(temp, true, self.span(expr))?;
        Ok(temp)
    }

    fn bind(&mut self, pat: PatId, place: PlaceId) -> Result<(), BuildError> {
        *self.work.0.bindings.get_mut(pat.ix()).ok_or(malformed("a binding index"))? = Some(place);
        Ok(())
    }

    fn binding(&self, pat: PatId) -> Result<PlaceId, BuildError> {
        self.work.0.bindings.get(pat.ix()).copied().flatten().ok_or(malformed("a local used before its binding"))
    }

    fn block(&mut self, kind: BlockKind) -> Result<Block, BuildError> {
        let id = Block(ix(self.work.0.blocks.len())?);
        self.facts.0.has_landing |= kind != BlockKind::Normal;
        with alloc = self.air.1 {
            self.work.0.blocks.push(PendingBlock {
                kind, first: None, last: None, incoming: false, incoming_goto: false,
            });
        }
        Ok(id)
    }

    fn begin(&mut self, block: Block) -> Result<(), BuildError> {
        let pending = self.work.0.blocks.get(block.index()).ok_or(malformed("an AIR block index"))?;
        if self.current.is_some() || pending.first.is_some() {
            return Err(malformed("an AIR block begun before its predecessor ended"));
        }
        self.current = Some(block);
        Ok(())
    }

    fn emit(&mut self, kind: StmtKind, span: Span) -> Result<(), BuildError> {
        self.emit_with_call_binding(kind, span, CallAlloc::None, false)
    }

    fn emit_with_call_binding(
        &mut self, kind: StmtKind, span: Span, call_alloc: CallAlloc, closure_dispatch: bool,
    ) -> Result<(), BuildError> {
        let write = self.provider_write(kind)?;
        self.track_write(kind, call_alloc, closure_dispatch)?;
        // Call arguments still see the pre-call destination until this point.
        if let Some((dest, region)) = write {
            self.record_provider_write(dest, region)?;
        }
        self.reset_moves(kind)?;
        // Coroutine state retains the copyable handle across resume and
        // cancellation, including before first poll. It needs no extra slot.
        if let StmtKind::DropWith { ctx, .. } = kind
            && let Some((local, source)) = self.work.0.coroutine_provider
            && local == ctx
        {
            // Only this compiler-generated refresh may write a live context.
            // Both slots were branded together when the scope was pushed.
            let dest = self.root_place(ctx)?;
            self.append_statement(StmtKind::Assign { dest, value: Value::Use(Operand::Copy(source)) }, span)?;
        }
        self.append_statement(kind, span)
    }

    fn append_statement(&mut self, kind: StmtKind, span: Span) -> Result<(), BuildError> {
        let block = self.current.ok_or(malformed("an AIR statement outside a block"))?;
        let at = ix(self.air.0.statements.len())?;
        if at == NO_STMT {
            return Err(malformed("an AIR statement column past u32"));
        }
        self.record_emitted_drop(kind, at)?;
        self.record_statement(block, kind, span)?;
        let arena = self.air.1;
        let work = &mut self.work.0;
        with alloc = arena {
            self.air.0.statements.push(Statement { kind, span });
            work.stmt_next.push(NO_STMT);
        }
        let pending = work.blocks.get_mut(block.index()).ok_or(malformed("an AIR block index"))?;
        if let Some(last) = pending.last {
            *work.stmt_next.get_mut(idx(last)).ok_or(malformed("an AIR statement predecessor"))? = at;
        } else {
            pending.first = Some(at);
        }
        pending.last = Some(at);
        if kind.is_terminator() {
            self.current = None;
        }
        Ok(())
    }

    fn assign(&mut self, dest: PlaceId, value: Value, span: Span) -> Result<(), BuildError> {
        self.emit(StmtKind::Assign { dest, value }, span)
    }

    fn constant(&mut self, ty: AirTy, kind: ConstKind) -> Result<Operand, BuildError> using alloc: Alloc<'a>
    {
        let id = ConstId(ix(self.air.0.consts.len())?);
        self.air.0.consts.push(ConstDecl { ty, kind });
        Ok(Operand::Const(id))
    }

    fn borrow(
        &mut self,
        dest: PlaceId,
        place: PlaceId,
        kind: BorrowKind,
        span: Span,
    ) -> Result<u32, BuildError> using alloc: Alloc<'a> {
        let loan = ix(self.air.0.loans.len())?;
        self.air.0.loans.push(LoanDecl { place, kind, origin: loan, statement: 0 });
        self.emit(StmtKind::BorrowPlace { dest, place, kind, loan }, span)?;
        Ok(loan)
    }

    fn ops(&mut self, ops: &[Operand]) -> Result<Range, BuildError> using alloc: Alloc<'a>
    {
        let start = ix(self.air.0.operands.len())?;
        self.air.0.operands.extend_from_slice(ops);
        Ok(Range { start, end: ix(self.air.0.operands.len())? })
    }

    fn callee(&mut self, row: Callee, target: CalleeTarget) -> Result<CalleeId, BuildError>
using alloc: Alloc<'a> {
        let id = CalleeId(ix(self.air.0.callees.len())?);
        self.air.0.callees.push(row);
        self.callees.push(target);
        Ok(id)
    }

    fn exit_scope(&mut self, mark: usize, defer_mark: usize, span: Span) -> Result<(), BuildError>
using alloc: Alloc<'a> {
        self.run_defers(defer_mark, span)?;
        self.drop_entries(mark, span)
    }

    fn run_defers(&mut self, defer_mark: usize, span: Span) -> Result<(), BuildError> using alloc: Alloc<'a>
    {
        if self.in_defer || defer_mark == self.work.0.defers.len() {
            return Ok(());
        }
        self.in_defer = true;
        for i in (defer_mark..self.work.0.defers.len()).rev() {
            let cleanup = *self.work.0.defers.get(i).ok_or(malformed("an AIR defer entry"))?;
            let local_mark = self.work.0.live.len();
            self.discard(cleanup)?;
            if self.current.is_none() {
                return Err(
                    self.unsupported(cleanup, "an AIR defer that leaves its cleanup continuation")
                );
            }
            self.drop_entries(local_mark, span)?;
            self.work.0.live.truncate(local_mark);
        }
        self.in_defer = false;
        Ok(())
    }

    fn drop_entries(&mut self, mark: usize, span: Span) -> Result<(), BuildError> {
        self.drop_range(mark, self.work.0.live.len(), span)
    }

    fn drop_range(&mut self, start: usize, end: usize, span: Span) -> Result<(), BuildError> {
        for i in (start..end).rev() {
            let live = *self.work.0.live.get(i).ok_or(malformed("an AIR live entry"))?;
            if live.drop != DropAction::None {
                let next = self.block(BlockKind::Normal)?;
                // Later entries in this range have already been dropped. The
                // entries above the range are still live on the unwind edge.
                // Stage B can reject a proposed bump elision after layout.
                let resolved = self.resolve_drop_for_site(live.place, live.drop, Some(i))?;
                let unwind = if resolved == DropAction::Unresolved {
                    Unwind::Unreachable
                } else {
                    self.unwind_ranges(i, end, span)?
                };
                self.emit_drop(resolved, live.place, next, unwind, span)?;
                self.begin(next)?;
            }
            if live.storage {
                let local = self.place_row(live.place)?.local;
                self.emit(StmtKind::StorageDead(local), span)?;
            }
        }
        Ok(())
    }

    fn remove_live_range(&mut self, start: usize, end: usize) -> Result<(), BuildError> {
        if start > end || end > self.work.0.live.len() {
            return Err(malformed("an AIR live range"));
        }
        let new_len = self.work.0.live.len() - (end - start);
        self.work.0.live.copy_within(end.., start);
        self.work.0.live.truncate(new_len);
        for entry in self.work.0.live.get_mut(start..).ok_or(malformed("an AIR live suffix"))? {
            entry.cleanup = None;
        }
        Ok(())
    }

    fn unwind(&mut self, limit: usize, span: Span) -> Result<Unwind, BuildError> {
        self.unwind_ranges(limit, self.work.0.live.len(), span)
    }

    fn unwind_ranges(&mut self, prefix: usize, suffix: usize, span: Span) -> Result<Unwind, BuildError> {
        if self.adts.panic() == Panic::Abort {
            return Ok(Unwind::Unreachable);
        }
        if !self.work.0.defers.is_empty() {
            return Err(BuildError::NoCleanup { what: "AIR unwind with an active defer" });
        }
        let current = self.current.take();
        let mut head = None;
        for i in (0..prefix).chain(suffix..self.work.0.live.len()) {
            let live = *self.work.0.live.get(i).ok_or(malformed("an AIR live entry"))?;
            if live.drop == DropAction::None {
                continue;
            }
            if i < prefix {
                if let Some(block) = live.cleanup {
                    head = Some(block);
                    continue;
                }
            }
            let next = if let Some(head) = head {
                head
            } else {
                self.resume_block(span)?
            };
            let block = self.block(BlockKind::Cleanup)?;
            self.begin(block)?;
            let resolved = self.resolve_drop_for_site(live.place, live.drop, Some(i))?;
            self.emit_drop(resolved, live.place, next, Unwind::Terminate, span)?;
            if i < prefix {
                self.work.0.live.get_mut(i).ok_or(malformed("an AIR cleanup entry"))?.cleanup = Some(block);
            }
            head = Some(block);
        }
        if head.is_none() && self.coro.is_some() {
            head = Some(self.resume_block(span)?);
        }
        self.current = current;
        Ok(head.map_or(Unwind::Continue, Unwind::Cleanup))
    }

    fn resume_block(&mut self, span: Span) -> Result<Block, BuildError> {
        if let Some(resume) = self.resume {
            return Ok(resume);
        }
        let resume = self.block(BlockKind::Cleanup)?;
        self.begin(resume)?;
        self.emit(StmtKind::Resume, span)?;
        self.resume = Some(resume);
        Ok(resume)
    }

    fn return_now(&mut self, span: Span) -> Result<(), BuildError> using alloc: Alloc<'a>
    {
        if let (Some(entry), Some(ret)) = (self.entry_alloc_region, self.ret) {
            self.validate_return_origin(ret, entry)?;
            self.record_checked_return(ret, entry)?;
        }
        self.exit_scope(0, 0, span)?;
        if let Some((dest, ty, ready)) = self.ready {
            let ret = self.ret.ok_or(malformed("missing coroutine return place"))?;
            let operands = self.ops(&[Operand::Move(ret)])?;
            self.assign(
                dest,
                Value::Aggregate { kind: AggregateKind::Adt(ready), ty, operands },
                span,
            )?;
        }
        self.emit(StmtKind::Return, span)
    }

    fn borrow_kind(mutbl: Mutbl) -> BorrowKind {
        match mutbl {
            Mutbl::Not => BorrowKind::Shared,
            Mutbl::Mut => BorrowKind::Mut,
        }
    }
}

#[cfg(test)]
mod contract_erasure_tests {
    use super::lower_checked_to_air;
    use blaze_typeck::typed_body::StmtKind;
    use blaze_own::{DropWith, LinearGuard};
    use blaze_typeck::{
        Adt, BinOp, InferCtx, ItemKey, Needs, Outcome, PTy, PortableTys,
        fixture::{Bb, Fx},
    };

    use crate::{
        Adts, BuildError, OverflowChecks, Subst, UbChecks,
        layout::{LayoutFacts, Missing, ReprAttrs, ValidRange},
    };

    struct ContractFacts<'a> {
        world: &'a Fx,
    }

    impl LayoutFacts for ContractFacts<'_> {
        fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
            self.world.adt_of(key)
        }

        fn repr(&self, _: ItemKey) -> Result<ReprAttrs, Missing> {
            Ok(ReprAttrs::RUST)
        }

        fn discriminant(&self, _: ItemKey, _: u32) -> Result<Option<i128>, Missing> {
            Ok(None)
        }

        fn valid_range(&self, _: ItemKey) -> Result<ValidRange, Missing> {
            Ok(ValidRange::default())
        }
    }

    impl Adts for ContractFacts<'_> {
        fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
            self.world.adt_of(key)
        }

        fn facts(&self) -> &dyn LayoutFacts {
            self
        }

        fn overflow_checks(&self) -> OverflowChecks {
            OverflowChecks::Off
        }

        fn ub_checks(&self) -> UbChecks {
            UbChecks::Off
        }

        fn drop_impl(
            &self,
            _: PTy,
            _: &mut PortableTys<'_>,
        ) -> Result<Option<ItemKey>, BuildError> {
            Ok(None)
        }
    }

    #[test]
    fn verification_clauses_never_reach_air() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut world = Fx::new();
        let u32_ty = world.u32();
        let owner = world.func("checked_positive", 0, &[u32_ty], u32_ty, Default::default());
        world.finish();

        let mut body = Bb::new();
        let x = body.param("x");
        let zero = body.int_valued(None, 0);
        let req_x = body.local(x);
        let req_expr = body.bin(BinOp::Gt, req_x, zero);
        let recommendation = body.bool();
        let measure = body.local(x);
        let ens_expr = body.bool();
        let ret_expr = body.local(x);
        let root = body.block(&[], Some(ret_expr));
        let reqs = [req_expr];
        let enss = [ens_expr];
        let recommendations = [recommendation];
        let measures = [measure];
        let mut view = body.view(owner, root);
        view.requires = &reqs;
        view.recommends = &recommendations;
        view.decreases = &measures;
        view.ensures = &enss;

        let mut infer = InferCtx::new_in(alloc);
        let checked = match blaze_typeck::check(&view, &world, &mut infer, &Needs::new_in(alloc), alloc) {
            Ok(Outcome::Done(checked)) => checked,
            Ok(Outcome::Need(_)) => panic!("fixture needs additional facts"),
            Err(err) => panic!("type check: {err:?}"),
        };
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);

        let projected = with alloc = alloc { blaze_typeck::project_exec(&view, &checked) };
        let exec = match projected {
            Ok(Some(exec)) => exec,
            Ok(None) => panic!("runtime function"),
            Err(err) => panic!("clean projection: {err:?}"),
        };
        let runtime = exec.body();
        assert!(runtime.requires.is_empty() && runtime.ensures.is_empty());
        assert!(runtime.recommends.is_empty() && runtime.decreases.is_empty());
        assert_eq!(runtime.exprs.len(), 2);
        assert_eq!(exec.checked().expr_ty.len(), runtime.exprs.len());
        for clause in [req_expr, recommendation, measure, ens_expr] {
            assert_eq!(exec.expr(clause), None);
        }
        assert_eq!(exec.verification().body.decreases, &measures);
        assert_eq!(exec.verification().checked.expr_ty.len(), view.exprs.len());

        let facts = ContractFacts { world: &world };
        let Some(sig) = world.sig_of(owner) else { panic!("signature") };

        {
            let mut ground = PortableTys::new_in(alloc);
            let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
            let air = match lower_checked_to_air(&view, &checked, &sig, &mut subst, &facts, alloc) {
                Ok(air) => air,
                Err(err) => panic!("default lower AIR: {err:?}"),
            };
            let air = LinearGuard::new(air, |air| air.drop_with(alloc));
            let verified_air = match air.body.verify() {
                Ok(verified) => verified,
                Err(err) => panic!("valid default AIR: {err:?}"),
            };
            let default_assumes = verified_air
                .view()
                .statements
                .iter()
                .filter(|stmt| matches!(stmt.kind, StmtKind::Assume(_)))
                .count();
            assert_eq!(default_assumes, 0, "default lowering must not emit unverified Assume");
        }
    }
}
