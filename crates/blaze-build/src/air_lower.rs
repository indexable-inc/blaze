//! Lowering from checked Rust into portable, item-relative AIR.

use core::alloc::Allocator;

use blaze_air::tys::{
    AggregateKind, AirBody, AirBodyBuilder, AirTy, Block, BlockDecl, BlockKind, BorrowKind, Callee, CalleeId,
    ConstDecl, ConstId, ConstKind, DropContext, LoanDecl, Local, LocalKind, Operand,
    Place, PlaceId, PortableTys, Range, Span, Statement, StmtKind, Unwind, Value,
};
use blaze_own::{Alloc, DropWith, Erased, LinearGuard, Vec};
use blaze_typeck::borrow_air::identity::{Identity, Role};
use blaze_typeck::{
    BodyView, CaptureKind, Checked, Expr, ExprId, FnSig, ItemKey, List, Mutbl, PNode, PTy, Pat, PatId,
};

use crate::guarded::{Guarded, guard};
use crate::{Adts, BuildError, FnTrait, Instance, Subst, ground, ground_own};

mod asm;
mod closure;
mod control;
mod expr;
mod outline;
pub(crate) mod place;
mod types;

pub use crate::air_stage_b::build_air_stage_b;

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
    pub using_caps: crate::UsingCapList,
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

pub(crate) struct LowerFacts<A: Allocator> {
    pub(crate) has_drop: bool,
    pub(crate) has_landing: bool,
    pub(crate) has_suspend: bool,
    pub(crate) first_suspend_span: Option<Span>,
    pub(crate) first_do_span: Option<Span>,
    root_places: Vec<Option<PlaceId>, A>,
}

impl<A: Allocator> LowerFacts<A> {
    pub(crate) fn hints(&self) -> blaze_air::LoweringHints<'_> {
        blaze_air::LoweringHints {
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
    builder: AirBodyBuilder,
    stmt_order: Option<Vec<u32, A>>,
    pub(crate) facts: LowerFacts<A>,
    pub(crate) air_types: crate::instance::PtyMap<AirTy, A>,
    pub(crate) drop_answers: crate::instance::PtyMap<bool, A>,
    pub(crate) array_tys: Vec<u64, A>,
    pub(crate) owner: ItemKey,
    pub(crate) entry: Option<Instance>,
    pub(crate) using_caps: crate::UsingCapList,
    pub(crate) ground_types: Vec<PTy, A>,
    pub(crate) refs: Vec<ItemKey, A>,
    pub(crate) callees: Vec<CalleeTarget, A>,
}

impl<A: Allocator> DropWith<Alloc<'_>> for DirectAirLowering<A> {
    fn drop_with(self, alloc: Alloc<'_>) {
        // As for LoweredAir, keep the allocator and owned columns visible to bootstrap.
        let _ = core::any::type_name::<A>();
        self.builder.drop_with(alloc);
        core::mem::drop(self.stmt_order);
        core::mem::drop(self.facts.root_places);
        core::mem::drop(self.air_types);
        core::mem::drop(self.drop_answers);
        core::mem::drop(self.array_tys);
        core::mem::drop(self.ground_types);
        core::mem::drop(self.refs);
        core::mem::drop(self.callees);
    }
}

impl<A: Allocator> DirectAirLowering<A> {
    pub(crate) fn view(&self) -> blaze_air::LoweringView<'_> {
        let b = &self.builder;
        blaze_air::LoweringView {
            tys: b.tys.view(),
            lir: b.lir.view(),
            metadata: b.metadata,
            flags: b.flags,
            origins: b.origins,
            refs: &b.refs,
            local_items: &b.local_items,
            data: &b.data,
            stmt_order: self.stmt_order.as_deref(),
            locals: &b.locals,
            places: &b.places,
            consts: &b.consts,
            callees: &b.callees,
            blocks: &b.blocks,
            statements: &b.statements,
            operands: &b.operands,
            asm_outputs: &b.asm_outputs,
            cases: &b.cases,
            loans: &b.loans,
            subsets: &b.subsets,
        }
    }

    fn into_owned(mut self, alloc: Alloc<'_>) -> Result<LoweredAir<A>, BuildError> {
        #[cfg(test)]
        crate::lowering_counts::materialize();
        if let Some(mut order) = self.stmt_order {
            // For each permutation cycle, move the next physical row into
            // the current logical position and mark that position complete.
            for start in 0..order.len() {
                let mut at = start;
                while order[at] as usize != start {
                    let next = order[at] as usize;
                    self.builder.statements.swap(at, next);
                    #[cfg(test)]
                    crate::lowering_counts::copy_rows(2);
                    order[at] = at as u32;
                    at = next;
                }
                order[at] = at as u32;
            }
        }
        let mut air = guard(self.builder.finish(), alloc);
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

/// Controls whether `requires`/`ensures` contract clauses lower into optimizer-visible
/// [`StmtKind::Assume`] statements (Rule 3 / Rule 74: unverified contract predicates must
/// never silently become UB-inducing optimizer assumptions).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContractAssumeMode {
    /// Emit [`StmtKind::Assume`] ONLY when `verified_contracts` is `true` (backed by a
    /// machine-checked proof certificate from `blaze-verify` / `blaze-cert`).
    VerifiedOnly,
    /// Explicitly trusted contract assumptions (e.g., an audited `#[blaze::trust]` boundary):
    /// always emit [`StmtKind::Assume`] for `body.requires` / `body.ensures`.
    TrustedExplicit,
}

impl ContractAssumeMode {
    /// Returns `true` iff `requires`/`ensures` predicates may lower into [`StmtKind::Assume`].
    #[inline]
    pub const fn may_emit_assume(self, verified_contracts: bool) -> bool {
        match self {
            ContractAssumeMode::VerifiedOnly => verified_contracts,
            ContractAssumeMode::TrustedExplicit => true,
        }
    }
}

/// Lower a checked function instance into Stage A AIR in `alloc`.
///
/// Defaults to [`ContractAssumeMode::VerifiedOnly`] with `verified_contracts = false` so
/// unverified `requires`/`ensures` clauses never silently emit UB-inducing [`StmtKind::Assume`].
pub fn lower_checked_to_air<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<LoweredAir<A>, BuildError> {
    lower_function_to_air_with_contracts(
        body,
        checked,
        sig,
        subst,
        adts,
        alloc,
        true,
        ContractAssumeMode::VerifiedOnly,
        false,
    )
}

/// Lower a checked function instance into Stage A AIR with explicit contract-assumption gating.
pub fn lower_checked_to_air_with_contracts<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
    contract_assume_mode: ContractAssumeMode,
    verified_contracts: bool,
) -> Result<LoweredAir<A>, BuildError> {
    lower_function_to_air_with_contracts(
        body,
        checked,
        sig,
        subst,
        adts,
        alloc,
        true,
        contract_assume_mode,
        verified_contracts,
    )
}

pub(crate) fn lower_function_to_air<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
    source_entry: bool,
) -> Result<LoweredAir<A>, BuildError> {
    lower_function_to_air_with_contracts(
        body,
        checked,
        sig,
        subst,
        adts,
        alloc,
        source_entry,
        ContractAssumeMode::VerifiedOnly,
        false,
    )
}

fn lower_function_to_air_with_contracts<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
    source_entry: bool,
    contract_assume_mode: ContractAssumeMode,
    verified_contracts: bool,
) -> Result<LoweredAir<A>, BuildError> {
    let erased = Erased::new(&alloc);
    lower_checked_direct(
        body, checked, sig, subst, adts, alloc, LowerEntry::Owned { source_entry },
        contract_assume_mode, verified_contracts,
    )?.into_owned(erased.handle())
}

/// The ordinary build entry rejects bad instance arguments before querying the ABI.
/// Owned AIR has historically reported those together with parameter count errors.
pub(crate) enum LowerEntry {
    Build,
    Owned { source_entry: bool },
}

pub(crate) fn lower_checked_direct<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
    entry: LowerEntry,
    contract_assume_mode: ContractAssumeMode,
    verified_contracts: bool,
) -> Result<DirectAirLowering<A>, BuildError> {
    if !checked.diags.is_empty() {
        return Err(BuildError::Diagnostics {
            count: u32::try_from(checked.diags.len()).unwrap_or(u32::MAX),
        });
    }
    let generics = sig.parent_count.checked_add(sig.own_count);
    let (source_entry, wrong_args) = match entry {
        LowerEntry::Build => {
            let count = generics.ok_or(malformed("a generic count past u32"))?;
            if subst.args.len() != count as usize {
                return Err(malformed("an instance whose argument count is not its fn's generic count"));
            }
            (true, false)
        }
        LowerEntry::Owned { source_entry } => {
            let count = generics.ok_or(malformed("generic count"))?;
            (source_entry, subst.args.len() != count as usize)
        }
    };
    let variadic = adts.c_variadic(body.owner);
    let input_count = sig.call_inputs().count();
    if wrong_args
        || sig.c_variadic != variadic.is_some()
        || input_count + usize::from(variadic.is_some()) != body.params.len()
        || variadic.is_some_and(|fixed| fixed as usize != input_count)
    {
        return Err(malformed("checked AIR function parameter count"));
    }
    let erased = Erased::new(&alloc);
    let arena = erased.handle();
    let backing = alloc;
    with alloc = arena
    {
        let mut cx = Lower::new(body, checked, subst, adts, backing, arena);
        cx.contract_assume_mode = contract_assume_mode;
        cx.verified_contracts = verified_contracts;
        #[cfg(test)]
        crate::lowering_counts::visit();
        cx.function(sig)?;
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
    if !checked.diags.is_empty() {
        return Err(BuildError::Diagnostics {
            count: u32::try_from(checked.diags.len()).unwrap_or(u32::MAX),
        });
    }
    let erased = Erased::new(&alloc);
    let arena = erased.handle();
    let backing = alloc;
    with alloc = arena
    {
        let mut cx = Lower::new(body, checked, subst, adts, backing, arena);
        cx.closure(closure, which)?;
        cx.finish(false)
    }
}

pub(crate) struct ReadyCoroutine<A: Allocator> {
    pub air: LoweredAir<A>,
    pub state_pointer: AirTy,
    pub env_ty: PTy,
    pub unresumed: Block,
    pub panic_returned: Option<Block>,
    pub panic_panicked: Option<Block>,
    pub poll: PTy,
    pub local_identities: Vec<Option<Identity>, A>,
    pub local_exprs: Vec<Option<ExprId>, A>,
    pub upvar_identities: Vec<(PlaceId, Identity), A>,
}

#[derive(Clone, Copy)]
pub(super) struct CoroLower {
    pub(super) cx: PlaceId,
    pub(super) result: PlaceId,
    pub(super) poll_ty: AirTy,
    pub(super) items: crate::AsyncItems,
    pub(super) plant: crate::coroutine_state::StatePlant,
}

#[expect(clippy::too_many_arguments, reason = "explicit coroutine lowering inputs avoid ambient state")]
pub(crate) fn lower_ready_coroutine<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    expr: ExprId,
    root: ExprId,
    output: PTy,
    items: crate::AsyncItems,
    plant: crate::coroutine_state::StatePlant,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    backing: A,
) -> Result<ReadyCoroutine<A>, BuildError> {
    let erased = Erased::new(backing);
    let arena = erased.handle();
    with alloc = arena
    {
        let mut cx = Lower::new(body, checked, subst, adts, backing, arena);
        cx.is_closure = true;
        cx.track_identities = true;
        let entry = cx.block(BlockKind::Normal)?;
        cx.begin(entry)?;
        let unit = cx.new_type(PNode::Tuple(List::EMPTY))?;
        cx.local(unit, NonParamLocalKind::Return, true)?;
        let unit_ground = cx.ground_types[unit.index()];
        let cx_pointer = cx.new_type(PNode::Ptr(Mutbl::Mut, unit_ground))?;

        let mut stored = Vec::new_in(backing);
        let mut referents = Vec::new_in(backing);
        for field in checked.env_fields_by::<crate::layout::BuildEnv>(expr) {
            let ty =
                field.place_ty(checked).ok_or(malformed("a coroutine's captured place type"))?;
            let referent = cx.check_type(ty)?;
            let wrapped = cx.capture_type(field, referent)?;
            stored.push(cx.ground_types[wrapped.index()]);
            referents.push((field, wrapped, referent));
        }
        let env_list = cx
            .subst
            .ground
            .intern_list(&stored)
            .map_err(|_| malformed("a coroutine environment type list"))?;
        let env_ty = cx.new_type(PNode::Tuple(env_list))?;
        let env_ground = cx.ground_types[env_ty.index()];
        let state_pointer = cx.new_type(PNode::Ptr(Mutbl::Mut, env_ground))?;

        let output = cx.check_type(output)?;
        let output_ground = cx.ground_types[output.index()];
        let args = cx
            .subst
            .ground
            .intern_list(&[output_ground])
            .map_err(|_| malformed("a coroutine's Poll argument list"))?;
        let poll = cx.new_type(PNode::Adt(items.poll, args))?;
        let poll_ground = cx.ground_types[poll.index()];
        let result_ptr = cx.new_type(PNode::Ptr(Mutbl::Mut, poll_ground))?;
        let result = cx.declare_param(AbiParamTy::from_synthetic(result_ptr), 0, false)?;
        let state = cx.declare_param(AbiParamTy::from_synthetic(state_pointer), 1, false)?;
        let cx_param = cx.declare_param(AbiParamTy::from_synthetic(cx_pointer), 2, false)?;
        let dest = cx.project(result, blaze_air::tys::Proj::Deref, poll)?;
        let env_place = cx.project(state, blaze_air::tys::Proj::Deref, env_ty)?;

        let span = cx.span(expr);
        for (i, &(capture, field_ty, referent_ty)) in referents.iter().enumerate() {
            let field = cx.project(env_place, blaze_air::tys::Proj::Field(ix(i)?), field_ty)?;
            let referent = if capture.how == CaptureKind::ByValue {
                field
            } else {
                cx.project(field, blaze_air::tys::Proj::Deref, referent_ty)?
            };
            if capture.is_whole() {
                cx.bind(capture.base, referent)?;
            }
            if capture.how == CaptureKind::ByValue {
                cx.schedule(field, false, span)?;
                if capture.is_whole() {
                    cx.upvar_identities.push((field, Identity::Binding(capture.base)));
                }
            }
            cx.capture_fields.push(capture);
            cx.captures.push(closure::CapturePlace { field, referent });
        }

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
            cx: cx_param,
            result: dest,
            poll_ty: poll,
            items,
            plant,
        });
        cx.lower_into(root, ret)?;
        if cx.current.is_some() {
            cx.return_now(cx.span(root))?;
        }
        let unresumed = cx.block(BlockKind::Normal)?;
        cx.begin(unresumed)?;
        if !referents.is_empty() && cx.place_needs_drop(env_place)? {
            let done = cx.block(BlockKind::Normal)?;
            cx.emit(
                StmtKind::DropPlace { place: env_place, next: done, unwind: Unwind::Terminate },
                span,
            )?;
            cx.begin(done)?;
        }
        cx.emit(StmtKind::Cancelled, cx.span(root))?;

        let panic_returned = cx.coroutine_panic_block("panic_const_async_fn_resumed", span)?;
        let panic_panicked = cx.coroutine_panic_block("panic_const_async_fn_resumed_panic", span)?;

        let local_identities = core::mem::replace(&mut cx.local_identities, Vec::new_in(backing));
        let local_exprs = core::mem::replace(&mut cx.local_exprs, Vec::new_in(backing));
        let upvar_identities = core::mem::replace(&mut cx.upvar_identities, Vec::new_in(backing));
        Ok(ReadyCoroutine {
            air: cx.finish(false)?,
            state_pointer,
            env_ty: env_ground,
            unresumed,
            panic_returned,
            panic_panicked,
            poll: poll_ground,
            local_identities,
            local_exprs,
            upvar_identities,
        })
    }
}

mod local_gate {
    use core::alloc::Allocator;

    use blaze_air::tys::{AirBodyBuilder, AirTy, Local, LocalDecl, LocalKind, Place, PlaceId};
    use blaze_own::{Alloc, Vec};

    use super::{NonParamLocalKind, ix};
    use crate::BuildError;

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

    fn push<A: Allocator>(
        air: &mut AirBodyBuilder,
        roots: &mut Vec<Option<PlaceId>, A>,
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

    pub(super) fn param<A: Allocator>(
        air: &mut AirBodyBuilder,
        roots: &mut Vec<Option<PlaceId>, A>,
        ty: AbiParamTy,
        index: u32,
        mutable: bool,
    ) -> Result<PlaceId, BuildError> using alloc: Alloc<'_> {
        push(air, roots, ty.air_ty(), LocalKind::Param(index), mutable)
    }

    pub(super) fn non_param<A: Allocator>(
        air: &mut AirBodyBuilder,
        roots: &mut Vec<Option<PlaceId>, A>,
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

#[derive(Clone, Copy)]
struct Live {
    place: PlaceId,
    drop: DropAction,
    storage: bool,
    cleanup: Option<Block>,
    super_block: Option<ExprId>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DropAction {
    None,
    Ordinary,
    Context { binding: Local, needs_drop: bool },
}

impl DropAction {
    fn statement(self, place: PlaceId, next: Block, unwind: Unwind) -> Option<StmtKind> {
        Some(match self {
            Self::None => return None,
            Self::Ordinary => StmtKind::DropPlace { place, next, unwind },
            Self::Context { binding, needs_drop } => StmtKind::DropWith {
                place,
                ctx: binding,
                is_bump_alloc: false,
                needs_drop,
                next,
                unwind,
            },
        })
    }
}

#[derive(Clone, Copy)]
struct Target {
    expr: ExprId,
    dest: PlaceId,
    head: Option<Block>,
    exit: Block,
    mark: usize,
    defer_mark: usize,
}

struct Lower<'a, 'b, 'v, 'c, 'g, 's, 't, A: Allocator + Copy> {
    body: &'b BodyView<'v>,
    checked: &'b Checked<'c>,
    subst: &'g mut Subst<'s, 't>,
    adts: &'b dyn Adts,
    air: Guarded<'a, AirBodyBuilder>,
    blocks: Vec<PendingBlock, A>,
    stmt_next: Vec<u32, A>,
    current: Option<Block>,
    facts: LowerFacts<A>,
    first_suspend_block: u32,
    first_do_block: u32,
    drop_answers: crate::instance::PtyMap<bool, A>,
    array_tys: Vec<u64, A>,
    expr_scratch: expr::ExprScratch<A>,
    type_children: Vec<AirTy, A>,
    pending_types: Vec<types::PendingType, A>,
    ground_types: Vec<PTy, A>,
    air_types: crate::instance::PtyMap<AirTy, A>,
    refs: Vec<ItemKey, A>,
    ref_slots: crate::instance::IndexSlots<A>,
    proj_places: Vec<PlaceId, A>,
    proj_slots: crate::instance::IndexSlots<A>,
    field_expanded_words: Vec<u64, A>,
    callees: Vec<CalleeTarget, A>,
    bindings: Vec<Option<PlaceId>, A>,
    capture_fields: Vec<blaze_typeck::EnvField, A>,
    captures: Vec<closure::CapturePlace, A>,
    is_closure: bool,
    contract_assume_mode: ContractAssumeMode,
    verified_contracts: bool,
    live: Vec<Live, A>,
    // Places borrowed by the current let initializer, including through branch results.
    active_extended: Vec<ExprId, A>,
    defers: Vec<ExprId, A>,
    in_defer: bool,
    targets: Vec<Target, A>,
    using_caps: crate::UsingCapList,
    outline_plan: crate::MonoOutlinePlan<A>,
    resume: Option<Block>,
    ret: Option<PlaceId>,
    ready: Option<(PlaceId, AirTy, u32)>,
    coro: Option<CoroLower>,
    track_identities: bool,
    local_identities: Vec<Option<Identity>, A>,
    local_exprs: Vec<Option<ExprId>, A>,
    upvar_identities: Vec<(PlaceId, Identity), A>,
    depth: u32,
    backing: A,
}

fn malformed(what: &'static str) -> BuildError {
    BuildError::Malformed { what }
}

fn ix(len: usize) -> Result<u32, BuildError> {
    u32::try_from(len).map_err(|_| malformed("an AIR column past u32"))
}

#[inline]
#[blaze::max_complexity(O(1))]
fn hash_proj_key(parent: PlaceId, projection: blaze_air::tys::Proj) -> u64 {
    use blaze_air::tys::Proj;
    let p_hash = match projection {
        Proj::Field(index) => 1u64 ^ (u64::from(index) << 8),
        Proj::Fields(mask) => {
            2u64
                ^ mask.0[0]
                ^ mask.0[1].rotate_left(13)
                ^ mask.0[2].rotate_left(29)
                ^ mask.0[3].rotate_left(47)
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
        let mut bindings = Vec::new_in(backing);
        bindings.resize(body.pats.len(), None);
        Self {
            body,
            checked,
            subst,
            adts,
            air: guard(AirBodyBuilder::new(PortableTys::new()), arena),
            blocks: Vec::new_in(backing),
            stmt_next: Vec::new_in(backing),
            current: None,
            first_suspend_block: u32::MAX,
            first_do_block: u32::MAX,
            facts: LowerFacts {
                has_drop: false,
                has_landing: false,
                has_suspend: false,
                first_suspend_span: None,
                first_do_span: None,
                root_places: Vec::new_in(backing),
            },
            drop_answers: crate::instance::PtyMap::new_in(backing),
            array_tys: Vec::new_in(backing),
            expr_scratch: expr::ExprScratch::new(backing),
            type_children: Vec::new_in(backing),
            pending_types: Vec::new_in(backing),
            ground_types: Vec::new_in(backing),
            air_types: crate::instance::PtyMap::new_in(backing),
            refs: Vec::new_in(backing),
            ref_slots: crate::instance::IndexSlots::new_in(backing),
            proj_places: Vec::new_in(backing),
            proj_slots: crate::instance::IndexSlots::new_in(backing),
            field_expanded_words: Vec::new_in(backing),
            callees: Vec::new_in(backing),
            bindings,
            capture_fields: Vec::new_in(backing),
            captures: Vec::new_in(backing),
            is_closure: false,
            contract_assume_mode: ContractAssumeMode::VerifiedOnly,
            verified_contracts: false,
            live: Vec::new_in(backing),
            active_extended: Vec::new_in(backing),
            defers: Vec::new_in(backing),
            in_defer: false,
            targets: Vec::new_in(backing),
            using_caps: crate::UsingCapList::EMPTY,
            outline_plan: crate::MonoOutlinePlan::empty_in(backing),
            resume: None,
            ret: None,
            ready: None,
            coro: None,
            track_identities: false,
            local_identities: Vec::new_in(backing),
            local_exprs: Vec::new_in(backing),
            upvar_identities: Vec::new_in(backing),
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
        let unwind = if self.adts.panic() == crate::Panic::Unwind {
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

    fn function(&mut self, sig: &FnSig<'_>) -> Result<(), BuildError> using alloc: Alloc<'a>
    {
        self.using_caps = crate::UsingCapList::from_sig(sig);
        let entry = self.block(BlockKind::Normal)?;
        self.begin(entry)?;
        let output = self.sig_type(sig, sig.output)?;
        let ret = self.local(output, NonParamLocalKind::Return, true)?;
        self.ret = Some(ret);
        let naked = self.adts.fn_attrs(self.body.owner).0 & blaze_lir::func::FnAttrs::NAKED != 0;
        let spread = if self.adts.abi(self.body.owner) == Some(crate::Abi::RustCall) {
            Some(sig.explicit_input_count().checked_sub(1)
                .ok_or(malformed("a rust-call entry without a tuple parameter"))?)
        } else {
            None
        };
        let mut parameters = Vec::with_capacity_in(self.body.params.len(), self.backing);
        let mut tuple = None;
        let mut param = 0;
        for (i, ty) in sig.call_inputs().enumerate() {
            let param_ty = self.sig_param_type(sig, ty)?;
            if spread == Some(i) {
                let ty = param_ty.air_ty();
                let PNode::Tuple(fields) = self.node(ty)? else {
                    return Err(malformed("a rust-call entry with a non-tuple final argument"));
                };
                let mark = self.expr_scratch.operands.len();
                let bad_tuple = |_| malformed("a rust-call entry tuple outside the ground table");
                let count = self.subst.ground.view().list(fields).map_err(bad_tuple)?.len();
                for index in 0..count {
                    let field = self.subst.ground.view().list(fields).map_err(bad_tuple)?[index];
                    let field_ty = AbiParamTy::from_sig(self.air_type(field)?);
                    let place = self.declare_param(field_ty, param, false)?;
                    param += 1;
                    if !naked {
                        let value = self.consume(place)?;
                        self.expr_scratch.operands.push(value);
                    }
                }
                if !naked {
                    tuple = Some((i, ty, self.commit_operands(mark)?));
                }
                parameters.push(None);
            } else {
                parameters.push(Some(self.declare_param(param_ty, param, true)?));
                param += 1;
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
        if let Some((index, ty, operands)) = tuple {
            let place = self.local(ty, NonParamLocalKind::Temp(self.body.root.0), true)?;
            let value = Value::Aggregate { kind: AggregateKind::Tuple, ty, operands };
            self.assign(place, value, self.pat_span(self.body.params[index]))?;
            parameters[index] = Some(place);
        }
        for (i, &pat) in self.body.params.iter().enumerate() {
            let place = parameters[i].ok_or(malformed("a source parameter without an AIR place"))?;
            self.schedule(place, false, self.pat_span(pat))?;
            if matches!(self.pat(pat)?, Pat::Bind { ann, sub: None, .. } if ann.by_ref.is_none())
                && self.binding_type(pat)?.air_ty() == self.air.0.places[place.index()].ty
            {
                self.bind(pat, place)?;
            } else {
                self.bind_pattern(pat, place)?;
            }
        }
        if self.contract_assume_mode.may_emit_assume(self.verified_contracts) {
            for &require in self.body.requires {
                let value = self.operand(require)?;
                self.emit(StmtKind::Assume(value), self.span(require))?;
            }
        }
        self.plan_outlines(sig)?;
        self.lower_into(self.body.root, ret)?;
        if self.current.is_some() {
            self.return_now(self.span(self.body.root))?;
        }
        Ok(())
    }

    fn finish(self, source_entry: bool) -> Result<LoweredAir<A>, BuildError> using alloc: Alloc<'a> {
        self.finish_direct(source_entry)?.into_owned(alloc)
    }

    fn finish_direct(mut self, source_entry: bool) -> Result<DirectAirLowering<A>, BuildError> using alloc: Alloc<'a>
    {
        self.finish_refs()?;
        let entry = if source_entry {
            let args = self
                .subst
                .ground
                .intern_list(self.subst.args)
                .map_err(|_| malformed("the source entry's instance arguments"))?;
            Some(Instance { item: self.body.owner, args })
        } else {
            None
        };
        let mut stmt_order = None;
        let mut end = 0u32;
        for (index, block) in self.blocks.iter().copied().enumerate() {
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
                self.stmt_next.push(NO_STMT);
                at
            };
            while at != NO_STMT {
                if at != end && stmt_order.is_none() {
                    let mut order = Vec::with_capacity_in(self.stmt_next.len(), self.backing);
                    for previous in 0..end {
                        order.push(previous);
                    }
                    stmt_order = Some(order);
                }
                if let Some(order) = &mut stmt_order {
                    order.push(at);
                }
                // Loan declarations refer to the logical statement position.
                if !self.air.0.loans.is_empty()
                    && let StmtKind::BorrowPlace { loan, .. } = self.air.0.statements[at as usize].kind
                {
                    self.air.0.loans[loan as usize].statement = end;
                }
                end += 1;
                at = self.stmt_next[at as usize];
            }
            self.air.0.blocks.push(BlockDecl { stmts: Range { start, end }, kind: block.kind });
        }
        self.air.0.origins = ix(self.air.0.loans.len())?;
        let (builder, _) = LinearGuard::dismiss(self.air);
        Ok(DirectAirLowering {
            builder,
            stmt_order,
            facts: self.facts,
            array_tys: self.array_tys,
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

    fn record_statement(&mut self, block: Block, stmt: StmtKind, span: Span) {
        let blocks = &mut self.blocks;
        match stmt {
            StmtKind::Goto(next) => {
                blocks[next.index()].incoming = true;
                blocks[next.index()].incoming_goto = true;
            }
            StmtKind::Defer(next) => blocks[next.index()].incoming = true,
            StmtKind::SwitchInt { cases, otherwise, .. } => {
                blocks[otherwise.index()].incoming = true;
                for case in &self.air.0.cases[cases.range()] {
                    blocks[case.target.index()].incoming = true;
                }
            }
            StmtKind::Suspend { .. } | StmtKind::Cancelled => {
                // Each suspension terminates its block, so the lowest block
                // number wins even if we emit a later block first.
                self.facts.has_suspend = true;
                if block.0 < self.first_suspend_block {
                    self.first_suspend_block = block.0;
                    self.facts.first_suspend_span = Some(span);
                }
                if let StmtKind::Suspend { kind, resume, drop } = stmt {
                    blocks[resume.index()].incoming = true;
                    blocks[drop.index()].incoming = true;
                    if matches!(kind, blaze_air::tys::SuspendKind::Do { .. }) && block.0 < self.first_do_block {
                        self.first_do_block = block.0;
                        self.facts.first_do_span = Some(span);
                    }
                }
            }
            StmtKind::DropPlace { next, unwind, .. }
            | StmtKind::DropWith { next, unwind, .. }
            | StmtKind::Assert { next, unwind, .. }
            | StmtKind::RefineCheck { next, unwind, .. } => {
                self.facts.has_drop |= matches!(stmt, StmtKind::DropPlace { .. } | StmtKind::DropWith { .. });
                blocks[next.index()].incoming = true;
                if let Unwind::Cleanup(target) = unwind {
                    blocks[target.index()].incoming = true;
                }
            }
            StmtKind::CallPoly { next, unwind, .. }
            | StmtKind::Intrinsic { next, unwind, .. }
            | StmtKind::InlineAsm { next, unwind, .. } => {
                if let Some(target) = next {
                    blocks[target.index()].incoming = true;
                }
                if let Unwind::Cleanup(target) = unwind {
                    blocks[target.index()].incoming = true;
                }
            }
            StmtKind::Assign { value, .. } => {
                if let Value::Aggregate { kind: AggregateKind::Array, ty, .. } = value {
                    crate::air_stage_b::mark_array_ty(&mut self.array_tys, ty);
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

    fn node(&self, ty: AirTy) -> Result<PNode, BuildError> {
        self.subst
            .ground
            .view()
            .node(self.ground_types[ty.index()])
            .map_err(|_| malformed("a type absent from the ground table"))
    }

    fn new_type(&mut self, node: PNode) -> Result<AirTy, BuildError> using alloc: Alloc<'a>
    {
        let ty =
            self.subst.ground.intern(node).map_err(|_| malformed("ground type table capacity"))?;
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
        let place = local_gate::param(&mut self.air.0, &mut self.facts.root_places, ty, index, mutable)?;
        if self.track_identities {
            self.local_identities.push(None);
            self.local_exprs.push(None);
        }
        Ok(place)
    }

    fn root_place(&self, local: Local) -> Result<PlaceId, BuildError> {
        self.facts.root_places.get(local.index()).copied().flatten()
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
        let place = local_gate::non_param(&mut self.air.0, &mut self.facts.root_places, ty, kind, mutable)?;
        if self.track_identities {
            self.local_identities.push(identity);
            self.local_exprs.push(expr_id);
        }
        Ok(place)
    }

    fn project(
        &mut self,
        base: PlaceId,
        projection: blaze_air::tys::Proj,
        ty: AirTy,
    ) -> Result<PlaceId, BuildError> using alloc: Alloc<'a> {
        use blaze_air::tys::Proj;
        // Partial drops need all fields of the product or selected enum variant.
        if matches!(projection, Proj::Field(_)) && !self.has_field_child(base) {
            let base_row = self.air.0.places[base.index()];
            let base_ty = base_row.ty;
            let variant = match base_row.projection {
                Some(Proj::Downcast(variant)) => Some(variant),
                _ => None,
            };
            let count = match self.node(base_ty)? {
                PNode::Tuple(fields) | PNode::Record(_, fields) => fields.len,
                PNode::Union(_) if variant.is_some() => 1,
                PNode::Adt(item, _) => {
                    let adt = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
                    match (adt.kind, variant) {
                        (blaze_typeck::AdtKind::Struct, None)
                        | (blaze_typeck::AdtKind::Enum, Some(_)) => adt.variants
                            .get(variant.unwrap_or(0) as usize)
                            .ok_or(malformed("an ADT variant index for sibling fields"))?
                            .fields.len,
                        _ => 0,
                    }
                }
                _ => 0,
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
        self.field_expanded_words.get(word).is_some_and(|&w| (w & (1u64 << bit)) != 0)
    }

    #[inline]
    fn mark_field_child(&mut self, base: PlaceId) {
        let idx = base.index();
        let word = idx / 64;
        let bit = idx % 64;
        if word >= self.field_expanded_words.len() {
            self.field_expanded_words.resize(word + 1, 0);
        }
        self.field_expanded_words[word] |= 1u64 << bit;
    }

    fn intern_projection(
        &mut self,
        base: PlaceId,
        projection: blaze_air::tys::Proj,
        ty: AirTy,
    ) -> Result<PlaceId, BuildError> using alloc: Alloc<'a> {
        let hash = hash_proj_key(base, projection);
        {
            let places = &self.air.0.places;
            if let Some(i) = self.proj_slots.find_by(&self.proj_places, hash, |&pid| {
                let p = &places[pid.index()];
                p.parent == Some(base) && p.projection == Some(projection) && p.ty == ty
            }) {
                return Ok(self.proj_places[i]);
            }
        }
        let local = self.air.0.places[base.index()].local;
        let place = PlaceId(ix(self.air.0.places.len())?);
        self.air.0.places.push(Place {
            local,
            parent: Some(base),
            projection: Some(projection),
            ty,
        });
        let proj_idx = self.proj_places.len();
        self.proj_places.push(place);
        let places = &self.air.0.places;
        self.proj_slots.record_push(&self.proj_places, proj_idx, hash, |&pid| {
            let p = &places[pid.index()];
            match (p.parent, p.projection) {
                (Some(parent), Some(proj)) => hash_proj_key(parent, proj),
                _ => 0,
            }
        });
        if matches!(projection, blaze_air::tys::Proj::Field(_)) {
            self.mark_field_child(base);
        }
        Ok(place)
    }

    fn place_needs_drop(&mut self, place: PlaceId) -> Result<bool, BuildError> {
        let air_ty = self.air.0.places[place.index()].ty;
        if self.adts.symbolic_air() {
            place::symbolic_needs_drop(
                self.subst.ground.view(),
                self.ground_types[air_ty.index()],
                self.backing,
            )
        } else {
            self.concrete_needs_drop(self.ground_types[air_ty.index()])
        }
    }

    fn concrete_needs_drop(&mut self, ty: PTy) -> Result<bool, BuildError> {
        let adts = self.adts;
        let subst = &mut *self.subst;
        crate::air_stage_b::cached_drop_answer(&mut self.drop_answers, ty, || {
            crate::drop_facts::needs_drop(
                ty,
                subst.ground,
                adts.facts(),
                adts.lang_adt(blaze_typeck::LangItem::ManuallyDrop),
                &mut |ty, ground| adts.drop_impl(ty, ground),
                subst.scratch,
            )
            .map_err(crate::shims::needs_drop_error)
        })
    }

    fn schedule(&mut self, place: PlaceId, storage: bool, span: Span) -> Result<(), BuildError> {
        let local = self.air.0.places[place.index()].local;
        let needs_drop = self.place_needs_drop(place)?;
        let kind = self.air.0.locals[local.index()].kind;
        let context = if let LocalKind::Var(pat) = kind {
            self.checked
                .local_region_owners
                .iter()
                .find(|&(source, _)| source.0 == pat)
                .map(|&(_, context)| self.binding(context))
                .transpose()?
        } else {
            None
        };
        let drop = if let Some(context) = context {
            let binding = self.air.0.places[context.index()].local;
            self.air.0.locals[local.index()].drop_context =
                Some(DropContext { binding, slot: binding.0 });
            self.air.0.locals[binding.index()].region_alloc = true;
            DropAction::Context { binding, needs_drop }
        } else if needs_drop {
            DropAction::Ordinary
        } else {
            DropAction::None
        };
        if storage {
            self.emit(StmtKind::StorageLive(local), span)?;
        }
        self.live.push(Live { place, drop, storage, cleanup: None, super_block: None });
        Ok(())
    }

    fn temp(&mut self, ty: AirTy, expr: ExprId) -> Result<PlaceId, BuildError> using alloc: Alloc<'a>
    {
        let temp = self.local(ty, NonParamLocalKind::Temp(expr.0), true)?;
        self.schedule(temp, true, self.span(expr))?;
        Ok(temp)
    }

    fn bind(&mut self, pat: PatId, place: PlaceId) -> Result<(), BuildError> {
        *self.bindings.get_mut(pat.ix()).ok_or(malformed("a binding index"))? = Some(place);
        Ok(())
    }

    fn binding(&self, pat: PatId) -> Result<PlaceId, BuildError> {
        self.bindings.get(pat.ix()).copied().flatten().ok_or(malformed("a local used before its binding"))
    }

    fn block(&mut self, kind: BlockKind) -> Result<Block, BuildError> {
        let id = Block(ix(self.blocks.len())?);
        self.facts.has_landing |= kind != BlockKind::Normal;
        self.blocks.push(PendingBlock {
            kind, first: None, last: None, incoming: false, incoming_goto: false,
        });
        Ok(id)
    }

    fn begin(&mut self, block: Block) -> Result<(), BuildError> {
        if self.current.is_some() || self.blocks[block.index()].first.is_some() {
            return Err(malformed("an AIR block begun before its predecessor ended"));
        }
        self.current = Some(block);
        Ok(())
    }

    fn emit(&mut self, kind: StmtKind, span: Span) -> Result<(), BuildError> {
        let block = self.current.ok_or(malformed("an AIR statement outside a block"))?;
        let at = ix(self.air.0.statements.len())?;
        if at == NO_STMT {
            return Err(malformed("an AIR statement column past u32"));
        }
        self.record_statement(block, kind, span);
        let arena = self.air.1;
        with alloc = arena {
            self.air.0.statements.push(Statement { kind, span });
        }
        self.stmt_next.push(NO_STMT);
        let pending = &mut self.blocks[block.index()];
        if let Some(last) = pending.last {
            self.stmt_next[last as usize] = at;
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
        if self.in_defer || defer_mark == self.defers.len() {
            return Ok(());
        }
        self.in_defer = true;
        for i in (defer_mark..self.defers.len()).rev() {
            let cleanup = self.defers[i];
            let local_mark = self.live.len();
            self.discard(cleanup)?;
            if self.current.is_none() {
                return Err(
                    self.unsupported(cleanup, "an AIR defer that leaves its cleanup continuation")
                );
            }
            self.drop_entries(local_mark, span)?;
            self.live.truncate(local_mark);
        }
        self.in_defer = false;
        Ok(())
    }

    fn drop_entries(&mut self, mark: usize, span: Span) -> Result<(), BuildError> {
        self.drop_range(mark, self.live.len(), span)
    }

    fn drop_range(&mut self, start: usize, end: usize, span: Span) -> Result<(), BuildError> {
        for i in (start..end).rev() {
            let live = self.live[i];
            if live.drop != DropAction::None {
                let next = self.block(BlockKind::Normal)?;
                // Later entries in this range have already been dropped. The
                // entries above the range are still live on the unwind edge.
                let unwind = self.unwind_ranges(i, end, span)?;
                let stmt = live
                    .drop
                    .statement(live.place, next, unwind)
                    .ok_or(malformed("an AIR drop action without a statement"))?;
                self.emit(stmt, span)?;
                self.begin(next)?;
            }
            if live.storage {
                let local = self.air.0.places[live.place.index()].local;
                self.emit(StmtKind::StorageDead(local), span)?;
            }
        }
        Ok(())
    }

    fn remove_live_range(&mut self, start: usize, end: usize) {
        drop(self.live.drain(start..end));
        for entry in &mut self.live[start..] {
            entry.cleanup = None;
        }
    }

    fn unwind(&mut self, limit: usize, span: Span) -> Result<Unwind, BuildError> {
        self.unwind_ranges(limit, self.live.len(), span)
    }

    fn unwind_ranges(&mut self, prefix: usize, suffix: usize, span: Span) -> Result<Unwind, BuildError> {
        if self.adts.panic() == crate::Panic::Abort {
            return Ok(Unwind::Unreachable);
        }
        if !self.defers.is_empty() {
            return Err(BuildError::NoCleanup { what: "AIR unwind with an active defer" });
        }
        let current = self.current.take();
        let mut head = None;
        for i in (0..prefix).chain(suffix..self.live.len()) {
            let live = self.live[i];
            if live.drop == DropAction::None {
                continue;
            }
            if i < prefix && let Some(block) = live.cleanup {
                head = Some(block);
                continue;
            }
            let next = if let Some(head) = head {
                head
            } else {
                self.resume_block(span)?
            };
            let block = self.block(BlockKind::Cleanup)?;
            self.begin(block)?;
            let statement = live
                .drop
                .statement(live.place, next, Unwind::Terminate)
                .ok_or(malformed("an AIR cleanup without a drop action"))?;
            self.emit(statement, span)?;
            if i < prefix {
                self.live[i].cleanup = Some(block);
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
        if !self.is_closure && self.contract_assume_mode.may_emit_assume(self.verified_contracts) {
            if let Some(pat) = self.body.ensures_ret {
                self.bind(pat, self.ret.ok_or(malformed("missing AIR return place"))?)?;
            }
            for &ensure in self.body.ensures {
                let cond = self.operand(ensure)?;
                self.emit(StmtKind::Assume(cond), self.span(ensure))?;
            }
        }
        self.exit_scope(0, 0, span)?;
        if let Some((dest, ty, ready)) = self.ready {
            let ret = self.ret.ok_or(malformed("missing coroutine return place"))?;
            let operands = self.ops(&[Operand::Move(ret)])?;
            self.assign(
                dest,
                Value::Aggregate { kind: blaze_air::tys::AggregateKind::Adt(ready), ty, operands },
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
mod contract_assume_tests {
    use super::{
        ContractAssumeMode, lower_checked_to_air, lower_checked_to_air_with_contracts,
    };
    use blaze_air::tys::StmtKind;
    use blaze_own::{DropWith, LinearGuard};
    use blaze_typeck::{
        Adt, BinOp, InferCtx, ItemKey, Needs, Outcome, PortableTys,
        fixture::{Bb, Fx},
    };

    use crate::{
        Adts, Subst,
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
    }

    #[test]
    fn verified_only_suppresses_unverified_contract_assumes_and_emits_when_verified() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut world = Fx::new();
        let u32_ty = world.u32();
        let owner = world.func("checked_positive", 0, &[u32_ty], u32_ty, Default::default());
        world.finish();

        let mut body = Bb::new();
        let x = body.param("x");
        let zero = body.int_valued(None, 0);
        let req_expr = body.bin(BinOp::Gt, body.local(x), zero);
        let ens_expr = body.bool();
        let ret_expr = body.local(x);
        let root = body.block(&[], Some(ret_expr));
        let reqs = [req_expr];
        let enss = [ens_expr];
        let mut view = body.view(owner, root);
        view.requires = &reqs;
        view.ensures = &enss;

        let mut infer = InferCtx::new_in(alloc);
        let Outcome::Done(checked) =
            blaze_typeck::check(&view, &world, &mut infer, &Needs::new_in(alloc), alloc)
                .expect("type check")
        else {
            panic!("fixture needs additional facts");
        };
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);

        let facts = ContractFacts { world: &world };
        let sig = world.sig_of(owner).expect("signature");

        let count_assumes = |mode: ContractAssumeMode, verified: bool| -> usize {
            let mut ground = PortableTys::new_in(alloc);
            let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
            let air = lower_checked_to_air_with_contracts(
                &view,
                &checked,
                &sig,
                &mut subst,
                &facts,
                alloc,
                mode,
                verified,
            )
            .expect("lower AIR");
            let air = LinearGuard::new(air, |air| air.drop_with(alloc));
            let verified_air = air.body.verify().expect("valid AIR");
            verified_air
                .view()
                .statements
                .iter()
                .filter(|stmt| matches!(stmt.kind, StmtKind::Assume(_)))
                .count()
        };

        // Default `lower_checked_to_air` and `VerifiedOnly` with `verified = false` MUST NOT emit `Assume`.
        {
            let mut ground = PortableTys::new_in(alloc);
            let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
            let air = lower_checked_to_air(&view, &checked, &sig, &mut subst, &facts, alloc)
                .expect("default lower AIR");
            let air = LinearGuard::new(air, |air| air.drop_with(alloc));
            let verified_air = air.body.verify().expect("valid default AIR");
            let default_assumes = verified_air
                .view()
                .statements
                .iter()
                .filter(|stmt| matches!(stmt.kind, StmtKind::Assume(_)))
                .count();
            assert_eq!(default_assumes, 0, "default lowering must not emit unverified Assume");
        }
        assert_eq!(
            count_assumes(ContractAssumeMode::VerifiedOnly, false),
            0,
            "VerifiedOnly with verified_contracts=false must suppress StmtKind::Assume",
        );

        // Once verified (or explicitly trusted), BOTH `requires` and `ensures` emit `StmtKind::Assume`.
        assert_eq!(
            count_assumes(ContractAssumeMode::VerifiedOnly, true),
            2,
            "VerifiedOnly with verified_contracts=true must emit requires+ensures Assume",
        );
        assert_eq!(
            count_assumes(ContractAssumeMode::TrustedExplicit, false),
            2,
            "TrustedExplicit must emit requires+ensures Assume",
        );
    }
}
