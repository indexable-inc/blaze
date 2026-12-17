//! Ground layout and reference resolution for verified AIR lowering.

use core::alloc::Allocator;

use blaze_own::Int;
use crate::u32_to_usize;

use blaze_code::record::{Space, Symbol, Target as RecordTarget};
use blaze_emit::opt::direct_isel::{DirectIselOpts, DirectIselOut};
use blaze_lir::builder::{AsmOperand, AsmPiece, MemAttrs, Param, RegKind, Sink, Variadic};
use blaze_lir::func::{AsmOperandKind, AsmPieceRec, AsmRec, Conv, FnAttrs, RefKind, SlotId};
use blaze_lir::{Builder, Flags, Ty, Value as Ssa, VerifiedFunc};
use blaze_own::{Alloc, DropWith};
use blaze_own::cap::Vec as CapVec;
use blaze_tier::{Emitted, Named, Names, Outside, RoutinePlaces};
use blaze_typeck::typed_body::{
    ASM_CONST_PIECE, AggregateKind, AirTy, AsmArch, AssertKind, BinOp, Callee, CalleeId, ConstId,
    ConstKind, Local, LoweringHints, Operand, PlaceId, PortableTy, PortableTys, StmtKind, Unwind,
    Value, VerifiedLowering, ref_flags, verify_lowering_in,
};
use blaze_typeck::{Adt, AdtKind, BodyView, Checked, FnSig, ItemKey, LangItem, PNode, PTy};

use crate::abi_split_result::{self, Boundary, SplitColdVariantAbi, SplitColdVariantPlan, Transport};
use crate::drop_lower::{self, DropAnalysis};
use crate::body_lower::{CalleeTarget, DirectAirLowering, LowerEntry, LoweredAir, lower_checked_direct};
use crate::guarded::{Guarded, guard, scratch as scratch_vec};
use crate::instance::{PtyMap, ground};
use crate::intrinsics::target::{self, Target};
use crate::intrinsics::{self, Arg, Call, GenericArg, IntrinsicCx, IntrinsicError, Out, VaListAbi, Which};
use crate::layout::{DynChain, Fields, LayoutCx, LayoutError, LayoutId, Layouts, Refusal, TagEncoding, Tail, Variants};
use crate::lower_lir::{
    BitFieldLayout, BoxDropCall, CallAbi, CallPass, CoroutinePlan, DropFlags, DropProjection, DropState,
    DropTarget, DynamicReceiverPlan, EnumTag, FieldAt, FieldLayout, IndirectReceiver, IntrinsicResult,
    IntrinsicValue, LayoutKind, NeedsDrop, StageBAsm, StageBError, StageBIntrinsic, StageBLowerCx,
    StageBOpts, TypeLayout, UnsizeCopy, UnsizeMetadata, UnsizePlan, VerifiedStageB, WitnessPlan,
    lower_do_machine_to_lir_with_allocator, lower_lowering_to_b_with_allocator,
};
use crate::sink_bridge::{
    AirDirectPlan, ColdSelection, PlainLir, SinkBridgeError, select_lowering_cold_direct_isel,
};
use crate::{Abi, Adts, BuildError, Built, Instance, List, PanicConst, Subst, UsingCapQuery};

mod const_data;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ContextualDrop {
    None,
    Bound,
    Missing,
    Incompatible,
}

fn alloc_item(names: &dyn crate::type_name::TypeNames, key: ItemKey) -> bool {
    let mut canonical = false;
    names.item_path(key, &mut |path| {
        canonical = matches!(path, "blaze_own::alloc_ref::Alloc" | "blaze_own::Alloc" | "bstd::Alloc");
    }) && canonical
}

pub(crate) fn is_canonical_alloc(
    names: Option<&dyn crate::type_name::TypeNames>,
    ty: PTy,
    tys: blaze_typeck::PTys<'_>,
) -> Result<bool, BuildError> {
    let PNode::Adt(key, args) = tys.node(ty).map_err(BuildError::Erasure)? else {
        return Ok(false);
    };
    Ok(tys.list(args).map_err(BuildError::Erasure)?.is_empty()
        && names.is_some_and(|names| alloc_item(names, key)))
}

/// Per lowering. Ground is append-only. The declaration table can already
/// contain Alloc from an impl header even when the function has no provider.
#[derive(Default)]
pub(crate) struct AllocLookup {
    canonical: Option<PTy>,
    ground_prefix: usize,
    declarations: Option<((usize, usize), usize)>,
}

impl AllocLookup {
    fn resolve<W: Adts + ?Sized>(
        &mut self,
        adts: &W,
        mut owner: PNode,
        ground: &mut blaze_typeck::PortableTys<'_>,
    ) -> Result<Option<PTy>, BuildError> {
        if self.canonical.is_some() {
            return Ok(self.canonical);
        }
        let Some(names) = adts.type_names() else { return Ok(None) };
        let candidate = |node: &PNode| {
            let PNode::Adt(key, args) = *node else { return None };
            (args.len == 0 && alloc_item(names, key)).then_some(key)
        };
        let tys = ground.view();
        let mut key = tys.nodes().skip(self.ground_prefix).find_map(candidate);
        self.ground_prefix = tys.len();
        // References to a local ADT can have their own impl. Its declaration
        // table still supplies the canonical identity for selecting on &T.
        if key.is_none() {
            let mut remaining = tys.len();
            while let PNode::Ref(_, inner) = owner {
                remaining = remaining.checked_sub(1).ok_or(BuildError::Malformed {
                    what: "a cycle in a contextual drop reference type",
                })?;
                owner = tys.node(inner).map_err(BuildError::Erasure)?;
            }
        }
        if let (None, PNode::Adt(item, _)) = (key, owner) {
            if let Some(adt) = adts.adt(item) {
                let table = adt.types;
                let identity = table.identity();
                let prefix = self.declarations.filter(|(id, _)| *id == identity)
                    .map_or(0, |(_, len)| len);
                key = table.nodes().skip(prefix).find_map(candidate);
                self.declarations = Some((identity, table.len()));
            }
        }
        if let Some(key) = key {
            self.canonical = Some(ground.intern(PNode::Adt(key, List::EMPTY)).map_err(BuildError::Erasure)?);
        }
        Ok(self.canonical)
    }
}

pub(crate) fn contextual_drop(
    adts: &dyn Adts,
    ty: PTy,
    context: Option<PTy>,
    ground: &mut blaze_typeck::PortableTys<'_>,
    lookup: &mut AllocLookup,
) -> Result<ContextualDrop, BuildError> {
    resolve_contextual_drop(adts, ty, context, ground, lookup, |canonical, ground| {
        // An impl index can know about Alloc even when neither type table
        // contains it. Only the world can decide whether that impl exists.
        adts.drop_with_alloc(ty, canonical, ground)
    })
}

pub(super) fn implements_drop_with<W: Adts + ?Sized>(
    adts: &W,
    ty: PTy,
    provider: PTy,
    ground: &mut blaze_typeck::PortableTys<'_>,
) -> Result<bool, BuildError> {
    match adts.drop_with_impl(ty, provider, ground) {
        Ok(_) => Ok(true),
        Err(BuildError::Select(blaze_typeck::ResolveError::NoImpl { .. })
            | BuildError::NoLangFn { expr: None, name: "drop_with" }) => Ok(false),
        Err(error) => Err(error),
    }
}

/// A negative provider lookup only excludes that provider. Retain a separate
/// obligation for move analysis if Alloc would have supplied a destructor.
pub(super) fn resolve_contextual_drop<W: Adts + ?Sized>(
    adts: &W,
    ty: PTy,
    context: Option<PTy>,
    ground: &mut blaze_typeck::PortableTys<'_>,
    lookup: &mut AllocLookup,
    required: impl FnOnce(Option<PTy>, &mut blaze_typeck::PortableTys<'_>) -> Result<bool, BuildError>,
) -> Result<ContextualDrop, BuildError> {
    let owner = ground.view().node(ty).map_err(BuildError::Erasure)?;
    // Only these heads have impl buckets. Importing a closure's own body here
    // could recursively request the body currently being built.
    if !matches!(owner, PNode::Adt(..) | PNode::Tuple(..) | PNode::Array(..)
        | PNode::Slice(..) | PNode::Ref(..) | PNode::Ptr(..))
    {
        return Ok(ContextualDrop::None);
    }
    if let Some(provider) = context {
        if implements_drop_with(adts, ty, provider, ground)? {
            return Ok(ContextualDrop::Bound);
        }
        if is_canonical_alloc(adts.type_names(), provider, ground.view())? {
            lookup.canonical = Some(provider);
            return Ok(ContextualDrop::None);
        }
    }
    let required = required(lookup.resolve(adts, owner, ground)?, ground)?;
    Ok(if !required {
        ContextualDrop::None
    } else if context.is_some() {
        ContextualDrop::Incompatible
    } else {
        ContextualDrop::Missing
    })
}

/// Owners with a concrete `DropWith<Alloc>` implementation in blaze-own
/// or blaze-hash. Their storage can hide a payload requiring teardown.
fn alloc_container(path: &str) -> bool {
    use blaze_typeck::drop_with::DropItem;

    match DropItem::from_path(path) {
        DropItem::Buffer | DropItem::IndexedVec | DropItem::IndexedString | DropItem::Bits
        | DropItem::Buckets | DropItem::Map | DropItem::Set => true,
        DropItem::Bump | DropItem::BrandedBump | DropItem::FixedState => false,
        DropItem::Unknown => matches!(path,
            "blaze_own::cap::SmallTagCol" | "blaze_own::cap::VecDeque"
            | "blaze_own::cap::BTreeMap" | "blaze_own::cap::BTreeSet"
            | "blaze_own::cap::Arc" | "blaze_own::cap::Rc" | "blaze_own::cap::ThinArc"
            | "blaze_own::cap::ThinStr" | "blaze_own::cap::Heap4" | "blaze_own::cap::BucketWriter"
            | "blaze_own::cap::FlatMap" | "blaze_own::cap::FlatSet" | "blaze_own::cap::Packed"
            | "blaze_own::cap::SharedSegs" | "blaze_hash::cap::OrderMap" | "blaze_hash::cap::OrderSet"
            | "blaze_hash::cap::shared::Map" | "blaze_hash::cap::shared::Set"
        ),
    }
}

pub(crate) fn library_alloc_drop(
    names: Option<&dyn crate::type_name::TypeNames>,
    ty: PTy,
    tys: blaze_typeck::PTys<'_>,
) -> Result<bool, BuildError> {
    let PNode::Adt(key, _) = tys.node(ty).map_err(BuildError::Erasure)? else {
        return Ok(false);
    };
    let mut owner = false;
    Ok(names.is_some_and(|names| names.item_path(key, &mut |path| owner = alloc_container(path))) && owner)
}

pub(crate) fn library_bump(
    names: Option<&dyn crate::type_name::TypeNames>,
    context: PTy,
    tys: blaze_typeck::PTys<'_>,
) -> bool {
    use blaze_typeck::drop_with::DropItem;

    let Some(names) = names else { return false };
    let role = |key| {
        let mut role = DropItem::Unknown;
        if names.item_path(key, &mut |path| role = DropItem::from_path(path)) {
            role
        } else {
            DropItem::Unknown
        }
    };
    let Ok(PNode::Adt(key, args)) = tys.node(context) else { return false };
    let Ok(args) = tys.list(args) else { return false };
    let owner = role(key);
    if owner == DropItem::Bump {
        return args.is_empty();
    }
    let [inner] = args else { return false };
    owner == DropItem::BrandedBump
        && matches!(tys.node(*inner), Ok(PNode::Adt(k, params))
            if role(k) == DropItem::Bump && matches!(tys.list(params), Ok([])))
}

/// A split plan for AIR whose entry ABI includes a coroutine state pointer.
#[derive(Clone, Copy, Debug)]
pub struct AirCoroutine {
    pub ty: AirTy,
    pub plan: CoroutinePlan,
}

/// Pre-laid state offsets for an async coroutine's AIR locals and dynamic drop flags.
#[derive(Clone, Copy)]
pub(crate) struct CoroutineSlotMap<'s> {
    pub local_offsets: &'s [Option<u32>],
    pub flag_offsets: &'s [Option<u32>],
    pub rest_bases: &'s [Option<u32>],
}

/// A verified target function and its function reference directory.
pub struct AirStageB<A: Allocator, L = VerifiedStageB<A>> {
    pub lir: L,
    pub refs: Vec<Instance, A>,
    pub statics: StageBStatics<A>,
    pub vtables: Vec<crate::vtable::VtableRef, A>,
}

impl<A: Allocator> AirStageB<A> {
    pub fn into_plain(self) -> Result<AirStageB<A, PlainLir<A>>, BuildError> {
        let Self { lir, refs, statics, vtables } = self;
        let lir = PlainLir::from_stage_b(lir).map_err(BuildError::AirStageB)?;
        Ok(AirStageB { lir, refs, statics, vtables })
    }
}

/// Static item identities in the two directories addressed by LIR.
#[derive(Clone)]
pub struct StageBStatics<A: Allocator> {
    ordinary: Vec<ItemKey, A>,
    thread_local: Vec<ItemKey, A>,
}

impl<A: Allocator> StageBStatics<A> {
    pub fn thread_locals(&self) -> &[ItemKey] {
        &self.thread_local
    }
}

impl<A: Allocator> core::ops::Deref for StageBStatics<A> {
    type Target = [ItemKey];

    fn deref(&self) -> &[ItemKey] {
        &self.ordinary
    }
}

/// Lower a checked ordinary function directly to verified LIR.
///
/// For bodies naming synthesized nominal types, pass [`crate::ComptimeAdts`]
/// as `adts`. Both direct lowering and Stage B must see the same overlay so
/// constructor indices, discriminants and layout agree.
pub fn build_checked_stage_b<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<AirStageB<A>, BuildError> {
    let exec = crate::exec_body(body, checked, subst.scratch)?;
    let body = &exec.body();
    let air = lower_checked_direct(
        &exec, sig, subst, adts, alloc, LowerEntry::Build,
    )?;
    build_direct_stage_b(air, Some(body), subst, adts, alloc)
}

pub(crate) fn build_direct<A: Allocator + Copy>(
    #[blaze::consumes] air: DirectAirLowering<A>,
    reject_do: Option<&BodyView<'_>>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    Ok(crate::finish_build(build_direct_stage_b(air, reject_do, subst, adts, alloc)?, alloc))
}

/// Keep the source columns alive through emission, including on errors.
fn build_direct_stage_b<A: Allocator + Copy>(
    #[blaze::consumes] air: DirectAirLowering<A>,
    reject_do: Option<&BodyView<'_>>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<AirStageB<A>, BuildError> {
    let erased = blaze_own::Erased::new(alloc);
    let scratch = erased.handle();
    let mut lowering = guard(air, scratch);
    let stage = DirectStage::verify(&mut lowering.0, reject_do, scratch, alloc)?;
    stage.build(subst, adts, None, None, None, scratch, alloc)
}

/// Coroutine layout and Stage B share this proof for the duration of the source guard.
pub(crate) struct DirectStage<'b, A: Allocator> {
    pub(crate) air: &'b DirectAirLowering<A>,
    pub(crate) body: VerifiedLowering<'b>,
    direct: DirectHints<'b, A>,
}

impl<'b, A: Allocator + Copy> DirectStage<'b, A> {
    pub(crate) fn verify(
        air: &'b mut DirectAirLowering<A>,
        reject_do: Option<&BodyView<'_>>,
        scratch: Alloc<'_>,
        alloc: A,
    ) -> Result<Self, BuildError> {
        // Move the mutable caches and borrow the completed bitset from the guarded AIR.
        let direct = DirectHints {
            ground_to_air: core::mem::replace(&mut air.air_types, PtyMap::new_in(alloc)),
            drop_answers: core::mem::replace(&mut air.drop_answers, PtyMap::new_in(alloc)),
            array_literal_tys: air.array_tys.as_slice(),
            hints: air.facts.hints(),
        };
        let body = verify_lowering_in(air.view(), scratch).map_err(BuildError::AirBody)?;
        if let (Some(source), Some(span)) = (reject_do, air.facts.first_do_span) {
            return Err(crate::do_suspend_error(source, span));
        }
        Ok(Self { air, body, direct })
    }

    fn context<'g, 't>(
        self,
        subst: &'g mut Subst<'_, 't>,
        adts: &'g dyn Adts,
        coroutine: Option<AirCoroutine>,
        slots: Option<CoroutineSlotMap<'b>>,
        alloc: A,
    ) -> Result<LowerCx<'b, 'g, 't, A>, BuildError> {
        let Self { air, body, direct } = self;
        #[cfg(test)]
        crate::lowering_counts::direct_run();
        let input = StageInput {
            body,
            owner: air.owner,
            entry: air.entry,
            using_caps: air.using_caps,
            ground_types: &air.ground_types,
            refs: &air.refs,
            callees: &air.callees,
        };
        LowerCx::new(&input, Some(direct), subst, adts, coroutine, slots, alloc)
    }

    pub(crate) fn build(
        self,
        subst: &mut Subst<'_, '_>,
        adts: &dyn Adts,
        coroutine: Option<AirCoroutine>,
        slots: Option<CoroutineSlotMap<'b>>,
        slot_locals_out: Option<&mut CapVec<(u32, Local)>>,
        scratch: Alloc<'_>,
        alloc: A,
    ) -> Result<AirStageB<A>, BuildError> {
        let cx = self.context(subst, adts, coroutine, slots, alloc)?;
        materialize_air_stage_b(cx, slot_locals_out, alloc, scratch)
    }
}

/// Resolve layout, moves and references for checked AIR, then write one verified
/// function into the destination allocator. Reference places index the returned directory.
pub fn build_air_stage_b<A: Allocator + Copy>(
    air: &LoweredAir<A>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    coroutine: Option<AirCoroutine>,
    scratch: Alloc<'_>,
    alloc: A,
) -> Result<AirStageB<A>, BuildError> {
    let _ = core::any::type_name::<A>();
    let cx = LowerCx::owned(air, subst, adts, coroutine, alloc)?;
    materialize_air_stage_b(cx, None, alloc, scratch)
}

#[cfg(all(test, target_arch = "aarch64"))]
pub(crate) fn build_owned_coroutine<A: Allocator + Copy>(
    air: &LoweredAir<A>, subst: &mut Subst<'_, '_>, adts: &dyn Adts,
    coroutine: AirCoroutine, slots: Option<CoroutineSlotMap<'_>>,
    locals: &mut CapVec<(u32, Local)>, scratch: Alloc<'_>, alloc: A,
) -> Result<AirStageB<A>, BuildError> {
    let mut cx = LowerCx::owned(air, subst, adts, Some(coroutine), alloc)?;
    cx.coroutine_slots = slots;
    materialize_air_stage_b(cx, Some(locals), alloc, scratch)
}

fn materialize_air_stage_b<A: Allocator + Copy>(
    mut cx: LowerCx<'_, '_, '_, A>,
    slot_locals_out: Option<&mut CapVec<(u32, Local)>>,
    alloc: A,
    scratch: Alloc<'_>,
) -> Result<AirStageB<A>, BuildError> {
    let body = cx.body;
    let opts = cx.stage_opts();
    let result = if let Some((plan, boundary)) = cx.split_boundary()? {
        abi_split_result::lower::<Result<VerifiedStageB<A>, StageBError>, A>(
            body, plan, boundary, scratch, |overlay, transport, alias| {
                cx.transport = Some(transport);
                if let Some((reply, dest)) = alias {
                    // The existing CallPoly sets these flags only on success.
                    // Reconstruction cannot unwind or run user code.
                    let affected = cx.drops.flags().affected;
                    if let Some(&range) = affected.get(dest.index()) {
                        with alloc = cx.layout_cx.scratch {
                            cx.work.0.split_flags.extend_from_slice(affected);
                            cx.work.0.split_flags.resize(reply.index(), blaze_typeck::typed_body::Range::EMPTY);
                            cx.work.0.split_flags.push(range);
                        }
                    }
                }
                let hints = LoweringHints { root_places: None, ..cx.hints };
                Ok::<_, BuildError>(lower_lowering_to_b_with_allocator(overlay, hints, &mut cx, opts, alloc, scratch))
            },
        )?
    } else {
        lower_lowering_to_b_with_allocator(body, cx.hints, &mut cx, opts, alloc, scratch)
    };
    if let Some(out) = slot_locals_out {
        with alloc = scratch { out.extend_from_slice(&cx.work.0.local_slots); }
    }
    if let Some(error) = cx.failure {
        return Err(error);
    }
    let lir = result.map_err(|error| cx.stage_error(error))?;
    finish_stage_b(cx, lir)
}

trait StageBLir {
    fn lir_view(&self) -> blaze_lir::View<'_>;
}

impl<A: Allocator> StageBLir for VerifiedStageB<A> {
    fn lir_view(&self) -> blaze_lir::View<'_> {
        self.view()
    }
}

impl<A: Allocator> StageBLir for PlainLir<A> {
    fn lir_view(&self) -> blaze_lir::View<'_> {
        self.verified().view()
    }
}

fn finish_stage_b<A: Allocator + Copy, L: StageBLir>(
    cx: LowerCx<'_, '_, '_, A>,
    lir: L,
) -> Result<AirStageB<A, L>, BuildError> {
    let view = lir.lir_view();
    for reference in view.refs {
        let limit = match RefKind::from_word(reference.kind) {
            Some(RefKind::Func) => cx.refs.len(),
            Some(RefKind::Static) => cx.statics.len(),
            Some(RefKind::Tls) => cx.thread_locals.len(),
            Some(RefKind::Data) => view.datas.len(),
            Some(RefKind::Vtable) => cx.vtables.len(),
            None => 0,
        };
        if u32_to_usize(reference.place) >= limit {
            return Err(BuildError::Malformed {
                what: "an AIR reference without a resolved directory row",
            });
        }
    }
    let statics = StageBStatics { ordinary: cx.statics, thread_local: cx.thread_locals };
    Ok(AirStageB { lir, refs: cx.refs, statics, vtables: cx.vtables })
}

/// Cold entry policy decides whether the prepared AIR can drive the AArch64
/// direct selector. Other bodies own one verified function in the caller's arena.
pub enum ColdAirStageB<'a> {
    Direct(PreparedAirStageB<'a>),
    Materialized(AirStageB<Alloc<'a>, PlainLir<Alloc<'a>>>),
}

/// Before instance resolution each target is a directory index in its own
/// symbol space. No symbolic target may escape the binding step below.
struct DirectoryNames;

impl Names for DirectoryNames {
    fn name(&self, of: Outside) -> Option<Named<'_>> {
        let place = match of {
            Outside::Func(place) | Outside::Vtable(place) | Outside::Static(place) => place,
            Outside::Tls(_) | Outside::TlsDesc | Outside::TlsGetter => return None,
        };
        let mut key = [0; 32];
        key.get_mut(..4)?.copy_from_slice(&place.to_le_bytes());
        Some(Named::Symbol(Symbol(key)))
    }

    fn routines(&self) -> RoutinePlaces { RoutinePlaces::NONE }
}

/// Phase one owns only the selected code, its metadata and reference directories.
pub struct PreparedAirStageB<'a> {
    refs: Vec<Instance, Alloc<'a>>,
    vtables: Vec<crate::vtable::VtableRef, Alloc<'a>>,
    opts: DirectIselOpts<'a>,
    plan: AirDirectPlan<'a>,
    selected: DirectIselOut<'a>,
}

impl PreparedAirStageB<'_> {
    pub fn refs(&self) -> &[Instance] {
        &self.refs
    }

    pub fn vtables(&self) -> &[crate::vtable::VtableRef] {
        &self.vtables
    }

    pub fn plan(&self) -> &AirDirectPlan<'_> {
        &self.plan
    }

    pub fn select<'o>(
        &self,
        names: &'o dyn Names,
        opts: DirectIselOpts<'o>,
        alloc: Alloc<'o>,
    ) -> Result<DirectIselOut<'o>, BuildError> {
        let prepared = self.opts;
        if opts.machine != prepared.machine || opts.call_mode != prepared.call_mode
            || opts.scratch_gpr_order != prepared.scratch_gpr_order
            || opts.preserve_all_cold != prepared.preserve_all_cold
            || opts.call_clobbers != prepared.call_clobbers
            || opts.internal_fast != prepared.internal_fast
            || opts.verify_intermediate != prepared.verify_intermediate
            || opts.ra_mode != prepared.ra_mode
        {
            return Err(BuildError::Malformed { what: "cold AIR selection policy changed after emission" });
        }
        // Resolution may be retried, and the record allocator can outlive phase one.
        // Copy the finished record while replacing targets at the same indices.
        let source = &self.selected.emitted;
        let mut emitted = Emitted::new_in(alloc);
        emitted.frame = source.frame;
        emitted.unwind_frame = source.unwind_frame;
        emitted.code_align = source.code_align;
        emitted.relro_align = source.relro_align;
        emitted.is_x86_64 = source.is_x86_64;
        with alloc = alloc {
            emitted.code.extend_from_slice(&source.code);
            emitted.relro.extend_from_slice(&source.relro);
            emitted.relocs.extend_from_slice(&source.relocs);
            emitted.words.extend_from_slice(&source.words);
            emitted.pads.extend_from_slice(&source.pads);
            emitted.unwind.extend_from_slice(&source.unwind);
            emitted.loops.extend_from_slice(&source.loops);
            emitted.live.extend_from_slice(&source.live);
            emitted.polls.extend_from_slice(&source.polls);
            emitted.frames.extend_from_slice(&source.frames);
            emitted.positions.extend_from_slice(&source.positions);
            emitted.reads.extend_from_slice(&source.reads);
            emitted.names.extend_from_slice(&source.names);
            emitted.declared.extend_from_slice(&source.declared);
            emitted.text.extend_from_slice(&source.text);
            emitted.traps.extend_from_slice(&source.traps);
            emitted.position_slots.extend_from_slice(&source.position_slots);
        }
        for &target in source.targets.iter() {
            bind_target(&mut emitted, target, names)?;
        }
        Ok(DirectIselOut { emitted, clobbers: self.selected.clobbers, stats: self.selected.stats })
    }
}

fn bind_target(emitted: &mut Emitted<'_>, target: RecordTarget, names: &dyn Names) -> Result<(), BuildError> {
    let [a, b, c, d, ..] = target.symbol.0;
    let place = u32::from_le_bytes([a, b, c, d]);
    let outside = match target.space {
        Space::Func => Outside::Func(place),
        Space::Vtable => Outside::Vtable(place),
        Space::Outside | Space::WeakOutside => {
            emitted.target(target);
            return Ok(());
        }
        Space::Static | Space::Tls => return Err(BuildError::Malformed {
            what: "cold AIR target outside the function and vtable directories",
        }),
    };
    match names.name(outside) {
        Some(Named::Symbol(symbol)) => emitted.target(RecordTarget { symbol, ..target }),
        Some(Named::C(name)) if target.space == Space::Func => emitted.outside(name),
        Some(Named::WeakC(name)) if target.space == Space::Func => emitted.weak_outside(name),
        Some(Named::C(_) | Named::WeakC(_)) | None => return Err(BuildError::Malformed {
            what: "missing or invalid name for a symbolic cold AIR target",
        }),
    };
    Ok(())
}

#[test]
fn symbolic_binding_preserves_target_indices_across_spaces() {
    struct Resolved;

    impl Names for Resolved {
        fn name(&self, of: Outside) -> Option<Named<'_>> {
            match of {
                Outside::Func(0x1234_5678) => Some(Named::WeakC("weak")),
                Outside::Vtable(0x1234_5678) => Some(Named::Symbol(Symbol([7; 32]))),
                Outside::Func(_) | Outside::Vtable(_) | Outside::Static(_) | Outside::Tls(_)
                | Outside::TlsDesc | Outside::TlsGetter => None,
            }
        }

        fn routines(&self) -> RoutinePlaces { RoutinePlaces::NONE }
    }

    let alloc = blaze_own::testing::heap().alloc();
    let mut emitted = Emitted::new_in(alloc);
    for (space, outside) in [
        (Space::Func, Outside::Func(0x1234_5678)),
        (Space::Vtable, Outside::Vtable(0x1234_5678)),
    ] {
        let Some(Named::Symbol(symbol)) = DirectoryNames.name(outside) else {
            panic!("directory reference must be symbolic");
        };
        if let Err(err) = bind_target(&mut emitted, RecordTarget { space, symbol }, &Resolved) {
            panic!("bind target: {err:?}");
        }
    }
    assert_eq!(emitted.targets.len(), 2);
    assert_eq!(emitted.targets[0], RecordTarget { space: Space::WeakOutside, symbol: Symbol::of_name("weak") });
    assert_eq!(emitted.targets[1], RecordTarget { space: Space::Vtable, symbol: Symbol([7; 32]) });
    assert_eq!(emitted.text.as_slice(), b"weak");
}

/// Select cold code directly from a checked function's verified builder columns.
pub fn prepare_checked_stage_b_cold<'a>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sig: &FnSig<'_>,
    selection: DirectIselOpts<'a>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: Alloc<'a>,
) -> Result<ColdAirStageB<'a>, BuildError> {
    let exec = crate::exec_body(body, checked, subst.scratch)?;
    let body = &exec.body();
    let air = lower_checked_direct(
        &exec, sig, subst, adts, alloc, LowerEntry::Build,
    )?;
    let mut lowering = guard(air, alloc);
    let stage = DirectStage::verify(&mut lowering.0, Some(body), alloc, alloc)?;
    prepare_cold(stage.context(subst, adts, None, None, alloc)?, selection, alloc)
}

/// Select against symbolic directory indices while live lowering resolves
/// generated callees, layouts, caller locations and drop facts.
pub fn prepare_air_stage_b_cold<'a>(
    #[blaze::consumes] air: LoweredAir<Alloc<'a>>,
    selection: DirectIselOpts<'a>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: Alloc<'a>,
) -> Result<ColdAirStageB<'a>, BuildError> {
    let air = guard(air, alloc);
    let cx = LowerCx::owned(&air.0, subst, adts, None, alloc)?;
    prepare_cold(cx, selection, alloc)
}

fn prepare_cold<'a>(
    mut cx: LowerCx<'_, '_, '_, Alloc<'a>>,
    selection: DirectIselOpts<'a>,
    alloc: Alloc<'a>,
) -> Result<ColdAirStageB<'a>, BuildError> {
    if cx.needs_const_data()? || cx.split_boundary()?.is_some() {
        return materialize_air_stage_b(cx, None, alloc, alloc)?.into_plain().map(ColdAirStageB::Materialized);
    }
    let body = cx.body;
    let opts = cx.stage_opts();
    let result = select_lowering_cold_direct_isel(body, cx.hints, &mut cx, opts, &DirectoryNames, selection, alloc);
    if let Some(error) = cx.failure.take() {
        return Err(error);
    }
    let selected = result.map_err(|error| match error {
        SinkBridgeError::StageB(error) => cx.stage_error(error),
        error => BuildError::AirSink(error),
    })?;
    match selected {
        ColdSelection::Direct(plan, selected) => Ok(ColdAirStageB::Direct(PreparedAirStageB {
            refs: cx.refs, vtables: cx.vtables, opts: selection, plan, selected,
        })),
        ColdSelection::Materialized(lir) => {
            finish_stage_b(cx, lir).map(ColdAirStageB::Materialized)
        }
    }
}

pub(crate) fn build_pre_split_machine<A: Allocator + Copy>(
    air: &mut DirectAirLowering<A>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    coroutine: AirCoroutine,
    alloc: A,
) -> Result<(blaze_lir::Func<A>, blaze_lir::coroutine_machine::MachineShape), BuildError> {
    let erased = blaze_own::Erased::new(alloc);
    let scratch = erased.handle();
    let stage = DirectStage::verify(air, None, scratch, alloc)?;
    let mut cx = stage.context(subst, adts, Some(coroutine), None, alloc)?;
    let opts = cx.stage_opts();
    let result = lower_do_machine_to_lir_with_allocator(cx.body, cx.hints, &mut cx, opts, alloc, scratch);
    if let Some(error) = cx.failure {
        return Err(error);
    }
    let (func, shape) = result.map_err(|error| cx.stage_error(error))?;
    if !cx.refs.is_empty() || !cx.statics.is_empty() || !cx.thread_locals.is_empty() || !cx.vtables.is_empty() {
        return Err(BuildError::UnsupportedSig {
            what: "a .do machine with external references at the pre-split API",
        });
    }
    Ok((func.into_func(), shape))
}

#[cfg(test)]
pub(crate) fn owned_pre_split<'a>(
    air: &LoweredAir<Alloc<'a>>, subst: &mut Subst<'_, '_>, adts: &dyn Adts,
    coroutine: AirCoroutine, alloc: Alloc<'a>,
) -> (VerifiedFunc<Alloc<'a>>, blaze_lir::coroutine_machine::MachineShape) {
    let mut cx = match LowerCx::owned(air, subst, adts, Some(coroutine), alloc) {
        Ok(cx) => cx,
        Err(err) => panic!("prepare coroutine lowering: {err:?}"),
    };
    let opts = cx.stage_opts();
    let result = lower_do_machine_to_lir_with_allocator(cx.body, cx.hints, &mut cx, opts, alloc, alloc);
    assert!(cx.failure.is_none(), "{:?}", cx.failure);
    match result {
        Ok(machine) => machine,
        Err(err) => panic!("lower coroutine machine: {err:?}"),
    }
}

pub(crate) fn build_from_stage_b<A: Allocator + Copy>(
    func: VerifiedFunc<A>,
    refs: Vec<Instance, A>,
    statics: StageBStatics<A>,
    vtables: Vec<crate::vtable::VtableRef, A>,
    alloc: A,
) -> Built<A> {
    Built {
        func,
        refs,
        statics: statics.ordinary,
        thread_locals: statics.thread_local,
        vtables,
        traps: Vec::new_in(alloc),
        copy_insts: 0,
    }
}

struct StageInput<'b> {
    body: VerifiedLowering<'b>,
    owner: ItemKey,
    entry: Option<Instance>,
    using_caps: crate::UsingCapList,
    ground_types: &'b [PTy],
    refs: &'b [ItemKey],
    callees: &'b [CalleeTarget],
}

struct DirectHints<'b, A: Allocator> {
    hints: LoweringHints<'b>,
    ground_to_air: PtyMap<AirTy, A>,
    array_literal_tys: &'b [u64],
    drop_answers: PtyMap<bool, A>,
}

enum ArrayLiteralTys<'b, 'g> {
    Direct(&'b [u64]),
    Collected(Guarded<'g, CapVec<u64>>),
}

pub(super) fn mark_array_ty(bits: &mut CapVec<u64>, ty: AirTy) using alloc: Alloc<'_> {
    let word = ty.index() / 64;
    let mask = 1u64 << (ty.0 % 64);
    if let Some(slot) = bits.get_mut(word) {
        *slot |= mask;
    } else {
        bits.resize(word, 0);
        bits.push(mask);
    }
}

struct LayoutScratch {
    split_flags: CapVec<blaze_typeck::typed_body::Range>,
    rest_cursors: CapVec<(u32, u32)>,
    local_slots: CapVec<(u32, Local)>,
    // Indexed by the full ground instance, not by the per-call AIR callee row.
    ref_tracks_caller: CapVec<Option<bool>>,
    field_types: CapVec<PTy>,
    fields: CapVec<FieldLayout>,
    variants: CapVec<core::ops::Range<usize>>,
    tags: CapVec<u128>,
    discriminants: CapVec<u128>,
    unsize_copies: CapVec<UnsizeCopy>,
    box_drop_calls: CapVec<BoxDropCall>,
}

impl DropWith<Alloc<'_>> for LayoutScratch {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.split_flags.drop_with(alloc);
        self.rest_cursors.drop_with(alloc);
        self.local_slots.drop_with(alloc);
        self.ref_tracks_caller.drop_with(alloc);
        self.field_types.drop_with(alloc);
        self.fields.drop_with(alloc);
        self.variants.drop_with(alloc);
        self.tags.drop_with(alloc);
        self.discriminants.drop_with(alloc);
        self.unsize_copies.drop_with(alloc);
        self.box_drop_calls.drop_with(alloc);
    }
}

struct LowerCx<'b, 'g, 't, A: Allocator + Copy> {
    body: VerifiedLowering<'b>,
    hints: LoweringHints<'b>,
    entry: Option<Instance>,
    owner: ItemKey,
    args: &'g [PTy],
    entry_caps: UsingCapQuery,
    witness_params: u32,
    ground_types: &'b [PTy],
    ground_to_air: PtyMap<AirTy, A>,
    array_literal_tys: ArrayLiteralTys<'b, 'g>,
    air_refs: &'b [ItemKey],
    callees: &'b [CalleeTarget],
    layout_cx: LayoutCx<'g, 't>,
    layouts: Layouts<A>,
    // This lowering owns one append-only ground table and borrows one set of
    // layout and impl facts. A PTy is a stable key only within that scope.
    drop_answers: PtyMap<bool, A>,
    drops: DropAnalysis<A>,
    transport: Option<Transport<A>>,
    work: Guarded<'g, LayoutScratch>,
    adts: &'g dyn Adts,
    coroutine: Option<AirCoroutine>,
    coroutine_slots: Option<CoroutineSlotMap<'b>>,
    refs: Vec<Instance, A>,
    ref_slots: crate::instance::IndexSlots<A>,
    statics: Vec<ItemKey, A>,
    static_slots: crate::instance::IndexSlots<A>,
    thread_locals: Vec<ItemKey, A>,
    thread_local_slots: crate::instance::IndexSlots<A>,
    vtables: Vec<crate::vtable::VtableRef, A>,
    vtable_slots: crate::instance::IndexSlots<A>,
    failure: Option<BuildError>,
}

impl<'b, 'g, 't, A: Allocator + Copy> LowerCx<'b, 'g, 't, A> {
    fn owned(
        air: &'b LoweredAir<A>,
        subst: &'g mut Subst<'_, 't>,
        adts: &'g dyn Adts,
        coroutine: Option<AirCoroutine>,
        alloc: A,
    ) -> Result<Self, BuildError> {
        let body = air.body.verify().map_err(BuildError::AirBody)?;
        let input = StageInput {
            body: body.as_lowering(),
            owner: air.owner,
            entry: air.entry,
            using_caps: air.using_caps,
            ground_types: &air.ground_types,
            refs: &air.refs,
            callees: &air.callees,
        };
        Self::new(&input, None, subst, adts, coroutine, None, alloc)
    }

    fn new(
        air: &StageInput<'b>,
        direct: Option<DirectHints<'b, A>>,
        subst: &'g mut Subst<'_, 't>,
        adts: &'g dyn Adts,
        coroutine: Option<AirCoroutine>,
        coroutine_slots: Option<CoroutineSlotMap<'b>>,
        alloc: A,
    ) -> Result<Self, BuildError> {
        let body = air.body;
        let scratch = subst.scratch;
        let entry_caps = match air.entry {
            Some(entry) if !air.using_caps.tracks_caller() => {
                match adts.using_caps(entry, subst.ground)? {
                    UsingCapQuery::Known(caps) if caps.tracks_caller() => {
                        UsingCapQuery::Known(air.using_caps.with_caller_location()?)
                    }
                    UsingCapQuery::Known(_) => UsingCapQuery::Known(air.using_caps),
                    UsingCapQuery::Unknown => UsingCapQuery::Unknown,
                }
            }
            Some(_) | None => UsingCapQuery::Known(air.using_caps),
        };
        let mut layout_cx = LayoutCx { ground: subst.ground, facts: adts.facts(), scratch };
        let mut layouts = Layouts::new_in(alloc);
        let coroutine_state = match coroutine {
            Some(c) if c.plan.do_machine.is_none() => {
                let local = c.plan.state_param.checked_add(1)
                    .ok_or(BuildError::AirStageB(StageBError::CoroutineLayout))?;
                Some(Local(local))
            }
            Some(_) | None => None,
        };
        let (hints, ground_to_air, array_literal_tys, mut drop_answers) = match direct {
            Some(direct) => (
                direct.hints,
                direct.ground_to_air,
                ArrayLiteralTys::Direct(direct.array_literal_tys),
                direct.drop_answers,
            ),
            None => {
                let mut ground_to_air = PtyMap::new_in(alloc);
                // Insert in reverse so the first AIR index wins for duplicate ground types.
                for (idx, &ty) in air.ground_types.iter().enumerate().rev() {
                    let index = u32::try_from(idx).map_err(|_| BuildError::Malformed { what: "an AIR type index past u32" })?;
                    ground_to_air.set(ty, AirTy(index));
                }
                let mut array_literal_tys = guard(CapVec::new(), scratch);
                let view = air.body.view();
                for index in 0..view.stmt_len() {
                    if let StmtKind::Assign {
                        value: Value::Aggregate { kind: AggregateKind::Array, ty, .. },
                        ..
                    } = view.statement_at(index).kind {
                        with alloc = scratch { mark_array_ty(&mut array_literal_tys.0, ty); }
                    }
                }
                (
                    LoweringHints::default(),
                    ground_to_air,
                    ArrayLiteralTys::Collected(array_literal_tys),
                    PtyMap::new_in(alloc),
                )
            }
        };
        // A local with a contextual destructor must be consumed or receive
        // DropWith. An ordinary DropPlace cannot discharge that obligation.
        let mut linear_locals = Vec::new_in(alloc);
        for (index, local) in body.view().locals.iter().enumerate() {
            if local.drop_context.is_some() {
                let index = u32::try_from(index).map_err(|_| BuildError::Malformed {
                    what: "a contextual AIR local index past u32",
                })?;
                linear_locals.push(Local(index));
            }
        }
        let drops = drop_lower::analyze_with_coroutine(
            body,
            air.ground_types,
            &mut layouts,
            &mut layout_cx,
            adts,
            &linear_locals,
            coroutine_state.zip(coroutine.map(|c| c.plan.unresumed)),
            hints.has_drop,
            &mut drop_answers,
            alloc,
        )?;
        // Trivial layout glue may never reach Stage B's drop-state query.
        // Consumption is still mandatory for a live contextual owner.
        for obligation in drops.obligations() {
            if obligation.kind == drop_lower::ObligationKind::LinearConsume {
                drops.state(obligation.statement).map_err(BuildError::AirStageB)?;
            }
        }
        Ok(Self {
            body,
            hints,
            entry: air.entry,
            owner: air.owner,
            args: subst.args,
            entry_caps,
            witness_params: air.using_caps.witness_count(),
            ground_types: air.ground_types,
            ground_to_air,
            array_literal_tys,
            air_refs: air.refs,
            callees: air.callees,
            layout_cx,
            layouts,
            drop_answers,
            drops,
            transport: None,
            work: guard(LayoutScratch {
                split_flags: CapVec::new(),
                rest_cursors: CapVec::new(),
                local_slots: CapVec::new(),
                ref_tracks_caller: CapVec::new(),
                field_types: CapVec::new(),
                fields: CapVec::new(),
                variants: CapVec::new(),
                tags: CapVec::new(),
                discriminants: CapVec::new(),
                unsize_copies: CapVec::new(),
                box_drop_calls: CapVec::new(),
            }, scratch),
            adts,
            coroutine,
            coroutine_slots,
            refs: Vec::new_in(alloc),
            ref_slots: crate::instance::IndexSlots::new_in(alloc),
            statics: Vec::new_in(alloc),
            static_slots: crate::instance::IndexSlots::new_in(alloc),
            thread_locals: Vec::new_in(alloc),
            thread_local_slots: crate::instance::IndexSlots::new_in(alloc),
            vtables: Vec::new_in(alloc),
            vtable_slots: crate::instance::IndexSlots::new_in(alloc),
            failure: None,
        })
    }

    fn has_outline(&self) -> bool {
        self.entry.map_or(false, |entry| entry.item == crate::MONO_OUTLINE_ITEM)
            || self.callees.iter().any(|target| {
                matches!(target, CalleeTarget::Direct(instance) if instance.item == crate::MONO_OUTLINE_ITEM)
            })
    }

    fn split_boundary(&mut self) -> Result<Option<(SplitColdVariantPlan<A>, Boundary)>, BuildError> {
        if !self.has_outline() {
            return Ok(None);
        }
        let view = self.body.view();
        let mut selected = None;
        if let Some(entry) = self.entry {
            if entry.item == crate::MONO_OUTLINE_ITEM {
                let local = view.locals.first().ok_or(BuildError::Malformed { what: "an outline without a return local" })?;
                selected = Some((entry, local.ty, Boundary::Entry));
            }
        }
        for index in 0..view.stmt_len() {
            let kind = view.statement_at(index).kind;
            if let StmtKind::TailCall { callee, .. } = kind {
                if let Some(CalleeTarget::Direct(instance)) = self.callees.get(callee.index()) {
                    if instance.item == crate::MONO_OUTLINE_ITEM {
                        return Err(BuildError::UnsupportedSig { what: "tail call to a monomorphic outline" });
                    }
                }
            }
            let StmtKind::CallPoly { callee, dest: Some(dest), .. } = kind else { continue };
            let Some(&CalleeTarget::Direct(instance)) = self.callees.get(callee.index()) else { continue };
            if instance.item != crate::MONO_OUTLINE_ITEM {
                continue;
            }
            if selected.is_some() {
                return Err(BuildError::Malformed { what: "multiple value-producing outline boundaries" });
            }
            let place = view.places.get(dest.index()).ok_or(BuildError::Malformed { what: "an invalid outline destination" })?;
            let statement = u32::try_from(index).map_err(|_| BuildError::Malformed { what: "an outline statement past u32" })?;
            selected = Some((instance, place.ty, Boundary::Call { statement }));
        }
        let Some((instance, ty, boundary)) = selected else { return Ok(None) };
        let result = self.ground_ty(ty).ok_or(BuildError::Malformed {
            what: "a monomorphic outline without a concrete output",
        })?;
        // The same LIR may be selected by the AArch64 baseline or x86-64.
        // Never choose a wider signature from a caller-local tier decision.
        let Some(abi) = self.adts.abi(self.owner) else { return Ok(None) };
        let plan = SplitColdVariantPlan::new(SplitColdVariantAbi::NativePair,
            instance, abi, result, &mut self.layouts, &mut self.layout_cx,
        )?;
        if plan.is_some() {
            // An outline can only belong to its original Rust body. Reject
            // inconsistent imported AIR instead of changing just one end.
            let target = crate::mono_outline_of(instance, self.layout_cx.ground.view())
                .ok_or(BuildError::Malformed { what: "invalid split outline identity" })?;
            if target.owner != self.owner || self.coroutine.is_some() {
                return Err(BuildError::Malformed { what: "split outline outside its Rust owner" });
            }
        }
        Ok(plan.map(|plan| (plan, boundary)))
    }

    fn stage_opts(&self) -> StageBOpts {
        StageBOpts {
            ptr_bits: u32::from(self.layouts.ptr_bytes()) * 8,
            conv: Conv::C,
            coroutine_ty: self.coroutine.map(|coroutine| coroutine.ty),
        }
    }

    fn ground_ty(&self, ty: AirTy) -> Option<PTy> {
        self.ground_types.get(ty.index()).copied()
    }

    fn stage_error(&self, error: StageBError) -> BuildError {
        let StageBError::Layout { ty } = error else { return BuildError::AirStageB(error) };
        let ground = self.ground_ty(ty);
        let portable = self.body.tys().get(ty);
        BuildError::AirLayout { ty, ground, portable }
    }

    fn caller_location_fact(
        &mut self, statement: u32,
    ) -> Result<(LayoutId, crate::CallerSite<'g>), StageBError> {
        let result = (|| {
            if self.entry_caps == UsingCapQuery::Unknown {
                return Err(BuildError::TrackCaller {
                    expr: None,
                    item: self.owner,
                    why: "the calling fn's own `#[track_caller]` is not known",
                    gap: None,
                });
            }
            let adts = self.adts;
            let view = self.body.view();
            let source = match self.transport.as_ref().map(|transport| transport.boundary) {
                Some(Boundary::Call { statement: original }) if u32_to_usize(statement) == view.stmt_len() => original,
                Some(Boundary::Call { .. } | Boundary::Entry) | None => statement,
            };
            if u32_to_usize(source) >= view.stmt_len() {
                return Err(BuildError::Malformed { what: "a caller location outside the statement table" });
            }
            let row = view.statement_at(u32_to_usize(source));
            let site = match row.kind {
                StmtKind::DropPlace { .. } => {
                    let glue = adts.lang_fn("drop_in_place").ok_or(BuildError::NoLangFn {
                        expr: None, name: "drop_in_place",
                    })?;
                    adts.def_site(glue)
                }
                StmtKind::DropWith { .. } => adts.def_site(self.owner),
                StmtKind::Nop | StmtKind::Assign { .. } | StmtKind::BorrowPlace { .. }
                | StmtKind::TwoPhaseActivate(_) | StmtKind::LoadPlace { .. } | StmtKind::StorePlace { .. }
                | StmtKind::MovePlace { .. } | StmtKind::StorageLive(_) | StmtKind::StorageDead(_)
                | StmtKind::CallPoly { .. } | StmtKind::MakeClosure { .. } | StmtKind::Suspend { .. }
                | StmtKind::SwitchInt { .. } | StmtKind::Goto(_) | StmtKind::Return | StmtKind::Resume
                | StmtKind::Unreachable | StmtKind::InlineAsm { .. } | StmtKind::Intrinsic { .. }
                | StmtKind::Assert { .. } | StmtKind::Assume(_) | StmtKind::RefineCheck { .. }
                | StmtKind::SetDiscriminant { .. } | StmtKind::Cancelled | StmtKind::Terminate
                | StmtKind::FakeRead(_) | StmtKind::Deinit(_) | StmtKind::Defer(_)
                | StmtKind::TailCall { .. } => adts.caller_site_at(self.owner, row.span.lo),
            }.map_err(|gap| {
                BuildError::TrackCaller {
                    expr: None,
                    item: self.owner,
                    why: "the AIR statement has no source caller location",
                    gap: Some(gap),
                }
            })?;
            let adt = adts.location_adt().ok_or(BuildError::NoLangFn {
                expr: None,
                name: "panic_location",
            })?;
            let ty = self.layout_cx.ground.intern(PNode::Adt(adt, List::EMPTY)).map_err(BuildError::Erasure)?;
            let layout = self.layouts.of(ty, &mut self.layout_cx).map_err(crate::shims::layout_error)?;
            Ok((layout, site))
        })();
        result.map_err(|error| {
            self.failure = Some(error);
            caller_location_error(statement)
        })
    }

    fn emit_caller_location<B: Allocator + Clone, S: Sink<B>>(
        &mut self,
        builder: &mut blaze_lir::Builder<B, S>,
        statement: u32,
        layout: LayoutId,
        site: crate::CallerSite<'_>,
    ) -> Result<blaze_lir::Value, StageBError> {
        crate::intrinsics::caller_location_at(builder, &self.layouts, layout, site).map_err(|error| {
            self.failure = Some(match error {
                crate::intrinsics::IntrinsicError::Layout(error) => crate::shims::layout_error(error),
                crate::intrinsics::IntrinsicError::Shape { why, .. }
                | crate::intrinsics::IntrinsicError::Unsupported { why, .. } => BuildError::TrackCaller {
                    expr: None, item: self.owner, why, gap: None,
                },
            });
            caller_location_error(statement)
        })
    }

    fn layout_id(&mut self, ty: AirTy) -> Result<LayoutId, StageBError> {
        let ground = self.ground_ty(ty).ok_or(StageBError::Layout { ty })?;
        self.layouts.of(ground, &mut self.layout_cx).map_err(|error| {
            self.failure = Some(crate::shims::layout_error(error));
            StageBError::Layout { ty }
        })
    }

    fn storage(&self, id: LayoutId, ty: AirTy) -> Result<TypeLayout<'static>, StageBError> {
        let row = self.layouts.try_get(id).ok_or(StageBError::Layout { ty })?;
        let portable = self.body.tys().get(ty).ok_or(StageBError::Layout { ty })?;
        let (kind, stride) = match row.tail {
            Tail::Slice { stride } => {
                let metadata = if self.layouts.ptr_bytes() == 4 { Ty::I32 } else { Ty::I64 };
                (LayoutKind::Unsized { metadata }, stride)
            }
            Tail::Dyn => (LayoutKind::Unsized { metadata: Ty::PTR }, row.size),
            Tail::Sized => {
                let kind = match (row.fields, row.variants, row.scalar, row.pair) {
                    (Fields::Array { count, .. }, _, _, _) => LayoutKind::Array { count },
                    (Fields::Primitive, Variants::Single { .. }, Some(scalar), _) => {
                        let scalar = if portable == PortableTy::Bool { Ty::I1 }
                            else { crate::intrinsics::lir(scalar.prim).0 };
                        LayoutKind::Scalar(scalar)
                    }
                    (_, _, _, Some((_, metadata))) if matches!(portable,
                        PortableTy::SharedRef(_) | PortableTy::MutRef(_) | PortableTy::OutRef(_)
                        | PortableTy::RawConst(_) | PortableTy::RawMut(_)) =>
                    {
                        LayoutKind::WidePointer(crate::intrinsics::lir(metadata.prim).0)
                    }
                    (Fields::Primitive | Fields::Struct { .. } | Fields::Union { .. }, _, _, _) => {
                        LayoutKind::Aggregate
                    }
                };
                (kind, row.size)
            }
        };
        Ok(TypeLayout { size: row.size, align: row.align_bytes(), stride, kind, fields: &[] })
    }

    fn ground_box_pointer_offset(&mut self, ground: PTy, ty: AirTy) -> Result<u64, StageBError> {
        let bad = || StageBError::Layout { ty };
        let ground_types = self.layout_cx.ground.view();
        let PNode::Adt(item, _) = ground_types.node(ground).map_err(|cause| {
            self.failure = Some(BuildError::Erasure(cause));
            bad()
        })? else {
            return Err(bad());
        };
        if self.adts.lang_adt(LangItem::OwnedBox) != Some(item) {
            return Err(bad());
        }
        with alloc = self.layout_cx.scratch {
            crate::shims::box_pointer_offset(ground, &mut self.layouts, &mut self.layout_cx, &mut self.work.0.field_types)
        }
            .map_err(|error| {
                self.failure = Some(error);
                bad()
            })
    }

    fn dyn_tail(&mut self, ty: AirTy) -> Result<DynChain, StageBError> {
        let id = self.layout_id(ty)?;
        self.layouts.dyn_chain(id).ok_or(StageBError::Layout { ty })
    }

    fn item_abi(&self, item: ItemKey) -> Result<CallAbi, BuildError> {
        if item == crate::MONO_OUTLINE_ITEM {
            return Ok(CallAbi::rust(Conv::C));
        }
        let abi = self.adts.abi(item).ok_or(BuildError::NoAbi { item })?;
        let variadic = self.adts.c_variadic(item);
        let nounwind = self.adts.nounwind(item) == Some(true);
        if variadic.is_some() && (abi != Abi::C || !nounwind) {
            return Err(BuildError::UnsupportedSig { what: "an unwinding or non-C variadic ABI" });
        }
        Ok(CallAbi {
            conv: abi.lir_conv(),
            c_abi: !matches!(abi, Abi::Rust | Abi::RustCall | Abi::RustCold),
            variadic,
            nounwind,
        })
    }

    fn pointer_abi(&self, value: Operand) -> Result<CallAbi, BuildError> {
        let ty = self.ground_ty(self.body.view().operand_ty(&value))
            .ok_or(BuildError::Malformed { what: "an AIR callee without a ground type" })?;
        let PNode::FnPtr(sig, header) = self.ground_node(ty)? else {
            return Err(BuildError::Malformed { what: "an indirect AIR callee without a function pointer type" });
        };
        let (abi, nounwind) = Abi::from_typeck(header.abi)
            .ok_or(BuildError::UnsupportedSig { what: "an unsupported AIR function pointer ABI" })?;
        let variadic = header.c_variadic.then(|| {
            sig.len.checked_sub(1).ok_or(BuildError::Malformed { what: "a function pointer without a result type" })
        }).transpose()?;
        if variadic.is_some() && (abi != Abi::C || !nounwind) {
            return Err(BuildError::UnsupportedSig { what: "an unwinding or non-C variadic function pointer" });
        }
        Ok(CallAbi {
            conv: abi.lir_conv(),
            c_abi: !matches!(abi, Abi::Rust | Abi::RustCall | Abi::RustCold),
            variadic,
            nounwind,
        })
    }

    fn reference(&mut self, instance: Instance) -> Result<u32, BuildError> {
        let hash = crate::instance::hash_instance(instance);
        let existing = self.ref_slots.find_by(&self.refs, hash, |&row| row == instance);
        let reference = existing.unwrap_or(self.refs.len());
        let place = u32::try_from(reference).map_err(|_| BuildError::Malformed {
            what: "an AIR function reference past u32",
        })?;
        if existing.is_some() {
            return Ok(place);
        }
        self.refs.push(instance);
        with alloc = self.layout_cx.scratch { self.work.0.ref_tracks_caller.push(None); }
        self.ref_slots.record_push(&self.refs, reference, hash, |&row| {
            crate::instance::hash_instance(row)
        });
        Ok(place)
    }

    // Resolving a trait method can run selection. Share only the ABI bit:
    // each tracked call still gets its own source location.
    fn reference_tracks_caller(&mut self, reference: u32) -> Result<bool, BuildError> {
        let index = u32_to_usize(reference);
        let slot = self.work.0.ref_tracks_caller.get_mut(index).ok_or(BuildError::Malformed {
            what: "a caller tracking index past the reference table",
        })?;
        if let Some(tracked) = *slot {
            return Ok(tracked);
        }
        let instance = *self.refs.get(index).ok_or(BuildError::Malformed { what: "an invalid AIR function reference" })?;
        let caps = self.adts.using_caps(instance, self.layout_cx.ground)?;
        if let UsingCapQuery::Known(list) = caps {
            *slot = Some(list.tracks_caller());
        }
        Ok(caps.tracks_caller())
    }

    fn ground_node(&self, ty: PTy) -> Result<PNode, BuildError> {
        self.layout_cx.ground.view().node(ty).map_err(BuildError::Erasure)
    }

    fn object_principal(&self, ty: PTy) -> Result<Option<(ItemKey, List)>, BuildError> {
        let PNode::Dynamic(predicates) = self.ground_node(ty)? else {
            return Ok(None);
        };
        let view = self.layout_cx.ground.view();
        let first = view.list(predicates)
            .map_err(BuildError::Erasure)?
            .first().copied()
            .ok_or(BuildError::Malformed { what: "a trait object without ground predicates" })?;
        let PNode::ExTrait(item, args) = self.ground_node(first)? else { return Ok(None) };
        Ok(Some((item, args)))
    }

    fn vtable_shape(&self, principal: ItemKey) -> Result<crate::vtable::Shape<'g>, BuildError> {
        crate::vtable::Shape::of(principal, |t| self.adts.object_trait(t), self.layout_cx.scratch)
            .map_err(|error| BuildError::Vtable { at: None, error })
    }

    fn vtable_offset(slot: u32) -> Result<i32, BuildError> {
        let word = u64::from(crate::vtable::HEADER_WORDS) + u64::from(slot);
        i32::try_from(word * u64::from(crate::vtable::WORD_BYTES)).map_err(|_| BuildError::Malformed {
            what: "an AIR trait-object vtable slot past 2^31 bytes",
        })
    }

    fn dynamic_method(&mut self, instance: Instance) -> Result<Option<WitnessPlan>, BuildError> {
        let view = self.layout_cx.ground.view();
        let Some(&receiver) = view.list(instance.args).map_err(BuildError::Erasure)?.first() else {
            return Ok(None);
        };
        let Some((principal, _)) = self.object_principal(receiver)? else {
            return Ok(None);
        };
        let shape = self.vtable_shape(principal)?;
        if let Some((slot, by_value)) = shape.slot_info(instance.item) {
            if self.adts.using_caps(instance, self.layout_cx.ground)?.tracks_caller() {
                return Err(BuildError::TrackCaller {
                    expr: None,
                    item: instance.item,
                    why: "dynamic dispatch of a tracked method requires a vtable shim",
                    gap: None,
                });
            }
            return Ok(Some(WitnessPlan::Dynamic { method_offset: Self::vtable_offset(slot)?, by_value }));
        }
        let traits = shape.prefix.iter().copied().chain(shape.words.iter().filter_map(|word| {
            match *word {
                crate::vtable::Word::Super { trait_, .. } => Some(trait_),
                crate::vtable::Word::Method { .. } => None,
            }
        }));
        for trait_ in traits {
            let object = self.adts.object_trait(trait_).ok_or(BuildError::Vtable {
                at: None,
                error: crate::vtable::VtableError::NoTrait(trait_),
            })?;
            if object.methods.iter().any(|method| method.item == instance.item) {
                return Err(BuildError::UnsupportedSig {
                    what: "a trait-object method without a vtable slot",
                });
            }
        }
        Ok(None)
    }

    fn record_vtable(&mut self, table: crate::vtable::VtableRef) -> Result<u32, BuildError> {
        let hash = crate::instance::hash_vtable_ref(table);
        let place = self.vtable_slots.find_by(&self.vtables, hash, |row| *row == table);
        let index = u32::try_from(place.unwrap_or(self.vtables.len())).map_err(|_| BuildError::Malformed {
            what: "an AIR function with more than 2^32 vtable references",
        })?;
        if place.is_none() {
            let new_idx = self.vtables.len();
            self.vtables.push(table);
            self.vtable_slots.record_push(&self.vtables, new_idx, hash, |&row| {
                crate::instance::hash_vtable_ref(row)
            });
        }
        Ok(index)
    }

    fn unsize_metadata(&mut self, from: PTy, to: PTy) -> Result<UnsizeMetadata, BuildError> {
        use crate::vtable::{AUTO_ONLY_PRINCIPAL, Upcast, VtableRef};

        match (self.ground_node(from)?, self.ground_node(to)?) {
            (PNode::Array(_, len), PNode::Slice(_)) => {
                let count = self.layout_cx.ground.view().value_u64(len).ok_or(BuildError::Malformed {
                    what: "an array unsizing without a ground length that fits in 64 bits",
                })?;
                Ok(UnsizeMetadata::Length(u128::from(count)))
            }
            (PNode::Dynamic(_), PNode::Dynamic(_)) => {
                let Some((target, _)) = self.object_principal(to)? else {
                    return Ok(UnsizeMetadata::Upcast(None));
                };
                let (source, _) = self.object_principal(from)?.ok_or(BuildError::UnsupportedSig {
                    what: "a trait-object upcast from an object with no principal",
                })?;
                let offset = if target == source {
                    None
                } else {
                    match self.vtable_shape(source)?.upcast(target) {
                        Some(Upcast::Prefix) => None,
                        Some(Upcast::Load(slot)) => Some(Self::vtable_offset(slot)?),
                        None => return Err(BuildError::Malformed {
                            what: "a trait-object upcast to a non-supertrait",
                        }),
                    }
                };
                Ok(UnsizeMetadata::Upcast(offset))
            }
            (_, PNode::Dynamic(_)) => {
                let (principal, args) = self.object_principal(to)?.unwrap_or((AUTO_ONLY_PRINCIPAL, List::EMPTY));
                let place = self.record_vtable(VtableRef { concrete: from, principal, args, slot_mask: None })?;
                Ok(UnsizeMetadata::Vtable(place))
            }
            (_, PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
                | PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_)
                | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..)
                | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
                | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Alias { .. }
                | PNode::Opaque(..) | PNode::Infer | PNode::Error
                | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::ExTrait(..)
                | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_)) => {
                Err(BuildError::UnsupportedSig { what: "an AIR unsizing without slice or trait-object metadata" })
            }
        }
    }

    fn ground_unsize_pointer(
        &mut self, mut from: PTy, mut to: PTy,
    ) -> Result<(u64, u64, PTy, PTy), BuildError> {
        let mut source_fields = scratch_vec(CapVec::new(), self.layout_cx.scratch);
        let mut dest_fields = scratch_vec(CapVec::new(), self.layout_cx.scratch);
        let mut source_pointer = 0u64;
        let mut dest_pointer = 0u64;
        let mut in_pointee = false;
        self.work.0.unsize_copies.clear();
        for _ in 0..32 {
            let source = self.ground_node(from)?;
            let dest = self.ground_node(to)?;
            match (source, dest) {
                (PNode::Ref(_, a) | PNode::Ptr(_, a) | PNode::OutRef(a),
                 PNode::Ref(_, b) | PNode::Ptr(_, b) | PNode::OutRef(b)) if !in_pointee => {
                    (from, to) = (a, b);
                    in_pointee = true;
                }
                (PNode::Pat(a, x), PNode::Pat(b, y)) if !in_pointee && x == y => {
                    (from, to) = (a, b);
                }
                (PNode::Adt(a, _), PNode::Adt(b, _)) if a == b => {
                    let adt = self.adts.adt(a).ok_or(BuildError::NoAdt { adt: a })?;
                    if adt.kind != AdtKind::Struct {
                        return Err(BuildError::UnsupportedSig { what: "an AIR unsizing through a non-struct ADT" });
                    }
                    source_fields.clear();
                    dest_fields.clear();
                    let layout_error = crate::shims::layout_error;
                    let source_id = self.layouts.of(from, &mut self.layout_cx).map_err(layout_error)?;
                    let dest_id = self.layouts.of(to, &mut self.layout_cx).map_err(layout_error)?;
                    with alloc = self.layout_cx.scratch {
                        self.layouts.field_types(from, &mut self.layout_cx, &mut source_fields)
                    }.map_err(layout_error)?;
                    with alloc = self.layout_cx.scratch {
                        self.layouts.field_types(to, &mut self.layout_cx, &mut dest_fields)
                    }.map_err(layout_error)?;
                    if source_fields.len() != dest_fields.len() {
                        return Err(BuildError::Malformed { what: "an AIR unsizing with unequal struct field counts" });
                    }
                    if in_pointee {
                        (from, to) = source_fields.last().copied().zip(dest_fields.last().copied())
                            .ok_or(BuildError::Malformed { what: "an AIR unsizing through a struct without a tail" })?;
                        continue;
                    }
                    let mut unsized_field = None;
                    for (n, (&source, &dest)) in source_fields.iter().zip(dest_fields.iter()).enumerate() {
                        let source_size = self.layouts.of(source, &mut self.layout_cx).map(|id| self.layouts.get(id).size).map_err(layout_error)?;
                        let dest_size = self.layouts.of(dest, &mut self.layout_cx).map(|id| self.layouts.get(id).size).map_err(layout_error)?;
                        if source_size == 0 && dest_size == 0 {
                            continue;
                        }
                        let missing = || BuildError::Malformed { what: "an AIR unsizing without a struct field offset" };
                        let field = u32::try_from(n).map_err(|_| missing())?;
                        let source_offset = self.layouts.field_offset(source_id, field).ok_or_else(missing)?;
                        let dest_offset = self.layouts.field_offset(dest_id, field).ok_or_else(missing)?;
                        if source == dest {
                            let copy = UnsizeCopy {
                                source: source_pointer + source_offset,
                                dest: dest_pointer + dest_offset,
                                size: source_size,
                            };
                            with alloc = self.layout_cx.scratch { self.work.0.unsize_copies.push(copy); }
                        } else if unsized_field.replace((source, dest, source_offset, dest_offset)).is_some() {
                            return Err(BuildError::UnsupportedSig {
                                what: "an AIR unsizing that changes more than one nonzero struct field",
                            });
                        }
                    }
                    let (source, dest, source_offset, dest_offset) = unsized_field
                        .ok_or(BuildError::Malformed { what: "an AIR unsizing without a changing struct field" })?;
                    (from, to) = (source, dest);
                    source_pointer += source_offset;
                    dest_pointer += dest_offset;
                }
                (PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
                 | PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_)
                 | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..)
                 | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                 | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
                 | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Alias { .. }
                 | PNode::Opaque(..) | PNode::Infer | PNode::Error
                 | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_)
                 | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_)
                 | PNode::Foreign(_), _) => {
                    if in_pointee {
                        return Ok((source_pointer, dest_pointer, from, to));
                    }
                    return Err(BuildError::UnsupportedSig { what: "an AIR unsizing without a pointer field" });
                }
            }
        }
        Err(BuildError::UnsupportedSig { what: "an AIR unsizing beyond the struct nesting limit" })
    }

    fn ground_unsize(
        &mut self, from: PTy, to: PTy,
    ) -> Result<(u64, u64, UnsizeMetadata), BuildError> {
        let (source, dest, from, to) = self.ground_unsize_pointer(from, to)?;
        Ok((source, dest, self.unsize_metadata(from, to)?))
    }

    fn dynamic_receiver_layout(&mut self, wide: PTy) -> Result<(u64, Option<IndirectReceiver>), BuildError> {
        let layout_error = crate::shims::layout_error;
        let id = self.layouts.of(wide, &mut self.layout_cx).map_err(layout_error)?;
        let abi_ty = self.layouts.get(id).call_ty;
        let (wide, item, args) = match (self.ground_node(wide)?, self.ground_node(abi_ty)?) {
            (PNode::Adt(item, args), _) if self.adts.lang_adt(LangItem::OwnedBox) == Some(item) =>
                (wide, item, args),
            (_, PNode::Adt(item, args)) if self.adts.lang_adt(LangItem::OwnedBox) == Some(item) =>
                (abi_ty, item, args),
            (_, PNode::Ref(..) | PNode::Ptr(..) | PNode::OutRef(_)) => return Ok((0, None)),
            (_, PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
                | PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_)
                | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..)
                | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
                | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(_)
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_)
                | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_)
                | PNode::Foreign(_)) => {
                return Err(BuildError::UnsupportedSig { what: "a dynamic receiver without a pointer ABI" });
            }
        };
        let malformed = |what| BuildError::Malformed { what };
        let unit = self.layout_cx.ground.intern(PNode::Tuple(List::EMPTY)).map_err(BuildError::Erasure)?;
        let view = self.layout_cx.ground.view();
        let args = view.list(args).map_err(BuildError::Erasure)?;
        let mut thin_args = with alloc = self.layout_cx.scratch {
            scratch_vec(CapVec::from_slice(args), self.layout_cx.scratch)
        };
        let pointee = thin_args.first_mut().ok_or_else(|| malformed("a boxed dynamic receiver without its pointee"))?;
        if !matches!(self.ground_node(*pointee)?, PNode::Dynamic(_)) {
            return Err(malformed("a boxed dynamic receiver without a trait-object pointee"));
        }
        *pointee = unit;
        let args = self.layout_cx.ground.intern_list(&thin_args).map_err(BuildError::Erasure)?;
        let thin = self.layout_cx.ground.intern(PNode::Adt(item, args)).map_err(BuildError::Erasure)?;
        let id = self.layouts.of(thin, &mut self.layout_cx).map_err(layout_error)?;
        let layout = *self.layouts.get(id);
        let (source, dest, _, _) = self.ground_unsize_pointer(thin, wide)?;
        let pass = layout.rust_pass(self.layout_cx.ground.view())
            .map_err(|why| layout_error(crate::layout::LayoutError { ty: thin, why }))?;
        let indirect = match pass {
            crate::abi::Pass::Scalar { ty: Ty::PTR, .. } => None,
            crate::abi::Pass::Ref => Some(IndirectReceiver {
                size: u32::try_from(layout.size)
                    .map_err(|_| malformed("a boxed dynamic receiver larger than a stack slot"))?,
                align: layout.align,
                pointer_offset: source,
            }),
            crate::abi::Pass::Ignore | crate::abi::Pass::Scalar { .. }
            | crate::abi::Pass::Wide { .. } | crate::abi::Pass::Memory { .. }
            | crate::abi::Pass::Words { .. } | crate::abi::Pass::Hfa { .. } => {
                return Err(BuildError::UnsupportedSig { what: "a boxed dynamic receiver without a thin pointer ABI" });
            }
        };
        Ok((dest, indirect))
    }

    fn unwrap_field_owner(&self, mut ty: PTy) -> (PTy, Option<Adt<'g>>) {
        let adts = self.adts;
        loop {
            match self.ground_node(ty) {
                Ok(PNode::Pat(base, _)) => ty = base,
                Ok(PNode::Adt(item, _)) => return (ty, adts.adt(item).filter(|adt| adt.kind == AdtKind::Enum)),
                Ok(PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
                   | PNode::Str | PNode::Never | PNode::Tuple(_) | PNode::Record(..)
                   | PNode::Union(_) | PNode::Ref(..) | PNode::OutRef(_)
                   | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(_)
                   | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
                   | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(_)
                   | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer
                   | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
                   | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. }
                   | PNode::ExAuto(_) | PNode::Foreign(_)) | Err(_) => return (ty, None),
            }
        }
    }

    fn is_array_literal(&self, ty: AirTy) -> bool {
        let words = match &self.array_literal_tys {
            ArrayLiteralTys::Direct(words) => *words,
            ArrayLiteralTys::Collected(bits) => bits.0.as_slice(),
        };
        words.get(ty.index() / 64)
            .map_or(false, |bits| bits & (1u64 << (ty.0 % 64)) != 0)
    }

    /// Index the declaration order used by Layouts::parts without grounding siblings.
    fn field_ground_type(&mut self, ty: PTy, index: usize) -> Result<PTy, Refusal> {
        let cx = &mut self.layout_cx;
        let view = cx.ground.view();
        let facts = cx.facts;
        let missing = Refusal::Malformed("a field past its ground declaration");
        let node = view.node(ty).map_err(Refusal::checked_type)?;
        let (types, field, args, named) = match node {
            PNode::Tuple(list) | PNode::Record(_, list) | PNode::Union(list) => {
                let fields = view.list(list).map_err(Refusal::checked_type)?;
                return fields.get(index).copied().ok_or(missing);
            }
            PNode::Array(elem, _) | PNode::Slice(elem) | PNode::Pat(elem, _) => {
                return (index == 0).then_some(elem).ok_or(missing);
            }
            PNode::Adt(key, args) => {
                let adt = facts.adt(key).ok_or(Refusal::NoAdt(key))?;
                if adt.generics != args.len {
                    return Err(Refusal::Malformed("an ADT type whose argument count is not its generic count"));
                }
                let field = adt.fields.get(index).ok_or(missing)?;
                (adt.types, field.ty, args, Some((key, field.name)))
            }
            PNode::Closure { owner, ordinal, args } => {
                if index != 0 { return Err(missing); }
                let c = facts.closure(owner, ordinal).ok_or(Refusal::NoClosure { owner, ordinal })?;
                (c.types, c.env, args, None)
            }
            PNode::Coroutine { owner, ordinal, args } => {
                if index != 0 { return Err(missing); }
                let c = facts.coroutine(owner, ordinal).ok_or(Refusal::NoCoroutine { owner, ordinal })?;
                (c.types, c.env, args, None)
            }
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
            | PNode::Str | PNode::Never | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..)
            | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Future(..) | PNode::Param(_)
            | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
            | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_)
            | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) =>
                return Err(missing),
        };
        // Grounding can grow the table that owns the argument list.
        let args = view.list(args).map_err(Refusal::checked_type)?;
        let copied;
        let args: &[PTy] = if args.is_empty() {
            &[]
        } else {
            copied = with alloc = cx.scratch { guard(CapVec::from_slice(args), cx.scratch) };
            copied.0.as_slice()
        };
        let index = u32::try_from(index).map_err(|_| Refusal::TooLarge)?;
        ground(types, field, args, cx.ground, cx.scratch, facts).map_err(|error| match named {
            Some((adt, name)) => Refusal::FieldGround { adt, field: index, name, error },
            None => Refusal::Ground(error),
        })
    }

    fn field_row(
        &self, id: LayoutId, index: u32, ty: PTy, owner: AirTy,
    ) -> Result<FieldLayout, StageBError> {
        let offset = self.layouts.field_offset(id, index).ok_or(StageBError::Layout { ty: owner })?;
        let bit = self.layouts.field_bit_layout(id, index).map(|span| BitFieldLayout {
            bit_offset: span.bit_offset,
            bit_width: span.bit_width,
            signed: span.signed,
        });
        Ok(FieldLayout { ty: self.ground_to_air.get(ty), offset, bit })
    }

    fn single_field_at(
        &mut self, id: LayoutId, field_owner: PTy, flat_index: usize, index: u32,
        owner: AirTy, container_size: u64,
    ) -> Result<Option<FieldAt>, StageBError> {
        let ty = self.field_ground_type(field_owner, flat_index).map_err(|why| {
            self.failure = Some(crate::shims::layout_error(LayoutError { ty: field_owner, why }));
            StageBError::Layout { ty: owner }
        })?;
        let field = self.field_row(id, index, ty, owner)?;
        Ok(Some(FieldAt { field, container_size }))
    }

    fn field_rows(
        &mut self,
        id: LayoutId,
        first: usize,
        count: usize,
        owner: AirTy,
    ) -> Result<(), StageBError> {
        let end = first.checked_add(count).ok_or(StageBError::Layout { ty: owner })?;
        if end > self.work.0.field_types.len() {
            return Err(StageBError::Layout { ty: owner });
        }
        with alloc = self.layout_cx.scratch { self.work.0.fields.try_reserve(count) }
            .map_err(|cause| StageBError::LayoutAllocation { ty: owner, cause })?;
        for (index, at) in (first..end).enumerate() {
            let ty = *self.work.0.field_types.get(at).ok_or(StageBError::Layout { ty: owner })?;
            let index = u32::try_from(index).map_err(|_| StageBError::Layout { ty: owner })?;
            let field = self.field_row(id, index, ty, owner)?;
            with alloc = self.layout_cx.scratch { self.work.0.fields.push(field); }
        }
        Ok(())
    }

    fn lang_target(&mut self, name: &'static str, args: List) -> Result<DropTarget, BuildError> {
        let item = self.adts.lang_fn(name).ok_or(BuildError::NoLangFn { expr: None, name })?;
        let instance = Instance { item, args };
        // The synthesized drop glue calls any tracked destructor with its own
        // definition site. Its own entry signature is always untracked.
        let reference = self.reference(instance)?;
        let tracks_caller = name != "drop_in_place" && self.reference_tracks_caller(reference)?;
        Ok(DropTarget { reference, conv: Conv::C, tracks_caller })
    }

    fn air_needs_drop(&mut self, ty: AirTy) -> NeedsDrop {
        let Some(ground) = self.ground_ty(ty) else {
            self.failure = Some(BuildError::Malformed { what: "a drop without an AIR ground type" });
            return NeedsDrop::MaybePoly;
        };
        match self.ground_needs_drop(ground) {
            Ok(true) => NeedsDrop::Yes,
            Ok(false) => NeedsDrop::No,
            Err(error) => {
                self.failure = Some(error);
                NeedsDrop::MaybePoly
            }
        }
    }

    fn ground_needs_drop(&mut self, ty: PTy) -> Result<bool, BuildError> {
        drop_lower::ground_needs_drop(ty, &mut self.layout_cx, self.adts, &mut self.drop_answers)
    }

    fn drop_in_place_target(&mut self, ty: PTy) -> Result<DropTarget, BuildError> {
        let args = self.layout_cx.ground.intern_list(&[ty]).map_err(BuildError::Erasure)?;
        self.lang_target("drop_in_place", args)
    }

    fn untouched_field(
        &mut self, id: LayoutId, projection: DropProjection,
    ) -> Result<(PTy, u64), BuildError> {
        let malformed = |what| BuildError::Malformed { what };
        let mut owner = self.layouts.get(id).ty;
        while let PNode::Pat(base, _) = self.ground_node(owner)? {
            owner = base;
        }
        let (id, index) = if let Some(variant) = projection.variant {
            let PNode::Adt(item, _) = self.ground_node(owner)? else {
                return Err(malformed("an untouched enum field without an ADT"));
            };
            let adt = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
            let fields = adt.variants.get(u32_to_usize(variant))
                .filter(|_| adt.kind == AdtKind::Enum)
                .ok_or_else(|| malformed("an untouched enum field without its variant"))?.fields;
            let index = fields.start.checked_add(projection.field)
                .filter(|_| projection.field < fields.len)
                .ok_or_else(|| malformed("an untouched field outside its enum variant"))?;
            let id = self.layouts.variant(id, variant)
                .ok_or_else(|| malformed("an untouched enum field without its variant layout"))?;
            (id, index)
        } else {
            let index = if matches!(self.layouts.get(id).fields, Fields::Array { .. }) {
                // field_types lists an array's element type once.
                0
            } else {
                projection.field
            };
            (id, index)
        };
        // Variant layout offsets are already relative to the enum base.
        let offset = self.layouts.field_offset(id, projection.field)
            .ok_or_else(|| malformed("an untouched field without a layout offset"))?;
        self.work.0.field_types.clear();
        with alloc = self.layout_cx.scratch {
            self.layouts.field_types(owner, &mut self.layout_cx, &mut self.work.0.field_types)
        }
            .map_err(crate::shims::layout_error)?;
        let field = self.work.0.field_types.get(u32_to_usize(index)).copied()
            .ok_or_else(|| malformed("an untouched field without a ground type"))?;
        Ok((field, offset))
    }
}

impl<A: Allocator + Copy> LowerCx<'_, '_, '_, A> {
    fn target_intrinsic<B: Allocator + Clone, S: Sink<B>>(
        &mut self,
        builder: &mut Builder<B, S>,
        target: Target,
        request: StageBIntrinsic<'_>,
    ) -> Result<IntrinsicResult, StageBError> {
        let refuse = |operation| StageBError::Unsupported { statement: request.statement, operation };
        let args = request.inputs;
        let scalar = |i| match args.get(i).copied() {
            Some((_, IntrinsicValue::Scalar(value))) => Ok(value),
            Some((_, IntrinsicValue::None | IntrinsicValue::At(_))) | None =>
                Err(refuse("a target intrinsic without its scalar operand")),
        };
        let arity = |expected| {
            if args.len() == expected { Ok(()) } else { Err(refuse("a target intrinsic with the wrong number of operands")) }
        };
        let result_ty = || request.result.ok_or_else(|| refuse("a target intrinsic without its result type"));
        let value = match target {
            Target::Aarch64Isb | Target::Aarch64Dmb | Target::Aarch64Dsb | Target::Aarch64Hint => {
                arity(1)?;
                target::build(builder, target, scalar(0)?).map_err(|error| {
                    self.failure = Some(error);
                    refuse("target intrinsic immediate")
                })?;
                IntrinsicValue::None
            }
            Target::X86Pause => {
                arity(0)?;
                target::build_pause(builder);
                IntrinsicValue::None
            }
            Target::X86Xgetbv => {
                arity(1)?;
                let value = target::build_xgetbv(builder, scalar(0)?).map_err(|error| {
                    self.failure = Some(error);
                    refuse("xgetbv operand type")
                })?;
                IntrinsicValue::Scalar(value)
            }
            Target::Crc32(which) => {
                arity(2)?;
                let crc = scalar(0)?;
                let data = scalar(1)?;
                if builder.ty(crc) != which.crc_ty() || builder.ty(data) != which.data_ty() {
                    return Err(refuse("CRC32 operand types"));
                }
                IntrinsicValue::Scalar(target::crc32::build(builder, which, crc, data))
            }
            Target::X86Pshufb128 | Target::X86Pshufb256 => {
                arity(2)?;
                let bytes = if target == Target::X86Pshufb128 { 16 } else { 32 };
                let vector = Ty::vector(blaze_lir::Scalar::I8, bytes)
                    .ok_or_else(|| refuse("a pshufb vector width"))?;
                let &[left, right] = args else { return Err(refuse("pshufb operand count")); };
                let a = self.load_target_vector(builder, left, vector)?;
                let b = self.load_target_vector(builder, right, vector)?;
                let value = target::build_x86_pshufb(builder, target, vector, a, b);
                self.store_target_vector(builder, result_ty()?, value)?
            }
            Target::Float(call) => {
                arity(call.func.arity())?;
                let elem = call.shape.elem();
                let op = call.func.op();
                let emit = |builder: &mut Builder<B, S>, values: &[Ssa]| match values {
                    &[a] => Ok(builder.unary(op, Flags::NONE, a)),
                    &[a, b] => Ok(builder.binary(op, Flags::NONE, a, b)),
                    &[a, b, c] => Ok(builder.ternary(op, Flags::NONE, a, b, c)),
                    &[] | &[_, _, _, _, ..] => Err(refuse("unsupported float intrinsic arity")),
                };
                let mut operands = [Ssa(0); 3];
                let operands = operands.get_mut(..args.len()).ok_or_else(|| refuse("float intrinsic operand count"))?;
                if let Some(lanes) = call.shape.lanes() {
                    let stride = call.shape.stride();
                    let bytes = lanes.checked_mul(stride).ok_or_else(|| refuse("float vector size"))?;
                    let stride_align = u8::try_from(stride.trailing_zeros()).map_err(|_| refuse("float lane alignment"))?;
                    let mut addresses = [(Ssa(0), 0); 3];
                    for (&arg, address) in args.iter().zip(&mut addresses) {
                        *address = self.target_place(arg, bytes)?;
                    }
                    let (dest, align) = self.target_temp(builder, result_ty()?, bytes)?;
                    for lane in 0..lanes {
                        let offset = i32::try_from(lane * stride).map_err(|_| refuse("float lane offset"))?;
                        for (&(addr, align), value) in addresses.iter().zip(operands.iter_mut()) {
                            *value = builder.load(elem, Flags::NONE, addr, offset, MemAttrs::aligned(align.min(stride_align)));
                        }
                        let value = emit(builder, operands)?;
                        builder.store(Flags::NONE, value, dest, offset, MemAttrs::aligned(align.min(stride_align)));
                    }
                    IntrinsicValue::At(dest)
                } else {
                    for (i, operand) in operands.iter_mut().enumerate() {
                        *operand = scalar(i)?;
                        if builder.ty(*operand) != elem {
                            return Err(refuse("a target float intrinsic operand type"));
                        }
                    }
                    IntrinsicValue::Scalar(emit(builder, operands)?)
                }
            }
            Target::Neon(call) => {
                let shapes = call.operands();
                let count = if call.is_scalar() { 1 } else { shapes.len() };
                let max = call.shift_imm_max();
                arity(count + usize::from(max.is_some()))?;
                let mut operands = [Ssa(0); 6];
                if call.is_scalar() {
                    let first = operands.get_mut(0).ok_or_else(|| refuse("missing NEON operand"))?;
                    *first = scalar(0)?;
                    if builder.ty(*first) != Ty::I64 {
                        return Err(refuse("a scalar NEON intrinsic operand type"));
                    }
                } else {
                    for ((&arg, shape), operand) in args.iter().zip(shapes).zip(&mut operands) {
                        *operand = self.load_target_vector(builder, arg, shape.ty())?;
                    }
                }
                let shift = match max {
                    Some(max) => target::neon::shift_amount(builder, scalar(count)?, max).map_err(|e| refuse(e.why()))?,
                    None => 0,
                };
                let value = target::neon::build(builder, call, operands.get(..count).ok_or_else(|| refuse("vector operand count"))?, shift)
                    .ok_or_else(|| refuse("a malformed NEON intrinsic"))?;
                if call.is_scalar() { IntrinsicValue::Scalar(value) } else { self.store_target_vector(builder, result_ty()?, value)? }
            }
            Target::Sha3(call) => {
                let count = call.vectors();
                arity(count + usize::from(call.takes_imm()))?;
                let mut operands = [Ssa(0); 3];
                for (&arg, operand) in args.iter().take(count).zip(&mut operands) {
                    *operand = self.load_target_vector(builder, arg, call.shape().ty())?;
                }
                let rotate = if call.takes_imm() {
                    target::sha3::rotate_amount(builder, scalar(count)?).map_err(|e| refuse(e.why()))?
                } else { 0 };
                let value = target::sha3::build(builder, call, operands.get(..count).ok_or_else(|| refuse("vector operand count"))?, rotate)
                    .ok_or_else(|| refuse("a malformed SHA3 intrinsic"))?;
                self.store_target_vector(builder, result_ty()?, value)?
            }
            Target::Sha2(call) => {
                let count = call.vectors();
                arity(count)?;
                let mut operands = [Ssa(0); 3];
                for (&arg, operand) in args.iter().zip(&mut operands) {
                    *operand = self.load_target_vector(builder, arg, call.shape().ty())?;
                }
                let value = target::sha2::build(builder, call, operands.get(..count).ok_or_else(|| refuse("vector operand count"))?)
                    .ok_or_else(|| refuse("a malformed SHA2 intrinsic"))?;
                self.store_target_vector(builder, result_ty()?, value)?
            }
            Target::Pmull(which) => {
                arity(2)?;
                let (dest, align) = self.target_temp(builder, result_ty()?, 16)?;
                match which {
                    target::pmull::PmullFn::Pmull64 => {
                        let a = scalar(0)?;
                        let b = scalar(1)?;
                        if builder.ty(a) != Ty::I64 || builder.ty(b) != Ty::I64 {
                            return Err(refuse("pmull64 operand types"));
                        }
                        let (lo, hi) = target::pmull::build_pmull64(builder, a, b);
                        let attrs = MemAttrs::aligned(align.min(3));
                        builder.store(Flags::NONE, lo, dest, 0, attrs);
                        builder.store(Flags::NONE, hi, dest, 8, attrs);
                    }
                    target::pmull::PmullFn::PmullV8I16 => {
                        let &[left, right] = args else { return Err(refuse("pmull operand count")); };
                        let (a, _) = self.target_place(left, 8)?;
                        let (b, _) = self.target_place(right, 8)?;
                        for lane in 0..8 {
                            let left = builder.load(Ty::I8, Flags::NONE, a, lane, MemAttrs::default());
                            let right = builder.load(Ty::I8, Flags::NONE, b, lane, MemAttrs::default());
                            let value = target::pmull::build_pmull8(builder, left, right);
                            builder.store(Flags::NONE, value, dest, lane * 2, MemAttrs::aligned(align.min(1)));
                        }
                    }
                }
                IntrinsicValue::At(dest)
            }
        };
        Ok(IntrinsicResult::Value(value))
    }

    fn target_place(&mut self, arg: (AirTy, IntrinsicValue), size: u64) -> Result<(Ssa, u8), StageBError> {
        let (ty, value) = arg;
        let id = self.layout_id(ty)?;
        let layout = self.layouts.get(id);
        match value {
            IntrinsicValue::At(addr) if layout.size == size => Ok((addr, layout.align)),
            IntrinsicValue::None | IntrinsicValue::Scalar(_) | IntrinsicValue::At(_) =>
                Err(StageBError::Layout { ty }),
        }
    }

    fn target_temp<B: Allocator + Clone, S: Sink<B>>(
        &mut self, builder: &mut Builder<B, S>, ty: AirTy, size: u64,
    ) -> Result<(Ssa, u8), StageBError> {
        let id = self.layout_id(ty)?;
        let layout = self.layouts.get(id);
        if layout.size != size {
            return Err(StageBError::Layout { ty });
        }
        let size = u32::try_from(size).map_err(|_| StageBError::Layout { ty })?;
        let slot = builder.slot(size, layout.align, blaze_lir::func::SlotKind::Temp);
        Ok((builder.slot_addr(slot), layout.align))
    }

    fn load_target_vector<B: Allocator + Clone, S: Sink<B>>(
        &mut self, builder: &mut Builder<B, S>, arg: (AirTy, IntrinsicValue), vector: Ty,
    ) -> Result<Ssa, StageBError> {
        let (addr, align) = self.target_place(arg, u64::from(vector.bits(builder.ptr_bits()) / 8))?;
        Ok(builder.load(vector, Flags::NONE, addr, 0, MemAttrs::aligned(align)))
    }

    fn store_target_vector<B: Allocator + Clone, S: Sink<B>>(
        &mut self, builder: &mut Builder<B, S>, ty: AirTy, value: Ssa,
    ) -> Result<IntrinsicValue, StageBError> {
        let size = u64::from(builder.ty(value).bits(builder.ptr_bits()) / 8);
        let (addr, align) = self.target_temp(builder, ty, size)?;
        builder.store(Flags::NONE, value, addr, 0, MemAttrs::aligned(align));
        Ok(IntrinsicValue::At(addr))
    }
}

fn caller_location_error(statement: u32) -> StageBError {
    StageBError::Unsupported { statement, operation: "caller location" }
}

impl<A: Allocator + Copy> StageBLowerCx for LowerCx<'_, '_, '_, A> {
    fn entry_abi(&mut self, conv: Conv) -> Result<CallAbi, StageBError> {
        let Some(entry) = self.entry else { return Ok(CallAbi::rust(conv)) };
        self.item_abi(entry.item).map_err(|why| {
            self.failure = Some(why);
            StageBError::Unsupported { statement: 0, operation: "AIR entry calling convention" }
        })
    }

    fn callee_abi(&mut self, callee: CalleeId, conv: Conv) -> Result<CallAbi, StageBError> {
        let answer = match self.callees.get(callee.index()).copied() {
            Some(CalleeTarget::Direct(instance)) => self.item_abi(instance.item),
            Some(CalleeTarget::Indirect) => match self.body.view().callees.get(callee.index()).copied()
                .ok_or(StageBError::Witness { callee })? {
                Callee::Value(value) => self.pointer_abi(value),
                Callee::FnItem { .. } | Callee::Method { .. } | Callee::Intrinsic { .. }
                | Callee::WitnessMethod { .. } => Ok(CallAbi::rust(conv)),
            },
            Some(CalleeTarget::WitnessSlot { .. }) | None => Ok(CallAbi::rust(conv)),
        };
        answer.map_err(|why| {
            self.failure = Some(why);
            StageBError::Witness { callee }
        })
    }

    fn call_pass(&mut self, ty: AirTy, _: &PortableTys, abi: CallAbi) -> Result<CallPass, StageBError> {
        use crate::abi::Pass;

        if let Some(pass) = self.transport.as_ref().and_then(|transport| transport.pass(ty)) {
            return Ok(pass);
        }
        let error = || StageBError::Layout { ty };
        let id = self.layout_id(ty)?;
        let layout = *self.layouts.get(id);
        let pass = if abi.c_abi {
            let alloc = *self.refs.allocator();
            crate::cabi::pass_of(&mut self.layouts, layout.ty, &mut self.layout_cx, alloc, abi.conv, None)
        } else {
            layout.rust_pass(self.layout_cx.ground.view())
                .map_err(|why| crate::shims::layout_error(crate::layout::LayoutError { ty: layout.ty, why }))
        };
        let pass = pass.map_err(|why| {
            self.failure = Some(why);
            error()
        })?;
        Ok(match pass {
            Pass::Ignore => CallPass::Ignore,
            Pass::Scalar { ty, ext, agg } => CallPass::Scalar { ty, ext, aggregate: agg },
            Pass::Wide { metadata } => CallPass::Wide(metadata),
            Pass::Ref => CallPass::Indirect,
            Pass::Memory { size, align } => CallPass::Memory { size, align },
            Pass::Words { size } if size == 0 || size > 16 => return Err(error()),
            Pass::Words { size } if size <= 8 => CallPass::Word(u8::try_from(size).map_err(|_| error())?),
            Pass::Words { size } => CallPass::Pair {
                first: Ty::I64, second: Ty::I64, second_offset: 8, last_bytes: Some(u8::try_from(size - 8).map_err(|_| error())?),
            },
            Pass::Hfa { ty, count } => CallPass::Hfa { ty, count, stride: u8::try_from(Pass::hfa_elem_bytes(ty)).map_err(|_| error())? },
        })
    }

    fn unsize_plan(&mut self, from: AirTy, to: AirTy) -> Result<UnsizePlan<'_>, StageBError> {
        let error = || StageBError::Layout { ty: to };
        let source = self.ground_ty(from).ok_or_else(error)?;
        let target = self.ground_ty(to).ok_or_else(error)?;
        let (source_pointer, dest_pointer, metadata) = self.ground_unsize(source, target).map_err(|why| {
            self.failure = Some(why);
            error()
        })?;
        Ok(UnsizePlan { source_pointer, dest_pointer, metadata, copies: &self.work.0.unsize_copies })
    }

    fn entry_attrs(&self) -> FnAttrs {
        self.entry.map_or(FnAttrs::default(), |entry| {
            let item = if entry.item == crate::MONO_OUTLINE_ITEM { self.owner } else { entry.item };
            let mut attrs = self.adts.fn_attrs(item);
            // A split return can write through an ordinary pointer argument.
            if self.transport.is_some() {
                attrs.0 &= !FnAttrs::PURE;
            }
            attrs
        })
    }

    fn cannot_unwind_target(&mut self) -> Result<Option<u32>, StageBError> {
        let Some(item) = self.adts.lang_fn("panic_cannot_unwind") else { return Ok(None) };
        let target = self.reference(Instance { item, args: List::EMPTY }).map_err(|error| {
            self.failure = Some(error);
            StageBError::Unsupported { statement: 0, operation: "panic_cannot_unwind function reference" }
        })?;
        Ok(Some(target))
    }

    fn entry_tracks_caller(&self) -> bool {
        self.entry_caps.tracks_caller()
    }

    fn entry_witnesses(&self) -> u32 {
        self.witness_params
    }

    fn call_tracks_caller(&mut self, callee: CalleeId) -> Result<bool, StageBError> {
        let target = self.callees.get(callee.index()).copied().ok_or(StageBError::Witness { callee })?;
        let CalleeTarget::Direct(instance) = target else { return Ok(false); };
        if self.adts.lang_fn("drop_in_place") == Some(instance.item) {
            return Ok(false);
        }
        let hash = crate::instance::hash_instance(instance);
        let tracked = match self.ref_slots.find_by(&self.refs, hash, |&row| row == instance) {
            Some(index) => self.reference_tracks_caller(u32::try_from(index).map_err(|_| StageBError::Witness { callee })?),
            // Dynamic dispatch uses a vtable slot, with no function reference.
            None => self.adts.using_caps(instance, self.layout_cx.ground).map(UsingCapQuery::tracks_caller),
        };
        tracked.map_err(|error| {
            self.failure = Some(error);
            StageBError::Witness { callee }
        })
    }

    fn caller_location_at<B: Allocator + Clone, S: Sink<B>>(
        &mut self,
        builder: &mut blaze_lir::Builder<B, S>,
        statement: u32,
    ) -> Result<blaze_lir::Value, StageBError> {
        let (layout, site) = self.caller_location_fact(statement)?;
        self.emit_caller_location(builder, statement, layout, site)
    }

    fn reify_function(&mut self, ty: AirTy) -> Result<u32, StageBError> {
        let bad = || StageBError::Layout { ty };
        let ground = self.ground_ty(ty).ok_or_else(bad)?;
        let node = self.layout_cx.ground.view().node(ground).map_err(|cause| {
            self.failure = Some(BuildError::Erasure(cause));
            bad()
        })?;
        let result = (|| {
            let instance = match node {
                PNode::FnDef(item, args) => self.reify_target(Instance { item, args })?,
                PNode::Closure { owner, ordinal, .. } => {
                    let facts = self.adts.facts().closure(owner, ordinal)
                        .ok_or(BuildError::ClosureOwnerUnchecked { owner, ordinal })?;
                    if !matches!(facts.types.node(facts.env), Ok(PNode::Tuple(fields)) if fields.len == 0) {
                        return Err(BuildError::UnsupportedSig {
                            what: "a closure with captures coerced to a fn pointer",
                        });
                    }
                    crate::instance::closure_method_instance(
                        ground, crate::FnTrait::FnOnce, self.layout_cx.ground,
                        self.adts, self.layout_cx.scratch,
                    )?
                }
                PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
                | PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_)
                | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..)
                | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnPtr(..)
                | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(_)
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_)
                | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_)
                | PNode::Foreign(_) => {
                    return Err(BuildError::Malformed { what: "a function pointer coercion without a function or closure" });
                }
            };
            self.reference(instance)
        })();
        result.map_err(|error| {
            self.failure = Some(error);
            StageBError::Layout { ty }
        })
    }

    fn scalar_constant(&mut self, constant: ConstId) -> Result<u128, StageBError> {
        let missing = || StageBError::MissingScalarConstant { constant };
        let body = self.body;
        let row = *body.view().consts.get(constant.index()).ok_or_else(missing)?;
        if let ConstKind::Scalar { bits } = row.kind {
            return Ok(bits);
        }
        let id = self.layout_id(row.ty)?;
        let layout = self.storage(id, row.ty)?;
        if !const_data::scalar_layout(layout.size, layout.kind) || layout.size > 16 {
            return Err(missing());
        }
        self.evaluated_scalar(row, usize::try_from(layout.size).map_err(|_| missing())?).map_err(|error| {
            self.failure = Some(error);
            missing()
        })
    }

    fn constant_address<B: Allocator + Clone, S: Sink<B>>(
        &mut self,
        builder: &mut Builder<B, S>,
        constant: ConstId,
    ) -> Result<Ssa, StageBError> {
        let body = self.body.view();
        let missing = || StageBError::MissingConstantData { constant };
        let row = *body.consts.get(constant.index()).ok_or_else(missing)?;
        if let ConstKind::StaticAddr(id) = row.kind {
            let flags = body.refs.get(id.index()).ok_or_else(missing)?.flags;
            if flags & ref_flags::IS_THREAD_LOCAL != 0 {
                let item = *self.air_refs.get(id.index()).ok_or_else(missing)?;
                let hash = crate::instance::hash_item_key(item);
                let existing = self.thread_local_slots.find_by(&self.thread_locals, hash, |&key| key == item);
                let place = u32::try_from(existing.unwrap_or(self.thread_locals.len())).map_err(|_| missing())?;
                if existing.is_none() {
                    let new_idx = self.thread_locals.len();
                    self.thread_locals.push(item);
                    self.thread_local_slots.record_push(&self.thread_locals, new_idx, hash, |&key| {
                        crate::instance::hash_item_key(key)
                    });
                }
                let reference = builder.reference(RefKind::Tls, place);
                return Ok(builder.tls_addr(reference));
            }
        }
        self.emit_const_address(builder, constant, row)
    }

    fn asm_vector_type(&mut self, ty: AirTy) -> Result<Ty, StageBError> {
        let error = || StageBError::Layout { ty };
        let ground = self.ground_ty(ty).ok_or_else(error)?;
        let lanes = self.layouts.lanes(ground, &mut self.layout_cx).map_err(|cause| {
            self.failure = Some(crate::shims::layout_error(cause));
            error()
        })?
            .ok_or_else(error)?;
        let elem = crate::intrinsics::lir(lanes.elem).0.elem();
        Ty::vector(elem, u32::try_from(lanes.count).map_err(|_| error())?).ok_or_else(error)
    }

    fn inline_asm<B: Allocator + Clone, S: Sink<B>>(
        &mut self,
        builder: &mut blaze_lir::Builder<B, S>,
        asm: StageBAsm<'_>,
    ) -> Result<blaze_lir::Value, StageBError> {
        let StageBAsm { tables, descriptor, arch, inputs, outputs, statement, has_next, unwind } = asm;
        let unsupported = |operation| StageBError::Unsupported { statement, operation };
        let row = *tables
            .asms
            .get(u32_to_usize(descriptor))
            .ok_or_else(|| unsupported("inline assembly without a descriptor"))?;
        if row.options & AsmRec::MAY_UNWIND != 0 || unwind != Unwind::Unreachable {
            return Err(unsupported("inline assembly with an unwind edge"));
        }
        if (row.options & AsmRec::NORETURN != 0) == has_next {
            return Err(unsupported("inline assembly with inconsistent noreturn control flow"));
        }
        let scratch = self.layout_cx.scratch;
        let text = |first: u32, len: u32, operation: &'static str| {
            let bytes = asm_rows(tables.asm_text, first, len).ok_or_else(|| unsupported(operation))?;
            core::str::from_utf8(bytes)
                .map_err(|cause| StageBError::InvalidUtf8 { statement, operation, cause })
        };
        let template = asm_rows(tables.asm_pieces, row.pieces_first, row.pieces_len)
            .ok_or_else(|| unsupported("inline assembly template range"))?;
        let mut constants = scratch_vec(CapVec::new(), scratch);
        for piece in template.iter().filter(|piece| piece.kind == ASM_CONST_PIECE) {
            let bits = self.scalar_constant(ConstId(piece.a))?;
            let decimal = asm_decimal(bits, piece.b).ok_or_else(|| unsupported("inline assembly constant format"))?;
            with alloc = scratch { constants.push(decimal); }
        }
        let mut constants = constants.iter();
        let mut pieces = scratch_vec(CapVec::new(), scratch);
        for &piece in template {
            let piece = match piece.kind {
                AsmPieceRec::TEXT => AsmPiece::Text(
                    text(piece.a, piece.b, "inline assembly template text")?,
                ),
                ASM_CONST_PIECE => {
                    let (bytes, start) = constants.next().ok_or_else(|| unsupported("inline assembly constant"))?;
                    AsmPiece::Text(core::str::from_utf8(bytes.get(*start..).ok_or_else(|| unsupported("inline assembly constant offset"))?)
                        .map_err(|cause| StageBError::InvalidUtf8 {
                            statement, operation: "inline assembly constant text", cause,
                        })?)
                }
                AsmPieceRec::OPERAND if piece.a < row.operands_len => AsmPiece::Operand {
                    index: piece.a,
                    modifier: if piece.b == 0 {
                        None
                    } else {
                        Some(
                            char::from_u32(piece.b)
                                .ok_or_else(|| unsupported("inline assembly modifier"))?,
                        )
                    },
                },
                AsmPieceRec::OPERAND | 3.. => return Err(unsupported("inline assembly template operand")),
            };
            with alloc = scratch { pieces.push(piece); }
        }
        let mut operands = scratch_vec(CapVec::new(), scratch);
        let mut members = scratch_vec(CapVec::new(), scratch);
        let mut input_types = inputs.iter().map(|&value| builder.ty(value));
        let mut output_types = outputs.iter().copied();
        let x86_64 = arch == AsmArch::X86_64;
        for &operand in asm_rows(tables.asm_operands, row.operands_first, row.operands_len)
            .ok_or_else(|| unsupported("inline assembly operand descriptor range"))?
        {
            let kind = AsmOperandKind::from_byte(operand.kind)
                .filter(|kind| *kind != AsmOperandKind::Label)
                .ok_or_else(|| unsupported("inline assembly operand kind"))?;
            let reg_kind = match operand.class {
                0 => RegKind::Reg,
                1 => RegKind::Class,
                2.. => return Err(unsupported("inline assembly register kind")),
            };
            let reg = text(operand.reg_first, operand.reg_len, "inline assembly register")?;
            let input = if kind.takes() {
                Some(input_types.next().ok_or_else(|| unsupported("inline assembly input count"))?)
            } else { None };
            if kind.gives() {
                let dest = output_types.next().ok_or_else(|| unsupported("inline assembly output count"))?;
                let ty = match dest.or(input) {
                    Some(ty) => ty,
                    None => match crate::asm_discard::discarded(x86_64, reg, reg_kind) {
                        Some(crate::asm_discard::Discarded::Word) => Ty::I64,
                        Some(crate::asm_discard::Discarded::Vector) => Ty::vector(blaze_lir::Scalar::I64, 2)
                            .ok_or_else(|| unsupported("inline assembly discarded vector type"))?,
                        None => return Err(unsupported("inline assembly discarded register")),
                    },
                };
                with alloc = scratch { members.push(ty); }
            }
            let operand = AsmOperand {
                kind,
                reg_kind,
                reg,
                aux: operand.aux,
            };
            with alloc = scratch { operands.push(operand); }
        }
        if input_types.next().is_some() || output_types.next().is_some() {
            return Err(unsupported("inline assembly operand count"));
        }
        for operand in operands.iter_mut().filter(|operand| operand.kind == AsmOperandKind::Sym) {
            let reference = tables.refs.get(u32_to_usize(operand.aux))
                .ok_or_else(|| unsupported("inline assembly symbol reference"))?;
            let place = u32_to_usize(reference.place);
            operand.aux = match RefKind::from_word(reference.kind) {
                Some(RefKind::Func) => {
                    let Some(CalleeTarget::Direct(instance)) = self.callees.get(place).copied() else {
                        return Err(unsupported("inline assembly function symbol"));
                    };
                    let reference = self.reference(instance).map_err(|error| {
                        self.failure = Some(error);
                        unsupported("inline assembly function reference")
                    })?;
                    builder.reference(RefKind::Func, reference).0
                }
                Some(RefKind::Static) => {
                    return Err(unsupported("inline assembly `sym` targeting a static"));
                }
                Some(RefKind::Tls | RefKind::Data | RefKind::Vtable) | None =>
                    return Err(unsupported("inline assembly symbol kind")),
            };
        }
        let clobbers = text(row.clobbers_first, row.clobbers_len, "inline assembly clobber list")?;
        let id = builder.asm_block(&pieces, &operands, row.options, clobbers);
        let ty = match members.as_slice() {
            [] => Ty::NONE,
            &[one] => one,
            many => builder.compound(many),
        };
        Ok(builder.asm(id, ty, inputs))
    }

    fn va_start<B: Allocator + Clone, S: Sink<B>>(
        &mut self,
        builder: &mut blaze_lir::Builder<B, S>,
        ty: AirTy,
        dest: Option<blaze_lir::Value>,
    ) -> Result<Option<blaze_lir::Value>, StageBError> {
        use blaze_lir::builder::{MemAttrs, Param, Variadic};
        let id = self.layout_id(ty)?;
        let layout = *self.layouts.get(id);
        let abi = intrinsics::va_list_abi(layout).ok_or(StageBError::Layout { ty })?;
        match abi.place_start() {
            None => {
                let sig = builder.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
                let id = builder.intrinsic("blaze.va_start", sig);
                let value = builder.target_intrinsic(id, &[]);
                if let Some(dest) = dest {
                    builder.store(blaze_lir::Flags::NONE, value, dest, 0, MemAttrs::aligned(layout.align));
                    Ok(None)
                } else {
                    Ok(Some(value))
                }
            }
            Some(name) => {
                let dest = dest.ok_or(StageBError::Layout { ty })?;
                let sig = builder.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
                let id = builder.intrinsic(name, sig);
                builder.target_intrinsic(id, &[dest]);
                Ok(None)
            }
        }
    }

    fn intrinsic<B: Allocator + Clone, S: Sink<B>>(
        &mut self,
        builder: &mut blaze_lir::Builder<B, S>,
        request: StageBIntrinsic<'_>,
    ) -> Result<IntrinsicResult, StageBError> {
        if let Some(transport) = self.transport.as_ref().filter(|transport| transport.handles(request.callee)) {
            return transport.emit(builder, request, self.body.view());
        }
        let refuse = |operation| StageBError::Unsupported { statement: request.statement, operation };
        let body = self.body;
        let Some(Callee::Intrinsic { item, args }) = body.view().callees.get(request.callee.index()).copied() else {
            return Err(refuse("an AIR intrinsic call without an intrinsic callee"));
        };
        let item = *self.air_refs.get(item.index()).ok_or_else(|| refuse("an AIR intrinsic without an item"))?;
        let which = match self.adts.intrinsic(item) {
            Some(crate::Intrinsic::Table(which)) => which,
            Some(crate::Intrinsic::Target(target)) => return self.target_intrinsic(builder, target, request),
            None => return Err(refuse("an AIR intrinsic without an intrinsic table entry")),
        };
        if which == Which::CallerLocation {
            let value = match request.inherited {
                Some(value) => value,
                None => self.caller_location_at(builder, request.statement)?,
            };
            return Ok(IntrinsicResult::Value(IntrinsicValue::Scalar(value)));
        }
        if which == Which::CatchUnwind {
            let unwind = self.adts.panic() != crate::Panic::Abort;
            if unwind && self.coroutine.is_some() {
                return Err(refuse("catch_unwind in a coroutine with unwind enabled"));
            }
            let result = request.result
                .ok_or_else(|| refuse("catch_unwind without a result type"))?;
            let id = self.layout_id(result)?;
            let result = match self.storage(id, result)?.kind {
                LayoutKind::Scalar(result @ (Ty::I1 | Ty::I32)) => result,
                LayoutKind::Scalar(_) | LayoutKind::WidePointer(_) | LayoutKind::Unsized { .. }
                | LayoutKind::Aggregate | LayoutKind::Array { .. } | LayoutKind::Enum(_)
                | LayoutKind::FlatEnum { .. } | LayoutKind::Closure { .. } =>
                    return Err(refuse("catch_unwind with an invalid result type")),
            };
            return request.catch_unwind(builder, unwind, result);
        }

        let mut type_args = body.tys().list(args)
            .ok_or_else(|| refuse("an AIR intrinsic's generic arguments past the type table"))?;
        let scratch = self.layout_cx.scratch;
        let mut generics = with alloc = scratch {
            scratch_vec(CapVec::with_capacity(type_args.len()), scratch)
        };
        let first = type_args.next();
        if let Some(check) = intrinsics::validity::Check::of(which) {
            let Some(ty) = first.filter(|_| type_args.len() == 0 && request.inputs.is_empty()) else {
                return Err(refuse("a validity assertion requires one type argument and no operands"));
            };
            let ground = self.ground_ty(ty).ok_or(StageBError::Layout { ty })?;
            let permitted = intrinsics::validity::permits(check, ground, &mut self.layouts, &mut self.layout_cx)
                .map_err(|error| {
                    self.failure = Some(crate::shims::layout_error(error));
                    StageBError::Layout { ty }
                })?;
            if permitted {
                return Ok(IntrinsicResult::Value(IntrinsicValue::None));
            }
            let names = self.adts.type_names().ok_or_else(|| refuse("a validity assertion without type names"))?;
            let name = crate::type_name::type_name_text(self.layout_cx.ground.view(), ground, names, self.layouts.alloc())
                .map_err(|error| refuse(error.what()))?;
            let (before, after) = check.message();
            let mut message = scratch_vec(CapVec::new(), scratch);
            for part in [before, name.as_str(), after] {
                with alloc = scratch { message.extend_from_slice(part.as_bytes()); }
            }
            let target = self.lang_target("panic_nounwind", List::EMPTY).map_err(|error| {
                self.failure = Some(error);
                refuse("a validity assertion without panic_nounwind")
            })?;
            let word = builder.usize_ty();
            let bytes = builder.ptr_bits() / 8;
            let align = u8::try_from(bytes.trailing_zeros()).map_err(|_| refuse("pointer alignment"))?;
            let data = builder.data(&message, 0, &[]);
            let data = builder.data_addr(data);
            let len = builder.iconst(word, message.len().widen_to::<u128>());
            let slot = builder.slot(bytes * 2, align, blaze_lir::func::SlotKind::Temp);
            let arg = builder.slot_addr(slot);
            builder.store(Flags::NONE, data, arg, 0, MemAttrs::aligned(align));
            builder.store(Flags::NONE, len, arg, i32::try_from(bytes).map_err(|_| refuse("pointer size"))?, MemAttrs::aligned(align));
            let mut values = [arg; 2];
            let [_, caller] = &mut values;
            let count = if target.tracks_caller {
                *caller = match request.inherited {
                    Some(value) => value,
                    None => self.caller_location_at(builder, request.statement)?,
                };
                2
            } else {
                1
            };
            let sig = builder.sig(target.conv, Variadic::No, [Param::of(Ty::PTR); 2].get(..count).ok_or_else(|| refuse("panic parameter count"))?, &[]);
            let reference = builder.reference(RefKind::Func, target.reference);
            builder.call(Flags::NONE, reference, sig, values.get(..count).ok_or_else(|| refuse("panic argument count"))?);
            builder.unreachable();
            return Ok(IntrinsicResult::Diverges);
        }
        for arg in first.into_iter().chain(type_args) {
            let ground = self.ground_ty(arg).ok_or(StageBError::Layout { ty: arg })?;
            let view = self.layout_cx.ground.view();
            let mut invalid_type = |cause| {
                self.failure = Some(BuildError::Erasure(cause));
                StageBError::Layout { ty: arg }
            };
            let arg = match view.node(ground).map_err(&mut invalid_type)? {
                PNode::ConstValue { ty, bits } => match view.node(ty).map_err(invalid_type)? {
                    PNode::Bool | PNode::Int(_) | PNode::Uint(_) | PNode::Char => GenericArg::Const(bits),
                    PNode::Adt(..) => {
                        let variant = u32::try_from(bits).map_err(|_| refuse("an intrinsic enum const argument beyond the variant table"))?;
                        let id = self.layouts.of(ty, &mut self.layout_cx).map_err(|error| {
                            self.failure = Some(crate::shims::layout_error(error));
                            StageBError::Layout { ty: arg }
                        })?;
                        let discriminant = self.layouts.discriminant(id, variant)
                            .ok_or_else(|| refuse("an intrinsic const argument without an enum discriminant"))?;
                        GenericArg::Const(u128::from_ne_bytes(discriminant.to_ne_bytes()))
                    }
                    PNode::Float(_) | PNode::Str | PNode::Never | PNode::Tuple(_) | PNode::Record(..)
                    | PNode::Union(_) | PNode::Ref(..) | PNode::OutRef(_)
                    | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(_)
                    | PNode::Pat(..) | PNode::FnDef(..) | PNode::FnPtr(..)
                    | PNode::Closure { .. } | PNode::Future(..)
                    | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Alias { .. }
                    | PNode::Opaque(..) | PNode::Infer | PNode::Error
                    | PNode::ConstValue { .. } | PNode::ConstParam(_)
                    | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. }
                    | PNode::ExAuto(_) | PNode::Foreign(_) => {
                        return Err(refuse("an intrinsic const argument outside integers, bool, char and enums"));
                    }
                },
                PNode::ConstParam(_) => return Err(refuse("an ungrounded intrinsic const argument")),
                PNode::Foreign(item) if which == Which::NeedsDrop
                    && crate::vtable::witness_byval_param_index(item).is_some() =>
                {
                    return Err(refuse("needs_drop requires a concrete type"));
                }
                PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str
                | PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_)
                | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..)
                | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
                | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Alias { .. }
                | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::Dynamic(_)
                | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_)
                | PNode::Foreign(_) => GenericArg::Ty(ground),
            };
            with alloc = scratch { generics.push(arg); }
        }

        let mut args = with alloc = scratch {
            scratch_vec(CapVec::with_capacity(request.inputs.len()), scratch)
        };
        let mut va_list = VaListAbi::Ptr;
        for (i, &(ty, value)) in request.inputs.iter().enumerate() {
            let layout = self.layout_id(ty)?;
            let layout = *self.layouts.get(layout);
            if i == 0 && which == Which::VaArg {
                let PNode::Ref(_, pointee) = self.layout_cx.ground.view().node(layout.ty)
                    .map_err(|cause| {
                        self.failure = Some(BuildError::Erasure(cause));
                        StageBError::Layout { ty }
                    })? else {
                    return Err(refuse("a va_arg receiver other than &mut VaList"));
                };
                let id = self.layouts.of(pointee, &mut self.layout_cx).map_err(|error| {
                    self.failure = Some(crate::shims::layout_error(error));
                    StageBError::Layout { ty }
                })?;
                va_list = intrinsics::va_list_abi(*self.layouts.get(id))
                    .ok_or_else(|| refuse("an unsupported VaList layout"))?;
            }
            let arg = match value {
                IntrinsicValue::None => Arg::None,
                IntrinsicValue::Scalar(value) if builder.ty(value) == Ty::I1 => {
                    Arg::Scalar(intrinsics::resize_in(builder, value, Ty::I8, false))
                }
                IntrinsicValue::Scalar(value) => Arg::Scalar(value),
                IntrinsicValue::At(address) => match layout.scalar {
                    Some(scalar) => Arg::Scalar(builder.load(
                        intrinsics::lir(scalar.prim).0, blaze_lir::Flags::NONE, address, 0,
                        blaze_lir::builder::MemAttrs::aligned(layout.align),
                    )),
                    None => Arg::Place(address),
                },
            };
            with alloc = scratch { args.push(arg); }
        }

        let ret = match request.result {
            Some(ty) => self.ground_ty(ty).ok_or(StageBError::Layout { ty })?,
            None => self.layout_cx.ground.intern(if request.diverges { PNode::Never } else { PNode::Tuple(List::EMPTY) })
                .map_err(|cause| {
                    self.failure = Some(BuildError::Erasure(cause));
                    refuse("an intrinsic result outside the ground type table")
                })?,
        };
        let call = Call { which, generics: &generics, args: &args, ret, site: None };
        let answer = if let (Which::NeedsDrop, Some(ty)) = (which, first) {
            match self.air_needs_drop(ty) {
                NeedsDrop::Yes | NeedsDrop::DropWithBumpElidable => true,
                NeedsDrop::No => false,
                NeedsDrop::MaybePoly => return Err(refuse("needs_drop requires a concrete type")),
            }
        } else {
            false
        };
        let adts = self.adts;
        let mut cx = IntrinsicCx {
            layouts: &mut self.layouts,
            cx: &mut self.layout_cx,
            needs_drop: &|_| answer,
            ub_checks: adts.ub_checks(),
            overflow_checks: adts.overflow_checks(),
            va_list,
        };
        let out = intrinsics::build(builder, &call, &mut cx).map_err(|error| match error {
            IntrinsicError::Shape { why, .. } | IntrinsicError::Unsupported { why, .. } => refuse(why),
            IntrinsicError::Layout(error) => {
                self.failure = Some(crate::shims::layout_error(error));
                refuse("intrinsic layout")
            }
        })?;
        Ok(match out {
            Out::None => IntrinsicResult::Value(IntrinsicValue::None),
            Out::Scalar(value) => IntrinsicResult::Value(IntrinsicValue::Scalar(value)),
            Out::At(addr) => IntrinsicResult::Value(IntrinsicValue::At(addr)),
            Out::Diverges => IntrinsicResult::Diverges,
            Out::Pair(a, b) => {
                let ty = request.result.ok_or_else(|| refuse("an intrinsic pair without a result type"))?;
                let id = self.layout_id(ty)?;
                let first = self.layouts.field_offset(id, 0).ok_or(StageBError::Layout { ty })?;
                let second = self.layouts.field_offset(id, 1).ok_or(StageBError::Layout { ty })?;
                IntrinsicResult::Pair([(first, a), (second, b)])
            }
        })
    }

    fn storage_layout(&mut self, ty: AirTy, _: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
        if let Some(layout) = self.transport.as_ref().and_then(|transport| transport.layout(ty)) {
            return Ok(layout);
        }
        let id = self.layout_id(ty)?;
        self.storage(id, ty)
    }

    fn box_pointer_offset(&mut self, ty: AirTy) -> Result<u64, StageBError> {
        let ground = self.ground_ty(ty).ok_or(StageBError::Layout { ty })?;
        self.ground_box_pointer_offset(ground, ty)
    }

    fn dynamic_receiver_plan(&mut self, ty: AirTy) -> Result<DynamicReceiverPlan<'_>, StageBError> {
        let error = || StageBError::Layout { ty };
        let ground = self.ground_ty(ty).ok_or_else(error)?;
        let (wide_pointer_offset, indirect) = self.dynamic_receiver_layout(ground).map_err(|why| {
            self.failure = Some(why);
            error()
        })?;
        let copies = if indirect.is_some() { self.work.0.unsize_copies.as_slice() } else { &[] };
        Ok(DynamicReceiverPlan { wide_pointer_offset, indirect, copies })
    }

    fn dyn_tail_offset<B: Allocator + Clone, S: Sink<B>>(
        &mut self, builder: &mut Builder<B, S>, ty: AirTy, vtable: Ssa,
    ) -> Result<Ssa, StageBError> {
        Ok(crate::dyn_tail::tail_offset(builder, self.dyn_tail(ty)?, vtable))
    }

    fn field_at(
        &mut self, ty: AirTy, variant: Option<u32>, index: u32, _: &PortableTys,
    ) -> Result<Option<FieldAt>, StageBError> {
        let id = self.layout_id(ty)?;
        let row = *self.layouts.get(id);
        let storage = self.storage(id, ty)?;
        let portable = self.body.tys().get(ty).ok_or(StageBError::Layout { ty })?;
        if matches!(storage.kind, LayoutKind::WidePointer(_))
            || matches!(portable, PortableTy::Slice(_) | PortableTy::Str | PortableTy::DynTrait(_))
        {
            return Ok(None);
        }
        let (field_owner, enum_decl) = self.unwrap_field_owner(row.ty);
        let (field_id, selected, len) = match row.variants {
            Variants::Multiple { encoding, .. } => {
                if encoding == TagEncoding::TbiTopByte {
                    return Err(StageBError::Layout { ty });
                }
                let Some(v) = variant else { return Ok(None); };
                let variant_id = self.layouts.variant(id, v).ok_or(StageBError::Layout { ty })?;
                let len = match self.layouts.get(variant_id).fields {
                    Fields::Struct { len, .. } => len,
                    Fields::Primitive => return Ok(None),
                    Fields::Array { .. } | Fields::Union { .. } => return Err(StageBError::Layout { ty }),
                };
                (variant_id, v, len)
            }
            Variants::Single { index: single } => {
                if self.layouts.discriminant(id, single).is_some() {
                    let Some(v) = variant else { return Ok(None); };
                    if v != single { return Err(StageBError::Layout { ty }); }
                }
                match row.fields {
                    Fields::Primitive => return Ok(None),
                    Fields::Array { elem, stride, count } => {
                        if !self.is_array_literal(ty) || u64::from(index) >= count {
                            return Ok(None);
                        }
                        let elem = self.ground_to_air.get(self.layouts.get(elem).ty);
                        let field = FieldLayout::byte(elem, u64::from(index) * stride);
                        return Ok(Some(FieldAt { field, container_size: storage.size }));
                    }
                    Fields::Struct { len, .. } | Fields::Union { count: len } => {
                        if matches!(portable, PortableTy::SharedRef(_) | PortableTy::MutRef(_)
                            | PortableTy::OutRef(_) | PortableTy::RawConst(_) | PortableTy::RawMut(_))
                        {
                            return Ok(None);
                        }
                        (id, single, len)
                    }
                }
            }
        };
        let start = match enum_decl {
            Some(adt) => u32_to_usize(adt.variants.get(u32_to_usize(selected))
                .ok_or(StageBError::Layout { ty })?.fields.start),
            // Structural unions are the only non-ADT multi-variant layouts.
            // Each variant contributes exactly one member to the flat list.
            None if matches!(row.variants, Variants::Multiple { .. })
                || matches!(portable, PortableTy::Union(_)) => u32_to_usize(selected),
            None => 0,
        };
        if index >= len { return Ok(None); }
        let flat = start.checked_add(u32_to_usize(index)).ok_or(StageBError::Layout { ty })?;
        self.single_field_at(field_id, field_owner, flat, index, ty, storage.size)
    }

    fn single_enum_variant(&mut self, ty: AirTy, _: &PortableTys) -> Result<Option<u32>, StageBError> {
        let id = self.layout_id(ty)?;
        let row = *self.layouts.get(id);
        let storage = self.storage(id, ty)?;
        let portable = self.body.tys().get(ty).ok_or(StageBError::Layout { ty })?;
        if matches!(storage.kind, LayoutKind::WidePointer(_))
            || matches!(portable, PortableTy::Slice(_) | PortableTy::Str | PortableTy::DynTrait(_))
        {
            return Ok(None);
        }
        match row.variants {
            Variants::Multiple { encoding: TagEncoding::TbiTopByte, .. } => Err(StageBError::Layout { ty }),
            Variants::Multiple { .. } => Ok(None),
            Variants::Single { index } => {
                if matches!(row.fields, Fields::Struct { .. } | Fields::Union { .. })
                    && !matches!(
                        portable,
                        PortableTy::SharedRef(_)
                            | PortableTy::MutRef(_)
                            | PortableTy::OutRef(_)
                            | PortableTy::RawConst(_)
                            | PortableTy::RawMut(_)
                    )
                {
                    let (_, enum_decl) = self.unwrap_field_owner(row.ty);
                    let variant = usize::try_from(index).map_err(|_| StageBError::Layout { ty })?;
                    if enum_decl.map_or(false, |adt| adt.variants.get(variant).is_none()) {
                        return Err(StageBError::Layout { ty });
                    }
                }
                Ok(self.layouts.discriminant(id, index).map(|_| index))
            }
        }
    }

    fn layout_of(&mut self, ty: AirTy, _: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
        let id = self.layout_id(ty)?;
        let row = *self.layouts.get(id);
        let storage = self.storage(id, ty)?;
        let portable = self.body.tys().get(ty).ok_or(StageBError::Layout { ty })?;
        if matches!(storage.kind, LayoutKind::WidePointer(_))
            || matches!(portable, PortableTy::Slice(_) | PortableTy::Str | PortableTy::DynTrait(_))
        {
            return Ok(storage);
        }
        self.work.0.fields.clear();
        self.work.0.field_types.clear();
        self.work.0.variants.clear();
        self.work.0.tags.clear();
        self.work.0.discriminants.clear();
        let (field_owner, enum_decl) = self.unwrap_field_owner(row.ty);
        let kind = match row.variants {
            Variants::Multiple { tag, tag_offset, encoding, count, .. } => {
                if encoding == TagEncoding::TbiTopByte {
                    return Err(StageBError::Layout { ty });
                }
                with alloc = self.layout_cx.scratch {
                    self.layouts.field_types(field_owner, &mut self.layout_cx, &mut self.work.0.field_types)
                }
                    .map_err(|error| {
                        self.failure = Some(crate::shims::layout_error(error));
                        StageBError::Layout { ty }
                    })?;
                let mut first = 0;
                for variant in 0..count {
                    let variant_id =
                        self.layouts.variant(id, variant).ok_or(StageBError::Layout { ty })?;
                    let len = match self.layouts.get(variant_id).fields {
                        Fields::Struct { len, .. } => len,
                        Fields::Primitive => 0,
                        Fields::Array { .. } | Fields::Union { .. } => return Err(StageBError::Layout { ty }),
                    };
                    let field_start = match enum_decl {
                        Some(adt) => u32_to_usize(adt.variants.get(u32_to_usize(variant))
                            .ok_or(StageBError::Layout { ty })?.fields.start),
                        None => first,
                    };
                    let start = self.work.0.fields.len();
                    self.field_rows(variant_id, field_start, u32_to_usize(len), ty)?;
                    let end = self.work.0.fields.len();
                    with alloc = self.layout_cx.scratch { self.work.0.variants.push(start..end); }
                    first += u32_to_usize(len);
                    let logical =
                        self.layouts.discriminant(id, variant).ok_or(StageBError::Layout { ty })?;
                    with alloc = self.layout_cx.scratch { self.work.0.discriminants.push(u128::from_ne_bytes(logical.to_ne_bytes())); }
                    let bits = match (encoding, self.layouts.tag_write(id, variant)) {
                        (_, Some(write)) => write.value,
                        // The data variant and absent variants outside the niche interval have no tag.
                        (TagEncoding::Niche { .. }, None) => 0,
                        (TagEncoding::Direct | TagEncoding::TbiTopByte, None) => {
                            return Err(StageBError::Layout { ty });
                        }
                    };
                    with alloc = self.layout_cx.scratch { self.work.0.tags.push(bits); }
                }
                let (tag_ty, signed) = crate::intrinsics::lir(tag.prim);
                let tag = match encoding {
                    TagEncoding::Direct => EnumTag::Explicit {
                        offset: tag_offset,
                        ty: tag_ty,
                        signed,
                        values: &self.work.0.tags,
                    },
                    TagEncoding::Niche { untagged, first, last, .. } => EnumTag::Niche {
                        offset: tag_offset,
                        ty: tag_ty,
                        data_variant: untagged,
                        first_tagged: first,
                        last_tagged: last,
                        values: &self.work.0.tags,
                        discriminants: &self.work.0.discriminants,
                    },
                    TagEncoding::TbiTopByte => return Err(StageBError::Layout { ty }),
                };
                LayoutKind::FlatEnum { tag, variants: &self.work.0.variants }
            }
            Variants::Single { index } => {
                match row.fields {
                    Fields::Primitive => {}
                    Fields::Array { elem, stride, count } => {
                        // Only array literals need one field row per element.
                        if self.is_array_literal(ty) {
                            let elem = self.layouts.get(elem).ty;
                            let field = self.ground_to_air.get(elem);
                            // A literal supplies one AIR operand per element, even for ZSTs
                            // whose array length has no bound from the storage size.
                            let reserve = usize::try_from(count).map_err(|_| StageBError::Layout { ty })?;
                            if reserve > self.body.view().operands.len() {
                                return Err(StageBError::Layout { ty });
                            }
                            with alloc = self.layout_cx.scratch { self.work.0.fields.try_reserve(reserve) }
                                .map_err(|cause| StageBError::LayoutAllocation { ty, cause })?;
                            for index in 0..count {
                                with alloc = self.layout_cx.scratch { self.work.0.fields.push(FieldLayout::byte(field, index * stride)); }
                            }
                        }
                    }
                    Fields::Struct { len, .. } | Fields::Union { count: len } if !matches!(
                        portable,
                        PortableTy::SharedRef(_)
                            | PortableTy::MutRef(_)
                            | PortableTy::OutRef(_)
                            | PortableTy::RawConst(_)
                            | PortableTy::RawMut(_)
                    ) => {
                        with alloc = self.layout_cx.scratch {
                            self.layouts.field_types(field_owner, &mut self.layout_cx, &mut self.work.0.field_types)
                        }
                            .map_err(|error| {
                                self.failure = Some(crate::shims::layout_error(error));
                                StageBError::Layout { ty }
                            })?;
                        let field_start = match enum_decl {
                            Some(adt) => u32_to_usize(adt.variants.get(u32_to_usize(index))
                                .ok_or(StageBError::Layout { ty })?.fields.start),
                            None if matches!(portable, PortableTy::Union(_)) => u32_to_usize(index),
                            None => 0,
                        };
                        self.field_rows(id, field_start, u32_to_usize(len), ty)?;
                    }
                    Fields::Struct { .. } | Fields::Union { .. } => {}
                }
                match self.layouts.discriminant(id, index) {
                    Some(discriminant) => LayoutKind::FlatEnum {
                        tag: EnumTag::Single { variant: index, discriminant: u128::from_ne_bytes(discriminant.to_ne_bytes()) },
                        variants: &[],
                    },
                    None => storage.kind,
                }
            }
        };
        Ok(TypeLayout { kind, fields: &self.work.0.fields, ..storage })
    }

    fn needs_drop(&mut self, ty: AirTy, _: &PortableTys) -> NeedsDrop {
        self.air_needs_drop(ty)
    }

    fn witness_for(&mut self, callee: CalleeId, _: &PortableTys) -> WitnessPlan {
        match self.callees.get(callee.index()).copied() {
            Some(CalleeTarget::Direct(instance)) => {
                match self.dynamic_method(instance) {
                    Ok(Some(plan)) => return plan,
                    Ok(None) => {}
                    Err(error) => {
                        self.failure = Some(error);
                        return WitnessPlan::Unavailable;
                    }
                }
                WitnessPlan::Monomorphic {
                    reference: match self.reference(instance) {
                        Ok(reference) => reference,
                        Err(error) => {
                            self.failure = Some(error);
                            return WitnessPlan::Unavailable;
                        }
                    },
                    pass_witnesses: false,
                    conv: Conv::C,
                }
            }
            Some(CalleeTarget::Indirect) => WitnessPlan::Indirect { conv: Conv::C },
            Some(CalleeTarget::WitnessSlot { slot, .. }) => {
                match crate::vtable::PolyWitness::method_offset(slot).and_then(|offset| {
                    u32::try_from(offset).map_err(|_| BuildError::Malformed { what: "negative witness method offset" })
                }) {
                    Ok(offset) => WitnessPlan::ErasedMethod {
                        method_offset: offset,
                        conv: Conv::C,
                    },
                    Err(error) => {
                        self.failure = Some(error);
                        WitnessPlan::Unavailable
                    }
                }
            }
            None => WitnessPlan::Unavailable,
        }
    }

    fn coroutine_layout(
        &mut self,
        ty: AirTy,
        _: &PortableTys,
    ) -> Result<CoroutinePlan, StageBError> {
        self.coroutine
            .filter(|row| row.ty == ty)
            .map(|row| row.plan)
            .ok_or(StageBError::CoroutineLayout)
    }

    fn coroutine_tag(
        &mut self,
        ty: AirTy,
        _: &PortableTys,
    ) -> Result<Option<(u32, Ty)>, StageBError> {
        let ground = self.ground_ty(ty).ok_or(StageBError::Layout { ty })?;
        let view = self.layout_cx.ground.view();
        let Some(of) = crate::coroutine_of(view, ground) else {
            return Ok(None);
        };
        let args = view.list(of.owner_args).map_err(|cause| {
            self.failure = Some(BuildError::Erasure(cause));
            StageBError::Layout { ty }
        })?;
        match self.adts.facts().coroutine_state(of.owner, of.ordinal, args, view) {
            Ok(Some(state)) => Ok(Some((state.tag_offset, state.tag_ty))),
            Ok(None) => {
                self.failure = Some(BuildError::UnsupportedSig {
                    what: "a coroutine whose state the world did not answer",
                });
                Err(StageBError::CoroutineLayout)
            }
            Err(missing) => {
                self.failure = Some(crate::shims::layout_error(crate::layout::LayoutError {
                    ty: ground,
                    why: crate::layout::Refusal::Missing(missing),
                }));
                Err(StageBError::CoroutineLayout)
            }
        }
    }

    fn coroutine_slot_offset(&mut self, local: Local) -> Option<u32> {
        self.coroutine_slots?.local_offsets.get(local.index()).copied().flatten()
    }

    fn coroutine_drop_flag_offset(&mut self, place: PlaceId) -> Option<u32> {
        let slots = self.coroutine_slots?;
        if let Some(offset) = slots.flag_offsets.get(place.index()).copied().flatten() {
            return Some(offset);
        }
        let base = slots.rest_bases.get(place.index()).copied().flatten()?;
        if let Some((_, next)) = self.work.0.rest_cursors.iter_mut().find(|row| row.0 == base) {
            if *next >= crate::coroutine_state::REST_BYTES {
                return None;
            }
            let offset = base + *next;
            *next += 1;
            Some(offset)
        } else {
            with alloc = self.layout_cx.scratch { self.work.0.rest_cursors.push((base, 1)); }
            Some(base)
        }
    }

    fn note_local_slot(&mut self, local: Local, slot: SlotId) {
        if self.coroutine.is_some() {
            with alloc = self.layout_cx.scratch { self.work.0.local_slots.push((slot.0, local)); }
        }
    }

    fn drop_state(&mut self, statement: u32) -> Result<DropState<'_>, StageBError> {
        self.drops.state(statement)
    }

    fn drop_flags(&self) -> DropFlags<'_> {
        let mut flags = self.drops.flags();
        if !self.work.0.split_flags.is_empty() {
            flags.affected = &self.work.0.split_flags;
        }
        flags
    }

    fn drop_target(
        &mut self,
        ty: AirTy,
        context: Option<AirTy>,
        _: &PortableTys,
    ) -> Result<DropTarget, StageBError> {
        let ground = self.ground_ty(ty).ok_or(StageBError::MissingDropTarget { ty })?;
        if let Some(context) = context {
            let context_ground =
                self.ground_ty(context).ok_or(StageBError::MissingDropTarget { ty })?;
            let target = self.adts.drop_with_impl(ground, context_ground, self.layout_cx.ground)
                .and_then(|instance| {
                    let abi = self.item_abi(instance.item)?;
                    if abi.c_abi || abi.variadic.is_some() {
                        return Err(BuildError::UnsupportedSig { what: "a non-Rust DropWith implementation" });
                    }
                    let reference = self.reference(instance)?;
                    let tracks_caller = self.reference_tracks_caller(reference)?;
                    Ok(DropTarget { reference, conv: abi.conv, tracks_caller })
                });
            return target.map_err(|error| {
                self.failure = Some(error);
                StageBError::MissingDropTarget { ty }
            });
        }
        self.drop_in_place_target(ground).map_err(|error| {
            self.failure = Some(error);
            StageBError::MissingDropTarget { ty }
        })
    }

    fn untouched_drop_call(
        &mut self, ty: AirTy, projection: DropProjection,
    ) -> Result<Option<BoxDropCall>, StageBError> {
        let id = self.layout_id(ty)?;
        let result = (|| {
            let (field, offset) = self.untouched_field(id, projection)?;
            if !self.ground_needs_drop(field)? {
                return Ok(None);
            }
            let target = self.drop_in_place_target(field)?;
            Ok(Some(BoxDropCall { offset, target }))
        })();
        result.map_err(|error| {
            self.failure = Some(error);
            StageBError::MissingDropTarget { ty }
        })
    }

    fn box_drop_calls(&mut self, ty: AirTy) -> Result<&[BoxDropCall], StageBError> {
        let bad = || StageBError::MissingDropTarget { ty };
        let ground = self.ground_ty(ty).ok_or_else(bad)?;
        let result = (|| {
            self.work.0.box_drop_calls.clear();
            if let Some(item) = self.adts.drop_impl(ground, self.layout_cx.ground)? {
                let args = self.layout_cx.ground.intern_list(&[ground]).map_err(BuildError::Erasure)?;
                let instance = Instance { item, args };
                let reference = self.reference(instance)?;
                let tracks_caller = self.reference_tracks_caller(reference)?;
                let target = DropTarget { reference, conv: Conv::C, tracks_caller };
                with alloc = self.layout_cx.scratch { self.work.0.box_drop_calls.push(BoxDropCall { offset: 0, target }); }
            }
            let id = self.layouts.of(ground, &mut self.layout_cx).map_err(crate::shims::layout_error)?;
            let mut fields = scratch_vec(CapVec::new(), self.layout_cx.scratch);
            with alloc = self.layout_cx.scratch {
                self.layouts.field_types(ground, &mut self.layout_cx, &mut fields)
            }
                .map_err(crate::shims::layout_error)?;
            for (index, &field) in fields.iter().enumerate() {
                if !self.ground_needs_drop(field)? {
                    continue;
                }
                let index = u32::try_from(index).map_err(|_| BuildError::Malformed { what: "a Box field index past u32" })?;
                let offset = self.layouts.field_offset(id, index).ok_or(
                    BuildError::Malformed { what: "a shallow Box drop field without an offset" }
                )?;
                let target = self.drop_in_place_target(field)?;
                with alloc = self.layout_cx.scratch { self.work.0.box_drop_calls.push(BoxDropCall { offset, target }); }
            }
            Ok(())
        })();
        result.map_err(|error| {
            self.failure = Some(error);
            bad()
        })?;
        Ok(&self.work.0.box_drop_calls)
    }

    fn assert_target(&mut self, statement: u32) -> Result<DropTarget, StageBError> {
        let bad = StageBError::Unsupported { statement, operation: "AIR assertion panic target" };
        let view = self.body.view();
        if u32_to_usize(statement) >= view.stmt_len() {
            return Err(bad);
        }
        let StmtKind::Assert { kind, .. } = view.statement_at(u32_to_usize(statement)).kind
        else {
            return Err(bad);
        };
        let name = match kind {
            AssertKind::Bounds => "panic_bounds_check",
            AssertKind::DivisionByZero => PanicConst::DivByZero.lang(),
            AssertKind::RemainderByZero => PanicConst::RemByZero.lang(),
            AssertKind::OverflowNeg => PanicConst::NegOverflow.lang(),
            AssertKind::Overflow(op) => match op {
                BinOp::Add => PanicConst::AddOverflow,
                BinOp::Sub => PanicConst::SubOverflow,
                BinOp::Mul => PanicConst::MulOverflow,
                BinOp::Div => PanicConst::DivOverflow,
                BinOp::Rem => PanicConst::RemOverflow,
                BinOp::Shl => PanicConst::ShlOverflow,
                BinOp::Shr => PanicConst::ShrOverflow,
                BinOp::BitXor | BinOp::BitAnd | BinOp::BitOr | BinOp::Eq | BinOp::Lt
                | BinOp::Le | BinOp::Ne | BinOp::Ge | BinOp::Gt | BinOp::Cmp | BinOp::Offset =>
                    return Err(bad),
            }
            .lang(),
            AssertKind::ResumedAfterReturn | AssertKind::ResumedAfterPanic | AssertKind::User =>
                return Err(bad),
        };
        let args =
            self.layout_cx.ground.intern_list(&[]).map_err(|cause| {
                self.failure = Some(BuildError::Erasure(cause));
                StageBError::Unsupported { statement, operation: "AIR assertion generic argument table" }
            })?;
        self.lang_target(name, args).map_err(|error| {
            self.failure = Some(error);
            bad
        })
    }
}

// Cache only complete root answers. A visited field may belong to an unfinished
// walk, and an error (e.g. a missing projection) must remain retryable.
pub(super) fn cached_drop_answer<A: Allocator + Copy>(
    answers: &mut PtyMap<bool, A>,
    ty: PTy,
    query: impl FnOnce() -> Result<bool, BuildError>,
) -> Result<bool, BuildError> {
    if let Some(answer) = answers.get(ty) {
        return Ok(answer);
    }
    let answer = query()?;
    answers.set(ty, answer);
    Ok(answer)
}

#[cfg(test)]
#[test]
fn contextual_drop_uses_defining_paths_and_arena_backing() {
    use crate::layout::{LayoutFacts, ReprAttrs, tests::{F, G, World}};

    struct Names;
    impl crate::type_name::TypeNames for Names {
        fn item_path(&self, key: ItemKey, out: &mut dyn FnMut(&str)) -> bool {
            let path = match key.0 {
                1 => "blaze_own::alloc_ref::Bump",
                2 => "blaze_own::brand::BrandedBump",
                3 => "blaze_own::alloc_ref::Alloc",
                4 => "blaze_own::cap::VecIdx",
                5 => "other::cap::VecIdx",
                8 => "app::Alloc",
                _unknown => return false,
            };
            out(path);
            true
        }
    }

    let mut g = G::new();
    let bump = g.adt(ItemKey(1), &[]);
    let arena = g.adt(ItemKey(2), &[bump]);
    let heap = g.adt(ItemKey(3), &[]);
    let other = g.adt(ItemKey(2), &[heap]);
    let elem = g.n(PNode::Bool);
    let index = g.n(PNode::Uint(blaze_typeck::UintTy::U32));
    let owner = g.adt(ItemKey(4), &[elem, index]);
    let unrelated = g.adt(ItemKey(5), &[elem, index]);
    let types = g.t.view();
    assert!(library_bump(Some(&Names), bump, types));
    assert!(library_bump(Some(&Names), arena, types));
    assert!(!library_bump(Some(&Names), heap, types));
    assert!(!library_bump(Some(&Names), other, types));
    assert!(matches!(library_alloc_drop(Some(&Names), owner, types), Ok(true)));
    assert!(matches!(library_alloc_drop(Some(&Names), unrelated, types), Ok(false)));

    // The only Alloc row is in the declaration table, at a different ordinal
    // from the ground table. A lexical app::Alloc must not hide this impl.
    struct Decl(World, ItemKey);
    impl Adts for Decl {
        fn adt(&self, key: ItemKey) -> Option<Adt<'_>> { self.0.adt(key) }
        fn facts(&self) -> &dyn LayoutFacts { &self.0 }
        fn type_names(&self) -> Option<&dyn crate::type_name::TypeNames> { Some(&Names) }
        fn overflow_checks(&self) -> crate::OverflowChecks { crate::OverflowChecks::Off }
        fn ub_checks(&self) -> crate::UbChecks { crate::UbChecks::Off }
        fn drop_impl(
            &self, _: PTy, _: &mut blaze_typeck::PortableTys<'_>,
        ) -> Result<Option<ItemKey>, BuildError> { Ok(None) }
        fn drop_with_impl(
            &self, ty: PTy, context: PTy, ground: &mut blaze_typeck::PortableTys<'_>,
        ) -> Result<Instance, BuildError> {
            if matches!(ground.view().get(ty), Some(PNode::Adt(key, _)) if *key == self.1)
                && matches!(ground.view().get(context), Some(PNode::Adt(ItemKey(1 | 3), _)))
            {
                return Ok(Instance { item: ItemKey(7), args: List::EMPTY });
            }
            Err(BuildError::Select(blaze_typeck::ResolveError::NoImpl {
                trait_: ItemKey(6), item: ItemKey(7),
            }))
        }
    }
    let mut world = World::default();
    let custom = world.strukt(0, &[F::Adt0(ItemKey(3))], ReprAttrs::RUST);
    let adts = Decl(world, custom);
    let mut ground = G::new();
    let value = ground.adt(custom, &[]);
    let shadow = ground.adt(ItemKey(8), &[]);
    let mut lookup = AllocLookup::default();
    assert!(matches!(contextual_drop(&adts, value, Some(shadow), &mut ground.t, &mut lookup),
        Ok(ContextualDrop::Incompatible)));
    assert!(matches!(adts.drop_with_alloc(value, Some(shadow), &mut ground.t), Ok(true)));
    assert!(matches!(contextual_drop(&adts, value, None, &mut ground.t, &mut lookup),
        Ok(ContextualDrop::Missing)));

    // Neither table names Alloc. A provider-specific impl can bind directly
    // but does not establish a DropWith<Alloc> obligation.
    let mut world = World::default();
    let custom = world.strukt(0, &[], ReprAttrs::RUST);
    let adts = Decl(world, custom);
    let mut ground = G::new();
    let value = ground.adt(custom, &[]);
    let provider = ground.adt(ItemKey(1), &[]);
    let mut lookup = AllocLookup::default();
    assert!(matches!(adts.drop_with_alloc(value, Some(provider), &mut ground.t), Ok(true)));
    assert!(matches!(contextual_drop(&adts, value, Some(provider), &mut ground.t, &mut lookup),
        Ok(ContextualDrop::Bound)));
    assert!(matches!(contextual_drop(&adts, value, None, &mut ground.t, &mut lookup),
        Ok(ContextualDrop::None)));
    let borrowed = ground.r(value);
    assert!(matches!(contextual_drop(&adts, borrowed, None, &mut ground.t, &mut lookup),
        Ok(ContextualDrop::None)));
}

#[cfg(test)]
#[test]
fn contextual_drop_queries_named_impl_index_without_alloc_row() {
    use crate::layout::{LayoutFacts, tests::{G, World}};

    struct Indexed(World);
    impl crate::type_name::TypeNames for Indexed {
        fn item_path(&self, _: ItemKey, out: &mut dyn FnMut(&str)) -> bool {
            out("app::Owner");
            true
        }
    }
    impl Adts for Indexed {
        fn adt(&self, key: ItemKey) -> Option<Adt<'_>> { self.0.adt(key) }
        fn facts(&self) -> &dyn LayoutFacts { &self.0 }
        fn type_names(&self) -> Option<&dyn crate::type_name::TypeNames> { Some(self) }
        fn overflow_checks(&self) -> crate::OverflowChecks { crate::OverflowChecks::Off }
        fn ub_checks(&self) -> crate::UbChecks { crate::UbChecks::Off }
        fn drop_impl(
            &self, _: PTy, _: &mut blaze_typeck::PortableTys<'_>,
        ) -> Result<Option<ItemKey>, BuildError> { Ok(None) }
        fn drop_with_alloc(
            &self, ty: PTy, context: Option<PTy>, ground: &mut blaze_typeck::PortableTys<'_>,
        ) -> Result<bool, BuildError> {
            assert_eq!(context, None);
            Ok(matches!(ground.view().get(ty), Some(PNode::Adt(ItemKey(1), _))))
        }
    }

    let mut ground = G::new();
    let value = ground.adt(ItemKey(1), &[]);
    let adts = Indexed(World::default());
    assert!(matches!(
        contextual_drop(&adts, value, None, &mut ground.t, &mut AllocLookup::default()),
        Ok(ContextualDrop::Missing)
    ));
}

#[cfg(test)]
#[test]
fn wide_tuple_projections_leave_field_directories_empty() {
    use blaze_typeck::UintTy;
    use blaze_typeck::typed_body::{
        AirBodyBuilder, BlockDecl, BlockKind, LocalDecl, LocalKind, Place, Range, Span, Statement,
    };
    use crate::layout::{LayoutFacts, tests::{G, World}};
    use crate::{OverflowChecks, UbChecks, UsingCapList};

    struct Facts(World);

    impl Adts for Facts {
        fn adt(&self, item: ItemKey) -> Option<Adt<'_>> { self.0.adt(item) }
        fn facts(&self) -> &dyn LayoutFacts { &self.0 }
        fn overflow_checks(&self) -> OverflowChecks { OverflowChecks::Off }
        fn ub_checks(&self) -> UbChecks { UbChecks::Off }
        fn drop_impl(
            &self, _: PTy, _: &mut blaze_typeck::PortableTys<'_>,
        ) -> Result<Option<ItemKey>, BuildError> {
            Ok(None)
        }
    }

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut tys = PortableTys::new();
        let unit = tys.push(PortableTy::Unit);
        let word = tys.push(PortableTy::U64);
        let members = tys.push_list(&[word; 64]);
        let tuple = tys.push(PortableTy::Tuple(members));
        let mut body = guard(AirBodyBuilder::new(tys), alloc);
        for (ty, kind) in [(unit, LocalKind::Return), (tuple, LocalKind::Param(0))] {
            let local = match u32::try_from(body.0.locals.len()) {
                Ok(index) => Local(index),
                Err(err) => panic!("fixture local index: {err:?}"),
            };
            body.0.locals.push(LocalDecl {
                ty, kind, mutable: true, drop_context: None, region_alloc: false,
            });
            body.0.places.push(Place { local, parent: None, projection: None, ty });
        }
        body.0.statements.push(Statement { span: Span::default(), kind: StmtKind::Return });
        body.0.blocks.push(BlockDecl { kind: BlockKind::Normal, stmts: Range { start: 0, end: 1 } });

        let mut g = G::new();
        let u64_ty = g.n(PNode::Uint(UintTy::U64));
        let ground_types = [g.tuple(&[]), u64_ty, g.tuple(&[u64_ty; 64])];
        let input = StageInput {
            body: match verify_lowering_in(body.0.as_lowering(None), alloc) {
                Ok(verified) => verified,
                Err(err) => panic!("verify tuple fixture: {err:?}"),
            },
            owner: ItemKey(1), entry: None, using_caps: UsingCapList::EMPTY,
            ground_types: &ground_types, refs: &[], callees: &[],
        };
        let mut subst = Subst { args: &[], ground: &mut g.t, scratch: alloc };
        let facts = Facts(World::default());
        let mut cx = match LowerCx::new(&input, None, &mut subst, &facts, None, None, alloc) {
            Ok(cx) => cx,
            Err(err) => panic!("prepare tuple fixture: {err:?}"),
        };
        for index in 0..64 {
            let field = FieldLayout::byte(Some(word), u64::from(index) * 8);
            let actual = match cx.field_at(tuple, None, index, &body.0.tys) {
                Ok(actual) => actual,
                Err(err) => panic!("look up tuple field {index}: {err:?}"),
            };
            assert_eq!(actual, Some(FieldAt { field, container_size: 64 * 8 }));
            assert!(cx.work.0.fields.is_empty() && cx.work.0.field_types.is_empty());
        }
        assert!(matches!(cx.field_at(tuple, None, 64, &body.0.tys), Ok(None)));
    }
}

#[cfg(test)]
#[test]
fn drop_answers_retry_errors_and_reuse_both_outcomes() -> Result<(), BuildError> {
    let mut answers = crate::instance::PtyMap::new_in(blaze_own::testing::heap().alloc());
    let a = PTy(1 << 28);
    let b = PTy(1);
    let failed = cached_drop_answer(&mut answers, a, || Err(BuildError::Malformed { what: "missing" }));
    assert!(matches!(failed, Err(BuildError::Malformed { what: "missing" })));
    assert_eq!(answers.len(), 0);
    for (ty, expected) in [(a, false), (b, true)] {
        assert_eq!(cached_drop_answer(&mut answers, ty, || Ok(expected))?, expected);
        assert_eq!(cached_drop_answer(&mut answers, ty, || panic!("repeated drop walk"))?, expected);
    }
    assert_eq!(answers.len(), 2);
    Ok(())
}

fn asm_decimal(bits: u128, format: u32) -> Option<([u8; 40], usize)> {
    let width = format & 0xff;
    if !matches!(width, 8 | 16 | 32 | 64 | 128) || format >> 8 > 1 {
        return None;
    }
    let mask = u128::MAX >> (128 - width);
    let bits = bits & mask;
    let negative = format >> 8 == 1 && (bits >> (width - 1)) & 1 != 0;
    let mut magnitude = if negative { bits.wrapping_neg() & mask } else { bits };
    let mut bytes = [0u8; 40];
    let mut start = bytes.len();
    loop {
        start = start.checked_sub(1)?;
        let Ok(digit) = u8::try_from(magnitude % 10) else { return None };
        *bytes.get_mut(start)? = b'0' + digit;
        magnitude /= 10;
        if magnitude == 0 {
            break;
        }
    }
    if negative {
        start = start.checked_sub(1)?;
        *bytes.get_mut(start)? = b'-';
    }
    Some((bytes, start))
}

fn asm_rows<T>(rows: &[T], first: u32, len: u32) -> Option<&[T]> {
    let end = first.checked_add(len)?;
    rows.get(u32_to_usize(first)..u32_to_usize(end))
}
