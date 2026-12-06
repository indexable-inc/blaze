//! [`MonoWorker<'m, 'f>`]: thread-local monomorphization and constant-evaluation worker over
//! [`UnifiedCatalog<'m>`].
//!
//! Uses a reusable thread-local bump frame (`fn_frame: &'f mut blaze_mem::Frame`) reset in **O(1)**
//! before each monomorphized function or constant evaluation — zero `LazyProgram`, zero `Store`,
//! zero `Keys`, zero cross-function leaks, zero `Global` heap allocations on the hot path.
//!
//! Produces:
//! - persisted verified LIR (`blaze_lir::persist::to_bytes_in`, ready for `BLZLIR02` / LTO),
//! - sealed AArch64 [`CodeRecord`](blaze_code::record::CodeRecord) bytes via `blaze_emit::emit_record`,
//! - canonical `BZCV01` constant value records via `blaze_body_eval::eval_unified` +
//!   `blaze_body_eval::bzcv::encode_data_record`.
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::fmt;

use blaze_body_build::BuildError as BodyBuildError;
use blaze_body_eval::{Bodied, BodyWorld, BzcvError, DropGlue, EvalError};
use blaze_build::Adts;
use blaze_build::layout::{LayoutFacts, Layouts, Missing, ReprAttrs, ValidRange};
use blaze_code::record::Symbol;
use blaze_tier::record::{BasicDeclares, Emitted, FormError, declare, encode, seal};
use blaze_consteval::{Answer, ConstRecord, ConstWorld, FnKind as ConstFnKind, Limits, Need, RecordKey, Refusal, Typed};
use blaze_emit::{Isa, Named, Names, Outside, RecordEmitError, RoutinePlaces};
use blaze_ids::{ContentId, Hasher};
use blaze_mem::Frame;
use blaze_own::{AVec, Alloc, Erased, Vec};
use blaze_own::cap::Vec as CapVec;
use blaze_typeck::{Adt, Fetch, ItemKey, List, PTy, PortableTys};

use crate::front2::head_record::FnRowKind;
use crate::guarded::guard;
use crate::unified::adts::{UnifiedAdts, UnifiedAdtsConfig};
use crate::unified::catalog::{CatalogError, UnifiedCatalog};

/// Why [`MonoWorker`] could not lower or evaluate a monomorphized instance.
#[derive(Debug)]
pub enum MonoWorkerError {
    /// Missing body, head, or closed-world `RefEntry` rejected at construction time.
    Catalog(CatalogError),
    /// `blaze_body_build::build_unified` refused the body.
    Build(BodyBuildError),
    /// `blaze_emit::emit_record` refused the LIR function.
    Emit(RecordEmitError),
    /// `bzcode10` seal or encoding failed.
    Record(FormError),
    /// `blaze_body_eval::eval_unified` faulted.
    Eval { item: ItemKey, message: &'static str },
    /// `blaze_body_eval::eval_unified` stopped needing an external item not in the catalog.
    EvalNeed(Need),
    /// `blaze_body_eval::bzcv::encode_data_record` failed.
    Bzcv(BzcvError),
    /// Grounding generic arguments into `PortableTys` exceeded table capacity.
    GroundTable,
}

impl fmt::Display for MonoWorkerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MonoWorkerError::Catalog(e) => write!(f, "mono worker: {e}"),
            MonoWorkerError::Build(e) => write!(f, "mono worker: build_unified failed: {e}"),
            MonoWorkerError::Emit(e) => write!(f, "mono worker: code record emit failed: {e}"),
            MonoWorkerError::Record(e) => write!(f, "mono worker: code record seal failed: {e}"),
            MonoWorkerError::Eval { item, message } => {
                write!(f, "mono worker: eval_unified failed for {:#034x}: {message}", item.0)
            }
            MonoWorkerError::EvalNeed(need) => write!(f, "mono worker: eval_unified needs {need:?}"),
            MonoWorkerError::Bzcv(e) => write!(f, "mono worker: BZCV01 encode failed: {e:?}"),
            MonoWorkerError::GroundTable => f.write_str("mono worker: ground type table capacity exceeded"),
        }
    }
}

impl core::error::Error for MonoWorkerError {}

impl From<CatalogError> for MonoWorkerError {
    fn from(e: CatalogError) -> MonoWorkerError {
        MonoWorkerError::Catalog(e)
    }
}

impl From<BodyBuildError> for MonoWorkerError {
    fn from(e: BodyBuildError) -> MonoWorkerError {
        MonoWorkerError::Build(e)
    }
}

/// Result of [`MonoWorker::build_mono_lir`]: persisted LIR bytes plus summary counts.
pub struct MonoLirOutput<A: Allocator> {
    /// Persisted verified `blaze-lir` bytes (`blaze_lir::persist::to_bytes_in`, feedable to `BLZLIR02`).
    pub lir_bytes: Vec<u8, A>,
    pub block_count: usize,
    pub inst_count: usize,
    pub ref_count: usize,
    pub static_count: usize,
    pub tls_count: usize,
    pub vtable_count: usize,
}

/// Result of [`MonoWorker::eval_const_bzcv`]: canonical `BZCV01` bytes and content digest.
pub struct ConstEvalOutput<A: Allocator> {
    pub bzcv_bytes: Vec<u8, A>,
    pub content_id: ContentId,
}

/// Deterministic symbol namer over a built LIR's `refs` / `statics` / `vtables` for
/// [`MonoWorker::build_mono_code_record`].
struct UnifiedNames<'a> {
    func_syms: &'a [Symbol],
    static_syms: &'a [Symbol],
    vtable_syms: &'a [Symbol],
    tls_syms: &'a [Symbol],
}

impl Names for UnifiedNames<'_> {
    fn name(&self, of: Outside) -> Option<Named<'_>> {
        match of {
            Outside::Func(place) => self.func_syms.get(usize::try_from(place).ok()?).copied().map(Named::Symbol),
            Outside::Static(place) => self.static_syms.get(usize::try_from(place).ok()?).copied().map(Named::Symbol),
            Outside::Vtable(place) => self.vtable_syms.get(usize::try_from(place).ok()?).copied().map(Named::Symbol),
            Outside::Tls(place) => self.tls_syms.get(usize::try_from(place).ok()?).copied().map(Named::Symbol),
            Outside::TlsDesc | Outside::TlsGetter => None,
        }
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

fn canonical_item_symbol(domain: &'static str, key: ItemKey) -> Symbol {
    let mut h = Hasher::new(domain);
    h.update(&key.0.to_le_bytes());
    Symbol(h.finish().0)
}

/// `ConstWorld` + `BodyWorld` adapter over [`UnifiedCatalog<'m, A>`] and [`UnifiedAdts<'m, 'f, A>`] for
/// [`MonoWorker::eval_const_bzcv`].
struct UnifiedBodyWorld<'m, 'a, 'f, A: Allocator = Alloc<'m>> {
    catalog: &'m UnifiedCatalog<'m, A>,
    adts: &'a UnifiedAdts<'m, 'f, A>,
}

impl<A: Allocator> LayoutFacts for UnifiedBodyWorld<'_, '_, '_, A> {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        self.adts.facts().adt(key)
    }

    fn repr(&self, key: ItemKey) -> Result<ReprAttrs, Missing> {
        self.adts.facts().repr(key)
    }

    fn discriminant(&self, key: ItemKey, variant: u32) -> Result<Option<i128>, Missing> {
        self.adts.facts().discriminant(key, variant)
    }

    fn valid_range(&self, key: ItemKey) -> Result<ValidRange, Missing> {
        self.adts.facts().valid_range(key)
    }

    fn opaque_hidden(&self, opaque: ItemKey, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<PTy, blaze_build::BuildError> {
        self.adts.facts().opaque_hidden(opaque, args, ground)
    }
}

impl<A: Allocator> ConstWorld for UnifiedBodyWorld<'_, '_, '_, A> {
    fn body(&self, _item: ItemKey) -> Fetch<Option<Typed<'_>>> {
        // `eval_unified` executes `VerifiedUnified` directly without legacy `Typed` AST bodies.
        Ok(None)
    }

    fn fn_kind(&self, item: ItemKey) -> ConstFnKind {
        if let Some(ir) = self.catalog.body(item)
            && (ir.flags() & blaze_body::unified_flags::IS_CONST_FN) != 0
        {
            return ConstFnKind::Const;
        }
        if let Some(head) = self.catalog.head(item)
            && let Some(facts) = head.fn_facts()
            && matches!(facts.row_kind(), Some(FnRowKind::Const | FnRowKind::Static))
        {
            return ConstFnKind::Const;
        }
        ConstFnKind::NotConst
    }

    fn code_id(&self, item: ItemKey) -> ContentId {
        if let Some(ir) = self.catalog.body(item) {
            return ContentId(ir.table_id());
        }
        ContentId::of("blaze-ladder.unified.code_id.v1", &item.0.to_le_bytes())
    }

    fn is_static(&self, item: ItemKey) -> bool {
        self.catalog
            .head(item)
            .and_then(|h| h.fn_facts())
            .is_some_and(|f| f.row_kind() == Some(FnRowKind::Static))
    }

    fn record(&self, _key: RecordKey) -> Fetch<&ConstRecord<Alloc<'_>>> {
        Err(blaze_typeck::Missing)
    }

    fn explicit_discriminant(&self, _adt: ItemKey, _variant: u32) -> Option<ItemKey> {
        None
    }
}

impl<A: Allocator> BodyWorld for UnifiedBodyWorld<'_, '_, '_, A> {
    fn verified(&self, _item: ItemKey) -> Fetch<Option<Bodied<'_>>> {
        // Root body is supplied directly as `VerifiedUnified` to `eval_unified`.
        Ok(None)
    }

    fn drop_glue(
        &self,
        _ty: PTy,
        _ground: &mut PortableTys<'_>,
        _scratch: Alloc<'_>,
    ) -> Result<DropGlue, Refusal<'static>> {
        Ok(DropGlue::Nothing)
    }
}

/// Thread-local monomorphization & constant-evaluation worker with O(1) per-fn bump-frame reset.
pub struct MonoWorker<'m, 'f, A: Allocator = Alloc<'m>> {
    catalog: &'m UnifiedCatalog<'m, A>,
    config: UnifiedAdtsConfig,
    fn_frame: &'f mut Frame,
    built_count: u64,
    eval_count: u64,
}

impl<'m, 'f, C: Allocator> MonoWorker<'m, 'f, C> {
    /// Creates a worker bound to read-only `catalog`, explicit `config`, and reusable bump frame
    /// `fn_frame` (reset in O(1) before every function/const).
    pub fn new(catalog: &'m UnifiedCatalog<'m, C>, config: UnifiedAdtsConfig, fn_frame: &'f mut Frame) -> MonoWorker<'m, 'f, C> {
        MonoWorker { catalog, config, fn_frame, built_count: 0, eval_count: 0 }
    }

    /// Number of monomorphized functions lowered by this worker.
    #[inline]
    pub const fn built_count(&self) -> u64 {
        self.built_count
    }

    /// Number of constants evaluated to `BZCV01` by this worker.
    #[inline]
    pub const fn eval_count(&self) -> u64 {
        self.eval_count
    }

    /// Lowers `item` at concrete ground arguments `args` directly from its mmap'd `BZIR01` record
    /// via `blaze_body_build::build_unified` into verified persisted LIR bytes in `out_alloc`.
    ///
    /// Resets `self.fn_frame` in O(1) at entry so per-fn scratch never leaks across calls.
    pub fn build_mono_lir<A: Allocator + Copy>(
        &mut self,
        item: ItemKey,
        args: &[PTy],
        out_alloc: A,
    ) -> Result<MonoLirOutput<A>, MonoWorkerError> {
        self.fn_frame.reset();
        let erased = Erased::new(&*self.fn_frame);
        let frame_alloc = erased.handle();

        let ir = self.catalog.body(item).ok_or(CatalogError::MissingBody { key: item })?;
        let adts = UnifiedAdts::new_in(self.catalog, ir, self.config, frame_alloc)?;

        let mut ground = PortableTys::new_in(frame_alloc);
        let mut subst = blaze_build::Subst { args, ground: &mut ground, scratch: frame_alloc };
        let built = blaze_body_build::build_unified(ir, &mut subst, &adts, frame_alloc)?;

        let view = built.func.verified().view();
        let lir_bytes = blaze_lir::persist::to_bytes_in(&view, out_alloc);
        let output = MonoLirOutput {
            lir_bytes,
            block_count: view.block_starts.len(),
            inst_count: view.ops.len(),
            ref_count: built.refs.len(),
            static_count: built.statics.len(),
            tls_count: built.thread_locals.len(),
            vtable_count: built.vtables.len(),
        };
        self.built_count = self.built_count.saturating_add(1);
        Ok(output)
    }

    /// Lowers `item` directly from `BZIR01` via `blaze_body_build::build_unified` and emits a
    /// sealed position-independent [`CodeRecord`] into `out_alloc` for `isa`.
    pub fn build_mono_code_record<A: Allocator + Copy>(
        &mut self,
        item: ItemKey,
        args: &[PTy],
        isa: Isa,
        out_alloc: A,
    ) -> Result<Vec<u8, A>, MonoWorkerError> {
        self.fn_frame.reset();
        let erased = Erased::new(&*self.fn_frame);
        let frame_alloc = erased.handle();

        let ir = self.catalog.body(item).ok_or(CatalogError::MissingBody { key: item })?;
        let adts = UnifiedAdts::new_in(self.catalog, ir, self.config, frame_alloc)?;

        let mut ground = PortableTys::new_in(frame_alloc);
        let mut subst = blaze_build::Subst { args, ground: &mut ground, scratch: frame_alloc };
        let built = blaze_body_build::build_unified(ir, &mut subst, &adts, frame_alloc)?;

        with alloc = frame_alloc {
            let mut func_syms = guard(CapVec::with_capacity(built.refs.len()), frame_alloc);
            for r in built.refs.iter() {
                func_syms.0.push(canonical_item_symbol("blaze-ladder.unified.fn.v1", r.item));
            }
            let mut static_syms = guard(CapVec::with_capacity(built.statics.len()), frame_alloc);
            for &s in built.statics.iter() {
                static_syms.0.push(canonical_item_symbol("blaze-ladder.unified.static.v1", s));
            }
            let mut vtable_syms = guard(CapVec::with_capacity(built.vtables.len()), frame_alloc);
            for v in built.vtables.iter() {
                vtable_syms.0.push(canonical_item_symbol("blaze-ladder.unified.vtable.v1", v.principal));
            }
            let mut tls_syms = guard(CapVec::with_capacity(built.thread_locals.len()), frame_alloc);
            for &t in built.thread_locals.iter() {
                tls_syms.0.push(canonical_item_symbol("blaze-ladder.unified.tls.v1", t));
            }

            let names = UnifiedNames {
                func_syms: func_syms.0.as_slice(),
                static_syms: static_syms.0.as_slice(),
                vtable_syms: vtable_syms.0.as_slice(),
                tls_syms: tls_syms.0.as_slice(),
            };
            let (mut record, _called): (Emitted<'_>, _) =
                blaze_emit::emit_record(built.func.verified(), &names, &RoutinePlaces::NONE, isa, frame_alloc)
                    .map_err(MonoWorkerError::Emit)?;
            declare(&mut record, &BasicDeclares).map_err(MonoWorkerError::Record)?;
            let sealed = seal(record).map_err(MonoWorkerError::Record)?;
            let mut frame_buf: AVec<'_, u8> = AVec::new_in(frame_alloc);
            encode(&sealed, &mut frame_buf);
            let mut encoded = Vec::with_capacity_in(frame_buf.len(), out_alloc);
            encoded.extend_from_slice(frame_buf.as_slice());
            self.built_count = self.built_count.saturating_add(1);
            Ok(encoded)
        }
    }

    /// Evaluates constant/static `item` directly from its mmap'd `BZIR01` record via
    /// `blaze_body_eval::eval_unified` and encodes the result as a canonical `BZCV01` record in
    /// `out_alloc`.
    pub fn eval_const_bzcv<A: Allocator + Copy>(
        &mut self,
        item: ItemKey,
        args: &[PTy],
        limits: Limits,
        out_alloc: A,
    ) -> Result<ConstEvalOutput<A>, MonoWorkerError> {
        self.fn_frame.reset();
        let erased = Erased::new(&*self.fn_frame);
        let frame_alloc = erased.handle();

        let ir = self.catalog.body(item).ok_or(CatalogError::MissingBody { key: item })?;
        let adts = UnifiedAdts::new_in(self.catalog, ir, self.config, frame_alloc)?;

        let mut ground = PortableTys::new_in(frame_alloc);
        let args_list = if args.is_empty() {
            List::EMPTY
        } else {
            ground.intern_list(args).map_err(|_| MonoWorkerError::GroundTable)?
        };
        let mut layouts = Layouts::new_in(frame_alloc);
        let world = UnifiedBodyWorld { catalog: self.catalog, adts: &adts };

        let answer = blaze_body_eval::eval_unified(&world, &mut layouts, &mut ground, ir, args_list, limits, frame_alloc)
            .map_err(|err: EvalError<'_>| {
                let _ = err;
                MonoWorkerError::Eval { item, message: "eval_unified faulted on BZIR01 constant body" }
            })?;
        let data = match answer {
            Answer::Done(rec) => rec,
            Answer::Need(need) => return Err(MonoWorkerError::EvalNeed(need)),
        };
        let bzcv_bytes = blaze_body_eval::bzcv::encode_data_record(&data, out_alloc).map_err(MonoWorkerError::Bzcv)?;
        let verified = blaze_body_eval::bzcv::decode(bzcv_bytes.as_slice()).map_err(MonoWorkerError::Bzcv)?;
        let content_id = verified.content_id();
        self.eval_count = self.eval_count.saturating_add(1);
        Ok(ConstEvalOutput { bzcv_bytes, content_id })
    }
}

#[cfg(test)]
mod tests {
    use blaze_body::{
        BinOp, BlockKind, BodyBuilder, Callee, ConstDecl, ConstKind, LocalDecl, LocalKind, Operand, RefEntry,
        Span, StmtKind, UnifiedInput, Unwind, Value, ref_kind, unified_flags,
    };
    use blaze_build::{OverflowChecks, Panic, UbChecks};
    use blaze_consteval::Limits;
    use blaze_emit::{Isa, Os};
    use blaze_id::ItemKey as LibKey;
    use blaze_ids::ContentId;
    use blaze_mem::{Frame, Tag};
    use blaze_own::Alloc;
    use blaze_typeck::{ItemKey, List, Mutbl, PNode, PTy, PTys, UintTy};

    use crate::front2::head_record::{
        DefOrigin, ExtendedHeadInput, FnRowFacts, FnRowKind, HeadView, HeadViewKind, encode_extended_head,
    };
    use crate::unified::{CatalogError, MonoWorker, MonoWorkerError, UnifiedAdts, UnifiedAdtsConfig, UnifiedCatalogBuilder};

    const TABLE: [PNode; 2] = [PNode::Bool, PNode::Uint(UintTy::U32)];
    const NO_LISTS: [PTy; 0] = [];
    const U32_TY: PTy = PTy(1);

    const K_ADD_ONE: ItemKey = ItemKey(0x1111_0000_0000_0000_0000_0000_0000_0001);
    const K_CALLER: ItemKey = ItemKey(0x1111_0000_0000_0000_0000_0000_0000_0002);
    const K_CONST_42: ItemKey = ItemKey(0x1111_0000_0000_0000_0000_0000_0000_0003);
    const K_MISSING: ItemKey = ItemKey(0x1111_0000_0000_0000_0000_0000_0000_0099);

    fn fn_head_bytes<'a>(key: ItemKey, kind: FnRowKind, alloc: Alloc<'a>) -> blaze_surface::RecordBytes<'a> {
        let mut lib = [0u8; 32];
        lib[..16].copy_from_slice(&key.0.to_be_bytes());
        let facts = FnRowFacts::new_rust(kind);
        let input = ExtendedHeadInput {
            key,
            kind: HeadViewKind::Fn,
            origin: DefOrigin::Item(LibKey(ContentId(lib))),
            fn_facts: Some(facts),
            export_symbol: None,
            link_symbol: None,
            object_trait: None,
            adt: None,
            raw_bzhd: &[],
        };
        encode_extended_head(&input, alloc).unwrap_or_else(|e| panic!("encode extended head: {e}"))
    }

    /// `fn add_one(x: u32) -> u32 { x + 1 }` encoded as `BZIR01`.
    fn make_add_one_bzir<'a>(alloc: Alloc<'a>) -> blaze_own::Vec<u8, Alloc<'a>> {
        let tys = PTys::flat(&TABLE, &NO_LISTS);
        let mut b = BodyBuilder::new_with_types_in(tys, alloc);
        let ret = b.new_local(LocalDecl { ty: U32_TY, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let arg = b.new_local(LocalDecl { ty: U32_TY, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let entry = b.new_block(BlockKind::Normal);
        b.start(entry);
        let one = b.new_const(ConstDecl { kind: ConstKind::Scalar { bits: 1 }, ty: U32_TY });
        let p_ret = b.local_place(ret);
        let p_arg = b.local_place(arg);
        b.assign(
            p_ret,
            Value::Binary {
                op: BinOp::Add,
                lhs: Operand::Copy(p_arg),
                rhs: Operand::Const(one),
            },
            Span::default(),
        );
        b.terminate(StmtKind::Return, Span::default());
        let body = b.finish().unwrap_or_else(|e| panic!("finish add_one: {e:?}"));
        let input = UnifiedInput {
            owner: K_ADD_ONE,
            flags: unified_flags::DROP_ELABORATED,
            tys,
            record_schemas: &[],
            record_names: &[],
            root_body: body.view(),
            sub_bodies: &[],
            refs: &[],
            ref_strings: &[],
            closures: &[],
            coroutines: &[],
            sub_consts: &[],
            local_items: &[],
            opaques: &[],
            fmt_templates: &[],
            fmt_data: &[],
            item_sites: &[],
            poly_usage: &[],
            inline_for_tpl: &[],
        };
        blaze_body::unified::encode(&input, alloc).unwrap_or_else(|e| panic!("encode add_one BZIR01: {e:?}"))
    }

    /// `fn caller() -> u32 { target(41) }` encoded as `BZIR01` with closed-world `RefEntry` for `target`.
    fn make_caller_bzir<'a>(owner: ItemKey, target: ItemKey, alloc: Alloc<'a>) -> blaze_own::Vec<u8, Alloc<'a>> {
        let tys = PTys::flat(&TABLE, &NO_LISTS);
        let mut b = BodyBuilder::new_with_types_in(tys, alloc);
        let ret = b.new_local(LocalDecl { ty: U32_TY, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let entry = b.new_block(BlockKind::Normal);
        let done = b.new_block(BlockKind::Normal);
        b.start(entry);
        let c41 = b.new_const(ConstDecl { kind: ConstKind::Scalar { bits: 41 }, ty: U32_TY });
        let callee = b.callee(Callee::FnItem { key: target, args: List::EMPTY });
        let ops = b.operands(&[Operand::Const(c41)]);
        let p_ret = b.local_place(ret);
        b.terminate(
            StmtKind::Call {
                callee,
                args: ops,
                dest: Some(p_ret),
                target: Some(done),
                unwind: Unwind::Continue,
            },
            Span::default(),
        );
        b.start(done);
        b.terminate(StmtKind::Return, Span::default());
        let body = b.finish().unwrap_or_else(|e| panic!("finish caller: {e:?}"));
        let ref_name = b"add_one";
        let refs = [RefEntry::new(target, 0, u32::try_from(ref_name.len()).unwrap_or(0), ref_kind::FN, 0, 1)];
        let input = UnifiedInput {
            owner,
            flags: unified_flags::DROP_ELABORATED,
            tys,
            record_schemas: &[],
            record_names: &[],
            root_body: body.view(),
            sub_bodies: &[],
            refs: &refs,
            ref_strings: ref_name,
            closures: &[],
            coroutines: &[],
            sub_consts: &[],
            local_items: &[],
            opaques: &[],
            fmt_templates: &[],
            fmt_data: &[],
            item_sites: &[],
            poly_usage: &[],
            inline_for_tpl: &[],
        };
        blaze_body::unified::encode(&input, alloc).unwrap_or_else(|e| panic!("encode caller BZIR01: {e:?}"))
    }

    /// `const ANSWER: u32 = 42;` encoded as `BZIR01`.
    fn make_const_42_bzir<'a>(alloc: Alloc<'a>) -> blaze_own::Vec<u8, Alloc<'a>> {
        let tys = PTys::flat(&TABLE, &NO_LISTS);
        let mut b = BodyBuilder::new_with_types_in(tys, alloc);
        let ret = b.new_local(LocalDecl { ty: U32_TY, kind: LocalKind::Return, mutbl: Mutbl::Mut });
        let entry = b.new_block(BlockKind::Normal);
        b.start(entry);
        let c42 = b.new_const(ConstDecl { kind: ConstKind::Scalar { bits: 42 }, ty: U32_TY });
        let p_ret = b.local_place(ret);
        b.assign(p_ret, Value::Use(Operand::Const(c42)), Span::default());
        b.terminate(StmtKind::Return, Span::default());
        let body = b.finish().unwrap_or_else(|e| panic!("finish const_42: {e:?}"));
        let input = UnifiedInput {
            owner: K_CONST_42,
            flags: unified_flags::DROP_ELABORATED | unified_flags::IS_CONST_FN,
            tys,
            record_schemas: &[],
            record_names: &[],
            root_body: body.view(),
            sub_bodies: &[],
            refs: &[],
            ref_strings: &[],
            closures: &[],
            coroutines: &[],
            sub_consts: &[],
            local_items: &[],
            opaques: &[],
            fmt_templates: &[],
            fmt_data: &[],
            item_sites: &[],
            poly_usage: &[],
            inline_for_tpl: &[],
        };
        blaze_body::unified::encode(&input, alloc).unwrap_or_else(|e| panic!("encode const_42 BZIR01: {e:?}"))
    }

    #[test]
    fn unified_catalog_and_mono_worker_lower_bzir01_end_to_end() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        let add_one_ir = make_add_one_bzir(alloc);
        let caller_ir = make_caller_bzir(K_CALLER, K_ADD_ONE, alloc);
        let const_42_ir = make_const_42_bzir(alloc);

        let h_add_one = fn_head_bytes(K_ADD_ONE, FnRowKind::Free, alloc);
        let h_caller = fn_head_bytes(K_CALLER, FnRowKind::Free, alloc);
        let h_const = fn_head_bytes(K_CONST_42, FnRowKind::Const, alloc);

        let mut builder = UnifiedCatalogBuilder::new_in(alloc);
        assert!(builder.add_body_bytes(add_one_ir.as_slice()).is_ok());
        assert!(builder.add_body_bytes(caller_ir.as_slice()).is_ok());
        assert!(builder.add_body_bytes(const_42_ir.as_slice()).is_ok());
        assert!(builder.add_head_bytes(h_add_one.as_slice()).is_ok());
        assert!(builder.add_head_bytes(h_caller.as_slice()).is_ok());
        assert!(builder.add_head_bytes(h_const.as_slice()).is_ok());
        let catalog = builder.build().unwrap_or_else(|e| panic!("build catalog: {e}"));

        let mut frame = Frame::new(Tag::Infer).unwrap_or_else(|e| panic!("fn frame: {e:?}"));
        let cfg = UnifiedAdtsConfig::new(Panic::Abort, OverflowChecks::Off, UbChecks::Off);
        let mut worker = MonoWorker::new(&catalog, cfg, &mut frame);

        // 1. Lower `add_one` twice and assert byte-for-byte deterministic LIR across O(1) frame resets.
        let out1 = worker
            .build_mono_lir(K_ADD_ONE, &[], alloc)
            .unwrap_or_else(|e| panic!("build add_one 1: {e}"));
        let out2 = worker
            .build_mono_lir(K_ADD_ONE, &[], alloc)
            .unwrap_or_else(|e| panic!("build add_one 2: {e}"));
        assert!(!out1.lir_bytes.is_empty());
        assert_eq!(out1.lir_bytes.as_slice(), out2.lir_bytes.as_slice(), "LIR output must be deterministic");
        assert!(blaze_lir::persist::read(out1.lir_bytes.as_slice()).is_ok(), "persisted LIR must verify");

        // 2. Lower `caller` (which references `K_ADD_ONE` in RefEntry[]) -> verified LIR with 1 callee ref.
        let caller_out = worker
            .build_mono_lir(K_CALLER, &[], alloc)
            .unwrap_or_else(|e| panic!("build caller: {e}"));
        assert_eq!(caller_out.ref_count, 1, "caller must record 1 callee ref");
        assert!(blaze_lir::persist::read(caller_out.lir_bytes.as_slice()).is_ok());

        // 3. Emit sealed AArch64 CodeRecord directly from `BZIR01` with zero LazyProgram.
        let code_bytes = worker
            .build_mono_code_record(K_ADD_ONE, &[], Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true }, alloc)
            .unwrap_or_else(|e| panic!("emit code record: {e}"));
        assert!(blaze_tier::record::read(code_bytes.as_slice()).is_ok(), "sealed bzcode10 record must open");

        // 4. Evaluate `const ANSWER: u32 = 42` directly from `BZIR01` -> canonical `BZCV01` record.
        let cv = worker
            .eval_const_bzcv(K_CONST_42, &[], Limits::DEFAULT, alloc)
            .unwrap_or_else(|e| panic!("eval_const_bzcv: {e}"));
        let verified_cv = blaze_body_eval::bzcv::decode(cv.bzcv_bytes.as_slice())
            .unwrap_or_else(|e| panic!("decode BZCV01: {e:?}"));
        assert_eq!(verified_cv.alloc_count(), 1);
        assert_eq!(verified_cv.alloc_bytes(0), Some(&42u32.to_le_bytes()[..]));
        assert_eq!(worker.built_count(), 4);
        assert_eq!(worker.eval_count(), 1);
    }

    /// Planted-bug control (Rule 23): a `BZIR01` body whose `RefEntry` names an item missing from
    /// `UnifiedCatalog` MUST be rejected at construction time (`resolve_body_refs`, `UnifiedAdts::new_in`,
    /// and `MonoWorker::build_mono_lir`), never reaching `build_unified`.
    #[test]
    fn resolved_ref_rejects_missing_ref_at_construction_time() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        let caller_ir = make_caller_bzir(K_CALLER, K_MISSING, alloc);
        let h_caller = fn_head_bytes(K_CALLER, FnRowKind::Free, alloc);

        let mut builder = UnifiedCatalogBuilder::new_in(alloc);
        let ir = builder
            .add_body_bytes(caller_ir.as_slice())
            .unwrap_or_else(|e| panic!("open caller BZIR01: {e}"));
        assert!(builder.add_head_bytes(h_caller.as_slice()).is_ok());
        // Intentionally omit `K_MISSING`'s head from `catalog`!
        let catalog = builder.build().unwrap_or_else(|e| panic!("build catalog: {e}"));

        // 1. Direct `resolve_body_refs` rejects `K_MISSING`.
        assert!(matches!(
            catalog.resolve_body_refs(ir, alloc),
            Err(CatalogError::MissingRef { owner, missing }) if owner == K_CALLER && missing == K_MISSING
        ));

        // 2. `UnifiedAdts::new_in` rejects `K_MISSING` before any `Adts` method can be called.
        let cfg = UnifiedAdtsConfig::new(Panic::Abort, OverflowChecks::Off, UbChecks::Off);
        assert!(matches!(
            UnifiedAdts::new_in(&catalog, ir, cfg, alloc),
            Err(CatalogError::MissingRef { owner, missing }) if owner == K_CALLER && missing == K_MISSING
        ));

        // 3. `MonoWorker::build_mono_lir` rejects `K_MISSING` at construction time.
        let mut frame = Frame::new(Tag::Infer).unwrap_or_else(|e| panic!("fn frame: {e:?}"));
        let mut worker = MonoWorker::new(&catalog, cfg, &mut frame);
        assert!(matches!(
            worker.build_mono_lir(K_CALLER, &[], alloc),
            Err(MonoWorkerError::Catalog(CatalogError::MissingRef { owner, missing }))
                if owner == K_CALLER && missing == K_MISSING
        ));
    }

    #[test]
    fn fn_row_facts_and_head_view_round_trip_and_reject_corrupt_bytes() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        assert_eq!(core::mem::size_of::<FnRowFacts>(), 32);

        let raw = fn_head_bytes(K_ADD_ONE, FnRowKind::Free, alloc);
        let view = HeadView::open_extended(raw.as_slice()).unwrap_or_else(|e| panic!("open_extended: {e}"));
        assert_eq!(view.key(), K_ADD_ONE);
        assert_eq!(view.kind(), HeadViewKind::Fn);
        assert_eq!(view.fn_facts().and_then(|f| f.abi_enum()), Some(blaze_build::Abi::Rust));

        let mut bad = raw.to_vec();
        bad[0] ^= 0xff;
        assert!(HeadView::open_extended(bad.as_slice()).is_err());
    }
}
