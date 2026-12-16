//! The summary and its checks over verified AIR fixtures.
//!
//! Items: k10 `Cell::set` as its body is after inlining `UnsafeCell::get` (the shared pointer
//! made mutable: the one primitive); k20 a `static X: AtomicU32`; k21 a `static Y: u32`; k40 a
//! memo's `get_or_compute<#[blaze::pure] F>`; k50 `__rust_alloc`.

use core::convert::Infallible;

use blaze_typeck::typed_body::{
    AirBody, AirBodyBuilder, AirBodyView, AirTy, AssertKind, BinOp, Block, BlockDecl, BlockKind, BorrowKind,
    Callee, CalleeId, CastKind, ClosureKind, ConstDecl, ConstId, ConstKind, ItemId, LoanDecl,
    Local, LocalDecl, LocalKind, Operand, Place, PlaceId, PortableTy, PortableTys, Proj, Range,
    RefEntry, Span, Statement, StmtKind, SuspendKind, SwitchCase, Unwind, Value, ref_kind,
};
use blaze_ids::Fingerprint;
use blaze_own::{Alloc, LinearGuard};

use blaze_ty::effect_ty::{EffectError, EffectSet};

use crate::check::{Declared, Judged, chain, check_bound_args, check_declared, judge};
use crate::facts::{Answer, DropStyle, EffectFacts, RowFrom, Shape, StaticKind, Target, Unseen};
use crate::guard;
use crate::scan::{Cause, Op, ScanError, scan};
use crate::solve::{Known, Solver, Source};

const UNIT: AirTy = AirTy(0);
const WORD: AirTy = AirTy(1);
const CELL: AirTy = AirTy(2);
const SHARED_CELL: AirTy = AirTy(3);
const CONST_CELL_PTR: AirTy = AirTy(4);
const MUT_WORD_PTR: AirTy = AirTy(5);
const EXCL_CELL: AirTy = AirTy(6);
const CAPTURING: AirTy = AirTy(7);
const SHARED_CAPTURING: AirTy = AirTy(8);
const NONCAPTURING: AirTy = AirTy(9);
const SHARED_NONCAPTURING: AirTy = AirTy(10);
const SHARED_WORD: AirTy = AirTy(11);
const ATOMIC: AirTy = AirTy(12);
const SHARED_ATOMIC: AirTy = AirTy(13);
const BOOL: AirTy = AirTy(14);
const FLOAT: AirTy = AirTy(15);
const SHARED_WORD_REF: AirTy = AirTy(16);
const SUB_ROOTS: u32 = 80;

const KEYS: &[u128] = &[
    0x03, 0x04, 0x10, 0x11, 0x12, 0x18, 0x19, 0x1a, 0x1b, 0x20, 0x21, 0x30, 0x31, 0x40, 0x50, 0x60,
    0x61, 0x72, 0x99,
];

/// The world: bodies by key, statics, foreign functions, and callable bounds.
struct World {
    /// Keys whose body is known to exist but whose record is still pending.
    pending: &'static [u128],
}

const WORLD: World = World { pending: &[] };

fn item(key: u128) -> ItemId {
    ItemId(u32::try_from(KEYS.binary_search(&key).expect("fixture item")).expect("fixture item id"))
}

fn fixture(inst: u128) -> AirBody using alloc: Alloc<'_> {
    let mut tys = PortableTys::new();
    for ty in [
        PortableTy::Unit,
        PortableTy::U32,
        PortableTy::Adt { item: item(0x03), args: Range::EMPTY },
        PortableTy::SharedRef(CELL),
        PortableTy::RawConst(CELL),
        PortableTy::RawMut(WORD),
        PortableTy::MutRef(CELL),
        PortableTy::Closure { item: item(0x30), ordinal: 0, args: Range::EMPTY },
        PortableTy::SharedRef(CAPTURING),
        PortableTy::Closure { item: item(0x31), ordinal: 0, args: Range::EMPTY },
        PortableTy::SharedRef(NONCAPTURING),
        PortableTy::SharedRef(WORD),
        PortableTy::Adt { item: item(0x04), args: Range::EMPTY },
        PortableTy::SharedRef(ATOMIC),
        PortableTy::Bool,
        PortableTy::F32,
        PortableTy::SharedRef(SHARED_WORD),
    ] {
        tys.push(ty);
    }
    let mut f = Fixture { body: AirBodyBuilder::new(tys), block_start: 0 };
    for &key in KEYS {
        let kind = match key {
            0x03 | 0x04 => ref_kind::ADT,
            0x20 | 0x21 => ref_kind::STATIC,
            0x30 | 0x31 => ref_kind::CLOSURE_OWNER,
            0x60 => ref_kind::INTRINSIC,
            _ => ref_kind::FN,
        };
        f.body.refs.push(RefEntry::new(Fingerprint(key), Range::EMPTY, 0, kind, 0));
    }
    let ret_ty = if matches!(inst, 0x14 | 0x15 | 0x16 | 0x31) { WORD } else { UNIT };
    let ret = f.local(ret_ty, LocalKind::Return);
    match inst {
        // Cell::set mutates through a writable pointer made from a shared reference.
        0x10 => {
            let this = f.local(SHARED_CELL, LocalKind::Param(0));
            let value = f.local(WORD, LocalKind::Param(1));
            let raw = f.local(CONST_CELL_PTR, LocalKind::Temp(0));
            let writable = f.local(MUT_WORD_PTR, LocalKind::Temp(1));
            let data = f.project(this, Proj::Deref, CELL);
            f.assign(raw, Value::RawAddress { place: data, mutable: false }, (0, 4));
            f.assign(
                writable,
                Value::Cast {
                    kind: CastKind::PtrToPtr,
                    operand: Operand::Copy(raw),
                    ty: MUT_WORD_PTR,
                },
                (5, 9),
            );
            let dst = f.project(writable, Proj::Deref, WORD);
            f.stmt(StmtKind::StorePlace { place: dst, value: Operand::Copy(value) }, (10, 14));
        }
        // Shared cell, shared reborrow of an exclusive cell, or a wholly local cell.
        0x11 | 0x13 | 0x34 => {
            let cell = match inst {
                0x11 => f.local(SHARED_CELL, LocalKind::Param(0)),
                0x34 => {
                    let exclusive = f.local(EXCL_CELL, LocalKind::Param(0));
                    let place = f.project(exclusive, Proj::Deref, CELL);
                    f.borrow_shared(place, SHARED_CELL)
                }
                _ => {
                    let place = f.local(CELL, LocalKind::Temp(0));
                    f.borrow_shared(place, SHARED_CELL)
                }
            };
            let one = f.constant(WORD, ConstKind::Scalar { bits: 1 });
            f.call(0x10, &[Operand::Copy(cell), one], (4, 16));
        }
        0x12 => {
            let cell = f.local(SHARED_CELL, LocalKind::Param(0));
            f.call(0x11, &[Operand::Copy(cell)], (0, 8));
        }
        0x14 => {
            let a = f.local(WORD, LocalKind::Param(0));
            let b = f.local(WORD, LocalKind::Param(1));
            f.assign(
                ret,
                Value::Binary { op: BinOp::Add, lhs: Operand::Copy(a), rhs: Operand::Copy(b) },
                (0, 5),
            );
        }
        0x15 | 0x16 | 0x1b => {
            let (ty, key) = if inst == 0x16 { (SHARED_WORD, 0x21) } else { (SHARED_ATOMIC, 0x20) };
            let ptr = f.local(ty, LocalKind::Temp(0));
            let addr = f.constant(ty, ConstKind::StaticAddr(item(key)));
            f.assign(ptr, Value::Use(addr), (0, 1));
            if inst == 0x16 {
                let value = f.project(ptr, Proj::Deref, WORD);
                f.stmt(StmtKind::LoadPlace { dest: ret, place: value }, (2, 3));
            } else if inst == 0x1b {
                f.call(0x1a, &[], (2, 6));
            }
        }
        0x17 => {
            let size = f.constant(WORD, ConstKind::Scalar { bits: 8 });
            f.call(0x50, &[size, size], (0, 9));
        }
        0x18 => f.call(0x19, &[], (0, 3)),
        0x19 => f.call(0x18, &[], (0, 3)),
        0x1a => f.call(0x1b, &[], (0, 4)),
        0x30 => {
            let env = f.local(SHARED_CAPTURING, LocalKind::Param(0));
            let closure = f.project(env, Proj::Deref, CAPTURING);
            let field = f.project(closure, Proj::Field(0), SHARED_CELL);
            let cell = f.local(SHARED_CELL, LocalKind::Temp(0));
            f.assign(cell, Value::Use(Operand::Copy(field)), (0, 1));
            let one = f.constant(WORD, ConstKind::Scalar { bits: 1 });
            f.call(0x10, &[Operand::Copy(cell), one], (2, 10));
        }
        0x31 => {
            f.local(SHARED_NONCAPTURING, LocalKind::Param(0));
            let seven = f.constant(WORD, ConstKind::Scalar { bits: 7 });
            f.assign(ret, Value::Use(seven), (0, 1));
        }
        0x32 | 0x33 => {
            let (ty, owner, captures) = if inst == 0x32 {
                let cell = f.local(SHARED_CELL, LocalKind::Param(0));
                (CAPTURING, 0x30, f.operands(&[Operand::Copy(cell)]))
            } else {
                (NONCAPTURING, 0x31, Range::EMPTY)
            };
            let dest = f.local(ty, LocalKind::Temp(0));
            let callee = f.callee(owner);
            f.stmt(StmtKind::MakeClosure { dest, callee, captures, kind: ClosureKind::Fn }, (0, 4));
            f.call(0x40, &[Operand::Move(dest)], (5, 25));
        }
        0x61 => f.call(0x60, &[], (0, 13)),
        0x62 => f.call(0x61, &[], (0, 10)),
        0x63 => {
            f.call(0x61, &[], (0, 10));
            f.call(0x50, &[], (12, 24));
        }
        0x70 => f.call(0x99, &[], (0, 8)),
        0x71 | 0x73 => {
            let context = f.local(SHARED_CELL, LocalKind::Param(0));
            let place = f.local(CELL, LocalKind::Param(1));
            let is_bump_alloc = inst == 0x73;
            f.stmt(
                StmtKind::DropWith {
                    place,
                    ctx: f.body.places[context.index()].local,
                    is_bump_alloc,
                    needs_drop: !is_bump_alloc,
                    next: Block(1),
                    unwind: Unwind::Continue,
                },
                (0, 10),
            );
        }
        0x72 => {
            f.local(EXCL_CELL, LocalKind::Param(0));
            let ctx = f.local(SHARED_CELL, LocalKind::Param(1));
            let one = f.constant(WORD, ConstKind::Scalar { bits: 1 });
            f.call(0x10, &[Operand::Copy(ctx), one], (0, 10));
        }
        0x74 => {
            let zero = f.constant(WORD, ConstKind::Scalar { bits: 0 });
            f.body.cases.push(SwitchCase { value: 0, target: Block(1) });
            let cases = Range { start: 0, end: 1 };
            f.stmt(StmtKind::SwitchInt { on: zero, cases, otherwise: Block(0) }, (0, 10));
        }
        0x75 => {
            let one = f.constant(WORD, ConstKind::Scalar { bits: 1 });
            let dest = f.local(WORD, LocalKind::Temp(0));
            let kind = SuspendKind::Do { operand: one, dest };
            f.stmt(StmtKind::Suspend { kind, resume: Block(1), drop: Block(2) }, (0, 10));
            f.stmt(StmtKind::Return, (0, 0));
            f.stmt(StmtKind::Cancelled, (0, 0));
        }
        0x76 | 0x77 => {
            let input = f.local(BOOL, LocalKind::Param(0));
            let cond = f.local(BOOL, LocalKind::Temp(0));
            let value = if inst == 0x76 {
                f.constant(BOOL, ConstKind::Scalar { bits: 1 })
            } else {
                Operand::Copy(input)
            };
            f.assign(cond, Value::Use(value), (0, 1));
            f.stmt(StmtKind::Assert {
                cond: Operand::Copy(cond),
                expected: true,
                kind: AssertKind::User,
                msg: Range::EMPTY,
                next: Block(1),
                unwind: Unwind::Unreachable,
            }, (1, 2));
            f.stmt(StmtKind::DropPlace {
                place: cond,
                next: Block(2),
                unwind: Unwind::Unreachable,
            }, (2, 3));
        }
        0x78 | 0x79 => {
            // Both comparisons are true, but comparing the encodings gives false.
            let (op, a, b): (BinOp, u128, u128) = if inst == 0x78 {
                (BinOp::Eq, 0, 0x8000_0000) // 0.0 == -0.0
            } else {
                (BinOp::Ne, 0x7fc0_0000, 0x7fc0_0000) // NaN != NaN
            };
            let lhs = f.constant(FLOAT, ConstKind::Scalar { bits: a });
            let rhs = f.constant(FLOAT, ConstKind::Scalar { bits: b });
            let cond = f.local(BOOL, LocalKind::Temp(0));
            f.assign(cond, Value::Binary { op, lhs, rhs }, (0, 1));
            f.body.cases.push(SwitchCase { value: 1, target: Block(1) });
            let cases = Range { start: 0, end: 1 };
            f.stmt(
                StmtKind::SwitchInt { on: Operand::Copy(cond), cases, otherwise: Block(2) },
                (1, 2),
            );
            f.call(0x50, &[], (2, 3));
        }
        0x7a => {
            let mut params = guard(blaze_own::cap::Vec::new(), alloc);
            for j in 0..SUB_ROOTS {
                params.push(f.local(SHARED_WORD, LocalKind::Param(j)));
            }
            // Whole facts in reverse parameter order, then an Exact reborrow of the same roots.
            let input = f.local(SHARED_WORD, LocalKind::Temp(0));
            for &param in params.iter().rev() {
                f.assign(input, Value::Use(Operand::Copy(param)), (0, 1));
            }
            // Reborrow from the original input so call feedback cannot weaken the Exact facts.
            let merged = f.local(SHARED_WORD, LocalKind::Temp(2));
            f.assign(merged, Value::Use(Operand::Copy(input)), (0, 1));
            let global = f.constant(SHARED_WORD, ConstKind::StaticAddr(item(0x21)));
            f.assign(merged, Value::Use(global), (0, 1));
            let word = f.project(input, Proj::Deref, WORD);
            let reborrow = f.borrow_shared(word, SHARED_WORD);
            f.assign(merged, Value::Use(Operand::Copy(reborrow)), (1, 2));
            let first = Operand::Copy(params[0]);
            f.call(0x11, &[Operand::Copy(merged), first], (2, 3));
            // Passing the slot also flows Opaque facts back into it during settlement.
            let slot = f.borrow_shared(merged, SHARED_WORD_REF);
            f.call(0x12, &[first, Operand::Copy(slot)], (3, 4));
        }
        _ => panic!("no body k{inst:x}"),
    }
    if inst != 0x75 {
        f.stmt(StmtKind::Return, (0, 0));
    }
    let Fixture { body, .. } = f;
    body.finish()
}

#[blaze::linear]
struct Fixture {
    body: AirBodyBuilder,
    block_start: u32,
}

impl Fixture {
    fn local(&mut self, ty: AirTy, kind: LocalKind) -> PlaceId using alloc: Alloc<'_> {
        let local = Local(u32::try_from(self.body.locals.len()).expect("fixture locals"));
        let place = PlaceId(u32::try_from(self.body.places.len()).expect("fixture places"));
        self.body.locals.push(LocalDecl {
            ty,
            kind,
            mutable: true,
            drop_context: None,
            region_alloc: false,
        });
        self.body.places.push(Place { local, ty, parent: None, projection: None });
        place
    }

    fn project(&mut self, base: PlaceId, projection: Proj, ty: AirTy) -> PlaceId using alloc: Alloc<'_>
    {
        let place = PlaceId(u32::try_from(self.body.places.len()).expect("fixture places"));
        let local = self.body.places[base.index()].local;
        self.body.places.push(Place {
            local,
            ty,
            parent: Some(base),
            projection: Some(projection),
        });
        place
    }

    fn constant(&mut self, ty: AirTy, kind: ConstKind) -> Operand using alloc: Alloc<'_> {
        let id = ConstId(u32::try_from(self.body.consts.len()).expect("fixture constants"));
        self.body.consts.push(ConstDecl { ty, kind });
        Operand::Const(id)
    }

    fn operands(&mut self, ops: &[Operand]) -> Range using alloc: Alloc<'_> {
        let start = u32::try_from(self.body.operands.len()).expect("fixture operands");
        self.body.operands.extend_from_slice(ops);
        Range { start, end: u32::try_from(self.body.operands.len()).expect("fixture operands") }
    }

    fn callee(&mut self, key: u128) -> CalleeId using alloc: Alloc<'_> {
        let id = CalleeId(u32::try_from(self.body.callees.len()).expect("fixture callees"));
        let item = item(key);
        let args = Range::EMPTY;
        let callee = if key == 0x60 {
            Callee::Intrinsic { item, args }
        } else {
            Callee::FnItem { item, args }
        };
        self.body.callees.push(callee);
        id
    }

    fn call(&mut self, key: u128, args: &[Operand], span: (u32, u32)) using alloc: Alloc<'_>
    {
        let callee = self.callee(key);
        let args = self.operands(args);
        let next = Some(Block(u32::try_from(self.body.blocks.len() + 1).expect("fixture blocks")));
        let dest = Some(PlaceId(0));
        let unwind = Unwind::Continue;
        let stmt = if key == 0x60 {
            StmtKind::Intrinsic { callee, args, dest, next, unwind }
        } else {
            StmtKind::CallPoly {
                callee,
                witness_args: Range::EMPTY,
                using_args: Range::EMPTY,
                args,
                dest,
                next,
                unwind,
            }
        };
        self.stmt(stmt, span);
    }

    fn borrow_shared(&mut self, place: PlaceId, ty: AirTy) -> PlaceId using alloc: Alloc<'_> {
        let dest = self.local(ty, LocalKind::Temp(1));
        let statement = u32::try_from(self.body.statements.len()).expect("fixture statements");
        let loan = u32::try_from(self.body.loans.len()).expect("fixture loans");
        let kind = BorrowKind::Shared;
        let origin = self.body.origins;
        self.body.origins += 1;
        self.body.loans.push(LoanDecl { place, kind, origin, statement });
        self.stmt(StmtKind::BorrowPlace { dest, place, kind, loan }, (0, 3));
        dest
    }

    fn assign(&mut self, dest: PlaceId, value: Value, span: (u32, u32)) using alloc: Alloc<'_>
    {
        self.stmt(StmtKind::Assign { dest, value }, span);
    }

    fn stmt(&mut self, kind: StmtKind, (lo, hi): (u32, u32)) using alloc: Alloc<'_>
    {
        self.body.statements.push(Statement { kind, span: Span { lo, hi } });
        if kind.is_terminator() {
            let end = u32::try_from(self.body.statements.len()).expect("fixture statements");
            self.body.blocks.push(BlockDecl {
                stmts: Range { start: self.block_start, end },
                kind: BlockKind::Normal,
            });
            self.block_start = end;
        }
    }
}

struct Facts<'a> {
    body: AirBodyView<'a>,
}

impl EffectFacts for Facts<'_> {
    type Inst = u128;
    type Need = u128;
    type Error = Infallible;

    fn shape(&self, ty: AirTy) -> Result<Answer<Shape, u128>, Infallible> {
        Ok(Answer::Have(match self.body.tys.get(ty).expect("fixture type") {
            PortableTy::Unit | PortableTy::U32 => Shape::Scalar,
            PortableTy::SharedRef(pointee) => Shape::Ref { mutable: false, pointee },
            PortableTy::MutRef(pointee) => Shape::Ref { mutable: true, pointee },
            PortableTy::RawConst(pointee) => Shape::Ptr { mutable: false, pointee },
            PortableTy::RawMut(pointee) => Shape::Ptr { mutable: true, pointee },
            PortableTy::Bool | PortableTy::Char | PortableTy::Never | PortableTy::I8
            | PortableTy::I16 | PortableTy::I32 | PortableTy::I64 | PortableTy::I128
            | PortableTy::Isize | PortableTy::U8 | PortableTy::U16 | PortableTy::U64
            | PortableTy::U128 | PortableTy::Usize | PortableTy::BitInt { .. }
            | PortableTy::F16 | PortableTy::F32 | PortableTy::F64 | PortableTy::F128
            | PortableTy::Str | PortableTy::OutRef(_) | PortableTy::Slice(_)
            | PortableTy::Array(..) | PortableTy::ArrayGeneric(..) | PortableTy::Tuple(_)
            | PortableTy::Adt { .. } | PortableTy::FnDef { .. } | PortableTy::FnPtr { .. }
            | PortableTy::Closure { .. } | PortableTy::Coroutine { .. } | PortableTy::Future { .. }
            | PortableTy::DynTrait(_) | PortableTy::Param(_) | PortableTy::ConstParam(_)
            | PortableTy::ConstValue { .. } | PortableTy::Opaque { .. } | PortableTy::Alias { .. }
            | PortableTy::ExTrait { .. } | PortableTy::ExProjection { .. } | PortableTy::ExAuto(_)
            | PortableTy::Foreign(_) | PortableTy::Record { .. } | PortableTy::Union(_)
            | PortableTy::Pattern { .. } | PortableTy::Capability(_) | PortableTy::Secret(_) => Shape::Other,
        }))
    }

    fn static_kind(&self, item: ItemId) -> Result<Answer<StaticKind, u128>, Infallible> {
        Ok(Answer::Have(match self.body.refs[item.index()].fingerprint().0 {
            0x20 => StaticKind::Interior,
            0x21 => StaticKind::Frozen,
            k => panic!("no static k{k:x}"),
        }))
    }

    fn callee(&self, callee: Callee) -> Result<Answer<Target<u128>, u128>, Infallible> {
        let item = match callee {
            Callee::FnItem { item, .. }
            | Callee::Method { item, .. }
            | Callee::Intrinsic { item, .. } => item,
            Callee::Value(_) | Callee::WitnessMethod { .. } => {
                panic!("unexpected fixture callee {callee:?}")
            }
        };
        Ok(Answer::Have(match self.body.refs[item.index()].fingerprint().0 {
            0x40 => Target::Row { row: EffectSet::ALLOC, from: RowFrom::Trusted },
            0x50 => Target::Row { row: EffectSet::ALLOC, from: RowFrom::Foreign },
            0x60 => Target::Row {
                row: crate::facts::intrinsic_effect_row("gpu_barrier").expect("gpu_barrier row"),
                from: RowFrom::Intrinsic,
            },
            0x99 => Target::Unseen(Unseen::Foreign),
            key => Target::Body(key),
        }))
    }

    fn callable(&self, ty: AirTy) -> Result<Answer<Target<u128>, u128>, Infallible> {
        let ty = self.body.tys.get(ty).expect("fixture type");
        let target = if let PortableTy::Closure { item, .. } = ty {
            Target::Body(self.body.refs[item.index()].fingerprint().0)
        } else {
            Target::Unseen(Unseen::FnPtr)
        };
        Ok(Answer::Have(target))
    }

    fn drop_glue(
        &self,
        ty: AirTy,
        style: DropStyle,
    ) -> Result<Answer<Option<Target<u128>>, u128>, Infallible> {
        let target = match (ty, style) {
            (
                CELL,
                DropStyle::Contextual {
                    context: SHARED_CELL,
                    is_bump_alloc: false,
                    needs_drop: true,
                },
            ) => Some(Target::Body(0x72)),
            (
                CELL,
                DropStyle::Contextual {
                    context: SHARED_CELL,
                    is_bump_alloc: true,
                    needs_drop: false,
                },
            )
            | (_, DropStyle::Ordinary) => None,
            (_, DropStyle::Contextual { .. }) => panic!("unexpected fixture drop of {ty:?} with {style:?}"),
        };
        Ok(Answer::Have(target))
    }

    fn bound(
        &self,
        callee: Callee,
        arg: u32,
    ) -> Result<Answer<Option<EffectSet>, u128>, Infallible> {
        Ok(Answer::Have(match (callee, arg) {
            (Callee::FnItem { item, .. }, 0)
                if self.body.refs[item.index()].fingerprint().0 == 0x40 =>
            {
                Some(EffectSet::PURE_BOUND)
            }
            (Callee::FnItem { .. } | Callee::Value(_) | Callee::WitnessMethod { .. }
            | Callee::Method { .. } | Callee::Intrinsic { .. }, _) => None,
        }))
    }
}

/// Builds and scans each verified AIR body the solver asks for.
struct Src<'w> {
    world: &'w World,
}

impl<'w> Source for Src<'w> {
    type Inst = u128;
    type Need = u128;
    type Error = ScanError<Infallible>;

    fn ask(
        &mut self,
        inst: u128,
    ) -> Result<Answer<Known<u128>, u128>, ScanError<Infallible>> using alloc: Alloc<'_> {
        if self.world.pending.contains(&inst) {
            return Ok(Answer::Need(inst));
        }
        let body = guard(fixture(inst), alloc);
        let verified =
            body.verify().unwrap_or_else(|e| panic!("k{inst:x} AIR verification failed: {e:?}"));
        let facts = Facts { body: verified.view() };
        Ok(match scan(verified, &facts)? {
            Answer::Have(s) => Answer::Have(Known::Scan(s)),
            Answer::Need(n) => Answer::Need(n),
        })
    }
}

fn solved(world: &World, roots: &[u128]) -> Solver<u128> using alloc: Alloc<'_> {
    let mut solver = guard(Solver::new(), alloc);
    let mut src = Src { world };
    for &root in roots {
        match solver.solve(root, &mut src) {
            Ok(Answer::Have(())) => {}
            Ok(Answer::Need(n)) => panic!("needs k{n:x}"),
            Err(e) => panic!("{e:?}"),
        }
    }
    LinearGuard::dismiss(solver)
}

fn judged(root: u128) -> Judged<u128> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let solver = guard(solved(&WORLD, &[root]), alloc);
        match solver.summary(root) {
            Some(s) => judge(s),
            None => panic!("k{root:x} not settled"),
        }
    }
}

fn pure(root: u128) -> Result<(), crate::check::Violation<u128>> {
    check_declared(&judged(root), Declared::Bound(EffectSet::PURE_BOUND))
}

#[test]
fn substitutions_join_by_argument_and_root_in_first_seen_order() {
    use crate::{Mode, Root, Sub};

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let body = guard(fixture(0x7a), alloc);
        let verified = body.verify().expect("substitution fixture");
        let facts = Facts { body: verified.view() };
        let Answer::Have(result) = scan(verified, &facts).expect("scan substitutions") else {
            panic!("unexpected pending fixture");
        };
        let result = guard(result, alloc);
        assert_eq!(result.calls.len(), 2);
        let mut direct = result.subs_of(&result.calls[0]).iter().copied();
        let mut indirect = result.subs_of(&result.calls[1]).iter().copied();
        let first = Sub { arg: 0, root: Root::Param(0), floor: Mode::Excl };
        assert_eq!(indirect.next(), Some(first));
        let params = (0..SUB_ROOTS).rev().map(Root::Param);
        for root in params.chain(core::iter::once(Root::Global)) {
            // Only the direct Opaque facts take the shared hop of the slot's value.
            assert_eq!(direct.next(), Some(Sub { arg: 0, root, floor: Mode::Shared }));
            assert_eq!(indirect.next(), Some(Sub { arg: 1, root, floor: Mode::Excl }));
        }
        assert_eq!(direct.next(), Some(Sub { arg: 1, ..first }));
        assert_eq!(direct.next(), None);
        assert_eq!(indirect.next(), None);
    }
}

#[test]
fn assert_folding_keeps_the_definition_of_a_temp_dropped_at_scope_exit() {
    assert!(!judged(0x76).row.contains(EffectSet::PANIC));
    assert!(judged(0x77).row.contains(EffectSet::PANIC));
}

#[test]
fn float_comparisons_keep_reachable_allocation_effects() {
    assert!(judged(0x78).row.contains(EffectSet::ALLOC));
    assert!(judged(0x79).row.contains(EffectSet::ALLOC));
}

/// The bodies a refusal's chain walks for `word` (index into `EffectSet::WORDS`).
fn assert_chain(root: u128, word: usize, expected: &[u128]) {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let solver = guard(solved(&WORLD, &[root]), alloc);
        let Some(s) = solver.summary(root) else { panic!("not settled") };
        let j = judge(s);
        let Some(first) = j.witness[word] else { panic!("k{root:x} has no word {word}") };
        let steps = guard(chain(root, first, word, |i| solver.summary(i)), alloc);
        assert!(steps.iter().map(|s| s.body).eq(expected.iter().copied()));
    }
}

const STATE: usize = 4;

// ---- accepted ----

#[test]
fn a_pure_fn_is_pure() {
    assert_eq!(judged(0x14).row, EffectSet::PURE);
    assert_eq!(pure(0x14), Ok(()));
}

#[test]
fn an_allocating_fn_declared_expect_alloc() {
    let j = judged(0x17);
    assert_eq!(j.row, EffectSet::ALLOC);
    assert_eq!(check_declared(&j, Declared::Exact(EffectSet::ALLOC)), Ok(()));
    // The rejected control: the same body declared `expect()`.
    let v = check_declared(&j, Declared::Exact(EffectSet::PURE)).unwrap_err();
    assert_eq!(v.error, EffectError::UndeclaredEffects { missing: EffectSet::ALLOC });
    assert_eq!(v.witness.map(|w| w.cause), Some(Cause::Row(RowFrom::Foreign)));
    // And a word declared that no site has is stale.
    let stale =
        check_declared(&j, Declared::Exact(EffectSet::ALLOC.union(EffectSet::PANIC))).unwrap_err();
    assert_eq!(stale.error, EffectError::UnfulfilledEffects { extra: EffectSet::PANIC });
}

#[test]
fn own_cell_and_exclusive_cell_are_not_state() {
    assert_eq!(pure(0x13), Ok(()));
    assert_eq!(pure(0x34), Ok(()));
}

#[test]
fn a_frozen_static_is_not_state() {
    assert_eq!(pure(0x16), Ok(()));
}

#[test]
fn a_no_capture_closure_passes_a_pure_bound() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let solver = guard(solved(&WORLD, &[0x31, 0x33]), alloc);
        let Some(caller) = solver.summary(0x33) else { panic!("not settled") };
        assert_eq!(caller.row, EffectSet::ALLOC);
        let bad = check_bound_args(solver.bound_args(0x33), |i| solver.summary(i))
            .unwrap_or_else(|i| panic!("k{i:x} unsolved"));
        let bad = guard(bad, alloc);
        assert!(bad.is_empty());
    }
}

// ---- rejected ----

#[test]
fn a_pure_fn_writing_a_cell() {
    let v = pure(0x11).unwrap_err();
    assert_eq!(v.word, EffectSet::STATE);
    assert_eq!(v.witness.map(|w| w.cause), Some(Cause::Call { callee: 0x10, via: Some(0) }));
    assert_chain(0x11, STATE, &[0x11, 0x10]);
}

#[test]
fn a_pure_fn_writing_a_cell_two_levels_down() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        assert!(pure(0x12).is_err());
        assert_chain(0x12, STATE, &[0x12, 0x11, 0x10]);
        let solver = guard(solved(&WORLD, &[0x12]), alloc);
        let Some(leaf) = solver.summary(0x10) else { panic!("not settled") };
        let Some(via) = leaf.via.first() else { panic!("k10 has no via") };
        assert_eq!(via.witness.cause, Cause::Op(Op::SharedToMut));
    }
}

#[test]
fn a_pure_fn_reading_a_static_atomic() {
    let v = pure(0x15).unwrap_err();
    assert_eq!(v.witness.map(|w| w.cause), Some(Cause::Op(Op::InteriorStatic(Fingerprint(0x20)))));
}

#[test]
fn a_closure_capturing_a_cell_fails_a_pure_bound() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let solver = guard(solved(&WORLD, &[0x30, 0x32]), alloc);
        let bad = check_bound_args(solver.bound_args(0x32), |i| solver.summary(i))
            .unwrap_or_else(|i| panic!("k{i:x} unsolved"));
        let bad = guard(bad, alloc);
        assert_eq!(bad.len(), 1);
        assert_eq!(bad[0].extra, EffectSet::STATE);
        assert_eq!(bad[0].arg.value, Target::Body(0x30));
        assert_eq!(bad[0].witness.map(|w| w.cause), Some(Cause::Call { callee: 0x10, via: Some(0) }));
    }
}

#[test]
fn mutual_recursion_one_impure_rejects_both() {
    // The pure pair: recursion is `diverge`, which `pure` allows.
    for k in [0x18, 0x19] {
        let j = judged(k);
        assert_eq!(j.row, EffectSet::DIVERGE, "k{k:x}");
        assert_eq!(check_declared(&j, Declared::Bound(EffectSet::PURE_BOUND)), Ok(()));
    }
    for k in [0x1a, 0x1b] {
        let v = pure(k).unwrap_err();
        assert_eq!(v.word, EffectSet::STATE, "k{k:x}");
    }
    assert_chain(0x1a, STATE, &[0x1a, 0x1b]);
}

// ---- needs ----

#[test]
fn a_missing_callee_is_a_need_then_resumes() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        // The dependency can arrive after the initial solve.
        let waiting = World { pending: &[0x11] };
        let mut solver = guard(Solver::new(), alloc);
        let got = solver.solve(0x12, &mut Src { world: &waiting });
        assert!(matches!(got, Ok(Answer::Need(0x11))));
        assert!(solver.summary(0x12).is_none());
        // Made: the same solver resumes on top of what it kept.
        let got = solver.solve(0x12, &mut Src { world: &WORLD });
        assert!(matches!(got, Ok(Answer::Have(()))));
        let Some(s) = solver.summary(0x12) else { panic!("not settled") };
        assert!(judge(s).row.contains(EffectSet::STATE));
    }
}

#[test]
fn contextual_drop_passes_the_contexts_reach_to_the_destructor() {
    let v = pure(0x71).unwrap_err();
    assert_eq!(v.word, EffectSet::STATE);
    assert_eq!(v.witness.map(|w| w.cause), Some(Cause::Call { callee: 0x72, via: Some(1) }));
    assert_chain(0x71, STATE, &[0x71, 0x72, 0x10]);
    assert_eq!(pure(0x73), Ok(()));
}

#[test]
fn an_unselected_back_edge_does_not_diverge() {
    assert_eq!(judged(0x74).row, EffectSet::PURE);
}

#[test]
fn a_do_suspension_contributes_suspend() {
    let j = judged(0x75);
    assert_eq!(j.row, EffectSet::SUSPEND);
    assert!(j.witness.iter().flatten().any(|w| w.cause == Cause::Op(Op::Suspend)));
}

#[test]
fn convergent_propagates_up_call_graph_and_device_forbids_host_alloc() {
    // Leaf and caller both acquire DEVICE | CONVERGENT from `gpu_barrier`.
    let dev_conv = EffectSet::DEVICE.union(EffectSet::CONVERGENT);
    let j_leaf = judged(0x61);
    assert_eq!(j_leaf.row, dev_conv);
    assert_eq!(check_declared(&j_leaf, Declared::Exact(dev_conv)), Ok(()));

    let j_caller = judged(0x62);
    assert_eq!(j_caller.row, dev_conv);
    assert_eq!(check_declared(&j_caller, Declared::Exact(dev_conv)), Ok(()));
    // Caller declaring only `expect(device)` fails because `convergent` propagated up.
    let missing_conv = check_declared(&j_caller, Declared::Exact(EffectSet::DEVICE)).unwrap_err();
    assert_eq!(missing_conv.word, EffectSet::CONVERGENT);
    assert_chain(0x62, 7, &[0x62, 0x61]);

    // A device body calling host `alloc` is refused even if someone forged a bound allowing
    // `ALL_HOST_AND_DEVICE`.
    let j_bad = judged(0x63);
    assert!(j_bad.row.contains(EffectSet::DEVICE));
    assert!(j_bad.row.contains(EffectSet::ALLOC));
    let v_exact =
        check_declared(&j_bad, Declared::Exact(dev_conv.union(EffectSet::ALLOC))).unwrap_err();
    assert_eq!(v_exact.word, EffectSet::ALLOC);
    let v_bound =
        check_declared(&j_bad, Declared::Bound(EffectSet::ALL_HOST_AND_DEVICE)).unwrap_err();
    assert_eq!(v_bound.word, EffectSet::ALLOC);
}

#[test]
fn host_unseen_and_bound_marks_do_not_inject_device_effect() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        // Host bound marks (`noalloc`, `nopanic`, `nonblocking`) start from `HOST_ALL`, never `DEVICE`.
        let noalloc_nopanic = Declared::from_marks(false, true, true, false).expect("bound");
        assert_eq!(
            noalloc_nopanic,
            Declared::Bound(
                EffectSet::HOST_ALL.difference(EffectSet::ALLOC).difference(EffectSet::PANIC)
            )
        );
        let Declared::Bound(b) = noalloc_nopanic else { unreachable!() };
        assert!(!b.contains(EffectSet::DEVICE));
        assert!(!b.contains(EffectSet::CONVERGENT));

        // A body calling an unseen foreign function acquires `HOST_ALL` (NOT `DEVICE`), so a host
        // function declaring `nonblocking` fails ONLY on `block`, never on spurious `device_violations`.
        let mut solver = guard(Solver::new(), alloc);
        assert!(matches!(solver.solve(0x70, &mut Src { world: &WORLD }), Ok(Answer::Have(()))));
        let j = judge(solver.summary(0x70).expect("settled"));
        assert_eq!(j.row, EffectSet::HOST_ALL);
        assert!(!j.row.contains(EffectSet::DEVICE));

        // Host `nonblocking` bound: only `block` is missing (NOT `alloc`/`suspend`).
        let nonblocking = Declared::from_marks(false, false, false, true).expect("nonblocking");
        let v_host = check_declared(&j, nonblocking).unwrap_err();
        assert_eq!(v_host.error, EffectError::UndeclaredEffects { missing: EffectSet::BLOCK });

        // Calling a trusted `noalloc`+`nopanic` host function (`bound = HOST_ALL - {ALLOC, PANIC}`)
        // from another `noalloc`+`nopanic` host function passes cleanly.
        let trusted_host: Judged<u128> = Judged { row: b, witness: [None; crate::EFFECT_BITS] };
        assert_eq!(check_declared(&trusted_host, noalloc_nopanic), Ok(()));

        // Device code calling an unseen host function is STILL refused by `device_violations`.
        let v_dev = check_declared(&j, Declared::Exact(EffectSet::DEVICE)).unwrap_err();
        assert_eq!(
            v_dev.error,
            EffectError::UndeclaredEffects { missing: EffectSet::DEVICE_FORBIDDEN }
        );
    }
}

#[test]
fn foreign_and_core_arch_effect_tables_are_honest() {
    use crate::{EffectSet, core_arch_intrinsic_effect_row, foreign_effect_row};

    // Pure C memory/string primitives.
    assert_eq!(foreign_effect_row("memcmp"), Some(EffectSet::PURE));
    assert_eq!(foreign_effect_row("memcpy"), Some(EffectSet::PURE));
    assert_eq!(foreign_effect_row("strlen"), Some(EffectSet::PURE));

    // Non-blocking, non-allocating OS queries have STATE only (no ALLOC/PANIC/BLOCK).
    for sym in [
        "pthread_self",
        "pthread_threadid_np",
        "pthread_get_stackaddr_np",
        "pthread_get_stacksize_np",
        "pthread_getattr_np",
        "pthread_attr_getstack",
        "pthread_attr_destroy",
        "clock_gettime",
        "mach_absolute_time",
        "mach_timebase_info",
        "getpid",
        "__error",
        "__errno_location",
    ] {
        let row = foreign_effect_row(sym).expect("known non-blocking OS query");
        assert_eq!(row, EffectSet::STATE, "{sym}");
        assert!(!row.contains(EffectSet::ALLOC), "{sym}");
        assert!(!row.contains(EffectSet::PANIC), "{sym}");
        assert!(!row.contains(EffectSet::BLOCK), "{sym}");
    }

    // Blocking syscalls honestly include BLOCK (and never falsely claim nonblocking).
    for sym in [
        "read",
        "write",
        "openat",
        "close",
        "poll",
        "kevent",
        "nanosleep",
        "waitpid",
        "pthread_mutex_lock",
    ] {
        let row = foreign_effect_row(sym).expect("known blocking syscall");
        assert!(row.contains(EffectSet::BLOCK), "{sym} must include BLOCK");
        assert!(row.contains(EffectSet::STATE), "{sym} must include STATE");
        assert!(!row.contains(EffectSet::ALLOC), "{sym} does not allocate");
        assert!(!row.contains(EffectSet::PANIC), "{sym} does not panic");
    }

    // Allocating C calls honestly include ALLOC.
    for sym in [
        "malloc",
        "calloc",
        "realloc",
        "free",
        "setenv",
        "realpath",
        "dlopen",
        "posix_spawnattr_init",
    ] {
        let row = foreign_effect_row(sym).expect("known allocating C call");
        assert!(row.contains(EffectSet::ALLOC), "{sym} must include ALLOC");
    }

    // Unknown or arbitrary-callback foreign symbols stay None (Unseen::Foreign).
    assert_eq!(foreign_effect_row("pthread_create"), None);
    assert_eq!(foreign_effect_row("dl_iterate_phdr"), None);
    assert_eq!(foreign_effect_row("some_unknown_c_symbol"), None);

    // Pure core_arch CRC32 / LLVM intrinsics.
    assert_eq!(core_arch_intrinsic_effect_row("___crc32cd"), Some(EffectSet::PURE));
    assert_eq!(core_arch_intrinsic_effect_row("___crc32cb"), Some(EffectSet::PURE));
    assert_eq!(core_arch_intrinsic_effect_row("crc32_64_64"), Some(EffectSet::PURE));
    assert_eq!(core_arch_intrinsic_effect_row("llvm.aarch64.crc32cx"), Some(EffectSet::PURE));
    assert_eq!(core_arch_intrinsic_effect_row("llvm.x86.sse42.crc32.64.64"), Some(EffectSet::PURE));
    assert_eq!(core_arch_intrinsic_effect_row("__isb"), Some(EffectSet::STATE));
    assert_eq!(core_arch_intrinsic_effect_row("unknown_llvm_intrinsic"), None);
}
