//! Terminators: goto, switch, return through the calling convention, calls (direct by an
//! instance's reference, or through a fn pointer), asserts, drops, resume and unreachable
//! (lib.rs, "Unwinding").

use blaze_own::Vec;
use core::alloc::Allocator;

use blaze_body::{AssertKind, BinOp, Block as BodyBlock, Callee, CalleeId, Operand, Ops, Place, StmtKind, Unwind};
use blaze_build::intrinsics::target::{Target as IntrinsicTarget, float::FloatCall};
use blaze_build::intrinsics::{Arg, Call, GenericArg, IntrinsicCx, IntrinsicError, Out, Site, Which, lir};
use blaze_build::layout::{LayoutCx, LayoutId, Prim};
use blaze_build::vtable::{self, HEADER_WORDS};
use blaze_build::{Abi, BecomeRefusal, CallerSite, Instance, Intrinsic, OverflowChecks, Panic, PanicConst, abi};
use blaze_lir::builder::{MemAttrs, Param, Variadic};
use blaze_lir::func::{BlockKind, Conv, Ext, RefId, SigId, SlotKind};
use blaze_lir::{Block, Flags, IntCond, Ty, Value};
use blaze_typeck::{ItemKey, List, Mutbl, PNode, PTy};

use crate::value::At;
use crate::{BuildError, Cx, Pass, Track, V};

/// Maps a fn-pointer's surface ABI onto the calling convention plan (matching `blaze-build`).
pub(crate) fn pointer_abi(abi: blaze_typeck::Abi) -> Option<Abi> {
    match abi {
        blaze_typeck::Abi::Rust
        | blaze_typeck::Abi::RustCold
        | blaze_typeck::Abi::RustPreserveNone
        | blaze_typeck::Abi::RustTail => Some(Abi::Rust),
        blaze_typeck::Abi::C | blaze_typeck::Abi::CUnwind => Some(Abi::C),
        blaze_typeck::Abi::RustCall => Some(Abi::RustCall),
        _ => None,
    }
}

/// What a call calls.
#[derive(Clone, Copy)]
enum Target {
    Direct(RefId),
    /// A fn pointer's value.
    Pointer(Value),
}

/// Where an unwinding call goes.
#[derive(Clone, Copy)]
enum Landing {
    /// The body's cleanup block.
    Cleanup(BodyBlock),
    /// A landing that calls `panic_cannot_unwind`.
    Terminate,
}

/// Where a call's result goes.
#[derive(Clone, Copy)]
enum ResultTo {
    /// Nowhere: a zero-sized result, or a call that does not return.
    Nothing,
    /// The call's one value, to `dest`.
    Value { dest: Place, lay: LayoutId },
    /// The returned data pointer and its metadata, to `dest`.
    Wide { dest: Place, lay: LayoutId },
    /// Already written through the hidden result pointer, at `dest` itself (`temp: None`) or
    /// at a temporary copied to `dest` after the call.
    Memory { dest: Place, lay: LayoutId, temp: Option<Value> },
    /// C composite result of 1..=16 bytes returned in 1 or 2 `i64` registers.
    Words { dest: Place, lay: LayoutId, size: u32 },
    /// C AAPCS64 HFA result of 1..=4 homogeneous floats returned in `v0..v[count-1]`.
    Hfa { dest: Place, lay: LayoutId, ty: Ty, count: u8 },
}

impl<'a, A: Allocator + Copy> Cx<'a, '_, '_, A> {
    /// The terminator `kind`, the last row of its block.
    pub(crate) fn terminator(&mut self, kind: StmtKind) -> Result<(), BuildError> {
        match kind {
            StmtKind::Goto(to) => self.goto(to),
            StmtKind::Switch { on, cases, otherwise } => self.switch(on, cases, otherwise),
            StmtKind::Return => {
                if self.co.is_some() {
                    self.coroutine_return()
                } else {
                    self.ret()
                }
            }
            StmtKind::Call { callee, args, dest, target, unwind } => self.call(callee, args, dest, target, unwind),
            StmtKind::Drop { place, target, unwind } => self.drop_place(place, target, unwind),
            StmtKind::Assert { cond, expected, kind, msg, target, unwind } => self.assert(cond, expected, kind, msg, target, unwind),
            StmtKind::Unreachable => {
                self.b.unreachable();
                Ok(())
            }
            StmtKind::Resume => {
                let exn = self.exn.ok_or(self.malformed("a resume outside a cleanup block"))?;
                self.b.resume(exn);
                Ok(())
            }
            StmtKind::Terminate => self.cannot_unwind(),
            StmtKind::Suspend { resume, cancel } => self.coroutine_suspend(resume, cancel),
            StmtKind::Cancelled => self.cancelled(),
            StmtKind::InlineAsm { asm, operands, target, .. } => self.inline_asm(asm, operands, target),
            StmtKind::TailCall { callee, args } => self.tail_call(callee, args),
            StmtKind::Do { operand, dest, resume, cancel } => self.do_suspend(operand, dest, resume, cancel),
            StmtKind::Assign { .. }
            | StmtKind::StorageLive(_)
            | StmtKind::StorageDead(_)
            | StmtKind::Activate(_)
            | StmtKind::FakeRead(_)
            | StmtKind::SetDiscriminant { .. }
            | StmtKind::Deinit(_)
            | StmtKind::Defer(_)
            | StmtKind::Assume(_) => Err(self.malformed("a statement as a block's terminator")),
        }
    }

    pub(crate) fn goto(&mut self, to: BodyBlock) -> Result<(), BuildError> {
        let block = self.lir_block(to)?;
        let args = self.args_for(to)?;
        self.b.jump((block, &args));
        Ok(())
    }

    /// Emits `Op::Cancelled` for `StmtKind::Cancelled` inside either an `async` coroutine build
    /// (`self.co.is_some()`) or a `.do` effect-suspension body containing `StmtKind::Do`.
    fn cancelled(&mut self) -> Result<(), BuildError> {
        if self.co.is_some() {
            return self.coroutine_cancelled();
        }
        let has_do = (0..self.v.stmts())
            .any(|s| matches!(self.v.stmt(blaze_body::Stmt(s)).kind, StmtKind::Do { .. }));
        if has_do {
            self.b.cancelled();
            Ok(())
        } else {
            self.coroutine_cancelled()
        }
    }

    /// Lowers `StmtKind::Do { operand, dest, resume, cancel }` (one-shot lexical algebraic effect
    /// suspension):
    /// 1. Evaluates `operand` and yields the request value into the outgoing request slot (`sret`
    ///    when building a coroutine/machine whose result buffer fits it, or a temporary request slot
    ///    ended before suspension so no `Op::SlotAddr` crosses `Op::Suspend`).
    /// 2. Emits `Op::Suspend` targeting zero-parameter `resume_bridge` and `cancel_bridge` blocks
    ///    with pending return values matching the function's own LIR signature (`verify.rs`).
    /// 3. In `cancel_bridge`, forwards the pre-suspend value-local SSA state directly to `cancel`.
    /// 4. In `resume_bridge`, loads the resumed answer from the reply slot (`co.cx` in a coroutine
    ///    build, or a temporary reply slot ended immediately after writing `dest`), writes it to
    ///    `dest`, and jumps to `resume`.
    fn do_suspend(
        &mut self,
        operand: Operand,
        dest: Place,
        resume: BodyBlock,
        cancel: BodyBlock,
    ) -> Result<(), BuildError> {
        let (req_val, req_ty) = self.operand(operand)?;
        let req_lay = self.layout(req_ty)?;
        if !self.layouts.get(req_lay).is_zst() {
            let store_in_sret = match (self.co, self.sret) {
                (Some(co), Some(sret))
                    if co.poll_lay.is_some_and(|pl| {
                        self.layouts.get(req_lay).size <= self.layouts.get(pl).size
                    }) =>
                {
                    Some(sret)
                }
                _ => None,
            };
            if let Some(sret) = store_in_sret {
                self.store_v(sret, 0, req_lay, req_val)?;
            } else {
                let req_slot = self.new_slot(req_lay, SlotKind::Temp)?;
                let req_ptr = self.b.slot_addr(req_slot);
                self.store_v(req_ptr, 0, req_lay, req_val)?;
                self.b.slot_dead(req_slot);
            }
        }

        let point = if let Some(mut co) = self.co {
            let p = co.points;
            co.points = p
                .checked_add(1)
                .ok_or(self.malformed("a coroutine with more suspend points than a `u32` counts"))?;
            self.co = Some(co);
            p
        } else {
            let cur = self.row()?;
            let mut count = 0u32;
            for s in 0..cur.0 {
                if matches!(self.v.stmt(blaze_body::Stmt(s)).kind, StmtKind::Do { .. }) {
                    count = count
                        .checked_add(1)
                        .ok_or(self.malformed("a `.do` body with more suspend points than a `u32` counts"))?;
                }
            }
            count
        };

        let resume_bridge = self.b.create_block(BlockKind::Normal);
        let cancel_bridge = self.b.create_block(BlockKind::Normal);

        let mut pending: Vec<Value, A> = Vec::with_capacity_in(2, self.alloc);
        match self.ret {
            Pass::Ignore | Pass::Ref | Pass::Memory { .. } => {}
            Pass::Scalar { ty, .. } => pending.push(self.b.uninit(ty)),
            Pass::Wide { metadata } => {
                pending.push(self.b.uninit(Ty::PTR));
                pending.push(self.b.uninit(metadata));
            }
            Pass::Words { size } => {
                pending.push(self.b.uninit(Ty::I64));
                if size > 8 {
                    pending.push(self.b.uninit(Ty::I64));
                }
            }
            Pass::Hfa { ty, count } => {
                for _ in 0..count {
                    pending.push(self.b.uninit(ty));
                }
            }
        }
        self.b.suspend(point, resume_bridge, cancel_bridge, &pending);

        // Emit `cancel_bridge` before `resume_bridge` so `self.cur` still holds the exact
        // pre-suspend SSA values for any value locals.
        self.b.begin(cancel_bridge);
        self.goto(cancel)?;

        self.b.begin(resume_bridge);
        let dest_lay = self.dest_layout(dest)?;
        let mut reply_slot = None;
        let reply = if self.layouts.get(dest_lay).is_zst() {
            V::None
        } else if let Some(co) = self.co {
            self.load_at(co.cx, 0, dest_lay)?
        } else {
            let slot = self.new_slot(dest_lay, SlotKind::Temp)?;
            let ptr = self.b.slot_addr(slot);
            reply_slot = Some(slot);
            self.load_at(ptr, 0, dest_lay)?
        };
        self.write(dest, reply, dest_lay)?;
        if let Some(slot) = reply_slot {
            self.b.slot_dead(slot);
        }
        self.goto(resume)
    }

    fn switch(&mut self, on: Operand, cases: Ops, otherwise: BodyBlock) -> Result<(), BuildError> {
        let (x, _) = self.operand(on)?;
        let x = self.scalar(x)?;
        let default = (self.lir_block(otherwise)?, self.args_for(otherwise)?);
        let mut targets: Vec<(u128, Block, Vec<Value, A>), A> = Vec::with_capacity_in(cases.len() as usize, self.alloc);
        let rows: Vec<(u128, BodyBlock), A> = {
            let mut out = Vec::with_capacity_in(cases.len() as usize, self.alloc);
            out.extend(self.v.cases(cases));
            out
        };
        for &(value, to) in rows.iter() {
            targets.push((value, self.lir_block(to)?, self.args_for(to)?));
        }
        let mut arms: Vec<(u128, (Block, &[Value])), A> = Vec::with_capacity_in(targets.len(), self.alloc);
        for (value, block, args) in targets.iter() {
            arms.push((*value, (*block, args.as_slice())));
        }
        self.b.switch(x, (default.0, &default.1), &arms);
        Ok(())
    }

    /// Return the registers of `_0`. An ignored or indirect (`Pass::Ref` / `sret`) result has no
    /// return registers; a C composite of 1..=16 bytes returns 1 or 2 `i64` words.
    fn ret(&mut self) -> Result<(), BuildError> {
        match self.ret {
            Pass::Ignore | Pass::Ref | Pass::Memory { .. } => self.b.ret(&[]),
            Pass::Scalar { .. } => {
                let place = self.v.local_place(blaze_body::Local(0));
                let (x, _) = self.operand(Operand::Move(place))?;
                let x = self.scalar(x)?;
                self.b.ret(&[x]);
            }
            Pass::Wide { .. } => {
                let place = self.v.local_place(blaze_body::Local(0));
                let (x, _) = self.operand(Operand::Move(place))?;
                let values = self.wide_values(x)?;
                self.b.ret(&values);
            }
            Pass::Words { size } => {
                let place = self.v.local_place(blaze_body::Local(0));
                let (x, _) = self.operand(Operand::Move(place))?;
                let lay = *self.lays.first().ok_or(self.malformed("a body without its return local"))?;
                let align = self.layouts.get(lay).align;
                let (ptr, off) = self.in_memory(x, lay)?;
                let w0 = self.read_word(ptr, off, 0, size.min(8), align)?;
                if size > 8 {
                    let w1 = self.read_word(ptr, off, 8, size - 8, align)?;
                    self.b.ret(&[w0, w1]);
                } else {
                    self.b.ret(&[w0]);
                }
            }
            Pass::Hfa { ty, count } => {
                let place = self.v.local_place(blaze_body::Local(0));
                let (x, _) = self.operand(Operand::Move(place))?;
                let lay = *self.lays.first().ok_or(self.malformed("a body without its return local"))?;
                let (ptr, off) = self.in_memory(x, lay)?;
                let elem_bytes = i32::try_from(Pass::hfa_elem_bytes(ty)).unwrap_or(8);
                let elem_align = Pass::hfa_elem_align(ty);
                let mut vals: Vec<Value, A> = Vec::with_capacity_in(usize::from(count), self.alloc);
                for k in 0..i32::from(count) {
                    vals.push(self.b.load(ty, Flags::NONE, ptr, off + k * elem_bytes, MemAttrs::aligned(elem_align)));
                }
                self.b.ret(&vals);
            }
        }
        Ok(())
    }

    /// The landing an unwinding call takes, if it is an `invoke`: only when panics unwind, the
    /// callee may unwind and the row names somewhere to go.
    fn landing(&self, unwind: Unwind, may_unwind: bool) -> Option<Landing> {
        if self.panic == Panic::Abort || !may_unwind {
            return None;
        }
        match unwind {
            Unwind::Cleanup(block) => Some(Landing::Cleanup(block)),
            Unwind::Terminate => Some(Landing::Terminate),
            Unwind::Continue | Unwind::Unreachable => None,
        }
    }

    /// The instance of fn item `item` at the body's arguments `args` (of the body's table),
    /// grounded.
    fn instance(&mut self, item: ItemKey, args: List) -> Result<Instance, BuildError> {
        let raw = self.body_ty_list(args, "a callee's arguments past the body's tables")?;
        let mut ground: Vec<blaze_typeck::PTy, A> = Vec::with_capacity_in(raw.len(), self.alloc);
        for &t in raw.iter() {
            ground.push(self.ground(t)?);
        }
        let args = self.subst.ground.intern_list(&ground).map_err(|_| self.malformed("the ground table is full"))?;
        Ok(Instance { item, args })
    }

    /// The instance of lang fn `name` at `args` (ground).
    fn lang_instance(&mut self, name: &'static str, args: &[blaze_typeck::PTy]) -> Result<(Instance, bool), BuildError> {
        let stmt = self.row()?;
        let item = self.adts.lang_fn(name).ok_or(BuildError::NoLangFn { stmt, name })?;
        let args = self.subst.ground.intern_list(args).map_err(|_| self.malformed("the ground table is full"))?;
        let instance = Instance { item, args };
        Ok((instance, self.adts.nounwind(item) != Some(true)))
    }

    /// `core::panic::Location` and `&'static Location<'static>` in the ground table.
    fn location_tys(&mut self) -> Result<(PTy, PTy), BuildError> {
        let stmt = self.row()?;
        let adt = self.adts.location_adt().ok_or(BuildError::NoLangFn { stmt, name: "panic_location" })?;
        let loc_ty = self.subst.ground.intern(PNode::Adt(adt, List::EMPTY)).map_err(|_| self.malformed("the ground table is full"))?;
        let ret = self.subst.ground.intern(PNode::Ref(Mutbl::Not, loc_ty)).map_err(|_| self.malformed("the ground table is full"))?;
        Ok((loc_ty, ret))
    }

    /// The `CallerSite` of the current row: asks [`Adts::caller_site_at`] for the row's
    /// body-relative byte offset (`Span::lo`) when present so impl/trait members, written locals,
    /// macro-expanded locals, macro-generated items, and specialized items all record their
    /// persistent source anchor key and exact offset (rule 71), or [`Adts::def_site`] when a
    /// synthetic statement carries no span.
    fn row_caller_site(&self, name: &'static str) -> Result<CallerSite<'a>, BuildError> {
        let stmt = self.row()?;
        let span = self.v.stmt(stmt).span;
        if span.lo != 0 || span.hi != 0 {
            self.adts.caller_site_at(self.item, span.lo).map_err(|_| BuildError::TrackCaller { stmt, name })
        } else {
            self.adts.def_site(self.item).map_err(|_| BuildError::TrackCaller { stmt, name })
        }
    }

    /// The `Site` and `Location` type for `core::intrinsics::caller_location` at the current row.
    fn caller_location_site(&mut self, name: &'static str) -> Result<(Site<'a>, PTy), BuildError> {
        let stmt = self.row()?;
        let (loc_ty, _) = self.location_tys()?;
        let site = match self.track {
            Track::Passed(v) => Site::Passed(v),
            Track::No => Site::Here(self.row_caller_site(name)?),
            Track::Unsaid => return Err(BuildError::TrackCaller { stmt, name }),
        };
        Ok((site, loc_ty))
    }

    /// The hidden last `Location` argument for a call to `callee`, when `callee` is
    /// `#[track_caller]`: forwards this fn's own hidden parameter if tracked, or materializes a
    /// `Location` data row at the current row's site if untracked.
    pub(crate) fn caller_arg(&mut self, callee: Instance, name: &'static str) -> Result<Option<Value>, BuildError> {
        if self.adts.track_caller(callee, self.subst.ground).map_err(|e| self.facts(e))? != Some(true) {
            return Ok(None);
        }
        let stmt = self.row()?;
        match self.track {
            Track::Passed(v) => Ok(Some(v)),
            Track::Unsaid => Err(BuildError::TrackCaller { stmt, name }),
            Track::No => {
                let (loc_ty, ret) = self.location_tys()?;
                let here = Site::Here(self.row_caller_site(name)?);
                let call = Call { which: Which::CallerLocation, generics: &[], args: &[], ret, site: Some((here, loc_ty)) };
                let adts = self.adts;
                let needs_drop = |_: PTy| false;
                let out = {
                    let mut lcx = LayoutCx { ground: &mut *self.subst.ground, facts: adts.facts(), scratch: self.subst.scratch };
                    let mut icx = IntrinsicCx {
                        layouts: &mut self.layouts,
                        cx: &mut lcx,
                        needs_drop: &needs_drop,
                        ub_checks: adts.ub_checks(),
                        overflow_checks: adts.overflow_checks(),
                        va_list: blaze_build::intrinsics::VaListKind::Ptr,
                    };
                    blaze_build::intrinsics::build(&mut self.b, &call, &mut icx)
                }
                .map_err(|error| BuildError::Intrinsic { stmt, error })?;
                match out {
                    Out::Scalar(v) => Ok(Some(v)),
                    _ => Err(self.malformed("a `Location` row whose address is not one pointer")),
                }
            }
        }
    }

    /// Append the registers for argument `x` of layout `lay`: a scalar, the two words of a
    /// wide pointer, the address of a copy (`Pass::Ref` / C `Pass::Memory`), or 1-2 `i64` words
    /// for a small C composite (`Pass::Words`).
    fn pass_arg(&mut self, x: V, lay: LayoutId, pass: Pass, moved: bool, out: &mut Vec<Value, A>) -> Result<(), BuildError> {
        match pass {
            Pass::Ignore => {}
            Pass::Scalar { .. } => out.push(self.scalar(x)?),
            Pass::Wide { .. } => out.extend(self.wide_values(x)?),
            Pass::Ref | Pass::Memory { .. } => {
                let (ptr, off) = match (x, moved) {
                    (V::Mem { ptr, off, .. }, true) => (ptr, off),
                    (V::Mem { .. }, false) => {
                        let slot = self.new_slot(lay, SlotKind::Temp)?;
                        let to = self.b.slot_addr(slot);
                        self.store_v(to, 0, lay, x)?;
                        (to, 0)
                    }
                    (x, _) => self.in_memory(x, lay)?,
                };
                out.push(self.addr(ptr, off));
            }
            Pass::Words { size } => {
                let align = self.layouts.get(lay).align;
                let (ptr, off) = self.in_memory(x, lay)?;
                let w0 = self.read_word(ptr, off, 0, size.min(8), align)?;
                out.push(w0);
                if size > 8 {
                    let w1 = self.read_word(ptr, off, 8, size - 8, align)?;
                    out.push(w1);
                }
            }
            Pass::Hfa { ty, count } => {
                let (ptr, off) = self.in_memory(x, lay)?;
                let elem_bytes = i32::try_from(Pass::hfa_elem_bytes(ty)).unwrap_or(8);
                let elem_align = Pass::hfa_elem_align(ty);
                for k in 0..i32::from(count) {
                    out.push(self.b.load(ty, Flags::NONE, ptr, off + k * elem_bytes, MemAttrs::aligned(elem_align)));
                }
            }
        }
        Ok(())
    }

    /// Lowers a compiler intrinsic (`Intrinsic::Table(which)`) directly via
    /// `blaze_build::intrinsics::build`, returning `true` when execution continues normally
    /// (`false` when the intrinsic diverged and emitted `unreachable`).
    fn table_intrinsic_core(
        &mut self,
        which: Which,
        fn_args: List,
        args: Ops,
        dest: Option<Place>,
    ) -> Result<bool, BuildError> {
        let stmt = self.row()?;
        let generic_tys = self.body_ty_list(fn_args, "an intrinsic's generic arguments past the body's tables")?;
        let mut generics: Vec<GenericArg, A> = Vec::with_capacity_in(generic_tys.len(), self.alloc);
        for &t in generic_tys.iter() {
            let g = self.ground(t)?;
            let arg = match self.node(g)? {
                PNode::ConstValue { ty, bits } => match self.node(ty)? {
                    PNode::Bool | PNode::Int(_) | PNode::Uint(_) | PNode::Char => GenericArg::Const(bits),
                    PNode::Adt(adt, _) => {
                        let variant = u32::try_from(bits).map_err(|_| self.malformed("an enum const variant past u32"))?;
                        let d = self.adts.facts().discriminant(adt, variant)
                            .map_err(|_| self.malformed("an enum const generic without its discriminant"))?
                            .unwrap_or(i128::from(variant));
                        GenericArg::Const(d.cast_unsigned())
                    }
                    _ => return Err(self.unsupported("a const generic argument of an unsupported type in an intrinsic")),
                },
                PNode::ConstParam(_) => return Err(self.malformed("a const parameter left in an intrinsic's grounded arguments")),
                _ => GenericArg::Ty(g),
            };
            generics.push(arg);
        }
        let ops: Vec<Operand, A> = {
            let cap = usize::try_from(args.len()).unwrap_or(0);
            let mut out = Vec::with_capacity_in(cap, self.alloc);
            out.extend(self.v.ops(args));
            out
        };
        let mut cargs: Vec<Arg, A> = Vec::with_capacity_in(ops.len(), self.alloc);
        let mut va_list = blaze_build::intrinsics::VaListKind::Ptr;
        for (i, &o) in ops.iter().enumerate() {
            let (x, g) = self.operand(o)?;
            if which == Which::VaArg && i == 0 {
                let PNode::Ref(_, va_ty) = self.node(g)? else {
                    return Err(BuildError::Intrinsic {
                        stmt,
                        error: IntrinsicError::Shape {
                            which,
                            why: "`va_arg` whose argument is not `&mut VaList`",
                        },
                    });
                };
                let va_lay = self.layout(va_ty)?;
                let va_l = *self.layouts.get(va_lay);
                let Some(kind) = blaze_build::intrinsics::va_list_kind(va_l) else {
                    return Err(BuildError::Intrinsic {
                        stmt,
                        error: IntrinsicError::Unsupported {
                            which,
                            why: "an unsupported `VaList` layout",
                        },
                    });
                };
                va_list = kind;
            }
            let lay = self.layout(g)?;
            let l = *self.layouts.get(lay);
            let arg = if l.is_zst() {
                Arg::None
            } else if l.scalar.is_some() {
                Arg::Scalar(self.scalar(x)?)
            } else {
                let (ptr, off) = self.in_memory(x, lay)?;
                Arg::Place(self.addr(ptr, off))
            };
            cargs.push(arg);
        }
        let ret = match dest {
            Some(dest) => self.place_ty(dest)?,
            None => self.subst.ground.intern(PNode::Never).map_err(|_| self.malformed("the ground table is full"))?,
        };
        let answer = match (which, generics.first()) {
            (Which::NeedsDrop, Some(&GenericArg::Ty(t0))) => self.needs_drop_of(t0)?,
            _ => false,
        };
        let site = if which == Which::CallerLocation {
            Some(self.caller_location_site("caller_location")?)
        } else {
            None
        };
        let needs_drop = move |_: PTy| answer;
        let call = Call { which, generics: &generics, args: &cargs, ret, site };
        let adts = self.adts;
        let out = {
            let mut lcx = LayoutCx { ground: &mut *self.subst.ground, facts: adts.facts(), scratch: self.subst.scratch };
            let mut icx = IntrinsicCx {
                layouts: &mut self.layouts,
                cx: &mut lcx,
                needs_drop: &needs_drop,
                ub_checks: adts.ub_checks(),
                overflow_checks: adts.overflow_checks(),
                va_list,
            };
            blaze_build::intrinsics::build(&mut self.b, &call, &mut icx)
        }
        .map_err(|error| BuildError::Intrinsic { stmt, error })?;
        match out {
            Out::Diverges => {
                self.b.unreachable();
                return Ok(false);
            }
            Out::None => {}
            Out::Scalar(val) => {
                if let Some(dest) = dest {
                    let lay = self.dest_layout(dest)?;
                    self.write(dest, V::One(val), lay)?;
                }
            }
            Out::Pair(a, b) => {
                if let Some(dest) = dest {
                    let dlay = self.dest_layout(dest)?;
                    let dl = *self.layouts.get(dlay);
                    if dl.pair.is_some() {
                        self.write(dest, V::Two(a, b), dlay)?;
                    } else {
                        let dty = self.place_ty(dest)?;
                        let PNode::Tuple(flist) = self.node(dty)? else {
                            return Err(self.malformed("an intrinsic pair result written to a non-pair place"));
                        };
                        let &[t0, t1] = self.subst.ground.view().list(flist).map_err(|_| self.malformed("a tuple's fields past the ground table"))? else {
                            return Err(self.malformed("an intrinsic pair result written to a non-2-tuple"));
                        };
                        let (l0, l1) = (self.layout(t0)?, self.layout(t1)?);
                        self.write_fields(dest, dlay, None, &[(0, V::One(a), l0), (1, V::One(b), l1)])?;
                    }
                }
            }
            Out::At(addr) => {
                if let Some(dest) = dest {
                    let lay = self.dest_layout(dest)?;
                    let v = self.load_at(addr, 0, lay)?;
                    self.write(dest, v, lay)?;
                }
            }
        }
        Ok(true)
    }

    fn table_intrinsic(
        &mut self,
        which: Which,
        fn_args: List,
        args: Ops,
        dest: Option<Place>,
        target: Option<BodyBlock>,
    ) -> Result<(), BuildError> {
        if !self.table_intrinsic_core(which, fn_args, args, dest)? {
            return Ok(());
        }
        match target {
            Some(to) => self.goto(to),
            None => {
                self.b.unreachable();
                Ok(())
            }
        }
    }

    /// Lowers a scalar floating-point intrinsic (`llvm.fma.*`, `llvm.sqrt.*`, `llvm.fabs.*`,
    /// etc.) directly to its native hardware LIR instruction, with zero call overhead.
    fn float_intrinsic_core(&mut self, fc: FloatCall, args: Ops, dest: Option<Place>) -> Result<(), BuildError> {
        if fc.shape.lanes().is_some() {
            return Err(self.unsupported("a vector float intrinsic call"));
        }
        let arity = fc.func.arity();
        if usize::try_from(args.len()).ok() != Some(arity) {
            return Err(self.malformed("a float intrinsic call with the wrong number of arguments"));
        }
        let ops: Vec<Operand, A> = {
            let mut out = Vec::with_capacity_in(arity, self.alloc);
            out.extend(self.v.ops(args));
            out
        };
        let mut vals = [Value(0); 3];
        let elem = fc.shape.elem();
        for (slot, &o) in vals.iter_mut().zip(ops.iter()) {
            let (x, _) = self.operand(o)?;
            let v = self.scalar(x)?;
            if self.b.ty(v) != elem {
                return Err(self.malformed("a float intrinsic argument of the wrong scalar type"));
            }
            *slot = v;
        }
        let [v0, v1, v2] = vals;
        let op = fc.func.op();
        let res = match arity {
            1 => self.b.unary(op, Flags::NONE, v0),
            2 => self.b.binary(op, Flags::NONE, v0, v1),
            3 => self.b.ternary(op, Flags::NONE, v0, v1, v2),
            _ => return Err(self.malformed("a float intrinsic of unsupported arity")),
        };
        if let Some(dest) = dest {
            let lay = self.dest_layout(dest)?;
            self.write(dest, V::One(res), lay)?;
        }
        Ok(())
    }

    fn float_intrinsic(&mut self, fc: FloatCall, args: Ops, dest: Option<Place>, target: Option<BodyBlock>) -> Result<(), BuildError> {
        self.float_intrinsic_core(fc, args, dest)?;
        match target {
            Some(to) => self.goto(to),
            None => {
                self.b.unreachable();
                Ok(())
            }
        }
    }

    /// Checks whether trait method `instance` dispatches through a `dyn Trait` vtable: returns
    /// `Some(slot)` when `Self` (its first generic argument) is `PNode::Dynamic(_)` and the
    /// method has a vtable slot on the object's principal/supertrait tree.
    fn dyn_vtable_slot(&self, instance: Instance) -> Result<Option<u32>, BuildError> {
        let view = self.subst.ground.view();
        let Some(&self_ty) = view.list(instance.args).map_err(|_| self.malformed("a callee's arguments past the ground table"))?.first() else {
            return Ok(None);
        };
        if !matches!(self.node(self_ty)?, PNode::Dynamic(_)) {
            return Ok(None);
        }
        let Some((principal, _)) = self.principal(self_ty)? else {
            return Ok(None);
        };
        let shape = vtable::Shape::of(principal, |t| self.adts.object_trait(t), self.subst.scratch)
            .map_err(|error| BuildError::Vtable { stmt: self.stmt, error })?;
        if let Some((slot, _by_value)) = shape.slot_info(instance.item) {
            return Ok(Some(slot));
        }
        let traits = shape.prefix.iter().copied().chain(shape.words.iter().filter_map(|w| match *w {
            vtable::Word::Super { trait_, .. } => Some(trait_),
            vtable::Word::Method { .. } => None,
        }));
        for t in traits {
            let o = self.adts.object_trait(t).ok_or(BuildError::Vtable { stmt: self.stmt, error: vtable::VtableError::NoTrait(t) })?;
            if o.methods.iter().any(|m| m.item == instance.item) {
                return Err(self.unsupported("a method of the object's own trait with no vtable slot"));
            }
        }
        Ok(None)
    }

    /// Checks that a C-variadic callee uses a non-unwinding `"C"` ABI, matching `blaze-build`'s
    /// `walk/c_variadic.rs`.
    fn check_c_variadic_abi(&self, abi: Abi, nounwind: Option<bool>) -> Result<(), BuildError> {
        match (abi, nounwind) {
            (Abi::C, Some(true)) => Ok(()),
            (Abi::C, Some(false)) => Err(self.unsupported("a call of a C-variadic fn of an unwinding ABI (\"C-unwind\", \"system-unwind\")")),
            (Abi::C, None) => Err(self.unsupported("a call of a C-variadic fn whose unwind category `Adts::nounwind` does not say")),
            (Abi::Rust | Abi::RustCall, _) => Err(self.unsupported("`...` on a fn of an ABI other than \"C\" or \"system\"")),
        }
    }

    /// Pass of one unnamed (`...`) C-variadic argument: register-sized promoted scalar (`i32`,
    /// `i64`, `f64`, or pointer), matching `blaze-build`'s `walk/c_variadic.rs::vararg_pass`.
    fn vararg_pass(&mut self, g: PTy) -> Result<Pass, BuildError> {
        let lay = self.layout(g)?;
        let l = *self.layouts.get(lay);
        let Some(s) = l.scalar else {
            return Err(self.unsupported("an aggregate, a wide pointer or a value-less type passed to `...`"));
        };
        if matches!(self.node(g)?, PNode::Bool) {
            return Err(self.unsupported("a variable argument narrower than `c_int`, a `bool` or an `f32`"));
        }
        let ty = lir(s.prim).0;
        match ty {
            Ty::I32 | Ty::I64 | Ty::F64 | Ty::PTR => Ok(Pass::Scalar { ty, ext: Ext::None, agg: false }),
            _ => Err(self.unsupported("a variable argument narrower than `c_int`, a `bool` or an `f32`")),
        }
    }

    fn call(&mut self, callee: CalleeId, args: Ops, dest: Option<Place>, target: Option<BodyBlock>, unwind: Unwind) -> Result<(), BuildError> {
        let ops: Vec<Operand, A> = {
            let mut out = Vec::with_capacity_in(args.len() as usize, self.alloc);
            out.extend(self.v.ops(args));
            out
        };
        let mut dyn_slot: Option<u32> = None;
        let mut variadic = Variadic::No;
        let mut declared: Option<usize> = None;
        let mut tracked_loc: Option<Value> = None;
        let mut append_cx: Option<Value> = None;
        let mut call_flags = Flags::NONE;
        let (to, call_abi, may_unwind) = match self.v.callee(callee) {
            Callee::FnItem { key, args: fn_args } => {
                match self.adts.intrinsic(key) {
                    Some(Intrinsic::Target(IntrinsicTarget::Float(fc))) => {
                        return self.float_intrinsic(fc, args, dest, target);
                    }
                    Some(Intrinsic::Table(which)) => {
                        return self.table_intrinsic(which, fn_args, args, dest, target);
                    }
                    Some(Intrinsic::Target(_)) => {
                        return Err(self.unsupported("a target-specific non-float intrinsic call"));
                    }
                    None => {}
                }
                let abi = self.adts.abi(key).ok_or(BuildError::NoAbi { item: key })?;
                if let Some(d) = self.adts.c_variadic(key) {
                    self.check_c_variadic_abi(abi, self.adts.nounwind(key))?;
                    variadic = Variadic::Yes;
                    declared = Some(usize::try_from(d).map_err(|_| self.malformed("a C-variadic parameter count past usize"))?);
                }
                let instance = self.instance(key, fn_args)?;
                tracked_loc = self.caller_arg(instance, "the callee")?;
                if tracked_loc.is_some() && variadic == Variadic::Yes {
                    return Err(self.malformed("a C-variadic fn that is `#[track_caller]` (E0737)"));
                }
                let is_pure = self
                    .adts
                    .pure_proof(key)
                    .is_some_and(|p| p.item() == key && p.authorizes_lir_pure())
                    || self.adts.fn_attrs(key).is_pure();
                if is_pure {
                    call_flags = call_flags.union(Flags::PURE);
                }
                (Target::Direct(self.func_ref(instance)), abi, self.adts.nounwind(key) != Some(true))
            }
            Callee::Method { key, args: fn_args } => {
                if let Some(co) = self.co
                    && self.adts.future_poll() == Some(key)
                    && ops.len() == 1
                {
                    append_cx = Some(co.cx);
                }
                let abi = self.adts.abi(key).ok_or(BuildError::NoAbi { item: key })?;
                let instance = self.instance(key, fn_args)?;
                let may_unwind = self.adts.nounwind(key) != Some(true);
                if let Some(slot) = self.dyn_vtable_slot(instance)? {
                    if self.adts.track_caller(instance, self.subst.ground).map_err(|e| self.facts(e))? == Some(true) {
                        return Err(BuildError::TrackCaller { stmt: self.row()?, name: "the dyn method" });
                    }
                    dyn_slot = Some(slot);
                    // Placeholder target; replaced below after evaluating receiver's `(data, vtable)`.
                    (Target::Direct(RefId(0)), abi, may_unwind)
                } else {
                    tracked_loc = self.caller_arg(instance, "the callee")?;
                    let is_pure = self
                        .adts
                        .pure_proof(key)
                        .is_some_and(|p| p.item() == key && p.authorizes_lir_pure())
                        || self.adts.fn_attrs(key).is_pure();
                    if is_pure {
                        call_flags = call_flags.union(Flags::PURE);
                    }
                    (Target::Direct(self.func_ref(instance)), abi, may_unwind)
                }
            }
            Callee::Value(o) => {
                let (x, g) = self.operand(o)?;
                let abi = match self.node(g)? {
                    PNode::FnPtr(_, header) => {
                        pointer_abi(header.abi).ok_or(self.unsupported("a fn pointer of an unsupported ABI"))?
                    }
                    _ => Abi::Rust,
                };
                (Target::Pointer(self.scalar(x)?), abi, true)
            }
            Callee::Intrinsic { key, args: fn_args } => match self.adts.intrinsic(key) {
                Some(Intrinsic::Target(IntrinsicTarget::Float(fc))) => {
                    return self.float_intrinsic(fc, args, dest, target);
                }
                Some(Intrinsic::Table(which)) => {
                    return self.table_intrinsic(which, fn_args, args, dest, target);
                }
                _ => return Err(self.unsupported("an intrinsic call")),
            },
        };
        let mut passes: Vec<Pass, A> = Vec::with_capacity_in(ops.len(), self.alloc);
        let mut values: Vec<Value, A> = Vec::with_capacity_in(ops.len() + 1, self.alloc);
        // The result: through a hidden first pointer (`Pass::Ref` or C `sret`), as 1-2 `i64`
        // words (`Pass::Words`), or as the call's value.
        let (rpass, result) = match dest {
            None => (Pass::Ignore, ResultTo::Nothing),
            Some(dest) => {
                let lay = self.dest_layout(dest)?;
                let g = self.place_ty(dest)?;
                let rpass = self.pass_of_abi(g, call_abi)?;
                let result = match rpass {
                    Pass::Ignore => ResultTo::Nothing,
                    Pass::Scalar { .. } => ResultTo::Value { dest, lay },
                    Pass::Wide { .. } => ResultTo::Wide { dest, lay },
                    Pass::Ref | Pass::Memory { .. } => {
                        let (ptr, temp) = match self.dest_memory(dest)? {
                            Some(ptr) => (ptr, None),
                            None => {
                                let slot = self.new_slot(lay, SlotKind::Temp)?;
                                let ptr = self.b.slot_addr(slot);
                                (ptr, Some(ptr))
                            }
                        };
                        values.push(ptr);
                        ResultTo::Memory { dest, lay, temp }
                    }
                    Pass::Words { size } => ResultTo::Words { dest, lay, size },
                    Pass::Hfa { ty, count } => ResultTo::Hfa { dest, lay, ty, count },
                };
                (rpass, result)
            }
        };
        let mut final_target = to;
        let regular_ops = if call_abi == Abi::RustCall && !ops.is_empty() { ops.len() - 1 } else { ops.len() };
        for (idx, &o) in ops.iter().take(regular_ops).enumerate() {
            let (x, g) = self.operand(o)?;
            if idx == 0
                && let Some(slot) = dyn_slot
            {
                let [data, vt] = self.wide_values(x)?;
                let off = 8 * (HEADER_WORDS + slot);
                let off = i32::try_from(off).map_err(|_| self.malformed("a vtable slot past 2^31 bytes"))?;
                let fn_ptr = self.b.load(Ty::PTR, Flags::NONE, vt, off, MemAttrs::aligned(3));
                final_target = Target::Pointer(fn_ptr);
                let ptr_pass = Pass::Scalar { ty: Ty::PTR, ext: blaze_lir::func::Ext::None, agg: false };
                values.push(data);
                passes.push(ptr_pass);
                continue;
            }
            let lay = self.layout(g)?;
            let pass = match declared {
                Some(d) if idx >= d => self.vararg_pass(g)?,
                _ => self.pass_of_abi(g, call_abi)?,
            };
            self.pass_arg(x, lay, pass, matches!(o, Operand::Move(_)), &mut values)?;
            passes.push(pass);
        }
        // `Abi::RustCall`: spread the last tuple argument's fields as individual Rust ABI arguments.
        if call_abi == Abi::RustCall
            && let Some(&last_op) = ops.last()
        {
            let (x, g) = self.operand(last_op)?;
            let tlay = self.layout(g)?;
            let PNode::Tuple(flist) = self.node(g)? else {
                return Err(self.malformed("a \"rust-call\" call whose last argument is not a tuple"));
            };
            let field_tys: Vec<PTy, A> = {
                let cap = usize::try_from(flist.len).unwrap_or(0);
                let mut out = Vec::with_capacity_in(cap, self.alloc);
                let slice = self.subst.ground.view().list(flist).map_err(|_| self.malformed("a tuple's fields past the ground table"))?;
                out.extend_from_slice(slice);
                out
            };
            if !field_tys.is_empty() {
                let (ptr, off) = self.in_memory(x, tlay)?;
                for (i, &fty) in field_tys.iter().enumerate() {
                    let flay = self.layout(fty)?;
                    let idx_u32 = u32::try_from(i).map_err(|_| self.malformed("a spread tuple field index past u32"))?;
                    let foff = self.layouts.field_offset(tlay, idx_u32)
                        .and_then(|o| i32::try_from(o).ok())
                        .ok_or(self.malformed("a spread tuple field past its layout"))?;
                    let fv = self.load_at(ptr, off + foff, flay)?;
                    let fpass = self.pass_of(fty)?;
                    self.pass_arg(fv, flay, fpass, matches!(last_op, Operand::Move(_)), &mut values)?;
                    passes.push(fpass);
                }
            }
        }
        if let Some(cx) = append_cx {
            values.push(cx);
            passes.push(Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: false });
        }
        if let Some(loc) = tracked_loc {
            values.push(loc);
            passes.push(Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: false });
        }
        let named = match declared {
            Some(d) => passes
                .get(..d)
                .ok_or(self.malformed("a C-variadic call with fewer arguments than declared parameters"))?,
            None => &passes,
        };
        abi::check_c_hfa_args(named).map_err(|why| BuildError::CAbi { stmt: self.stmt, why })?;
        let (params, rets) = abi::sig_of_in(named, rpass, self.alloc);
        let sig = self.b.sig(Conv::C, variadic, &params, &rets);
        let landing = self.landing(unwind, may_unwind);
        self.emit(final_target, call_flags, sig, &values, landing, result, target)
    }

    /// Explicit tail call (`StmtKind::TailCall`, RFC 3407 `become <call_expr>`): emits
    /// `Op::TailCall` / `Op::TailCallIndirect` (reusing incoming caller-owned `Pass::Ref`
    /// parameter buffers), or refuses by name as [`BuildError::Become`] when the callee cannot
    /// reuse the caller's frame, for the ABI reasons blaze-build's walk/tail_call.rs refuses:
    /// a C-variadic callee, an argument in stack memory, a `byval` parameter, another return
    /// lowering or hidden result pointer, a by-reference argument with no caller buffer; and a
    /// coroutine body. More arguments than the target's registers is the emitter's refusal, for
    /// the target it emits for. Never a call and a return instead: that
    /// keeps the caller's frame, so a recursive `become` grows the stack. An intrinsic callee is
    /// built in place and returned (it has no frame); the walk refuses it.
    fn tail_call(&mut self, callee: CalleeId, args: Ops) -> Result<(), BuildError> {
        let stmt = self.row()?;
        let refuse = |why| Err(BuildError::Become { stmt, why });
        if self.co.is_some() {
            return refuse(BecomeRefusal::Coroutine);
        }
        let ret_ty = *self.tys.first().ok_or(self.malformed("a body without its return local"))?;
        let ret_lay = *self.lays.first().ok_or(self.malformed("a body without its return local"))?;
        let ret_place = self.v.local_place(blaze_body::Local(0));
        let diverges = matches!(self.node(ret_ty)?, PNode::Never);

        let ops: Vec<Operand, A> = {
            let cap = usize::try_from(args.len()).unwrap_or(0);
            let mut out = Vec::with_capacity_in(cap, self.alloc);
            out.extend(self.v.ops(args));
            out
        };
        let mut dyn_slot: Option<u32> = None;
        let mut tracked_loc: Option<Value> = None;
        let (to, call_abi) = match self.v.callee(callee) {
            Callee::FnItem { key, args: fn_args } => {
                match self.adts.intrinsic(key) {
                    Some(Intrinsic::Target(IntrinsicTarget::Float(fc))) => {
                        return self.tail_intrinsic_float(fc, args, if diverges { None } else { Some(ret_place) });
                    }
                    Some(Intrinsic::Table(which)) => {
                        return self.tail_intrinsic_table(which, fn_args, args, if diverges { None } else { Some(ret_place) });
                    }
                    Some(Intrinsic::Target(_)) => {
                        return Err(self.unsupported("a target-specific non-float intrinsic call"));
                    }
                    None => {}
                }
                let abi = self.adts.abi(key).ok_or(BuildError::NoAbi { item: key })?;
                if self.adts.c_variadic(key).is_some() {
                    self.check_c_variadic_abi(abi, self.adts.nounwind(key))?;
                    return refuse(BecomeRefusal::CVariadic);
                }
                let instance = self.instance(key, fn_args)?;
                tracked_loc = self.caller_arg(instance, "the callee")?;
                (Target::Direct(self.func_ref(instance)), abi)
            }
            Callee::Method { key, args: fn_args } => {
                let abi = self.adts.abi(key).ok_or(BuildError::NoAbi { item: key })?;
                if self.adts.c_variadic(key).is_some() {
                    self.check_c_variadic_abi(abi, self.adts.nounwind(key))?;
                    return refuse(BecomeRefusal::CVariadic);
                }
                let instance = self.instance(key, fn_args)?;
                if let Some(slot) = self.dyn_vtable_slot(instance)? {
                    if self.adts.track_caller(instance, self.subst.ground).map_err(|e| self.facts(e))? == Some(true) {
                        return Err(BuildError::TrackCaller { stmt: self.row()?, name: "the dyn method" });
                    }
                    dyn_slot = Some(slot);
                    (Target::Direct(RefId(0)), abi)
                } else {
                    tracked_loc = self.caller_arg(instance, "the callee")?;
                    (Target::Direct(self.func_ref(instance)), abi)
                }
            }
            Callee::Value(o) => {
                let (x, g) = self.operand(o)?;
                let abi = match self.node(g)? {
                    PNode::FnPtr(_, header) => {
                        if header.c_variadic {
                            return refuse(BecomeRefusal::CVariadic);
                        }
                        pointer_abi(header.abi).ok_or(self.unsupported("a fn pointer of an unsupported ABI"))?
                    }
                    _ => Abi::Rust,
                };
                (Target::Pointer(self.scalar(x)?), abi)
            }
            Callee::Intrinsic { key, args: fn_args } => match self.adts.intrinsic(key) {
                Some(Intrinsic::Target(IntrinsicTarget::Float(fc))) => {
                    return self.tail_intrinsic_float(fc, args, if diverges { None } else { Some(ret_place) });
                }
                Some(Intrinsic::Table(which)) => {
                    return self.tail_intrinsic_table(which, fn_args, args, if diverges { None } else { Some(ret_place) });
                }
                _ => return Err(self.unsupported("an intrinsic call")),
            },
        };

        let mut final_target = to;
        let mut arg_vals: Vec<(V, LayoutId, Pass, bool), A> = Vec::with_capacity_in(ops.len() + 1, self.alloc);
        let mut passes: Vec<Pass, A> = Vec::with_capacity_in(ops.len() + 1, self.alloc);
        let regular_ops = if call_abi == Abi::RustCall && !ops.is_empty() { ops.len() - 1 } else { ops.len() };
        for (idx, &o) in ops.iter().take(regular_ops).enumerate() {
            let (x, g) = self.operand(o)?;
            if idx == 0
                && let Some(slot) = dyn_slot
            {
                let [data, vt] = self.wide_values(x)?;
                let off = 8 * (HEADER_WORDS + slot);
                let off = i32::try_from(off).map_err(|_| self.malformed("a vtable slot past 2^31 bytes"))?;
                let fn_ptr = self.b.load(Ty::PTR, Flags::NONE, vt, off, MemAttrs::aligned(3));
                final_target = Target::Pointer(fn_ptr);
                let ptr_pass = Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: false };
                let lay = self.layout(g)?;
                arg_vals.push((V::One(data), lay, ptr_pass, false));
                passes.push(ptr_pass);
                continue;
            }
            let lay = self.layout(g)?;
            let pass = self.pass_of_abi(g, call_abi)?;
            arg_vals.push((x, lay, pass, matches!(o, Operand::Move(_))));
            passes.push(pass);
        }
        if call_abi == Abi::RustCall
            && let Some(&last_op) = ops.last()
        {
            let (x, g) = self.operand(last_op)?;
            let tlay = self.layout(g)?;
            let PNode::Tuple(flist) = self.node(g)? else {
                return Err(self.malformed("a \"rust-call\" call whose last argument is not a tuple"));
            };
            let field_tys: Vec<PTy, A> = {
                let cap = usize::try_from(flist.len).unwrap_or(0);
                let mut out = Vec::with_capacity_in(cap, self.alloc);
                let slice = self.subst.ground.view().list(flist).map_err(|_| self.malformed("a tuple's fields past the ground table"))?;
                out.extend_from_slice(slice);
                out
            };
            if !field_tys.is_empty() {
                let (ptr, off) = self.in_memory(x, tlay)?;
                for (i, &fty) in field_tys.iter().enumerate() {
                    let flay = self.layout(fty)?;
                    let idx_u32 = u32::try_from(i).map_err(|_| self.malformed("a spread tuple field index past u32"))?;
                    let foff = self
                        .layouts
                        .field_offset(tlay, idx_u32)
                        .and_then(|o| i32::try_from(o).ok())
                        .ok_or(self.malformed("a spread tuple field past its layout"))?;
                    let fv = self.load_at(ptr, off + foff, flay)?;
                    let fpass = self.pass_of(fty)?;
                    arg_vals.push((fv, flay, fpass, matches!(last_op, Operand::Move(_))));
                    passes.push(fpass);
                }
            }
        }
        if let Some(loc) = tracked_loc {
            let ptr_pass = Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: false };
            arg_vals.push((V::One(loc), ret_lay, ptr_pass, false));
            passes.push(ptr_pass);
        }

        // A diverging caller tail-calls a diverging callee: nothing is returned either way.
        let rpass = if diverges { Pass::Ignore } else { self.pass_of_abi(ret_ty, call_abi)? };
        abi::check_c_hfa_args(&passes).map_err(|why| BuildError::CAbi { stmt: self.stmt, why })?;
        let (params, rets) = abi::sig_of_in(&passes, rpass, self.alloc);

        // The ABI reasons a callee cannot reuse this frame, in blaze-build walk/tail_call.rs
        // `emit_tail_call`'s order.
        let (_, own_rets) = abi::sig_of_in(&[], self.ret, self.alloc);
        if rets.as_slice() != own_rets.as_slice() {
            return refuse(BecomeRefusal::ReturnDiffers);
        }
        let need_sret = matches!(rpass, Pass::Ref | Pass::Memory { .. });
        let have_sret = matches!(self.ret, Pass::Ref | Pass::Memory { .. }) && self.sret.is_some();
        if need_sret != have_sret {
            return refuse(BecomeRefusal::SretDiffers);
        }
        if let (
            Pass::Memory { size: need_sz, align: need_al },
            Pass::Memory { size: have_sz, align: have_al },
        ) = (rpass, self.ret)
            && (need_sz > have_sz || need_al > have_al)
        {
            return refuse(BecomeRefusal::SretDiffers);
        }

        // Build the caller-owned indirect parameter buffer pool: `self.ref_params` (incoming
        // `Pass::Ref` buffers) plus any incoming `Pass::Memory` parameter buffers held via
        // `Held::At(ptr)` in `self.held` (which live in the grandcaller's frame).
        let mut caller_bufs: Vec<(Value, u64, u8), A> = Vec::with_capacity_in(self.ref_params.len() + 2, self.alloc);
        caller_bufs.extend_from_slice(&self.ref_params);
        for local_ix in 1..self.v.locals() {
            let local = blaze_body::Local(local_ix);
            if !matches!(self.v.local(local).kind, blaze_body::LocalKind::Arg(_)) {
                continue;
            }
            if let Some(crate::Held::At(ptr)) = self.held.get(local.index()).copied()
                && !caller_bufs.iter().any(|&(p, _, _)| p == ptr)
                && let Some(&lay) = self.lays.get(local.index())
            {
                let l = *self.layouts.get(lay);
                caller_bufs.push((ptr, l.size, l.align));
            }
        }

        // Match outgoing indirect (`Pass::Ref` and C `Pass::Memory` / `byval`) arguments against
        // `caller_bufs`: direct zero-copy forwarding first, then descending `(size, align)`
        // best-fit so swapped/reordered aggregate arguments always succeed cleanly.
        let mut ref_match: Vec<Option<Value>, A> = Vec::with_capacity_in(arg_vals.len(), self.alloc);
        ref_match.resize(arg_vals.len(), None);
        let mut used: Vec<bool, A> = Vec::with_capacity_in(caller_bufs.len(), self.alloc);
        used.resize(caller_bufs.len(), false);
        let mut pending: Vec<(usize, u64, u8, bool), A> = Vec::new_in(self.alloc);

        for (i, &(v, lay, pass, _)) in arg_vals.iter().enumerate() {
            let (need_size, need_align, is_mem) = match pass {
                Pass::Ref => {
                    let l = *self.layouts.get(lay);
                    (l.size, l.align, false)
                }
                Pass::Memory { size, align } => (u64::from(size), align, true),
                _ => continue,
            };
            let mut matched_self = false;
            if let V::Mem { ptr: src_ptr, off: 0, .. } = v {
                for (used_slot, &(ptr, in_size, in_align)) in used.iter_mut().zip(caller_bufs.iter()) {
                    if !*used_slot && ptr == src_ptr && in_size >= need_size && in_align >= need_align {
                        *used_slot = true;
                        ref_match[i] = Some(ptr);
                        matched_self = true;
                        break;
                    }
                }
            }
            if !matched_self {
                pending.push((i, need_size, need_align, is_mem));
            }
        }
        pending.sort_unstable_by(|a, b| (b.1, b.2).cmp(&(a.1, a.2)));
        for &(i, need_size, need_align, is_mem) in pending.iter() {
            let mut best: Option<(usize, Value, u64, u8)> = None;
            for (slot_idx, (&is_used, &(ptr, in_size, in_align))) in used.iter().zip(caller_bufs.iter()).enumerate() {
                if !is_used && in_size >= need_size && in_align >= need_align {
                    let better = match best {
                        None => true,
                        Some((_, _, best_sz, best_al)) => (in_size, in_align) < (best_sz, best_al),
                    };
                    if better {
                        best = Some((slot_idx, ptr, in_size, in_align));
                    }
                }
            }
            let Some((slot_idx, ptr, _, _)) = best else {
                return refuse(if is_mem { BecomeRefusal::MemoryArg } else { BecomeRefusal::RefArgUnmatched });
            };
            used[slot_idx] = true;
            ref_match[i] = Some(ptr);
        }

        let mut values: Vec<Value, A> = Vec::with_capacity_in(params.len(), self.alloc);
        if matches!(rpass, Pass::Ref | Pass::Memory { .. }) {
            let sret = self.sret.ok_or(self.malformed("an aggregate `become` result without its sret pointer"))?;
            values.push(sret);
        }
        let mut ref_copies: Vec<(LayoutId, V, Value), A> = Vec::new_in(self.alloc);
        for (i, &(v, lay, pass, moved)) in arg_vals.iter().enumerate() {
            if matches!(pass, Pass::Ref | Pass::Memory { .. }) {
                let dst_ptr = ref_match
                    .get(i)
                    .copied()
                    .flatten()
                    .ok_or(self.malformed("an indirect tail-call arg without a matched buffer"))?;
                if matches!(v, V::Mem { ptr, off: 0, .. } if ptr == dst_ptr) {
                    // Zero-copy direct forwarding: argument already lives in its target buffer.
                    values.push(dst_ptr);
                    continue;
                }
                let src = match v {
                    V::Mem { ptr, .. } if caller_bufs.iter().any(|&(rp, _, _)| rp == ptr) => {
                        let tmp = self.new_slot(lay, SlotKind::Temp)?;
                        let tptr = self.b.slot_addr(tmp);
                        self.store_v(tptr, 0, lay, v)?;
                        V::Mem { ptr: tptr, off: 0, lay }
                    }
                    other => other,
                };
                values.push(dst_ptr);
                ref_copies.push((lay, src, dst_ptr));
            } else {
                self.pass_arg(v, lay, pass, moved, &mut values)?;
            }
        }
        for &(lay, src, dst_ptr) in ref_copies.iter() {
            self.store_v(dst_ptr, 0, lay, src)?;
        }
        let sig = self.b.sig(Conv::C, Variadic::No, &params, &rets);
        match final_target {
            Target::Direct(r) => {
                self.b.tail_call(Flags::NONE, r, sig, &values);
            }
            Target::Pointer(p) => {
                self.b.tail_call_indirect(Flags::NONE, p, sig, &values);
            }
        }
        Ok(())
    }

    fn tail_intrinsic_table(&mut self, which: Which, fn_args: List, args: Ops, dest: Option<Place>) -> Result<(), BuildError> {
        if !self.table_intrinsic_core(which, fn_args, args, dest)? {
            return Ok(());
        }
        if dest.is_some() {
            self.ret()
        } else {
            self.b.unreachable();
            Ok(())
        }
    }

    fn tail_intrinsic_float(&mut self, fc: FloatCall, args: Ops, dest: Option<Place>) -> Result<(), BuildError> {
        self.float_intrinsic_core(fc, args, dest)?;
        if dest.is_some() {
            self.ret()
        } else {
            self.b.unreachable();
            Ok(())
        }
    }

    fn write_call_result(&mut self, r: Value, result: ResultTo) -> Result<(), BuildError> {
        match result {
            ResultTo::Nothing => {}
            ResultTo::Value { dest, lay } => {
                self.assume_layout_scalar(r, lay);
                self.write(dest, V::One(r), lay)?;
            }
            ResultTo::Wide { dest, lay } => {
                let data = self.b.project(r, 0);
                let metadata = self.b.project(r, 1);
                let dest_ty = self.place_ty(dest)?;
                self.assume_wide_invariants(dest_ty, lay, data, metadata)?;
                self.write(dest, V::Two(data, metadata), lay)?;
            }
            ResultTo::Memory { temp: None, .. } => {}
            ResultTo::Memory { dest, lay, temp: Some(ptr) } => {
                let x = self.load_at(ptr, 0, lay)?;
                self.write(dest, x, lay)?;
            }
            ResultTo::Words { dest, lay, size } => {
                let align = self.layouts.get(lay).align;
                let (ptr, is_temp) = match self.dest_memory(dest)? {
                    Some(ptr) => (ptr, false),
                    None => {
                        let slot = self.new_slot(lay, SlotKind::Temp)?;
                        (self.b.slot_addr(slot), true)
                    }
                };
                if size > 8 {
                    let w0 = self.b.project(r, 0);
                    let w1 = self.b.project(r, 1);
                    self.write_word(w0, ptr, 0, 0, 8, align);
                    self.write_word(w1, ptr, 0, 8, size - 8, align);
                } else {
                    self.write_word(r, ptr, 0, 0, size, align);
                }
                if is_temp {
                    let x = self.load_at(ptr, 0, lay)?;
                    self.write(dest, x, lay)?;
                }
            }
            ResultTo::Hfa { dest, lay, ty, count } => {
                let (ptr, temp_slot) = match self.dest_memory(dest)? {
                    Some(ptr) => (ptr, None),
                    None => {
                        let slot = self.new_slot(lay, SlotKind::Temp)?;
                        (self.b.slot_addr(slot), Some(slot))
                    }
                };
                let elem_bytes = i32::try_from(Pass::hfa_elem_bytes(ty)).unwrap_or(8);
                let elem_align = Pass::hfa_elem_align(ty);
                if count == 1 {
                    self.b.store(Flags::NONE, r, ptr, 0, MemAttrs::aligned(elem_align));
                } else {
                    for k in 0..u32::from(count) {
                        let lane = self.b.project(r, k);
                        let off = i32::try_from(k).unwrap_or(0) * elem_bytes;
                        self.b.store(Flags::NONE, lane, ptr, off, MemAttrs::aligned(elem_align));
                    }
                }
                if let Some(slot) = temp_slot {
                    let x = self.load_at(ptr, 0, lay)?;
                    self.write(dest, x, lay)?;
                    self.b.slot_dead(slot);
                }
            }
        }
        Ok(())
    }

    /// The address of `dest` when results can be written there directly. Value locals and
    /// packed payloads require `write` to install the result.
    pub(crate) fn dest_memory(&mut self, dest: Place) -> Result<Option<Value>, BuildError> {
        let row = self.v.place(dest);
        if row.depth == 0 {
            let i = self.ix(row.local)?;
            return match *self.held.get(i).ok_or(self.malformed("a local past the frame"))? {
                crate::Held::Slot(_) | crate::Held::At(_) | crate::Held::AtOff(..) => Ok(Some(self.base(row.local)?)),
                _ => Ok(None),
            };
        }
        match self.resolve(dest)?.0 {
            At::Mem { tbi: Some(_), .. } => Ok(None),
            At::Mem { ptr, off, .. } => Ok(Some(self.addr(ptr, off))),
            At::Val(_) => Err(self.malformed("a projection written through a value local")),
        }
    }

    /// The ground type of place `p`.
    pub(crate) fn place_ty(&mut self, p: Place) -> Result<blaze_typeck::PTy, BuildError> {
        let row = self.v.place(p);
        if row.depth == 0 {
            let i = self.ix(row.local)?;
            return self.tys.get(i).copied().ok_or(self.malformed("a local past the frame"));
        }
        Ok(self.resolve(p)?.1)
    }

    /// The call itself, then its result and its edge on: a plain call, or an `invoke` whose
    /// normal block writes the result and whose landing goes to the cleanup.
    fn emit(&mut self, to: Target, call_flags: Flags, sig: SigId, values: &[Value], landing: Option<Landing>, result: ResultTo, target: Option<BodyBlock>) -> Result<(), BuildError> {
        let r = match landing {
            None => match to {
                Target::Direct(r) => self.b.call(call_flags, r, sig, values),
                Target::Pointer(p) => self.b.call_indirect(Flags::NONE, p, sig, values),
            },
            Some(landing) => {
                // What the cleanup block takes, as the call's block holds it.
                let carried = match landing {
                    Landing::Cleanup(_) => self.local_args()?,
                    Landing::Terminate => Vec::new_in(self.alloc),
                };
                let normal = self.b.create_block(BlockKind::Normal);
                let pad = self.b.create_block(match landing {
                    Landing::Cleanup(_) => BlockKind::Cleanup,
                    Landing::Terminate => BlockKind::Terminate,
                });
                let r = match to {
                    Target::Direct(r) => self.b.invoke(call_flags, r, sig, values, normal, pad),
                    Target::Pointer(p) => self.b.invoke_indirect(Flags::NONE, p, sig, values, normal, pad),
                };
                self.b.begin(pad);
                let exn = self.b.param(Ty::PTR);
                match landing {
                    Landing::Cleanup(block) => {
                        let lir = self.lir_block(block)?;
                        let mut args: Vec<Value, A> = Vec::with_capacity_in(carried.len() + 1, self.alloc);
                        args.push(exn);
                        args.extend(carried.iter().copied());
                        self.b.jump((lir, &args));
                    }
                    Landing::Terminate => self.cannot_unwind()?,
                }
                self.b.begin(normal);
                r
            }
        };
        self.write_call_result(r, result)?;
        match target {
            Some(t) => self.goto(t),
            None => {
                self.b.unreachable();
                Ok(())
            }
        }
    }

    /// A call of `panic_cannot_unwind`, which does not return: a `Terminate` row or landing.
    fn cannot_unwind(&mut self) -> Result<(), BuildError> {
        let (instance, _) = self.lang_instance("panic_cannot_unwind", &[])?;
        let loc = self.caller_arg(instance, "panic_cannot_unwind")?;
        let r = self.func_ref(instance);
        let mut ps: Vec<Param, A> = Vec::with_capacity_in(1, self.alloc);
        let mut vs: Vec<Value, A> = Vec::with_capacity_in(1, self.alloc);
        if let Some(loc) = loc {
            ps.push(Param::of(Ty::PTR));
            vs.push(loc);
        }
        let sig = self.b.sig(Conv::C, Variadic::No, &ps, &[]);
        self.b.call(Flags::NONE, r, sig, &vs);
        self.b.unreachable();
        Ok(())
    }

    /// `drop place`: a call of the type's drop glue (`drop_in_place::<T>`) with the row's unwind
    /// edge; a jump when the type needs no drop.
    fn drop_place(&mut self, place: Place, target: BodyBlock, unwind: Unwind) -> Result<(), BuildError> {
        let (at, g) = self.resolve(place)?;
        if !self.needs_drop_of(g)? {
            return self.goto(target);
        }
        let At::Mem { ptr, off, lay, meta, tbi } = at else {
            return Err(self.malformed("a drop of a value local (the frame holds it in memory)"));
        };
        let (instance, may_unwind) = self.lang_instance("drop_in_place", &[g])?;
        let loc = self.caller_arg(instance, "drop_in_place")?;
        let r = self.func_ref(instance);
        // The argument: a `*mut T`, wide when `T` is unsized.
        let pointer = self.subst.ground.intern(PNode::Ptr(Mutbl::Mut, g)).map_err(|_| self.malformed("the ground table is full"))?;
        let plain = self.layout(pointer)?;
        let pass = self.pass_of(pointer)?;
        let address = if tbi.is_some() {
            let payload = self.read_at(at)?;
            self.in_memory(payload, lay)?.0
        } else {
            self.addr(ptr, off)
        };
        let x = match meta {
            Some(m) => V::Two(address, m),
            None => V::One(address),
        };
        let mut values: Vec<Value, A> = Vec::with_capacity_in(2, self.alloc);
        let mut passes: Vec<Pass, A> = Vec::with_capacity_in(2, self.alloc);
        self.pass_arg(x, plain, pass, false, &mut values)?;
        passes.push(pass);
        if let Some(loc) = loc {
            values.push(loc);
            passes.push(Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: false });
        }
        let (params, rets) = abi::sig_of_in(&passes, Pass::Ignore, self.alloc);
        let sig = self.b.sig(Conv::C, Variadic::No, &params, &rets);
        let landing = self.landing(unwind, may_unwind);
        self.emit(Target::Direct(r), Flags::NONE, sig, &values, landing, ResultTo::Nothing, Some(target))
    }

    /// `assert cond == expected`: a compare, a branch to `target`, and a cold block that calls
    /// the panic entry `kind` names with the row's unwind edge. When `OverflowChecks::Off`,
    /// arithmetic overflow asserts for `+ - * << >>` and unary `-` are elided (division/rem
    /// overflow, division/rem by zero, and bounds checks always stay checked, per Rust).
    fn assert(&mut self, cond: Operand, expected: bool, kind: AssertKind, msg: Ops, target: BodyBlock, unwind: Unwind) -> Result<(), BuildError> {
        if self.adts.overflow_checks() == OverflowChecks::Off
            && matches!(
                kind,
                AssertKind::Overflow(BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl | BinOp::Shr)
                    | AssertKind::OverflowNeg
            )
        {
            return self.goto(target);
        }
        let (c, _) = self.operand(cond)?;
        let c = self.scalar(c)?;
        let zero = self.b.iconst(self.b.ty(c), 0);
        let holds = self.b.icmp(if expected { IntCond::Ne } else { IntCond::Eq }, c, zero);
        let to = self.lir_block(target)?;
        let args = self.args_for(target)?;
        let cold = self.b.create_block(BlockKind::Cold);
        self.b.br(Flags::EXPECT_TRUE, holds, (to, &args), (cold, &[]));
        self.b.begin(cold);
        let lang_name: &'static str = match kind {
            AssertKind::Overflow(op) => match op {
                BinOp::Add => PanicConst::AddOverflow.lang(),
                BinOp::Sub => PanicConst::SubOverflow.lang(),
                BinOp::Mul => PanicConst::MulOverflow.lang(),
                BinOp::Div => PanicConst::DivOverflow.lang(),
                BinOp::Rem => PanicConst::RemOverflow.lang(),
                BinOp::Shl => PanicConst::ShlOverflow.lang(),
                BinOp::Shr => PanicConst::ShrOverflow.lang(),
                _ => return Err(self.malformed("an overflow assert of an operator that cannot overflow")),
            },
            AssertKind::OverflowNeg => PanicConst::NegOverflow.lang(),
            AssertKind::DivisionByZero => PanicConst::DivByZero.lang(),
            AssertKind::RemainderByZero => PanicConst::RemByZero.lang(),
            AssertKind::Bounds => return self.bounds_panic(msg, unwind),
            AssertKind::ResumedAfterReturn => "panic_const_async_fn_resumed",
            AssertKind::ResumedAfterPanic => "panic_const_async_fn_resumed_panic",
        };
        let (instance, may_unwind) = self.lang_instance(lang_name, &[])?;
        let loc = self.caller_arg(instance, lang_name)?;
        let r = self.func_ref(instance);
        let mut ps: Vec<Param, A> = Vec::with_capacity_in(1, self.alloc);
        let mut vs: Vec<Value, A> = Vec::with_capacity_in(1, self.alloc);
        if let Some(loc) = loc {
            ps.push(Param::of(Ty::PTR));
            vs.push(loc);
        }
        let sig = self.b.sig(Conv::C, Variadic::No, &ps, &[]);
        let landing = self.landing(unwind, may_unwind);
        self.emit(Target::Direct(r), Flags::NONE, sig, &vs, landing, ResultTo::Nothing, None)
    }

    /// The cold path of a bounds assert: `panic_bounds_check(index, len)`; the row's operands
    /// are the length, then the index.
    fn bounds_panic(&mut self, msg: Ops, unwind: Unwind) -> Result<(), BuildError> {
        let ops: Vec<Operand, A> = {
            let mut out = Vec::with_capacity_in(2, self.alloc);
            out.extend(self.v.ops(msg));
            out
        };
        let [len, index] = ops.as_slice() else {
            return Err(self.malformed("a bounds assert without its length and index"));
        };
        let (len, _) = self.operand(*len)?;
        let (index, _) = self.operand(*index)?;
        let (instance, may_unwind) = self.lang_instance("panic_bounds_check", &[])?;
        let loc = self.caller_arg(instance, "panic_bounds_check")?;
        let r = self.func_ref(instance);
        let usize_ty = self.b.usize_ty();
        let param = Param::of(usize_ty);
        let mut ps: Vec<Param, A> = Vec::with_capacity_in(3, self.alloc);
        ps.push(param);
        ps.push(param);
        let mut values: Vec<Value, A> = Vec::with_capacity_in(3, self.alloc);
        values.push(self.scalar(index)?);
        values.push(self.scalar(len)?);
        if let Some(loc) = loc {
            ps.push(Param::of(Ty::PTR));
            values.push(loc);
        }
        let sig = self.b.sig(Conv::C, Variadic::No, &ps, &[]);
        let landing = self.landing(unwind, may_unwind);
        self.emit(Target::Direct(r), Flags::NONE, sig, &values, landing, ResultTo::Nothing, None)
    }
}
