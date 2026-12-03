//! Full 148-op `Verified<'_>` LIR -> textual LLVM IR (`.ll`) lowering.
//!
//! Strictly `#![no_std]`, `#![blaze::sans_io]`, explicit `Alloc`, zero `core::fmt` overhead:
//! every byte is emitted directly into the caller's `AVec<'_, u8>` through [`IrBuf`].
//!
//! Semantic guarantees matching `blaze_lir::eval` and `Reference` tier:
//! - Defined division/remainder traps (`DIV_ZERO = 0xff00`, `DIV_OVERFLOW = 0xff01`) whenever
//!   `NONZERO` / `NSW` flags are absent.
//! - Defined masked shifts (`and amt, bitwidth - 1`) whenever `IN_RANGE` is absent; `rotl`/`rotr`
//!   via `@llvm.fshl.*` / `@llvm.fshr.*`.
//! - Defined saturating float-to-int conversions (`@llvm.fptoui.sat.*` / `@llvm.fptosi.sat.*`)
//!   whenever `IN_RANGE` is absent.
//! - Exact bit-preserving float constants via `bitcast` (no NaN payload canonicalization).
//! - Automatic edge-splitting for `Br`/`Switch` duplicate targets with block parameters, and
//!   accurate continuation-block predecessor tracking when internal checks split a block.
//! - Exact `Trap(imm16)` preservation (`brk #imm16` on AArch64, `ud2` on x86-64).
//! - Indexed TLS fast-path + slow-path matching `blaze-emit/src/pass/tls_index.rs` and
//!   `blaze_code::tls`.
//! - `TailCall`/`TailCallIndirect` emitted as LLVM `musttail call` (never silently degraded).
//! - Unsplit coroutine ops (`Suspend`/`Cancelled`) and Optimizer-only `Conv::BlazeResult` refused
//!   with typed [`LowerError`] variants (Rule 3).

#![blaze::sans_io]

use blaze_code::{
    record::TrapSource,
    tls::{DESC_ROOT, ROOT_OWN, TABLE_LEN, TABLE_SLOTS},
    trap::{DIV_OVERFLOW, DIV_ZERO, UNREACHABLE},
};
use blaze_lir::{
    AddrSpace, Flags, GpuBuiltinKind, GpuDerivKind, Op, RayQueryKind, SubgroupKind, TexSampleKind, Ty, Verified, View,
    flags::{AtomicRmw, Ordering},
    func::{
        AsmId, AsmOperandKind, AsmPieceRec, AsmRec, Block, BlockKind, Conv, DataId, DataPositionRec, Ext, FnAttrs,
        Inline, IntrinsicId, MemAttrsRec, ParamKind, ParamRec, RefId, RefKind, Sig, SigId, SigRec, SlotId, SlotKind,
        Value,
    },
    gpu_barrier,
    ty::{Form, Scalar},
};
use blaze_own::{AString, AVec, Alloc, String, Vec, planted::Planted};
use blaze_run::{CodeId, InstanceKey};
use blaze_tier::{Arch, Machine, Names, Os, Outside};

use crate::plant::OptPlant;

/// Canonical symbol name for the lowered root function inside the LLVM module.
pub const ROOT_SYMBOL: &str = "__bz_root";

/// Callee facts supplied to LLVM by blaze (replaces interprocedural fact inference).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct CalleeFacts {
    pub fact_id: [u8; 32],
    pub fact_digest: [u8; 32],
    pub nounwind: bool,
    pub willreturn: bool,
    pub readonly: bool,
    pub readnone: bool,
    pub noalias_ret: bool,
}

/// One offered callee body eligible for `available_externally` import and inlining.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OfferedBody<'a> {
    pub instance: InstanceKey,
    pub code: CodeId,
    /// Canonical symbol name (`__bz_o<64-hex>`).
    pub symbol: &'a str,
    /// Pre-simplified LLVM bitcode bytes.
    pub bitcode: &'a [u8],
    /// Direct `RefKind::Func` place in the root function, if directly called by root
    /// (`None` for transitively offered callees referenced only inside offered bitcode).
    pub func_place: Option<u32>,
}

/// Full input to [`lower_to_ir`].
pub struct CompileInput<'a> {
    pub func: Verified<'a>,
    pub names: &'a dyn Names,
    pub machine: Machine,
    /// Explicit LLVM target CPU (e.g. `"apple-m1"`, `"generic"`, `"x86-64-v3"` — NEVER `"native"`).
    pub cpu: &'a str,
    /// Facts for callees by `RefRec::place` (when `RefKind::Func`).
    pub callee_facts: &'a [(u32, CalleeFacts)],
    /// Offered callee bodies, sorted by `InstanceKey`.
    pub offer: &'a [OfferedBody<'a>],
    /// Optional `unreachable` trap source descriptors (layout ordinal order).
    pub trap_sources: &'a [TrapSource],
}

/// External symbol recorded during lowering so `ingest.rs` resolves every Mach-O/ELF relocation.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SymbolBinding<'a> {
    pub ir_name: AString<'a>,
    pub kind: BindingKind,
}

/// What a lowered LLVM symbol maps back to during object ingestion.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BindingKind {
    Outside(Outside),
    /// Offered callee (matched by index into `LowerMap::offered`).
    Offered { offer_index: u32, func_place: u32 },
    /// Own data global (`@__bz_d<row>`).
    OwnData(u32),
    /// Standard C library symbol directly introduced by lowering (e.g. `memcmp`).
    CSymbol(&'static str),
    /// Unwind personality routine (`rust_eh_personality`).
    Personality,
}

/// Source-position slot metadata carried from LIR `data_positions` into `ingest.rs`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DataPositionBinding {
    pub data_row: u32,
    pub rec: DataPositionRec,
}

/// Offered callee metadata retained for remark validation during ingestion.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct OfferedMeta<'a> {
    pub instance: InstanceKey,
    pub code: CodeId,
    pub symbol: AString<'a>,
}

/// Deterministic symbol & metadata map produced by [`lower_to_ir`] and consumed by `ingest.rs`.
pub struct LowerMap<'a> {
    pub root_symbol: &'static str,
    pub bindings: AVec<'a, SymbolBinding<'a>>,
    pub offered: AVec<'a, OfferedMeta<'a>>,
    pub callee_facts: AVec<'a, (u32, CalleeFacts)>,
    pub data_positions: AVec<'a, DataPositionBinding>,
    pub trap_sources: AVec<'a, TrapSource>,
}

/// Why lowering a verified LIR function to LLVM IR was refused (Rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LowerError {
    /// Unsplit coroutine operation (`Suspend` / `Cancelled`) reached codegen.
    UnsplitCoroutine { inst: u32 },
    /// Calling convention has no LLVM equivalent (`Conv::BlazeResult`).
    UnsupportedConv { inst: Option<u32>, conv: Conv },
    /// Trap code does not fit in AArch64 `brk #imm16`.
    TrapCodeOutOfRange { inst: u32, code: u32 },
    /// `func.features` is not valid UTF-8.
    NonUtf8Features,
    /// An intrinsic or asm text entry is not valid UTF-8.
    NonUtf8Text { inst: u32 },
    /// Target pointer width mismatch with `Machine::arch`.
    PointerWidthMismatch { ptr_bits: u32, arch: Arch },
    /// An unsupported operand shape for the target (e.g. scalable vector swizzle).
    UnsupportedForm { inst: u32, what: &'static str },
    /// Caller's `Names` lacked a binding for an `Outside` reference.
    MissingName { of: Outside },
}

/// Returns the LLVM target triple string for `machine`.
pub const fn target_triple(machine: Machine) -> &'static str {
    match (machine.arch, machine.os) {
        (Arch::Arm64, Os::MacOs) => "aarch64-apple-darwin",
        (Arch::Arm64, Os::Linux) => "aarch64-unknown-linux-gnu",
        (Arch::Arm64, Os::Device) => "aarch64-unknown-none",
        (Arch::X86_64, Os::MacOs) => "x86_64-apple-darwin",
        (Arch::X86_64, Os::Linux) => "x86_64-unknown-linux-gnu",
        (Arch::X86_64, Os::Device) => "x86_64-unknown-none",
        (Arch::Nvptx64, _) => "nvptx64-nvidia-cuda",
        (Arch::Amdgpu, _) => "amdgcn-amd-amdhsa",
    }
}

/// Returns the LLVM 23 target data layout string for `machine`.
pub const fn target_datalayout(machine: Machine) -> &'static str {
    match (machine.arch, machine.os) {
        (Arch::Arm64, Os::MacOs) => "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32",
        (Arch::Arm64, Os::Linux | Os::Device) => {
            "e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32"
        }
        (Arch::X86_64, Os::MacOs) => "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
        (Arch::X86_64, Os::Linux | Os::Device) => {
            "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
        }
        (Arch::Nvptx64, _) => {
            "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-i128:128:128-f32:32:32-f64:64:64-v16:16:16-v32:32:32-v64:64:64-v128:128:128-n16:32:64"
        }
        (Arch::Amdgpu, _) => {
            "e-p:64:64-p1:64:64-p2:32:32-p3:32:32-p4:64:64-p5:32:32-p6:32:32-p7:160:256:256:32-p8:128:128-p9:192:256:256:32-i64:64-v16:16-v24:32-v32:32-v48:64-v96:128-v192:256-v256:256-v512:512-v1024:1024-v2048:2048-n32:64-S32-A5-G1-ni:7:8:9"
        }
    }
}

/// Maps a LIR [`AddrSpace`] to its canonical LLVM GPU address-space number
/// (`Generic=0, Global=1, Shared=3, Constant=4, Local=5, Param=101`).
#[inline]
pub const fn llvm_addr_space(space: AddrSpace) -> u32 {
    match space {
        AddrSpace::Generic => 0,
        AddrSpace::Global => 1,
        AddrSpace::Shared => 3,
        AddrSpace::Constant => 4,
        AddrSpace::Local => 5,
        AddrSpace::Param => 101,
    }
}

/// Lowers `input` (`Verified<'_>` LIR) to canonical textual LLVM IR (`.ll`) appended to `out`.
pub fn lower_to_ir<'a>(
    input: &CompileInput<'_>,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
) -> Result<LowerMap<'a>, LowerError> {
    lower_to_ir_planted(input, out, blaze_own::planted::NoPlant, alloc)
}

/// Planted-bug seam of [`lower_to_ir`] for differential/control tests.
pub fn lower_to_ir_planted<'a, P: Planted<OptPlant>>(
    input: &CompileInput<'_>,
    out: &mut AVec<'a, u8>,
    plant: P,
    alloc: Alloc<'a>,
) -> Result<LowerMap<'a>, LowerError> {
    let view = input.func.view();
    if view.head.ptr_bits != 64 {
        return Err(LowerError::PointerWidthMismatch { ptr_bits: view.head.ptr_bits, arch: input.machine.arch });
    }
    let fn_features = core::str::from_utf8(view.features).map_err(|_| LowerError::NonUtf8Features)?;

    // Check root signature calling convention upfront.
    let root_sig = view.sig(SigId(view.head.sig));
    conv_llvm(root_sig.conv, input.machine.arch, None)?;

    let mut ctx = LowerCtx::new(view, input, plant, alloc);
    ctx.collect_declarations()?;
    ctx.lower_all_blocks()?;
    ctx.emit_module(out, fn_features)?;
    Ok(ctx.into_map())
}

// -------------------------------------------------------------------------------------------------
// Zero-allocation ASCII IR writer over `AVec<u8>`.

struct IrBuf<'b, 'a>(&'b mut AVec<'a, u8>);

impl<'b, 'a> IrBuf<'b, 'a> {
    #[inline]
    fn s(&mut self, text: &str) -> &mut Self {
        self.0.extend_from_slice(text.as_bytes());
        self
    }

    #[inline]
    fn b(&mut self, byte: u8) -> &mut Self {
        self.0.push(byte);
        self
    }

    fn u64(&mut self, mut v: u64) -> &mut Self {
        let mut buf = [0u8; 20];
        let mut i = buf.len();
        if v == 0 {
            self.b(b'0');
            return self;
        }
        while v > 0 {
            i -= 1;
            buf[i] = b'0' + (v % 10) as u8;
            v /= 10;
        }
        self.0.extend_from_slice(&buf[i..]);
        self
    }

    fn u32(&mut self, v: u32) -> &mut Self {
        self.u64(u64::from(v))
    }

    fn i64(&mut self, v: i64) -> &mut Self {
        if v < 0 {
            self.b(b'-');
            self.u64(v.unsigned_abs());
        } else {
            self.u64(v as u64);
        }
        self
    }

    fn u128(&mut self, mut v: u128) -> &mut Self {
        let mut buf = [0u8; 39];
        let mut i = buf.len();
        if v == 0 {
            self.b(b'0');
            return self;
        }
        while v > 0 {
            i -= 1;
            buf[i] = b'0' + (v % 10) as u8;
            v /= 10;
        }
        self.0.extend_from_slice(&buf[i..]);
        self
    }

    fn i128(&mut self, v: i128) -> &mut Self {
        if v < 0 {
            self.b(b'-');
            self.u128(v.unsigned_abs());
        } else {
            self.u128(v as u128);
        }
        self
    }

    fn hex_byte(&mut self, b: u8) -> &mut Self {
        const HEX: &[u8; 16] = b"0123456789ABCDEF";
        self.b(HEX[(b >> 4) as usize]);
        self.b(HEX[(b & 0xf) as usize]);
        self
    }

    fn escaped_llvm_str(&mut self, bytes: &[u8]) -> &mut Self {
        self.b(b'"');
        for &ch in bytes {
            if (0x20..0x7f).contains(&ch) && ch != b'"' && ch != b'\\' {
                self.b(ch);
            } else {
                self.b(b'\\');
                self.hex_byte(ch);
            }
        }
        self.b(b'"');
        self
    }
}

// -------------------------------------------------------------------------------------------------
// Lowering state.

struct PhiIncoming<'a> {
    pred_label: AString<'a>,
    args: AVec<'a, Value>,
}

struct LowerCtx<'i, 'a, P> {
    view: View<'i>,
    input: &'i CompileInput<'i>,
    plant: P,
    alloc: Alloc<'a>,
    /// Per-block lowered instruction body slices inside `block_bodies`.
    block_bodies: AVec<'a, u8>,
    block_ranges: AVec<'a, (usize, usize)>,
    /// Incoming edges collected for each block's parameters.
    phi_incomings: AVec<'a, AVec<'a, PhiIncoming<'a>>>,
    /// Edge-split trampoline blocks emitted after normal blocks.
    trampolines: AVec<'a, u8>,
    /// Cold trap blocks (div-zero / div-overflow) emitted at the end of the function.
    cold_traps: AVec<'a, u8>,
    /// Function-level metadata nodes (`!0 = ...`) emitted at the end of the module.
    metadata: AVec<'a, AString<'a>>,
    /// Deduplicated LLVM intrinsic / helper declarations (`declare ...`).
    decls: AVec<'a, AString<'a>>,
    /// External global/function bindings for `LowerMap`.
    bindings: AVec<'a, SymbolBinding<'a>>,
    /// Data positions collected for `LowerMap`.
    data_positions: AVec<'a, DataPositionBinding>,
    /// Counter for synthetic temporary SSA names (`%t<n>`).
    next_tmp: u32,
    /// Counter for edge-split trampoline labels (`%es<n>`).
    next_edge: u32,
    /// Counter for cold trap labels (`%trap<n>`).
    next_trap: u32,
    /// Whether the module uses indexed TLS (`@__bz_tlsd` + `@__bz_tlsg`).
    uses_tls: bool,
    /// Whether the module has any landing blocks (`@__bz_pers`).
    uses_personality: bool,
    /// Whether the module uses `memcmp`.
    uses_memcmp: bool,
    /// Whether any data row has `data_positions` (emitted into `@llvm.used`).
    used_datas: AVec<'a, u32>,
}

impl<'i, 'a, P: Planted<OptPlant>> LowerCtx<'i, 'a, P> {
    fn new(view: View<'i>, input: &'i CompileInput<'i>, plant: P, alloc: Alloc<'a>) -> Self {
        let nb = view.blocks();
        let mut phi_incomings = Vec::with_capacity_in(nb, alloc);
        for _ in 0..nb {
            phi_incomings.push(Vec::new_in(alloc));
        }
        Self {
            view,
            input,
            plant,
            alloc,
            block_bodies: Vec::new_in(alloc),
            block_ranges: Vec::with_capacity_in(nb, alloc),
            phi_incomings,
            trampolines: Vec::new_in(alloc),
            cold_traps: Vec::new_in(alloc),
            metadata: Vec::new_in(alloc),
            decls: Vec::new_in(alloc),
            bindings: Vec::new_in(alloc),
            data_positions: Vec::new_in(alloc),
            next_tmp: 0,
            next_edge: 0,
            next_trap: 0,
            uses_tls: false,
            uses_personality: false,
            uses_memcmp: false,
            used_datas: Vec::new_in(alloc),
        }
    }

    fn fresh_tmp(&mut self) -> u32 {
        let id = self.next_tmp;
        self.next_tmp = self.next_tmp.wrapping_add(1);
        id
    }

    fn add_md(&mut self, body: AString<'a>) -> u32 {
        if let Some(pos) = self.metadata.iter().position(|m| m.as_str() == body.as_str()) {
            return pos as u32;
        }
        let id = self.metadata.len() as u32;
        self.metadata.push(body);
        id
    }

    fn add_decl(&mut self, decl_line: AString<'a>) {
        if !self.decls.iter().any(|d| d.as_str() == decl_line.as_str()) {
            self.decls.push(decl_line);
        }
    }

    fn add_binding(&mut self, ir_name: AString<'a>, kind: BindingKind) {
        if !self.bindings.iter().any(|b| b.ir_name.as_str() == ir_name.as_str()) {
            self.bindings.push(SymbolBinding { ir_name, kind });
        }
    }

    fn collect_declarations(&mut self) -> Result<(), LowerError> {
        // Scan blocks for landing pads (personality routine).
        for b in 0..self.view.blocks() {
            if self.view.block_kind(Block(b as u32)).is_landing() {
                self.uses_personality = true;
            }
        }
        // Scan instructions for TLS, memcmp, and coroutine rejections.
        for inst in 0..self.view.len() {
            match self.view.op(inst) {
                Op::TlsAddr => self.uses_tls = true,
                Op::Memcmp => self.uses_memcmp = true,
                Op::Suspend | Op::Cancelled => return Err(LowerError::UnsplitCoroutine { inst: inst as u32 }),
                _ => {}
            }
        }
        // Collect all external reference bindings from `refs`.
        for r in self.view.refs {
            let Some(kind) = RefKind::from_word(r.kind) else { continue };
            match kind {
                RefKind::Func => {
                    if let Some((offer_idx, off)) = self
                        .input
                        .offer
                        .iter()
                        .enumerate()
                        .find(|(_, o)| o.func_place == Some(r.place))
                    {
                        let sym = String::from_str_in(off.symbol, self.alloc);
                        self.add_binding(
                            sym,
                            BindingKind::Offered { offer_index: offer_idx as u32, func_place: r.place },
                        );
                    } else {
                        let sym = self.sym_for_ref(RefKind::Func, r.place);
                        self.add_binding(sym, BindingKind::Outside(Outside::Func(r.place)));
                    }
                }
                RefKind::Static => {
                    let sym = self.sym_for_ref(RefKind::Static, r.place);
                    self.add_binding(sym, BindingKind::Outside(Outside::Static(r.place)));
                }
                RefKind::Vtable => {
                    let sym = self.sym_for_ref(RefKind::Vtable, r.place);
                    self.add_binding(sym, BindingKind::Outside(Outside::Vtable(r.place)));
                }
                RefKind::Tls => {
                    let sym = self.sym_for_ref(RefKind::Tls, r.place);
                    self.add_binding(sym, BindingKind::Outside(Outside::Tls(r.place)));
                }
                RefKind::Data => {
                    let sym = self.sym_for_data(r.place);
                    self.add_binding(sym, BindingKind::OwnData(r.place));
                }
            }
        }
        // Collect own data rows and position slots.
        for row in 0..self.view.datas.len() {
            let sym = self.sym_for_data(row as u32);
            self.add_binding(sym, BindingKind::OwnData(row as u32));
            let positions = self.view.data_positions_of(DataId(row as u32));
            if !positions.is_empty() {
                self.used_datas.push(row as u32);
                for &rec in positions {
                    self.data_positions.push(DataPositionBinding { data_row: row as u32, rec });
                }
            }
        }
        if self.uses_tls {
            self.add_binding(String::from_str_in("__bz_tlsd", self.alloc), BindingKind::Outside(Outside::TlsDesc));
            self.add_binding(String::from_str_in("__bz_tlsg", self.alloc), BindingKind::Outside(Outside::TlsGetter));
        }
        if self.uses_personality {
            self.add_binding(String::from_str_in("__bz_pers", self.alloc), BindingKind::Personality);
        }
        if self.uses_memcmp {
            self.add_binding(String::from_str_in("memcmp", self.alloc), BindingKind::CSymbol("memcmp"));
        }
        Ok(())
    }

    fn sym_for_ref(&self, kind: RefKind, place: u32) -> AString<'a> {
        if kind == RefKind::Func {
            if let Some(off) = self.input.offer.iter().find(|o| o.func_place == Some(place)) {
                return String::from_str_in(off.symbol, self.alloc);
            }
        }
        let mut bytes = Vec::new_in(self.alloc);
        let mut w = IrBuf(&mut bytes);
        match kind {
            RefKind::Func => w.s("__bz_rf").u32(place),
            RefKind::Static => w.s("__bz_rs").u32(place),
            RefKind::Vtable => w.s("__bz_rv").u32(place),
            RefKind::Tls => w.s("__bz_rt").u32(place),
            RefKind::Data => w.s("__bz_d").u32(place),
        };
        String::from_utf8(bytes).unwrap_or_else(|_| String::new_in(self.alloc))
    }

    fn sym_for_data(&self, row: u32) -> AString<'a> {
        let mut bytes = Vec::new_in(self.alloc);
        IrBuf(&mut bytes).s("__bz_d").u32(row);
        String::from_utf8(bytes).unwrap_or_else(|_| String::new_in(self.alloc))
    }

    fn format_label(&self, block: u32, cont: Option<u32>) -> AString<'a> {
        let mut bytes = Vec::new_in(self.alloc);
        let mut w = IrBuf(&mut bytes);
        w.b(b'b').u32(block);
        if let Some(c) = cont {
            w.s("_c").u32(c);
        }
        String::from_utf8(bytes).unwrap_or_else(|_| String::new_in(self.alloc))
    }

    fn lower_all_blocks(&mut self) -> Result<(), LowerError> {
        let nb = self.view.blocks();
        for b in 0..nb {
            let start = self.block_bodies.len();
            let block = Block(b as u32);
            let range = self.view.block(block);
            let params_end = self.view.params(block).end;
            let mut cur_label = self.format_label(b as u32, None);
            let mut cont_idx: u32 = 0;

            for inst in params_end..range.end {
                self.lower_inst(b as u32, inst, &mut cur_label, &mut cont_idx)?;
            }
            let end = self.block_bodies.len();
            self.block_ranges.push((start, end));
        }
        Ok(())
    }

    fn lower_inst(
        &mut self,
        block_idx: u32,
        inst: usize,
        cur_label: &mut AString<'a>,
        cont_idx: &mut u32,
    ) -> Result<(), LowerError> {
        let op = self.view.op(inst);
        let flags = self.view.flags(inst);
        let ty = Ty(self.view.tys[inst]);
        let mut o = self.view.operands(inst);
        let view = self.view;

        match op {
            // Leading params are emitted as LLVM fn args (entry) or phis / landingpad in Pass 2.
            Op::Param => {}

            // ---- Values (8) ----
            Op::Iconst => {
                let raw = o.imm();
                let val_i128 = sign_extend_iconst(ty, raw);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = bitcast ");
                write_ty(&mut w, view, ty);
                w.b(b' ');
                write_int_const(&mut w, ty, val_i128);
                w.s(" to ");
                write_ty(&mut w, view, ty);
                w.b(b'\n');
            }
            Op::IconstWide => {
                let words = o.constant();
                let bits = words_to_u128(words);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = bitcast ");
                write_ty(&mut w, view, ty);
                w.b(b' ');
                write_int_const_u128(&mut w, ty, bits);
                w.s(" to ");
                write_ty(&mut w, view, ty);
                w.b(b'\n');
            }
            Op::Fconst => {
                let bits = o.imm();
                let int_ty = match ty.elem() {
                    Scalar::F16 => "i16",
                    Scalar::F32 => "i32",
                    _ => return Err(LowerError::UnsupportedForm { inst: inst as u32, what: "fconst type" }),
                };
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = bitcast ").s(int_ty).b(b' ').u32(bits).s(" to ");
                write_ty(&mut w, view, ty);
                w.b(b'\n');
            }
            Op::FconstWide => {
                let words = o.constant();
                let bits = words_to_u128(words);
                let int_ty = match ty.elem() {
                    Scalar::F64 => "i64",
                    Scalar::F128 => "i128",
                    _ => return Err(LowerError::UnsupportedForm { inst: inst as u32, what: "fconst_wide type" }),
                };
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = bitcast ").s(int_ty).b(b' ').u128(bits).s(" to ");
                write_ty(&mut w, view, ty);
                w.b(b'\n');
            }
            Op::Vconst => {
                let words = o.constant();
                self.emit_vconst(inst as u32, ty, words)?;
            }
            Op::Null => {
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = bitcast ");
                write_ty(&mut w, view, ty);
                w.s(" null to ");
                write_ty(&mut w, view, ty);
                w.b(b'\n');
            }
            Op::Uninit => {
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = select i1 true, ");
                write_ty(&mut w, view, ty);
                w.s(" undef, ");
                write_ty(&mut w, view, ty);
                w.s(" undef\n");
            }

            // ---- Integer Basic (10) ----
            Op::Add | Op::Sub | Op::Mul => {
                let (a, b) = (o.value(), o.value());
                let mnem = match op {
                    Op::Add => "add",
                    Op::Sub => "sub",
                    _ => "mul",
                };
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = ").s(mnem);
                if flags.contains(Flags::NUW) {
                    w.s(" nuw");
                }
                if flags.contains(Flags::NSW) {
                    w.s(" nsw");
                }
                w.b(b' ');
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(a.0).s(", %v").u32(b.0).b(b'\n');
            }
            Op::Neg => {
                let a = o.value();
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = sub");
                if flags.contains(Flags::NSW) {
                    w.s(" nsw");
                }
                w.b(b' ');
                write_ty(&mut w, view, ty);
                w.b(b' ');
                write_zero(&mut w, ty);
                w.s(", %v").u32(a.0).b(b'\n');
            }
            Op::And | Op::Or | Op::Xor => {
                let (a, b) = (o.value(), o.value());
                let mnem = match op {
                    Op::And => "and",
                    Op::Or => "or",
                    _ => "xor",
                };
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = ").s(mnem);
                if op == Op::Or && flags.contains(Flags::DISJOINT) {
                    w.s(" disjoint");
                }
                w.b(b' ');
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(a.0).s(", %v").u32(b.0).b(b'\n');
            }
            Op::Not => {
                let a = o.value();
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = xor ");
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(a.0).s(", ");
                write_all_ones(&mut w, ty);
                w.b(b'\n');
            }
            Op::Icmp => {
                let cond = o.int_cond();
                let (a, b) = (o.value(), o.value());
                let op_ty = view.ty(a);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = icmp ").s(cond.name()).b(b' ');
                write_ty(&mut w, view, op_ty);
                w.s(" %v").u32(a.0).s(", %v").u32(b.0).b(b'\n');
            }
            Op::Fcmp => {
                let cond = o.float_cond();
                let (a, b) = (o.value(), o.value());
                let op_ty = view.ty(a);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = fcmp ").s(cond.name()).b(b' ');
                write_ty(&mut w, view, op_ty);
                w.s(" %v").u32(a.0).s(", %v").u32(b.0).b(b'\n');
            }
            Op::Select => {
                let (c, t, f) = (o.value(), o.value(), o.value());
                let c_ty = view.ty(c);
                let unpred_md = if flags.contains(Flags::UNPREDICTABLE) {
                    Some(self.add_md(String::from_str_in("!{}", self.alloc)))
                } else {
                    None
                };
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = select ");
                write_ty(&mut w, view, c_ty);
                w.s(" %v").u32(c.0).s(", ");
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(t.0).s(", ");
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(f.0);
                if let Some(md) = unpred_md {
                    w.s(", !unpredictable !").u32(md);
                }
                w.b(b'\n');
            }

            // ---- Defined Div/Rem (4) ----
            Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem => {
                let (lhs, rhs) = (o.value(), o.value());
                self.emit_div_rem(block_idx, inst as u32, op, flags, ty, lhs, rhs, cur_label, cont_idx)?;
            }

            // ---- Shifts & Rotates (5) ----
            Op::Shl | Op::Lshr | Op::Ashr => {
                let (val, amt) = (o.value(), o.value());
                self.emit_shift(inst as u32, op, flags, ty, val, amt);
            }
            Op::Rotl | Op::Rotr => {
                let (val, amt) = (o.value(), o.value());
                let base = if op == Op::Rotl { "llvm.fshl" } else { "llvm.fshr" };
                let intr = self.ensure_unary_ty_intr(base, ty, 3);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = call ");
                write_ty(&mut w, view, ty);
                w.s(" @").s(intr.as_str()).b(b'(');
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(val.0).s(", ");
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(val.0).s(", ");
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(amt.0).s(")\n");
            }

            // ---- Integer Intrinsics (21 + Fcmp above = 22) ----
            Op::Umulhi | Op::Smulhi => {
                let (a, b) = (o.value(), o.value());
                self.emit_mulhi(inst as u32, op == Op::Smulhi, ty, a, b);
            }
            Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin | Op::Smax => {
                let (a, b) = (o.value(), o.value());
                let base = match op {
                    Op::UaddSat => "llvm.uadd.sat",
                    Op::SaddSat => "llvm.sadd.sat",
                    Op::UsubSat => "llvm.usub.sat",
                    Op::SsubSat => "llvm.ssub.sat",
                    Op::Umin => "llvm.umin",
                    Op::Umax => "llvm.umax",
                    Op::Smin => "llvm.smin",
                    _ => "llvm.smax",
                };
                let intr = self.ensure_unary_ty_intr(base, ty, 2);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = call ");
                write_ty(&mut w, view, ty);
                w.s(" @").s(intr.as_str()).b(b'(');
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(a.0).s(", ");
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(b.0).s(")\n");
            }
            Op::UaddOverflow
            | Op::SaddOverflow
            | Op::UsubOverflow
            | Op::SsubOverflow
            | Op::UmulOverflow
            | Op::SmulOverflow => {
                let (a, b) = (o.value(), o.value());
                let op_ty = view.ty(a);
                let base = match op {
                    Op::UaddOverflow => "llvm.uadd.with.overflow",
                    Op::SaddOverflow => "llvm.sadd.with.overflow",
                    Op::UsubOverflow => "llvm.usub.with.overflow",
                    Op::SsubOverflow => "llvm.ssub.with.overflow",
                    Op::UmulOverflow => "llvm.umul.with.overflow",
                    _ => "llvm.smul.with.overflow",
                };
                let intr = self.ensure_overflow_intr(base, op_ty);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = call { ");
                write_ty(&mut w, view, op_ty);
                w.s(", i1 } @").s(intr.as_str()).b(b'(');
                write_ty(&mut w, view, op_ty);
                w.s(" %v").u32(a.0).s(", ");
                write_ty(&mut w, view, op_ty);
                w.s(" %v").u32(b.0).s(")\n");
            }
            Op::Clz | Op::Ctz => {
                let a = o.value();
                let base = if op == Op::Clz { "llvm.ctlz" } else { "llvm.cttz" };
                let is_zero_poison = if flags.contains(Flags::NONZERO) { "true" } else { "false" };
                let intr = self.ensure_count_zero_intr(base, ty);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = call ");
                write_ty(&mut w, view, ty);
                w.s(" @").s(intr.as_str()).b(b'(');
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(a.0).s(", i1 ").s(is_zero_poison).s(")\n");
            }
            Op::Popcnt | Op::Bswap | Op::Bitrev => {
                let a = o.value();
                let base = match op {
                    Op::Popcnt => "llvm.ctpop",
                    Op::Bswap => "llvm.bswap",
                    _ => "llvm.bitreverse",
                };
                let intr = self.ensure_unary_ty_intr(base, ty, 1);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = call ");
                write_ty(&mut w, view, ty);
                w.s(" @").s(intr.as_str()).b(b'(');
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(a.0).s(")\n");
            }

            // ---- Conversions (10) ----
            Op::Zext
            | Op::Sext
            | Op::Trunc
            | Op::Fpext
            | Op::Fptrunc
            | Op::UitoFp
            | Op::SitoFp
            | Op::Bitcast => {
                let a = o.value();
                let from_ty = view.ty(a);
                let mnem = match op {
                    Op::Zext => "zext",
                    Op::Sext => "sext",
                    Op::Trunc => "trunc",
                    Op::Fpext => "fpext",
                    Op::Fptrunc => "fptrunc",
                    Op::UitoFp => "uitofp",
                    Op::SitoFp => "sitofp",
                    _ => "bitcast",
                };
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = ").s(mnem).b(b' ');
                write_ty(&mut w, view, from_ty);
                w.s(" %v").u32(a.0).s(" to ");
                write_ty(&mut w, view, ty);
                w.b(b'\n');
            }
            Op::FptoUi | Op::FptoSi => {
                let a = o.value();
                let from_ty = view.ty(a);
                if flags.contains(Flags::IN_RANGE) {
                    let mnem = if op == Op::FptoUi { "fptoui" } else { "fptosi" };
                    let mut w = IrBuf(&mut self.block_bodies);
                    w.s("  %v").u32(inst as u32).s(" = ").s(mnem).b(b' ');
                    write_ty(&mut w, view, from_ty);
                    w.s(" %v").u32(a.0).s(" to ");
                    write_ty(&mut w, view, ty);
                    w.b(b'\n');
                } else {
                    let base = if op == Op::FptoUi { "llvm.fptoui.sat" } else { "llvm.fptosi.sat" };
                    let intr = self.ensure_two_ty_intr(base, ty, from_ty);
                    let mut w = IrBuf(&mut self.block_bodies);
                    w.s("  %v").u32(inst as u32).s(" = call ");
                    write_ty(&mut w, view, ty);
                    w.s(" @").s(intr.as_str()).b(b'(');
                    write_ty(&mut w, view, from_ty);
                    w.s(" %v").u32(a.0).s(")\n");
                }
            }

            // ---- Floats (20) ----
            Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem => {
                let (a, b) = (o.value(), o.value());
                let mnem = match op {
                    Op::Fadd => "fadd",
                    Op::Fsub => "fsub",
                    Op::Fmul => "fmul",
                    Op::Fdiv => "fdiv",
                    _ => "frem",
                };
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = ").s(mnem);
                write_fmf(&mut w, flags);
                w.b(b' ');
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(a.0).s(", %v").u32(b.0).b(b'\n');
            }
            Op::Fneg => {
                let a = o.value();
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = fneg");
                write_fmf(&mut w, flags);
                w.b(b' ');
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(a.0).b(b'\n');
            }
            Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum | Op::Fcopysign => {
                let (a, b) = (o.value(), o.value());
                let base = match op {
                    Op::FminNum => "llvm.minnum",
                    Op::FmaxNum => "llvm.maxnum",
                    Op::Fminimum => "llvm.minimum",
                    Op::Fmaximum => "llvm.maximum",
                    _ => "llvm.copysign",
                };
                let intr = self.ensure_unary_ty_intr(base, ty, 2);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = call");
                write_fmf(&mut w, flags);
                w.b(b' ');
                write_ty(&mut w, view, ty);
                w.s(" @").s(intr.as_str()).b(b'(');
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(a.0).s(", ");
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(b.0).s(")\n");
            }
            Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround => {
                let a = o.value();
                let base = match op {
                    Op::Fabs => "llvm.fabs",
                    Op::Sqrt => "llvm.sqrt",
                    Op::Floor => "llvm.floor",
                    Op::Ceil => "llvm.ceil",
                    Op::Ftrunc => "llvm.trunc",
                    Op::Nearest => "llvm.roundeven",
                    _ => "llvm.round",
                };
                let intr = self.ensure_unary_ty_intr(base, ty, 1);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = call");
                write_fmf(&mut w, flags);
                w.b(b' ');
                write_ty(&mut w, view, ty);
                w.s(" @").s(intr.as_str()).b(b'(');
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(a.0).s(")\n");
            }
            Op::Fma | Op::Fmuladd => {
                let (a, b, c) = (o.value(), o.value(), o.value());
                let base = if op == Op::Fma { "llvm.fma" } else { "llvm.fmuladd" };
                let intr = self.ensure_unary_ty_intr(base, ty, 3);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = call");
                write_fmf(&mut w, flags);
                w.b(b' ');
                write_ty(&mut w, view, ty);
                w.s(" @").s(intr.as_str()).b(b'(');
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(a.0).s(", ");
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(b.0).s(", ");
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(c.0).s(")\n");
            }

            // ---- Facts (2) ----
            Op::Freeze => {
                let a = o.value();
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = freeze ");
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(a.0).b(b'\n');
            }
            Op::Assume => {
                let c = o.value();
                self.add_decl(String::from_str_in("declare void @llvm.assume(i1 noundef)", self.alloc));
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  call void @llvm.assume(i1 %v").u32(c.0).s(")\n");
            }

            // ---- Pointers & Slots (11) ----
            Op::PtrAdd => {
                let (p, off) = (o.value(), o.value());
                let ptr_ty = view.ty(p);
                let off_ty = view.ty(off);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = getelementptr");
                if flags.contains(Flags::INBOUNDS) {
                    w.s(" inbounds");
                }
                if flags.contains(Flags::NUW) {
                    w.s(" nuw");
                }
                w.s(" i8, ");
                write_ty(&mut w, view, ptr_ty);
                w.s(" %v").u32(p.0).s(", ");
                write_ty(&mut w, view, off_ty);
                w.s(" %v").u32(off.0).b(b'\n');
            }
            Op::PtrAddr | Op::Expose => {
                let p = o.value();
                let ptr_ty = view.ty(p);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = ptrtoint ");
                write_ty(&mut w, view, ptr_ty);
                w.s(" %v").u32(p.0).s(" to ");
                write_ty(&mut w, view, ty);
                w.b(b'\n');
            }
            Op::FromExposed => {
                let addr = o.value();
                let from_ty = view.ty(addr);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = inttoptr ");
                write_ty(&mut w, view, from_ty);
                w.s(" %v").u32(addr.0).s(" to ");
                write_ty(&mut w, view, ty);
                w.b(b'\n');
            }
            Op::PtrWithAddr => {
                let (p, new_addr) = (o.value(), o.value());
                let ptr_ty = view.ty(p);
                let addr_ty = view.ty(new_addr);
                let t_old = self.fresh_tmp();
                let t_diff = self.fresh_tmp();
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %t").u32(t_old).s(" = ptrtoint ");
                write_ty(&mut w, view, ptr_ty);
                w.s(" %v").u32(p.0).s(" to ");
                write_ty(&mut w, view, addr_ty);
                w.b(b'\n');
                w.s("  %t").u32(t_diff).s(" = sub ");
                write_ty(&mut w, view, addr_ty);
                w.s(" %v").u32(new_addr.0).s(", %t").u32(t_old).b(b'\n');
                w.s("  %v").u32(inst as u32).s(" = getelementptr i8, ");
                write_ty(&mut w, view, ptr_ty);
                w.s(" %v").u32(p.0).s(", ");
                write_ty(&mut w, view, addr_ty);
                w.s(" %t").u32(t_diff).b(b'\n');
            }
            Op::FuncAddr | Op::DataAddr => {
                let rid = o.reference();
                let rec = view.reference(rid);
                let Some(kind) = RefKind::from_word(rec.kind) else {
                    return Err(LowerError::UnsupportedForm { inst: inst as u32, what: "unknown ref kind" });
                };
                let sym = self.sym_for_ref(kind, rec.place);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = bitcast ptr @").s(sym.as_str()).s(" to ptr\n");
            }
            Op::TlsAddr => {
                let rid = o.reference();
                let rec = view.reference(rid);
                self.emit_tls_addr(block_idx, inst as u32, rec.place, cur_label, cont_idx)?;
            }
            Op::SlotAddr => {
                let slot: SlotId = o.slot();
                let slot_kind = SlotKind::from_byte(view.slots[slot.index()].kind);
                let alloca_as = self.alloca_addr_space();
                let mut w = IrBuf(&mut self.block_bodies);
                if slot_kind == Some(SlotKind::WorkgroupShared) {
                    let cast = if ty.addr_space() == AddrSpace::Shared { "bitcast" } else { "addrspacecast" };
                    w.s("  %v").u32(inst as u32).s(" = ").s(cast).s(" ptr addrspace(3) @__bz_wg_ss").u32(slot.0).s(" to ");
                    write_ty(&mut w, view, ty);
                    w.b(b'\n');
                } else {
                    let dst_as = llvm_addr_space(ty.addr_space());
                    let cast = if alloca_as == dst_as { "bitcast" } else { "addrspacecast" };
                    w.s("  %v").u32(inst as u32).s(" = ").s(cast).b(b' ');
                    write_llvm_ptr_as(&mut w, alloca_as);
                    w.s(" %ss").u32(slot.0).s(" to ");
                    write_ty(&mut w, view, ty);
                    w.b(b'\n');
                }
            }
            Op::SlotLive | Op::SlotDead => {
                let slot: SlotId = o.slot();
                let slot_rec = view.slots[slot.index()];
                if SlotKind::from_byte(slot_rec.kind) != Some(SlotKind::WorkgroupShared) && self.alloca_addr_space() == 0 {
                    let size = slot_rec.size;
                    let intr = if op == Op::SlotLive {
                        self.add_decl(String::from_str_in(
                            "declare void @llvm.lifetime.start.p0(i64 immarg, ptr captures(none))",
                            self.alloc,
                        ));
                        "llvm.lifetime.start.p0"
                    } else {
                        self.add_decl(String::from_str_in(
                            "declare void @llvm.lifetime.end.p0(i64 immarg, ptr captures(none))",
                            self.alloc,
                        ));
                        "llvm.lifetime.end.p0"
                    };
                    let mut w = IrBuf(&mut self.block_bodies);
                    w.s("  call void @").s(intr).s("(i64 ").u32(size).s(", ptr %ss").u32(slot.0).s(")\n");
                }
            }

            // ---- Memory & Atomics (11) ----
            Op::Load => {
                let (ptr, offset) = (o.value(), o.offset());
                let ptr_ty = view.ty(ptr);
                let attrs = view.mem_attrs(inst).copied();
                let addr_tmp = self.emit_offset_ptr(ptr, offset, flags.contains(Flags::INBOUNDS));
                let align = attrs.map_or(1u64, |a| 1u64 << u32::from(a.align));
                let md_suffix = self.build_load_metadata(ty, flags, attrs);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = load");
                if flags.contains(Flags::VOLATILE) {
                    w.s(" volatile");
                }
                w.b(b' ');
                write_ty(&mut w, view, ty);
                w.s(", ");
                write_ty(&mut w, view, ptr_ty);
                w.b(b' ');
                write_ptr_ref(&mut w, ptr, addr_tmp);
                w.s(", align ").u64(align);
                w.s(md_suffix.as_str());
                w.b(b'\n');
            }
            Op::Store => {
                let (val, ptr, offset) = (o.value(), o.value(), o.offset());
                let val_ty = view.ty(val);
                let ptr_ty = view.ty(ptr);
                let attrs = view.mem_attrs(inst).copied();
                let addr_tmp = self.emit_offset_ptr(ptr, offset, flags.contains(Flags::INBOUNDS));
                let align = attrs.map_or(1u64, |a| 1u64 << u32::from(a.align));
                let nt_md = if flags.contains(Flags::NONTEMPORAL) {
                    Some(self.add_md(String::from_str_in("!{i32 1}", self.alloc)))
                } else {
                    None
                };
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  store");
                if flags.contains(Flags::VOLATILE) {
                    w.s(" volatile");
                }
                w.b(b' ');
                write_ty(&mut w, view, val_ty);
                w.s(" %v").u32(val.0).s(", ");
                write_ty(&mut w, view, ptr_ty);
                w.b(b' ');
                write_ptr_ref(&mut w, ptr, addr_tmp);
                w.s(", align ").u64(align);
                if let Some(md) = nt_md {
                    w.s(", !nontemporal !").u32(md);
                }
                w.b(b'\n');
            }
            Op::Memcpy | Op::Memmove => {
                let (dst, src, len) = (o.value(), o.value(), o.value());
                let len_ty = view.ty(len);
                let attrs = view.mem_attrs(inst).copied();
                let dst_align = attrs.map_or(1u64, |a| 1u64 << u32::from(a.align));
                let src_align = attrs.map_or(1u64, |a| 1u64 << u32::from(a.src_align));
                let is_vol = if flags.contains(Flags::VOLATILE) { "true" } else { "false" };
                let base = if op == Op::Memcpy { "llvm.memcpy.p0.p0" } else { "llvm.memmove.p0.p0" };
                let intr = self.ensure_bulk_copy_intr(base, len_ty);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  call void @").s(intr.as_str()).s("(ptr align ").u64(dst_align).s(" %v").u32(dst.0)
                    .s(", ptr align ").u64(src_align).s(" %v").u32(src.0).s(", ");
                write_ty(&mut w, view, len_ty);
                w.s(" %v").u32(len.0).s(", i1 ").s(is_vol).s(")\n");
            }
            Op::Memset => {
                let (dst, byte, len) = (o.value(), o.value(), o.value());
                let len_ty = view.ty(len);
                let attrs = view.mem_attrs(inst).copied();
                let dst_align = attrs.map_or(1u64, |a| 1u64 << u32::from(a.align));
                let is_vol = if flags.contains(Flags::VOLATILE) { "true" } else { "false" };
                let intr = self.ensure_memset_intr(len_ty);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  call void @").s(intr.as_str()).s("(ptr align ").u64(dst_align).s(" %v").u32(dst.0)
                    .s(", i8 %v").u32(byte.0).s(", ");
                write_ty(&mut w, view, len_ty);
                w.s(" %v").u32(len.0).s(", i1 ").s(is_vol).s(")\n");
            }
            Op::Memcmp => {
                let (a, b, len) = (o.value(), o.value(), o.value());
                let len_ty = view.ty(len);
                self.add_decl(String::from_str_in("declare i32 @memcmp(ptr, ptr, i64)", self.alloc));
                let len_ref = if len_ty != Ty::I64 {
                    let t = self.fresh_tmp();
                    let mut w = IrBuf(&mut self.block_bodies);
                    w.s("  %t").u32(t).s(" = zext ");
                    write_ty(&mut w, view, len_ty);
                    w.s(" %v").u32(len.0).s(" to i64\n");
                    Some(t)
                } else {
                    None
                };
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = call i32 @memcmp(ptr %v").u32(a.0).s(", ptr %v").u32(b.0).s(", i64 ");
                match len_ref {
                    Some(t) => w.s("%t").u32(t),
                    None => w.s("%v").u32(len.0),
                };
                w.s(")\n");
            }
            Op::AtomicLoad => {
                let ptr = o.value();
                let ptr_ty = view.ty(ptr);
                let ord = llvm_ordering(flags.ordering().unwrap_or(Ordering::SeqCst));
                let align = view.mem_attrs(inst).map_or_else(|| natural_align(ty), |a| 1u64 << u32::from(a.align));
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = load atomic");
                if flags.contains(Flags::VOLATILE) {
                    w.s(" volatile");
                }
                w.b(b' ');
                write_ty(&mut w, view, ty);
                w.s(", ");
                write_ty(&mut w, view, ptr_ty);
                w.s(" %v").u32(ptr.0).b(b' ').s(ord).s(", align ").u64(align).b(b'\n');
            }
            Op::AtomicStore => {
                let (val, ptr) = (o.value(), o.value());
                let val_ty = view.ty(val);
                let ptr_ty = view.ty(ptr);
                let ord = llvm_ordering(flags.ordering().unwrap_or(Ordering::SeqCst));
                let align = view.mem_attrs(inst).map_or_else(|| natural_align(val_ty), |a| 1u64 << u32::from(a.align));
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  store atomic");
                if flags.contains(Flags::VOLATILE) {
                    w.s(" volatile");
                }
                w.b(b' ');
                write_ty(&mut w, view, val_ty);
                w.s(" %v").u32(val.0).s(", ");
                write_ty(&mut w, view, ptr_ty);
                w.s(" %v").u32(ptr.0).b(b' ').s(ord).s(", align ").u64(align).b(b'\n');
            }
            Op::AtomicRmw => {
                let rmw = o.rmw();
                let (ptr, val) = (o.value(), o.value());
                let ptr_ty = view.ty(ptr);
                let ord = llvm_ordering(flags.ordering().unwrap_or(Ordering::SeqCst));
                let align = view.mem_attrs(inst).map_or_else(|| natural_align(ty), |a| 1u64 << u32::from(a.align));
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = atomicrmw");
                if flags.contains(Flags::VOLATILE) {
                    w.s(" volatile");
                }
                w.b(b' ').s(llvm_rmw(rmw)).b(b' ');
                write_ty(&mut w, view, ptr_ty);
                w.s(" %v").u32(ptr.0).s(", ");
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(val.0).b(b' ').s(ord).s(", align ").u64(align).b(b'\n');
            }
            Op::Cmpxchg => {
                let (ptr, expected, new_val) = (o.value(), o.value(), o.value());
                let ptr_ty = view.ty(ptr);
                let val_ty = view.ty(expected);
                let succ = llvm_ordering(flags.ordering().unwrap_or(Ordering::SeqCst));
                let fail = llvm_ordering(flags.failure().unwrap_or(Ordering::Relaxed));
                let align = view.mem_attrs(inst).map_or_else(|| natural_align(val_ty), |a| 1u64 << u32::from(a.align));
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = cmpxchg");
                if flags.contains(Flags::WEAK) {
                    w.s(" weak");
                }
                if flags.contains(Flags::VOLATILE) {
                    w.s(" volatile");
                }
                w.b(b' ');
                write_ty(&mut w, view, ptr_ty);
                w.s(" %v").u32(ptr.0).s(", ");
                write_ty(&mut w, view, val_ty);
                w.s(" %v").u32(expected.0).s(", ");
                write_ty(&mut w, view, val_ty);
                w.s(" %v").u32(new_val.0).b(b' ').s(succ).b(b' ').s(fail).s(", align ").u64(align).b(b'\n');
            }
            Op::Fence => {
                let ord = llvm_ordering(flags.ordering().unwrap_or(Ordering::SeqCst));
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  fence ");
                if flags.contains(Flags::SINGLE_THREAD) {
                    w.s("syncscope(\"singlethread\") ");
                }
                w.s(ord).b(b'\n');
            }

            // ---- Vectors (23) ----
            Op::Splat => {
                let scalar = o.value();
                let elem_ty = view.ty(scalar);
                let t_ins = self.fresh_tmp();
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %t").u32(t_ins).s(" = insertelement ");
                write_ty(&mut w, view, ty);
                w.s(" poison, ");
                write_ty(&mut w, view, elem_ty);
                w.s(" %v").u32(scalar.0).s(", i32 0\n");
                w.s("  %v").u32(inst as u32).s(" = shufflevector ");
                write_ty(&mut w, view, ty);
                w.s(" %t").u32(t_ins).s(", ");
                write_ty(&mut w, view, ty);
                w.s(" poison, ");
                write_ty(&mut w, view, ty.with_elem(Scalar::I32));
                w.s(" zeroinitializer\n");
            }
            Op::Extract => {
                let (vec, lane) = (o.value(), o.imm());
                let vec_ty = view.ty(vec);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = extractelement ");
                write_ty(&mut w, view, vec_ty);
                w.s(" %v").u32(vec.0).s(", i32 ").u32(lane).b(b'\n');
            }
            Op::Insert => {
                let (vec, elem, lane) = (o.value(), o.value(), o.imm());
                let elem_ty = view.ty(elem);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = insertelement ");
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(vec.0).s(", ");
                write_ty(&mut w, view, elem_ty);
                w.s(" %v").u32(elem.0).s(", i32 ").u32(lane).b(b'\n');
            }
            Op::Shuffle => {
                let (a, b) = (o.value(), o.value());
                let mask = o.mask();
                let op_ty = view.ty(a);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = shufflevector ");
                write_ty(&mut w, view, op_ty);
                w.s(" %v").u32(a.0).s(", ");
                write_ty(&mut w, view, op_ty);
                w.s(" %v").u32(b.0).s(", <").u32(mask.len() as u32).s(" x i32> <");
                for (idx, &lane) in mask.iter().enumerate() {
                    if idx > 0 {
                        w.s(", ");
                    }
                    w.s("i32 ").u32(lane);
                }
                w.s(">\n");
            }
            Op::Swizzle => {
                let (table, indices) = (o.value(), o.value());
                self.emit_swizzle(inst as u32, ty, table, indices)?;
            }
            Op::ReduceAdd
            | Op::ReduceMul
            | Op::ReduceAnd
            | Op::ReduceOr
            | Op::ReduceXor
            | Op::ReduceUmin
            | Op::ReduceUmax
            | Op::ReduceSmin
            | Op::ReduceSmax => {
                let vec = o.value();
                let vec_ty = view.ty(vec);
                let base = match op {
                    Op::ReduceAdd => "llvm.vector.reduce.add",
                    Op::ReduceMul => "llvm.vector.reduce.mul",
                    Op::ReduceAnd => "llvm.vector.reduce.and",
                    Op::ReduceOr => "llvm.vector.reduce.or",
                    Op::ReduceXor => "llvm.vector.reduce.xor",
                    Op::ReduceUmin => "llvm.vector.reduce.umin",
                    Op::ReduceUmax => "llvm.vector.reduce.umax",
                    Op::ReduceSmin => "llvm.vector.reduce.smin",
                    _ => "llvm.vector.reduce.smax",
                };
                let intr = self.ensure_reduce_intr(base, ty, vec_ty, false);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = call ");
                write_ty(&mut w, view, ty);
                w.s(" @").s(intr.as_str()).b(b'(');
                write_ty(&mut w, view, vec_ty);
                w.s(" %v").u32(vec.0).s(")\n");
            }
            Op::ReduceFadd | Op::ReduceFmul => {
                let (start, vec) = (o.value(), o.value());
                let vec_ty = view.ty(vec);
                let base = if op == Op::ReduceFadd { "llvm.vector.reduce.fadd" } else { "llvm.vector.reduce.fmul" };
                let intr = self.ensure_reduce_intr(base, ty, vec_ty, true);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = call");
                write_fmf(&mut w, flags);
                w.b(b' ');
                write_ty(&mut w, view, ty);
                w.s(" @").s(intr.as_str()).b(b'(');
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(start.0).s(", ");
                write_ty(&mut w, view, vec_ty);
                w.s(" %v").u32(vec.0).s(")\n");
            }
            Op::ReduceFmin | Op::ReduceFmax => {
                let vec = o.value();
                let vec_ty = view.ty(vec);
                let base = if op == Op::ReduceFmin { "llvm.vector.reduce.fmin" } else { "llvm.vector.reduce.fmax" };
                let intr = self.ensure_reduce_intr(base, ty, vec_ty, false);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = call");
                write_fmf(&mut w, flags);
                w.b(b' ');
                write_ty(&mut w, view, ty);
                w.s(" @").s(intr.as_str()).b(b'(');
                write_ty(&mut w, view, vec_ty);
                w.s(" %v").u32(vec.0).s(")\n");
            }
            Op::Bitmask => {
                let vec = o.value();
                let vec_ty = view.ty(vec);
                if vec_ty.form() != Form::Vector {
                    return Err(LowerError::UnsupportedForm { inst: inst as u32, what: "scalable bitmask" });
                }
                let lanes = vec_ty.lanes();
                let dst_bits = ty.bits(64);
                let t_raw = self.fresh_tmp();
                let mut w = IrBuf(&mut self.block_bodies);
                if lanes == dst_bits {
                    w.s("  %v").u32(inst as u32).s(" = bitcast ");
                    write_ty(&mut w, view, vec_ty);
                    w.s(" %v").u32(vec.0).s(" to ");
                    write_ty(&mut w, view, ty);
                    w.b(b'\n');
                } else {
                    w.s("  %t").u32(t_raw).s(" = bitcast ");
                    write_ty(&mut w, view, vec_ty);
                    w.s(" %v").u32(vec.0).s(" to i").u32(lanes).b(b'\n');
                    let cast = if lanes < dst_bits { "zext" } else { "trunc" };
                    w.s("  %v").u32(inst as u32).s(" = ").s(cast).s(" i").u32(lanes).s(" %t").u32(t_raw).s(" to ");
                    write_ty(&mut w, view, ty);
                    w.b(b'\n');
                }
            }
            Op::MaskedLoad => {
                let (ptr, mask, passthru) = (o.value(), o.value(), o.value());
                let mask_ty = view.ty(mask);
                let align = view.mem_attrs(inst).map_or(1u32, |a| 1u32 << u32::from(a.align));
                let intr = self.ensure_masked_load_intr(ty, mask_ty);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = call ");
                write_ty(&mut w, view, ty);
                w.s(" @").s(intr.as_str()).s("(ptr %v").u32(ptr.0).s(", i32 ").u32(align).s(", ");
                write_ty(&mut w, view, mask_ty);
                w.s(" %v").u32(mask.0).s(", ");
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(passthru.0).s(")\n");
            }
            Op::MaskedStore => {
                let (val, ptr, mask) = (o.value(), o.value(), o.value());
                let val_ty = view.ty(val);
                let mask_ty = view.ty(mask);
                let align = view.mem_attrs(inst).map_or(1u32, |a| 1u32 << u32::from(a.align));
                let intr = self.ensure_masked_store_intr(val_ty, mask_ty);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  call void @").s(intr.as_str()).b(b'(');
                write_ty(&mut w, view, val_ty);
                w.s(" %v").u32(val.0).s(", ptr %v").u32(ptr.0).s(", i32 ").u32(align).s(", ");
                write_ty(&mut w, view, mask_ty);
                w.s(" %v").u32(mask.0).s(")\n");
            }
            Op::Gather => {
                let (ptrs, mask, passthru) = (o.value(), o.value(), o.value());
                let ptrs_ty = view.ty(ptrs);
                let mask_ty = view.ty(mask);
                let align = view.mem_attrs(inst).map_or(1u32, |a| 1u32 << u32::from(a.align));
                let intr = self.ensure_gather_intr(ty, ptrs_ty, mask_ty);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = call ");
                write_ty(&mut w, view, ty);
                w.s(" @").s(intr.as_str()).b(b'(');
                write_ty(&mut w, view, ptrs_ty);
                w.s(" %v").u32(ptrs.0).s(", i32 ").u32(align).s(", ");
                write_ty(&mut w, view, mask_ty);
                w.s(" %v").u32(mask.0).s(", ");
                write_ty(&mut w, view, ty);
                w.s(" %v").u32(passthru.0).s(")\n");
            }
            Op::Scatter => {
                let (val, ptrs, mask) = (o.value(), o.value(), o.value());
                let val_ty = view.ty(val);
                let ptrs_ty = view.ty(ptrs);
                let mask_ty = view.ty(mask);
                let align = view.mem_attrs(inst).map_or(1u32, |a| 1u32 << u32::from(a.align));
                let intr = self.ensure_scatter_intr(val_ty, ptrs_ty, mask_ty);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  call void @").s(intr.as_str()).b(b'(');
                write_ty(&mut w, view, val_ty);
                w.s(" %v").u32(val.0).s(", ");
                write_ty(&mut w, view, ptrs_ty);
                w.s(" %v").u32(ptrs.0).s(", i32 ").u32(align).s(", ");
                write_ty(&mut w, view, mask_ty);
                w.s(" %v").u32(mask.0).s(")\n");
            }

            // ---- Calls & Special (8) ----
            Op::Call => {
                let rid = o.reference();
                let sig_id = o.sig();
                let args = o.values();
                self.emit_call(inst as u32, CallCallee::Direct(rid), sig_id, args, flags, ty, CallMode::Normal)?;
            }
            Op::CallIndirect => {
                let target = o.value();
                let sig_id = o.sig();
                let args = o.values();
                self.emit_call(inst as u32, CallCallee::Indirect(target), sig_id, args, flags, ty, CallMode::Normal)?;
            }
            Op::TargetIntrinsic => {
                let intr_id = o.intrinsic();
                let args = o.values();
                self.emit_target_intrinsic(inst as u32, intr_id, args, ty)?;
            }
            Op::Asm => {
                let asm_id = o.asm();
                let args = o.values();
                self.emit_asm(inst as u32, asm_id, None, &[], args, ty)?;
            }
            Op::Project => {
                let (agg, field) = (o.value(), o.imm());
                let agg_ty = view.ty(agg);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = extractvalue ");
                write_ty(&mut w, view, agg_ty);
                w.s(" %v").u32(agg.0).s(", ").u32(field).b(b'\n');
            }
            Op::FrameAddress => {
                self.add_decl(String::from_str_in("declare ptr @llvm.frameaddress.p0(i32 immarg)", self.alloc));
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = call ptr @llvm.frameaddress.p0(i32 0)\n");
            }
            Op::ReturnAddress => {
                self.add_decl(String::from_str_in("declare ptr @llvm.returnaddress(i32 immarg)", self.alloc));
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = call ptr @llvm.returnaddress(i32 0)\n");
            }
            Op::StackPointer => {
                self.add_decl(String::from_str_in("declare ptr @llvm.stacksave.p0()", self.alloc));
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst as u32).s(" = call ptr @llvm.stacksave.p0()\n");
            }

            // ---- Terminators (12) ----
            Op::Jump => {
                let tgt = o.target();
                let label = self.route_edge(cur_label.as_str(), tgt.block, tgt.args, false);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  br label %").s(label.as_str()).b(b'\n');
            }
            Op::Br => {
                let cond = o.value();
                let t = o.target();
                let f = o.target();
                // Split both edges if both arms target the same block with parameters!
                let need_split = t.block == f.block && !self.view.params(t.block).is_empty();
                let t_label = self.route_edge(cur_label.as_str(), t.block, t.args, need_split);
                let f_label = self.route_edge(cur_label.as_str(), f.block, f.args, need_split);
                let prof_md = if flags.contains(Flags::EXPECT_TRUE) {
                    Some(self.add_md(String::from_str_in("!{\"branch_weights\", i32 2000, i32 1}", self.alloc)))
                } else if flags.contains(Flags::EXPECT_FALSE) {
                    Some(self.add_md(String::from_str_in("!{\"branch_weights\", i32 1, i32 2000}", self.alloc)))
                } else {
                    None
                };
                let unpred_md = if flags.contains(Flags::UNPREDICTABLE) {
                    Some(self.add_md(String::from_str_in("!{}", self.alloc)))
                } else {
                    None
                };
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  br i1 %v").u32(cond.0).s(", label %").s(t_label.as_str()).s(", label %").s(f_label.as_str());
                if let Some(md) = prof_md {
                    w.s(", !prof !").u32(md);
                }
                if let Some(md) = unpred_md {
                    w.s(", !unpredictable !").u32(md);
                }
                w.b(b'\n');
            }
            Op::Switch => {
                let scrutinee = o.value();
                let default = o.target();
                let cases = o.cases(scrutinee);
                let scr_ty = view.ty(scrutinee);

                // Collect cases to check which target blocks appear > 1 time.
                let mut entries: AVec<'a, (u128, Block, blaze_lir::op::Values<'i>)> = Vec::new_in(self.alloc);
                for (val_words, tgt) in cases {
                    entries.push((words_to_u128(val_words), tgt.block, tgt.args));
                }
                let count_for = |blk: Block| -> usize {
                    let mut n = usize::from(default.block == blk);
                    for &(_, b, _) in entries.iter() {
                        if b == blk {
                            n += 1;
                        }
                    }
                    n
                };
                let def_split = count_for(default.block) > 1 && !self.view.params(default.block).is_empty();
                let def_label = self.route_edge(cur_label.as_str(), default.block, default.args, def_split);

                let mut case_labels: AVec<'a, (u128, AString<'a>)> = Vec::with_capacity_in(entries.len(), self.alloc);
                for &(val, blk, args) in entries.iter() {
                    let split = count_for(blk) > 1 && !self.view.params(blk).is_empty();
                    let lbl = self.route_edge(cur_label.as_str(), blk, args, split);
                    case_labels.push((val, lbl));
                }

                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  switch ");
                write_ty(&mut w, view, scr_ty);
                w.s(" %v").u32(scrutinee.0).s(", label %").s(def_label.as_str()).s(" [\n");
                for (val, lbl) in case_labels.iter() {
                    w.s("    ");
                    write_ty(&mut w, view, scr_ty);
                    w.b(b' ');
                    write_int_const_u128(&mut w, scr_ty, *val);
                    w.s(", label %").s(lbl.as_str()).b(b'\n');
                }
                w.s("  ]\n");
            }
            Op::Return => {
                let rets = o.values();
                let sig = view.sig(SigId(view.head.sig));
                self.emit_return(sig, rets);
            }
            Op::Unreachable => {
                if !self.input.trap_sources.is_empty() {
                    self.emit_trap_inst(UNREACHABLE, inst as u32)?;
                } else {
                    IrBuf(&mut self.block_bodies).s("  unreachable\n");
                }
            }
            Op::Trap => {
                let code = o.imm();
                self.emit_trap_inst(code, inst as u32)?;
            }
            Op::Resume => {
                let exn = o.value();
                let t = self.fresh_tmp();
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %t").u32(t).s(" = insertvalue { ptr, i32 } { ptr poison, i32 0 }, ptr %v").u32(exn.0).s(", 0\n");
                w.s("  resume { ptr, i32 } %t").u32(t).b(b'\n');
            }
            Op::Invoke => {
                let rid = o.reference();
                let sig_id = o.sig();
                let normal = o.block();
                let unwind = o.block();
                let args = o.values();
                self.emit_call(
                    inst as u32,
                    CallCallee::Direct(rid),
                    sig_id,
                    args,
                    flags,
                    ty,
                    CallMode::Invoke { normal, unwind },
                )?;
            }
            Op::InvokeIndirect => {
                let target = o.value();
                let sig_id = o.sig();
                let normal = o.block();
                let unwind = o.block();
                let args = o.values();
                self.emit_call(
                    inst as u32,
                    CallCallee::Indirect(target),
                    sig_id,
                    args,
                    flags,
                    ty,
                    CallMode::Invoke { normal, unwind },
                )?;
            }
            Op::TailCall => {
                let rid = o.reference();
                let sig_id = o.sig();
                let args = o.values();
                self.emit_call(inst as u32, CallCallee::Direct(rid), sig_id, args, flags, ty, CallMode::MustTail)?;
            }
            Op::TailCallIndirect => {
                let target = o.value();
                let sig_id = o.sig();
                let args = o.values();
                self.emit_call(
                    inst as u32,
                    CallCallee::Indirect(target),
                    sig_id,
                    args,
                    flags,
                    ty,
                    CallMode::MustTail,
                )?;
            }
            Op::AsmBr => {
                let asm_id = o.asm();
                let fallthrough = o.block();
                let labels = o.blocks();
                let args = o.values();
                self.emit_asm(inst as u32, asm_id, Some(fallthrough), labels, args, ty)?;
            }

            // ---- Coroutines (2, refused) ----
            Op::Suspend | Op::Cancelled => {
                return Err(LowerError::UnsplitCoroutine { inst: inst as u32 });
            }

            // ---- GPU operations (8, lowered on NVPTX / AMDGPU; refused on CPU targets) ----
            Op::AddrSpaceCast
            | Op::GpuBarrier
            | Op::SubgroupOp
            | Op::GpuBuiltin
            | Op::GpuDiscard
            | Op::GpuDeriv
            | Op::TexSample
            | Op::RayQuery => {
                self.emit_gpu_op(inst as u32, op, flags, ty, &mut o)?;
            }
        }
        Ok(())
    }

    /// Routes an outgoing control-flow edge to `dst`, allocating an edge-split trampoline block
    /// when `split == true` so LLVM `phi` predecessors remain unambiguous.
    fn route_edge(
        &mut self,
        pred_label: &str,
        dst: Block,
        args: blaze_lir::op::Values<'_>,
        split: bool,
    ) -> AString<'a> {
        let mut arg_vec = Vec::with_capacity_in(args.len(), self.alloc);
        for v in args.iter() {
            arg_vec.push(v);
        }
        if split {
            let edge_id = self.next_edge;
            self.next_edge = self.next_edge.wrapping_add(1);
            let mut lbl_bytes = Vec::new_in(self.alloc);
            IrBuf(&mut lbl_bytes).s("es").u32(edge_id);
            let edge_label = String::from_utf8(lbl_bytes).unwrap_or_else(|_| String::new_in(self.alloc));
            IrBuf(&mut self.trampolines).s(edge_label.as_str()).s(":\n  br label %b").u32(dst.0).b(b'\n');
            let pred_copy = String::from_str_in(edge_label.as_str(), self.alloc);
            self.phi_incomings[dst.index()].push(PhiIncoming { pred_label: pred_copy, args: arg_vec });
            edge_label
        } else {
            let pred_copy = String::from_str_in(pred_label, self.alloc);
            self.phi_incomings[dst.index()].push(PhiIncoming { pred_label: pred_copy, args: arg_vec });
            self.format_label(dst.0, None)
        }
    }

    fn emit_trap_inst(&mut self, code: u32, inst: u32) -> Result<(), LowerError> {
        if code > 0xffff {
            return Err(LowerError::TrapCodeOutOfRange { inst, code });
        }
        if self.input.machine.arch == Arch::Amdgpu {
            self.add_decl(String::from_str_in("declare void @llvm.amdgcn.s.trap(i16 immarg)", self.alloc));
        }
        let mut w = IrBuf(&mut self.block_bodies);
        match self.input.machine.arch {
            Arch::Arm64 => {
                w.s("  call void asm sideeffect \"brk #").u32(code).s("\", \"\"() noreturn\n  unreachable\n");
            }
            Arch::X86_64 => {
                w.s("  call void asm sideeffect \"ud2\", \"\"() noreturn\n  unreachable\n");
            }
            Arch::Nvptx64 => {
                w.s("  call void asm sideeffect \"trap;\", \"\"() noreturn\n  unreachable\n");
            }
            Arch::Amdgpu => {
                w.s("  call void @llvm.amdgcn.s.trap(i16 2)\n  unreachable\n");
            }
        }
        Ok(())
    }

    fn emit_cold_trap_block(&mut self, code: u32) -> AString<'a> {
        let id = self.next_trap;
        self.next_trap = self.next_trap.wrapping_add(1);
        if self.input.machine.arch == Arch::Amdgpu {
            self.add_decl(String::from_str_in("declare void @llvm.amdgcn.s.trap(i16 immarg)", self.alloc));
        }
        let mut lbl_bytes = Vec::new_in(self.alloc);
        IrBuf(&mut lbl_bytes).s("trap").u32(id);
        let lbl = String::from_utf8(lbl_bytes).unwrap_or_else(|_| String::new_in(self.alloc));
        let mut w = IrBuf(&mut self.cold_traps);
        w.s(lbl.as_str()).s(":\n");
        match self.input.machine.arch {
            Arch::Arm64 => {
                w.s("  call void asm sideeffect \"brk #").u32(code).s("\", \"\"() noreturn\n  unreachable\n");
            }
            Arch::X86_64 => {
                w.s("  call void asm sideeffect \"ud2\", \"\"() noreturn\n  unreachable\n");
            }
            Arch::Nvptx64 => {
                w.s("  call void asm sideeffect \"trap;\", \"\"() noreturn\n  unreachable\n");
            }
            Arch::Amdgpu => {
                w.s("  call void @llvm.amdgcn.s.trap(i16 2)\n  unreachable\n");
            }
        }
        lbl
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_div_rem(
        &mut self,
        block_idx: u32,
        inst: u32,
        op: Op,
        flags: Flags,
        ty: Ty,
        lhs: Value,
        rhs: Value,
        cur_label: &mut AString<'a>,
        cont_idx: &mut u32,
    ) -> Result<(), LowerError> {
        let view = self.view;
        let signed = matches!(op, Op::Sdiv | Op::Srem);
        let cold_md = self.add_md(String::from_str_in("!{\"branch_weights\", i32 1, i32 2000}", self.alloc));

        // 1. Check divisor == 0 unless NONZERO (or planted SkipDivZeroCheck).
        if !flags.contains(Flags::NONZERO) && !self.plant.has(OptPlant::SkipDivZeroCheck) {
            let trap_lbl = self.emit_cold_trap_block(DIV_ZERO);
            let cont_lbl = self.format_label(block_idx, Some(*cont_idx));
            *cont_idx += 1;
            let t_eq = self.fresh_tmp();
            let t_any = self.emit_any_lane_true_prefix(ty, t_eq, |w, view| {
                w.s("  %t").u32(t_eq).s(" = icmp eq ");
                write_ty(w, view, ty);
                w.s(" %v").u32(rhs.0).s(", ");
                write_zero(w, ty);
                w.b(b'\n');
            });
            let mut w = IrBuf(&mut self.block_bodies);
            w.s("  br i1 %t").u32(t_any).s(", label %").s(trap_lbl.as_str()).s(", label %").s(cont_lbl.as_str())
                .s(", !prof !").u32(cold_md).b(b'\n');
            w.s(cont_lbl.as_str()).s(":\n");
            *cur_label = cont_lbl;
        }

        // 2. For signed div/rem without NSW, check `(lhs == MIN) & (rhs == -1)` -> DIV_OVERFLOW.
        if signed && !flags.contains(Flags::NSW) {
            let trap_lbl = self.emit_cold_trap_block(DIV_OVERFLOW);
            let cont_lbl = self.format_label(block_idx, Some(*cont_idx));
            *cont_idx += 1;
            let t_min = self.fresh_tmp();
            let t_neg1 = self.fresh_tmp();
            let t_both = self.fresh_tmp();
            let t_any = self.emit_any_lane_true_prefix(ty, t_both, |w, view| {
                w.s("  %t").u32(t_min).s(" = icmp eq ");
                write_ty(w, view, ty);
                w.s(" %v").u32(lhs.0).s(", ");
                write_signed_min(w, ty);
                w.b(b'\n');
                w.s("  %t").u32(t_neg1).s(" = icmp eq ");
                write_ty(w, view, ty);
                w.s(" %v").u32(rhs.0).s(", ");
                write_all_ones(w, ty);
                w.b(b'\n');
                w.s("  %t").u32(t_both).s(" = and ");
                write_ty(w, view, ty.with_elem(Scalar::I1));
                w.s(" %t").u32(t_min).s(", %t").u32(t_neg1).b(b'\n');
            });
            let mut w = IrBuf(&mut self.block_bodies);
            w.s("  br i1 %t").u32(t_any).s(", label %").s(trap_lbl.as_str()).s(", label %").s(cont_lbl.as_str())
                .s(", !prof !").u32(cold_md).b(b'\n');
            w.s(cont_lbl.as_str()).s(":\n");
            *cur_label = cont_lbl;
        }

        let mnem = match op {
            Op::Udiv => "udiv",
            Op::Sdiv => "sdiv",
            Op::Urem => "urem",
            _ => "srem",
        };
        let mut w = IrBuf(&mut self.block_bodies);
        w.s("  %v").u32(inst).s(" = ").s(mnem);
        if matches!(op, Op::Udiv | Op::Sdiv) && flags.contains(Flags::EXACT) {
            w.s(" exact");
        }
        w.b(b' ');
        write_ty(&mut w, view, ty);
        w.s(" %v").u32(lhs.0).s(", %v").u32(rhs.0).b(b'\n');
        Ok(())
    }

    /// Reduces a scalar `i1` or `<n x i1>` predicate `%t<pred_tmp>` to a scalar `i1` tmp id.
    fn emit_any_lane_true_prefix(
        &mut self,
        op_ty: Ty,
        pred_tmp: u32,
        emit_pred: impl FnOnce(&mut IrBuf<'_, 'a>, View<'i>),
    ) -> u32 {
        let view = self.view;
        {
            let mut w = IrBuf(&mut self.block_bodies);
            emit_pred(&mut w, view);
        }
        match op_ty.form() {
            Form::Scalar => pred_tmp,
            Form::Vector => {
                let lanes = op_ty.lanes();
                let t_bits = self.fresh_tmp();
                let t_nz = self.fresh_tmp();
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %t").u32(t_bits).s(" = bitcast <").u32(lanes).s(" x i1> %t").u32(pred_tmp).s(" to i").u32(lanes).b(b'\n');
                w.s("  %t").u32(t_nz).s(" = icmp ne i").u32(lanes).s(" %t").u32(t_bits).s(", 0\n");
                t_nz
            }
            Form::Scalable => {
                let mask_ty = op_ty.with_elem(Scalar::I1);
                let intr = self.ensure_reduce_intr("llvm.vector.reduce.or", Ty::I1, mask_ty, false);
                let t_any = self.fresh_tmp();
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %t").u32(t_any).s(" = call i1 @").s(intr.as_str()).b(b'(');
                write_ty(&mut w, view, mask_ty);
                w.s(" %t").u32(pred_tmp).s(")\n");
                t_any
            }
            Form::Compound => pred_tmp,
        }
    }

    fn emit_shift(&mut self, inst: u32, op: Op, flags: Flags, ty: Ty, val: Value, amt: Value) {
        let view = self.view;
        let elem_bits = ty.elem().bits(64);
        let masked_tmp = if !flags.contains(Flags::IN_RANGE) {
            let mask = elem_bits.saturating_sub(1);
            let t = self.fresh_tmp();
            let mut w = IrBuf(&mut self.block_bodies);
            w.s("  %t").u32(t).s(" = and ");
            write_ty(&mut w, view, ty);
            w.s(" %v").u32(amt.0).s(", ");
            write_splat_u64(&mut w, ty, u64::from(mask));
            w.b(b'\n');
            Some(t)
        } else {
            None
        };
        let mnem = match op {
            Op::Shl => "shl",
            Op::Lshr => "lshr",
            _ => "ashr",
        };
        let mut w = IrBuf(&mut self.block_bodies);
        w.s("  %v").u32(inst).s(" = ").s(mnem);
        if op == Op::Shl {
            if flags.contains(Flags::NUW) {
                w.s(" nuw");
            }
            if flags.contains(Flags::NSW) {
                w.s(" nsw");
            }
        } else if flags.contains(Flags::EXACT) {
            w.s(" exact");
        }
        w.b(b' ');
        write_ty(&mut w, view, ty);
        w.s(" %v").u32(val.0).s(", ");
        match masked_tmp {
            Some(t) => w.s("%t").u32(t),
            None => w.s("%v").u32(amt.0),
        };
        w.b(b'\n');
    }

    fn emit_mulhi(&mut self, inst: u32, signed: bool, ty: Ty, a: Value, b: Value) {
        let view = self.view;
        let w_bits = ty.elem().bits(64);
        let wide_bits = w_bits * 2;
        let ext = if signed { "sext" } else { "zext" };
        let ta = self.fresh_tmp();
        let tb = self.fresh_tmp();
        let tm = self.fresh_tmp();
        let ts = self.fresh_tmp();
        let mut w = IrBuf(&mut self.block_bodies);

        let write_wide_ty = |w: &mut IrBuf<'_, 'a>| match ty.form() {
            Form::Scalar => {
                w.b(b'i').u32(wide_bits);
            }
            Form::Vector => {
                w.b(b'<').u32(ty.lanes()).s(" x i").u32(wide_bits).b(b'>');
            }
            Form::Scalable => {
                w.s("<vscale x ").u32(ty.lanes()).s(" x i").u32(wide_bits).b(b'>');
            }
            Form::Compound => {}
        };

        w.s("  %t").u32(ta).s(" = ").s(ext).b(b' ');
        write_ty(&mut w, view, ty);
        w.s(" %v").u32(a.0).s(" to ");
        write_wide_ty(&mut w);
        w.b(b'\n');

        w.s("  %t").u32(tb).s(" = ").s(ext).b(b' ');
        write_ty(&mut w, view, ty);
        w.s(" %v").u32(b.0).s(" to ");
        write_wide_ty(&mut w);
        w.b(b'\n');

        w.s("  %t").u32(tm).s(" = mul ");
        write_wide_ty(&mut w);
        w.s(" %t").u32(ta).s(", %t").u32(tb).b(b'\n');

        w.s("  %t").u32(ts).s(" = lshr ");
        write_wide_ty(&mut w);
        w.s(" %t").u32(tm).s(", ");
        match ty.form() {
            Form::Scalar => {
                w.u32(w_bits);
            }
            Form::Vector => {
                w.b(b'<');
                for lane in 0..ty.lanes() {
                    if lane > 0 {
                        w.s(", ");
                    }
                    w.b(b'i').u32(wide_bits).b(b' ').u32(w_bits);
                }
                w.b(b'>');
            }
            Form::Scalable => {
                w.s("splat (i").u32(wide_bits).b(b' ').u32(w_bits).b(b')');
            }
            Form::Compound => {}
        }
        w.b(b'\n');

        w.s("  %v").u32(inst).s(" = trunc ");
        write_wide_ty(&mut w);
        w.s(" %t").u32(ts).s(" to ");
        write_ty(&mut w, view, ty);
        w.b(b'\n');
    }

    fn emit_vconst(&mut self, inst: u32, ty: Ty, words: &[u32]) -> Result<(), LowerError> {
        let view = self.view;
        let lanes = ty.lanes() as usize;
        let elem = ty.elem();
        let elem_bits = elem.bits(64) as usize;
        let int_elem = match elem_bits {
            1 => "i1",
            8 => "i8",
            16 => "i16",
            32 => "i32",
            64 => "i64",
            128 => "i128",
            _ => return Err(LowerError::UnsupportedForm { inst, what: "vconst lane width" }),
        };
        let mut w = IrBuf(&mut self.block_bodies);
        w.s("  %v").u32(inst).s(" = bitcast <").u32(lanes as u32).s(" x ").s(int_elem).s("> <");
        for lane in 0..lanes {
            if lane > 0 {
                w.s(", ");
            }
            let lane_val = extract_bits_le(words, lane * elem_bits, elem_bits);
            w.s(int_elem).b(b' ');
            if elem_bits == 1 {
                w.s(if lane_val != 0 { "true" } else { "false" });
            } else {
                w.u128(lane_val);
            }
        }
        w.s("> to ");
        write_ty(&mut w, view, ty);
        w.b(b'\n');
        Ok(())
    }

    /// Exact indexed TLS lowering matching `blaze-emit/src/pass/tls_index.rs` & `blaze_code::tls`.
    fn emit_tls_addr(
        &mut self,
        block_idx: u32,
        inst: u32,
        place: u32,
        cur_label: &mut AString<'a>,
        cont_idx: &mut u32,
    ) -> Result<(), LowerError> {
        let arch = self.input.machine.arch;
        let os = self.input.machine.os;
        if arch.is_gpu() || os == Os::Device {
            return Err(LowerError::UnsupportedForm { inst, what: "tls_addr unsupported on bare/GPU device target" });
        }
        let tls_sym = self.sym_for_ref(RefKind::Tls, place);
        let slow_lbl = self.format_label(block_idx, Some(*cont_idx));
        *cont_idx += 1;
        let check_len_lbl = self.format_label(block_idx, Some(*cont_idx));
        *cont_idx += 1;
        let check_slot_lbl = self.format_label(block_idx, Some(*cont_idx));
        *cont_idx += 1;
        let done_lbl = self.format_label(block_idx, Some(*cont_idx));
        *cont_idx += 1;

        let t_root_ptr_field = self.fresh_tmp();
        let t_root_raw = self.fresh_tmp();
        let t_root = self.fresh_tmp();
        let t_tp = self.fresh_tmp();
        let t_tp_base = self.fresh_tmp();
        let t_root_addr = self.fresh_tmp();
        let t_root_ptr = self.fresh_tmp();
        let t_table = self.fresh_tmp();
        let t_idx = self.fresh_tmp();
        let t_has_tbl = self.fresh_tmp();
        let t_len = self.fresh_tmp();
        let t_in_bounds = self.fresh_tmp();
        let t_slots_base = self.fresh_tmp();
        let t_slot_ptr = self.fresh_tmp();
        let t_fast_val = self.fresh_tmp();
        let t_has_slot = self.fresh_tmp();
        let t_slow_val = self.fresh_tmp();

        let hot_md = self.add_md(String::from_str_in("!{\"branch_weights\", i32 2000, i32 1}", self.alloc));
        let mask_root = !ROOT_OWN;

        let mut w = IrBuf(&mut self.block_bodies);
        // Load descriptor.root & clear bit 63.
        w.s("  %t").u32(t_root_ptr_field).s(" = getelementptr i8, ptr @__bz_tlsd, i64 ").i64(i64::from(DESC_ROOT)).b(b'\n');
        w.s("  %t").u32(t_root_raw).s(" = load i64, ptr %t").u32(t_root_ptr_field).s(", align 8\n");
        w.s("  %t").u32(t_root).s(" = and i64 %t").u32(t_root_raw).s(", ").u64(mask_root).b(b'\n');

        // Read thread pointer register matching OS ABI.
        match (arch, os) {
            (Arch::Arm64, Os::MacOs) => {
                w.s("  %t").u32(t_tp).s(" = call i64 asm \"mrs $0, tpidrro_el0\", \"=r\"() memory(none)\n");
                w.s("  %t").u32(t_tp_base).s(" = and i64 %t").u32(t_tp).s(", -8\n");
            }
            (Arch::Arm64, Os::Linux) => {
                w.s("  %t").u32(t_tp).s(" = call i64 asm \"mrs $0, tpidr_el0\", \"=r\"() memory(none)\n");
                w.s("  %t").u32(t_tp_base).s(" = bitcast i64 %t").u32(t_tp).s(" to i64\n");
            }
            (Arch::X86_64, Os::Linux) => {
                w.s("  %t").u32(t_tp).s(" = call i64 asm \"movq %fs:0, $0\", \"=r\"() memory(none)\n");
                w.s("  %t").u32(t_tp_base).s(" = bitcast i64 %t").u32(t_tp).s(" to i64\n");
            }
            (Arch::X86_64, Os::MacOs) => {
                w.s("  %t").u32(t_tp).s(" = call i64 asm \"movq %gs:0, $0\", \"=r\"() memory(none)\n");
                w.s("  %t").u32(t_tp_base).s(" = bitcast i64 %t").u32(t_tp).s(" to i64\n");
            }
            _ => unreachable!("checked above"),
        }

        w.s("  %t").u32(t_root_addr).s(" = add i64 %t").u32(t_tp_base).s(", %t").u32(t_root).b(b'\n');
        w.s("  %t").u32(t_root_ptr).s(" = inttoptr i64 %t").u32(t_root_addr).s(" to ptr\n");
        w.s("  %t").u32(t_table).s(" = load ptr, ptr %t").u32(t_root_ptr).s(", align 8\n");
        // Under PIC, `ptrtoint ptr @__bz_rt<p> to i64` loads the Space::Tls GOT word directly!
        w.s("  %t").u32(t_idx).s(" = ptrtoint ptr @").s(tls_sym.as_str()).s(" to i64\n");

        w.s("  %t").u32(t_has_tbl).s(" = icmp ne ptr %t").u32(t_table).s(", null\n");
        w.s("  br i1 %t").u32(t_has_tbl).s(", label %").s(check_len_lbl.as_str()).s(", label %").s(slow_lbl.as_str())
            .s(", !prof !").u32(hot_md).b(b'\n');

        // check_len:
        w.s(check_len_lbl.as_str()).s(":\n");
        if TABLE_LEN == 0 {
            w.s("  %t").u32(t_len).s(" = load i64, ptr %t").u32(t_table).s(", align 8\n");
        } else {
            let t_lp = self.fresh_tmp();
            let mut w = IrBuf(&mut self.block_bodies);
            w.s("  %t").u32(t_lp).s(" = getelementptr i8, ptr %t").u32(t_table).s(", i64 ").i64(i64::from(TABLE_LEN)).b(b'\n');
            w.s("  %t").u32(t_len).s(" = load i64, ptr %t").u32(t_lp).s(", align 8\n");
        }
        let mut w = IrBuf(&mut self.block_bodies);
        w.s("  %t").u32(t_in_bounds).s(" = icmp ult i64 %t").u32(t_idx).s(", %t").u32(t_len).b(b'\n');
        w.s("  br i1 %t").u32(t_in_bounds).s(", label %").s(check_slot_lbl.as_str()).s(", label %").s(slow_lbl.as_str())
            .s(", !prof !").u32(hot_md).b(b'\n');

        // check_slot:
        w.s(check_slot_lbl.as_str()).s(":\n");
        w.s("  %t").u32(t_slots_base).s(" = getelementptr i8, ptr %t").u32(t_table).s(", i64 ").i64(i64::from(TABLE_SLOTS)).b(b'\n');
        w.s("  %t").u32(t_slot_ptr).s(" = getelementptr ptr, ptr %t").u32(t_slots_base).s(", i64 %t").u32(t_idx).b(b'\n');
        w.s("  %t").u32(t_fast_val).s(" = load ptr, ptr %t").u32(t_slot_ptr).s(", align 8\n");
        w.s("  %t").u32(t_has_slot).s(" = icmp ne ptr %t").u32(t_fast_val).s(", null\n");
        w.s("  br i1 %t").u32(t_has_slot).s(", label %").s(done_lbl.as_str()).s(", label %").s(slow_lbl.as_str())
            .s(", !prof !").u32(hot_md).b(b'\n');

        // slow:
        w.s(slow_lbl.as_str()).s(":\n");
        w.s("  %t").u32(t_slow_val).s(" = call cold ptr @__bz_tlsg(ptr @__bz_tlsd, i64 %t").u32(t_idx)
            .s(", ptr %t").u32(t_root_ptr).s(")\n");
        w.s("  br label %").s(done_lbl.as_str()).b(b'\n');

        // done:
        w.s(done_lbl.as_str()).s(":\n");
        w.s("  %v").u32(inst).s(" = phi ptr [ %t").u32(t_fast_val).s(", %").s(check_slot_lbl.as_str())
            .s(" ], [ %t").u32(t_slow_val).s(", %").s(slow_lbl.as_str()).s(" ]\n");

        *cur_label = done_lbl;
        Ok(())
    }

    /// Portable, exact vector `swizzle(table, indices)`: lanes with `idx >= N` produce 0.
    fn emit_swizzle(&mut self, inst: u32, ty: Ty, table: Value, indices: Value) -> Result<(), LowerError> {
        let view = self.view;
        if ty.form() != Form::Vector {
            return Err(LowerError::UnsupportedForm { inst, what: "scalable vector swizzle" });
        }
        let lanes = ty.lanes();
        let idx_ty = view.ty(indices);
        let idx_elem = idx_ty.lane();
        let elem_ty = ty.lane();

        // Extract all table lanes once.
        let mut tbl_lanes = Vec::with_capacity_in(lanes as usize, self.alloc);
        for k in 0..lanes {
            let t = self.fresh_tmp();
            let mut w = IrBuf(&mut self.block_bodies);
            w.s("  %t").u32(t).s(" = extractelement ");
            write_ty(&mut w, view, ty);
            w.s(" %v").u32(table.0).s(", i32 ").u32(k).b(b'\n');
            tbl_lanes.push(t);
        }

        // Build result lane by lane: start with zero, select matching table lane for each k in 0..lanes.
        let mut acc: Option<u32> = None;
        for out_lane in 0..lanes {
            let t_idx = self.fresh_tmp();
            {
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %t").u32(t_idx).s(" = extractelement ");
                write_ty(&mut w, view, idx_ty);
                w.s(" %v").u32(indices.0).s(", i32 ").u32(out_lane).b(b'\n');
            }
            let mut cur_val: Option<u32> = None;
            for k in 0..lanes {
                let t_eq = self.fresh_tmp();
                let t_sel = self.fresh_tmp();
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %t").u32(t_eq).s(" = icmp eq ");
                write_ty(&mut w, view, idx_elem);
                w.s(" %t").u32(t_idx).s(", ").u32(k).b(b'\n');
                w.s("  %t").u32(t_sel).s(" = select i1 %t").u32(t_eq).s(", ");
                write_ty(&mut w, view, elem_ty);
                w.s(" %t").u32(tbl_lanes[k as usize]).s(", ");
                write_ty(&mut w, view, elem_ty);
                w.b(b' ');
                match cur_val {
                    Some(prev) => {
                        w.s("%t").u32(prev);
                    }
                    None => write_zero(&mut w, elem_ty),
                }
                w.b(b'\n');
                cur_val = Some(t_sel);
            }
            let lane_val = cur_val.unwrap_or(0);
            let is_last = out_lane + 1 == lanes;
            let dst_tmp = if is_last { None } else { Some(self.fresh_tmp()) };
            let mut w = IrBuf(&mut self.block_bodies);
            if let Some(t) = dst_tmp {
                w.s("  %t").u32(t);
            } else {
                w.s("  %v").u32(inst);
            }
            w.s(" = insertelement ");
            write_ty(&mut w, view, ty);
            w.b(b' ');
            match acc {
                Some(prev) => w.s("%t").u32(prev),
                None => w.s("poison"),
            };
            w.s(", ");
            write_ty(&mut w, view, elem_ty);
            w.s(" %t").u32(lane_val).s(", i32 ").u32(out_lane).b(b'\n');
            acc = dst_tmp;
        }
        Ok(())
    }

    fn emit_offset_ptr(&mut self, ptr: Value, offset: i32, inbounds: bool) -> Option<u32> {
        if offset == 0 {
            return None;
        }
        let ptr_ty = self.view.ty(ptr);
        let t = self.fresh_tmp();
        let mut w = IrBuf(&mut self.block_bodies);
        w.s("  %t").u32(t).s(" = getelementptr");
        if inbounds {
            w.s(" inbounds");
        }
        w.s(" i8, ");
        write_ty(&mut w, self.view, ptr_ty);
        w.s(" %v").u32(ptr.0).s(", i32 ").i64(i64::from(offset)).b(b'\n');
        Some(t)
    }

    #[inline]
    fn alloca_addr_space(&self) -> u32 {
        match self.input.machine.arch {
            Arch::Amdgpu => 5,
            Arch::Arm64 | Arch::X86_64 | Arch::Nvptx64 => 0,
        }
    }

    fn emit_gpu_op(
        &mut self,
        inst: u32,
        op: Op,
        flags: Flags,
        ty: Ty,
        o: &mut blaze_lir::Operands<'_>,
    ) -> Result<(), LowerError> {
        let arch = self.input.machine.arch;
        if !arch.is_gpu() {
            return Err(LowerError::UnsupportedForm { inst, what: "GPU operation on CPU LLVM tier" });
        }
        let view = self.view;
        match op {
            Op::AddrSpaceCast => {
                let src = o.value();
                let src_ty = view.ty(src);
                let src_as = llvm_addr_space(src_ty.addr_space());
                let dst_as = llvm_addr_space(ty.addr_space());
                let cast = if src_as == dst_as { "bitcast" } else { "addrspacecast" };
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %v").u32(inst).s(" = ").s(cast).b(b' ');
                write_ty(&mut w, view, src_ty);
                w.s(" %v").u32(src.0).s(" to ");
                write_ty(&mut w, view, ty);
                w.b(b'\n');
            }
            Op::GpuBarrier => {
                let bits = o.imm();
                let scope_wg = (bits & gpu_barrier::SCOPE_WORKGROUP) != 0;
                let mem_global = (bits & gpu_barrier::MEM_GLOBAL) != 0;
                let mem_shared = (bits & gpu_barrier::MEM_SHARED) != 0;
                match arch {
                    Arch::Nvptx64 => {
                        if mem_global {
                            self.add_decl(String::from_str_in("declare void @llvm.nvvm.membar.gl()", self.alloc));
                        }
                        if scope_wg {
                            self.add_decl(String::from_str_in("declare void @llvm.nvvm.barrier0()", self.alloc));
                            let mut w = IrBuf(&mut self.block_bodies);
                            if mem_global {
                                w.s("  call void @llvm.nvvm.membar.gl()\n");
                            }
                            w.s("  call void @llvm.nvvm.barrier0()\n");
                        } else {
                            self.add_decl(String::from_str_in(
                                "declare void @llvm.nvvm.bar.warp.sync(i32)",
                                self.alloc,
                            ));
                            let mut w = IrBuf(&mut self.block_bodies);
                            w.s("  call void @llvm.nvvm.bar.warp.sync(i32 -1)\n");
                        }
                    }
                    Arch::Amdgpu => {
                        let ord = llvm_ordering(flags.ordering().unwrap_or(Ordering::AcqRel));
                        if scope_wg {
                            self.add_decl(String::from_str_in("declare void @llvm.amdgcn.s.barrier()", self.alloc));
                            let mut w = IrBuf(&mut self.block_bodies);
                            if mem_global || mem_shared {
                                w.s("  fence syncscope(\"workgroup\") ").s(ord).b(b'\n');
                            }
                            w.s("  call void @llvm.amdgcn.s.barrier()\n");
                        } else {
                            self.add_decl(String::from_str_in("declare void @llvm.amdgcn.wave.barrier()", self.alloc));
                            let mut w = IrBuf(&mut self.block_bodies);
                            if mem_global || mem_shared {
                                w.s("  fence syncscope(\"wavefront\") ").s(ord).b(b'\n');
                            }
                            w.s("  call void @llvm.amdgcn.wave.barrier()\n");
                        }
                    }
                    _ => unreachable!("is_gpu checked"),
                }
            }
            Op::GpuBuiltin => {
                let raw = o.imm();
                let Some(kind) = GpuBuiltinKind::from_word(raw) else {
                    return Err(LowerError::UnsupportedForm { inst, what: "unknown gpu_builtin kind" });
                };
                self.emit_gpu_builtin(inst, arch, ty, kind)?;
            }
            Op::SubgroupOp => {
                let raw = o.imm();
                let vals = o.values();
                let Some(kind) = SubgroupKind::from_word(raw) else {
                    return Err(LowerError::UnsupportedForm { inst, what: "unknown subgroup_op kind" });
                };
                self.emit_subgroup_op(inst, arch, ty, kind, vals)?;
            }
            Op::GpuDiscard => match arch {
                Arch::Amdgpu => {
                    self.add_decl(String::from_str_in("declare void @llvm.amdgcn.kill(i1)", self.alloc));
                    let mut w = IrBuf(&mut self.block_bodies);
                    w.s("  call void @llvm.amdgcn.kill(i1 false)\n  unreachable\n");
                }
                _ => {
                    return Err(LowerError::UnsupportedForm { inst, what: "gpu_discard unsupported on NVPTX" });
                }
            },
            Op::GpuDeriv => {
                let raw = o.imm();
                let val = o.value();
                let Some(kind) = GpuDerivKind::from_word(raw) else {
                    return Err(LowerError::UnsupportedForm { inst, what: "unknown gpu_deriv kind" });
                };
                if arch != Arch::Amdgpu {
                    return Err(LowerError::UnsupportedForm { inst, what: "gpu_deriv unsupported on NVPTX" });
                }
                self.emit_amdgpu_deriv(inst, ty, kind, val)?;
            }
            Op::TexSample => {
                let raw = o.imm();
                let tex = o.value();
                let samp = o.value();
                let coords = o.values();
                let Some(kind) = TexSampleKind::from_word(raw) else {
                    return Err(LowerError::UnsupportedForm { inst, what: "unknown tex_sample kind" });
                };
                self.emit_gpu_tex_sample(inst, arch, ty, kind, tex, samp, coords)?;
            }
            Op::RayQuery => {
                let raw = o.imm();
                let args = o.values();
                let Some(kind) = RayQueryKind::from_word(raw) else {
                    return Err(LowerError::UnsupportedForm { inst, what: "unknown ray_query kind" });
                };
                self.emit_gpu_ray_query(inst, arch, ty, kind, args)?;
            }
            _ => unreachable!("only GPU ops enter emit_gpu_op"),
        }
        Ok(())
    }

    fn emit_gpu_read_i32_intr(&mut self, intr: &str) -> u32 {
        let mut decl = Vec::new_in(self.alloc);
        IrBuf(&mut decl).s("declare i32 @").s(intr).s("()");
        if let Ok(s) = String::from_utf8(decl) {
            self.add_decl(s);
        }
        let t = self.fresh_tmp();
        IrBuf(&mut self.block_bodies).s("  %t").u32(t).s(" = call i32 @").s(intr).s("()\n");
        t
    }

    fn emit_gpu_builtin(
        &mut self,
        inst: u32,
        arch: Arch,
        ty: Ty,
        kind: GpuBuiltinKind,
    ) -> Result<(), LowerError> {
        let view = self.view;
        let (x, y, z): (u32, Option<u32>, Option<u32>) = match (arch, kind) {
            (Arch::Nvptx64, GpuBuiltinKind::LocalId) => (
                self.emit_gpu_read_i32_intr("llvm.nvvm.read.ptx.sreg.tid.x"),
                Some(self.emit_gpu_read_i32_intr("llvm.nvvm.read.ptx.sreg.tid.y")),
                Some(self.emit_gpu_read_i32_intr("llvm.nvvm.read.ptx.sreg.tid.z")),
            ),
            (Arch::Nvptx64, GpuBuiltinKind::WorkgroupId) => (
                self.emit_gpu_read_i32_intr("llvm.nvvm.read.ptx.sreg.ctaid.x"),
                Some(self.emit_gpu_read_i32_intr("llvm.nvvm.read.ptx.sreg.ctaid.y")),
                Some(self.emit_gpu_read_i32_intr("llvm.nvvm.read.ptx.sreg.ctaid.z")),
            ),
            (Arch::Nvptx64, GpuBuiltinKind::GlobalId) => {
                let cx = self.emit_gpu_read_i32_intr("llvm.nvvm.read.ptx.sreg.ctaid.x");
                let nx = self.emit_gpu_read_i32_intr("llvm.nvvm.read.ptx.sreg.ntid.x");
                let tx = self.emit_gpu_read_i32_intr("llvm.nvvm.read.ptx.sreg.tid.x");
                let mx = self.fresh_tmp();
                let gx = self.fresh_tmp();
                {
                    let mut w = IrBuf(&mut self.block_bodies);
                    w.s("  %t").u32(mx).s(" = mul i32 %t").u32(cx).s(", %t").u32(nx).b(b'\n');
                    w.s("  %t").u32(gx).s(" = add i32 %t").u32(mx).s(", %t").u32(tx).b(b'\n');
                }
                if ty.form() == Form::Vector {
                    let cy = self.emit_gpu_read_i32_intr("llvm.nvvm.read.ptx.sreg.ctaid.y");
                    let ny = self.emit_gpu_read_i32_intr("llvm.nvvm.read.ptx.sreg.ntid.y");
                    let ty_i = self.emit_gpu_read_i32_intr("llvm.nvvm.read.ptx.sreg.tid.y");
                    let my = self.fresh_tmp();
                    let gy = self.fresh_tmp();
                    let cz = self.emit_gpu_read_i32_intr("llvm.nvvm.read.ptx.sreg.ctaid.z");
                    let nz = self.emit_gpu_read_i32_intr("llvm.nvvm.read.ptx.sreg.ntid.z");
                    let tz = self.emit_gpu_read_i32_intr("llvm.nvvm.read.ptx.sreg.tid.z");
                    let mz = self.fresh_tmp();
                    let gz = self.fresh_tmp();
                    let mut w = IrBuf(&mut self.block_bodies);
                    w.s("  %t").u32(my).s(" = mul i32 %t").u32(cy).s(", %t").u32(ny).b(b'\n');
                    w.s("  %t").u32(gy).s(" = add i32 %t").u32(my).s(", %t").u32(ty_i).b(b'\n');
                    w.s("  %t").u32(mz).s(" = mul i32 %t").u32(cz).s(", %t").u32(nz).b(b'\n');
                    w.s("  %t").u32(gz).s(" = add i32 %t").u32(mz).s(", %t").u32(tz).b(b'\n');
                    (gx, Some(gy), Some(gz))
                } else {
                    (gx, None, None)
                }
            }
            (Arch::Nvptx64, GpuBuiltinKind::SubgroupLane) => {
                (self.emit_gpu_read_i32_intr("llvm.nvvm.read.ptx.sreg.laneid"), None, None)
            }
            (Arch::Nvptx64, GpuBuiltinKind::SubgroupId) => {
                (self.emit_gpu_read_i32_intr("llvm.nvvm.read.ptx.sreg.warpid"), None, None)
            }
            (Arch::Amdgpu, GpuBuiltinKind::LocalId | GpuBuiltinKind::GlobalId) => (
                self.emit_gpu_read_i32_intr("llvm.amdgcn.workitem.id.x"),
                Some(self.emit_gpu_read_i32_intr("llvm.amdgcn.workitem.id.y")),
                Some(self.emit_gpu_read_i32_intr("llvm.amdgcn.workitem.id.z")),
            ),
            (Arch::Amdgpu, GpuBuiltinKind::WorkgroupId) => (
                self.emit_gpu_read_i32_intr("llvm.amdgcn.workgroup.id.x"),
                Some(self.emit_gpu_read_i32_intr("llvm.amdgcn.workgroup.id.y")),
                Some(self.emit_gpu_read_i32_intr("llvm.amdgcn.workgroup.id.z")),
            ),
            (Arch::Amdgpu, GpuBuiltinKind::SubgroupLane) => {
                self.add_decl(String::from_str_in("declare i32 @llvm.amdgcn.mbcnt.lo(i32, i32)", self.alloc));
                self.add_decl(String::from_str_in("declare i32 @llvm.amdgcn.mbcnt.hi(i32, i32)", self.alloc));
                let lo = self.fresh_tmp();
                let hi = self.fresh_tmp();
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %t").u32(lo).s(" = call i32 @llvm.amdgcn.mbcnt.lo(i32 -1, i32 0)\n");
                w.s("  %t").u32(hi).s(" = call i32 @llvm.amdgcn.mbcnt.hi(i32 -1, i32 %t").u32(lo).s(")\n");
                (hi, None, None)
            }
            (Arch::Amdgpu, GpuBuiltinKind::SubgroupId) => {
                let lid = self.emit_gpu_read_i32_intr("llvm.amdgcn.workitem.id.x");
                let sg = self.fresh_tmp();
                IrBuf(&mut self.block_bodies).s("  %t").u32(sg).s(" = lshr i32 %t").u32(lid).s(", 6\n");
                (sg, None, None)
            }
            _ => {
                return Err(LowerError::UnsupportedForm {
                    inst,
                    what: "graphics-stage gpu_builtin unsupported on NVPTX/AMDGPU compute tier",
                });
            }
        };

        if ty.form() == Form::Vector {
            let lanes = ty.lanes();
            let mut cur_vec: Option<u32> = None;
            for lane in 0..lanes {
                let src = match lane {
                    0 => Some(x),
                    1 => y,
                    2 => z,
                    _ => None,
                };
                let is_last = lane + 1 == lanes;
                let dst_tmp = if is_last { None } else { Some(self.fresh_tmp()) };
                let mut w = IrBuf(&mut self.block_bodies);
                if let Some(t) = dst_tmp {
                    w.s("  %t").u32(t).s(" = insertelement ");
                } else {
                    w.s("  %v").u32(inst).s(" = insertelement ");
                }
                write_ty(&mut w, view, ty);
                if let Some(prev) = cur_vec {
                    w.s(" %t").u32(prev);
                } else {
                    w.s(" zeroinitializer");
                }
                w.s(", i32 ");
                if let Some(sv) = src {
                    w.s("%t").u32(sv);
                } else {
                    w.b(b'0');
                }
                w.s(", i32 ").u32(lane).b(b'\n');
                cur_vec = dst_tmp;
            }
        } else {
            let mut w = IrBuf(&mut self.block_bodies);
            match ty.elem() {
                Scalar::I32 => {
                    w.s("  %v").u32(inst).s(" = bitcast i32 %t").u32(x).s(" to i32\n");
                }
                Scalar::I64 => {
                    w.s("  %v").u32(inst).s(" = zext i32 %t").u32(x).s(" to i64\n");
                }
                Scalar::I1 => {
                    w.s("  %v").u32(inst).s(" = icmp ne i32 %t").u32(x).s(", 0\n");
                }
                _ => {
                    return Err(LowerError::UnsupportedForm { inst, what: "gpu_builtin result type" });
                }
            }
        }
        Ok(())
    }

    fn emit_subgroup_op(
        &mut self,
        inst: u32,
        arch: Arch,
        ty: Ty,
        kind: SubgroupKind,
        vals: blaze_lir::op::Values<'_>,
    ) -> Result<(), LowerError> {
        let view = self.view;
        match (arch, kind) {
            (Arch::Nvptx64, SubgroupKind::Ballot) => {
                let pred = vals.iter().next().ok_or(LowerError::UnsupportedForm { inst, what: "ballot operand" })?;
                self.add_decl(String::from_str_in(
                    "declare i32 @llvm.nvvm.vote.ballot.sync(i32, i1)",
                    self.alloc,
                ));
                let t = self.fresh_tmp();
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %t").u32(t).s(" = call i32 @llvm.nvvm.vote.ballot.sync(i32 -1, i1 %v").u32(pred.0).s(")\n");
                if ty == Ty::I64 {
                    w.s("  %v").u32(inst).s(" = zext i32 %t").u32(t).s(" to i64\n");
                } else {
                    w.s("  %v").u32(inst).s(" = bitcast i32 %t").u32(t).s(" to ");
                    write_ty(&mut w, view, ty);
                    w.b(b'\n');
                }
            }
            (Arch::Amdgpu, SubgroupKind::Ballot) => {
                let pred = vals.iter().next().ok_or(LowerError::UnsupportedForm { inst, what: "ballot operand" })?;
                self.add_decl(String::from_str_in("declare i64 @llvm.amdgcn.ballot.i64(i1)", self.alloc));
                let t = self.fresh_tmp();
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %t").u32(t).s(" = call i64 @llvm.amdgcn.ballot.i64(i1 %v").u32(pred.0).s(")\n");
                if ty == Ty::I32 {
                    w.s("  %v").u32(inst).s(" = trunc i64 %t").u32(t).s(" to i32\n");
                } else {
                    w.s("  %v").u32(inst).s(" = bitcast i64 %t").u32(t).s(" to ");
                    write_ty(&mut w, view, ty);
                    w.b(b'\n');
                }
            }
            (Arch::Nvptx64, SubgroupKind::Shuffle | SubgroupKind::ShuffleXor | SubgroupKind::BroadcastFirst) => {
                let mut it = vals.iter();
                let val = it.next().ok_or(LowerError::UnsupportedForm { inst, what: "shuffle value" })?;
                let lane_or_mask = it.next();
                let intr = match kind {
                    SubgroupKind::ShuffleXor => "llvm.nvvm.shfl.sync.bfly.i32",
                    _ => "llvm.nvvm.shfl.sync.idx.i32",
                };
                let mut decl = Vec::new_in(self.alloc);
                IrBuf(&mut decl).s("declare i32 @").s(intr).s("(i32, i32, i32, i32)");
                if let Ok(s) = String::from_utf8(decl) {
                    self.add_decl(s);
                }
                let is_f32 = ty == Ty::F32;
                let in_tmp = if is_f32 {
                    let t = self.fresh_tmp();
                    IrBuf(&mut self.block_bodies).s("  %t").u32(t).s(" = bitcast float %v").u32(val.0).s(" to i32\n");
                    Some(t)
                } else {
                    None
                };
                let out_tmp = if is_f32 { Some(self.fresh_tmp()) } else { None };
                let mut w = IrBuf(&mut self.block_bodies);
                if let Some(t) = out_tmp {
                    w.s("  %t").u32(t).s(" = call i32 @").s(intr).s("(i32 -1, i32 ");
                } else {
                    w.s("  %v").u32(inst).s(" = call i32 @").s(intr).s("(i32 -1, i32 ");
                }
                if let Some(t) = in_tmp {
                    w.s("%t").u32(t);
                } else {
                    w.s("%v").u32(val.0);
                }
                w.s(", i32 ");
                if let Some(lm) = lane_or_mask {
                    w.s("%v").u32(lm.0);
                } else {
                    w.b(b'0');
                }
                w.s(", i32 31)\n");
                if let Some(t) = out_tmp {
                    w.s("  %v").u32(inst).s(" = bitcast i32 %t").u32(t).s(" to float\n");
                }
            }
            (Arch::Amdgpu, SubgroupKind::Shuffle | SubgroupKind::ShuffleXor | SubgroupKind::BroadcastFirst) => {
                let mut it = vals.iter();
                let val = it.next().ok_or(LowerError::UnsupportedForm { inst, what: "shuffle value" })?;
                let lane_or_mask = it.next();
                let is_f32 = ty == Ty::F32;
                let in_tmp = if is_f32 {
                    let t = self.fresh_tmp();
                    IrBuf(&mut self.block_bodies).s("  %t").u32(t).s(" = bitcast float %v").u32(val.0).s(" to i32\n");
                    Some(t)
                } else {
                    None
                };
                let out_tmp = if is_f32 { Some(self.fresh_tmp()) } else { None };
                if kind == SubgroupKind::BroadcastFirst {
                    self.add_decl(String::from_str_in("declare i32 @llvm.amdgcn.readfirstlane(i32)", self.alloc));
                    let mut w = IrBuf(&mut self.block_bodies);
                    if let Some(t) = out_tmp {
                        w.s("  %t").u32(t).s(" = call i32 @llvm.amdgcn.readfirstlane(i32 ");
                    } else {
                        w.s("  %v").u32(inst).s(" = call i32 @llvm.amdgcn.readfirstlane(i32 ");
                    }
                    if let Some(t) = in_tmp {
                        w.s("%t").u32(t);
                    } else {
                        w.s("%v").u32(val.0);
                    }
                    w.s(")\n");
                } else {
                    self.add_decl(String::from_str_in("declare i32 @llvm.amdgcn.ds.bpermute(i32, i32)", self.alloc));
                    let addr_tmp = self.fresh_tmp();
                    let lm = lane_or_mask.ok_or(LowerError::UnsupportedForm { inst, what: "shuffle lane" })?;
                    let mut w = IrBuf(&mut self.block_bodies);
                    w.s("  %t").u32(addr_tmp).s(" = shl i32 %v").u32(lm.0).s(", 2\n");
                    if let Some(t) = out_tmp {
                        w.s("  %t").u32(t).s(" = call i32 @llvm.amdgcn.ds.bpermute(i32 %t").u32(addr_tmp).s(", i32 ");
                    } else {
                        w.s("  %v").u32(inst).s(" = call i32 @llvm.amdgcn.ds.bpermute(i32 %t").u32(addr_tmp).s(", i32 ");
                    }
                    if let Some(t) = in_tmp {
                        w.s("%t").u32(t);
                    } else {
                        w.s("%v").u32(val.0);
                    }
                    w.s(")\n");
                }
                if let Some(t) = out_tmp {
                    IrBuf(&mut self.block_bodies).s("  %v").u32(inst).s(" = bitcast i32 %t").u32(t).s(" to float\n");
                }
            }
            (Arch::Nvptx64, SubgroupKind::ReduceAdd | SubgroupKind::ReduceMin | SubgroupKind::ReduceMax | SubgroupKind::PrefixAdd) => {
                let val = vals.iter().next().ok_or(LowerError::UnsupportedForm { inst, what: "subgroup reduce operand" })?;
                let intr = match kind {
                    SubgroupKind::ReduceAdd => "llvm.nvvm.redux.sync.add",
                    SubgroupKind::ReduceMin => "llvm.nvvm.redux.sync.min",
                    SubgroupKind::ReduceMax => "llvm.nvvm.redux.sync.max",
                    SubgroupKind::PrefixAdd => "llvm.nvvm.shfl.sync.up.i32",
                    _ => unreachable!(),
                };
                if kind == SubgroupKind::PrefixAdd {
                    self.add_decl(String::from_str_in(
                        "declare i32 @llvm.nvvm.shfl.sync.up.i32(i32, i32, i32, i32)",
                        self.alloc,
                    ));
                    let t_up = self.fresh_tmp();
                    let mut w = IrBuf(&mut self.block_bodies);
                    w.s("  %t").u32(t_up).s(" = call i32 @llvm.nvvm.shfl.sync.up.i32(i32 -1, i32 %v").u32(val.0).s(", i32 1, i32 0)\n");
                    w.s("  %v").u32(inst).s(" = add i32 %v").u32(val.0).s(", %t").u32(t_up).b(b'\n');
                } else {
                    let mut decl = Vec::new_in(self.alloc);
                    IrBuf(&mut decl).s("declare i32 @").s(intr).s("(i32, i32)");
                    if let Ok(s) = String::from_utf8(decl) {
                        self.add_decl(s);
                    }
                    let mut w = IrBuf(&mut self.block_bodies);
                    w.s("  %v").u32(inst).s(" = call i32 @").s(intr).s("(i32 %v").u32(val.0).s(", i32 -1)\n");
                }
            }
            (Arch::Amdgpu, SubgroupKind::ReduceAdd | SubgroupKind::ReduceMin | SubgroupKind::ReduceMax | SubgroupKind::PrefixAdd) => {
                let val = vals.iter().next().ok_or(LowerError::UnsupportedForm { inst, what: "subgroup reduce operand" })?;
                self.add_decl(String::from_str_in(
                    "declare i32 @llvm.amdgcn.update.dpp.i32(i32, i32, i32 immarg, i32 immarg, i32 immarg, i1 immarg)",
                    self.alloc,
                ));
                let dpp = self.fresh_tmp();
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %t").u32(dpp).s(" = call i32 @llvm.amdgcn.update.dpp.i32(i32 0, i32 %v").u32(val.0).s(", i32 273, i32 15, i32 15, i1 true)\n");
                match kind {
                    SubgroupKind::ReduceAdd | SubgroupKind::PrefixAdd => {
                        w.s("  %v").u32(inst).s(" = add i32 %v").u32(val.0).s(", %t").u32(dpp).b(b'\n');
                    }
                    SubgroupKind::ReduceMin => {
                        let cmp = self.fresh_tmp();
                        let mut w = IrBuf(&mut self.block_bodies);
                        w.s("  %t").u32(cmp).s(" = icmp slt i32 %v").u32(val.0).s(", %t").u32(dpp).b(b'\n');
                        w.s("  %v").u32(inst).s(" = select i1 %t").u32(cmp).s(", i32 %v").u32(val.0).s(", i32 %t").u32(dpp).b(b'\n');
                    }
                    SubgroupKind::ReduceMax => {
                        let cmp = self.fresh_tmp();
                        let mut w = IrBuf(&mut self.block_bodies);
                        w.s("  %t").u32(cmp).s(" = icmp sgt i32 %v").u32(val.0).s(", %t").u32(dpp).b(b'\n');
                        w.s("  %v").u32(inst).s(" = select i1 %t").u32(cmp).s(", i32 %v").u32(val.0).s(", i32 %t").u32(dpp).b(b'\n');
                    }
                    _ => unreachable!(),
                }
            }
            (Arch::Nvptx64, SubgroupKind::Elect) => {
                self.add_decl(String::from_str_in("declare i32 @llvm.nvvm.vote.ballot.sync(i32, i1)", self.alloc));
                self.add_decl(String::from_str_in("declare i32 @llvm.cttz.i32(i32, i1 immarg)", self.alloc));
                let lane = self.emit_gpu_read_i32_intr("llvm.nvvm.read.ptx.sreg.laneid");
                let mask = self.fresh_tmp();
                let first = self.fresh_tmp();
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %t").u32(mask).s(" = call i32 @llvm.nvvm.vote.ballot.sync(i32 -1, i1 true)\n");
                w.s("  %t").u32(first).s(" = call i32 @llvm.cttz.i32(i32 %t").u32(mask).s(", i1 true)\n");
                w.s("  %v").u32(inst).s(" = icmp eq i32 %t").u32(lane).s(", %t").u32(first).b(b'\n');
            }
            (Arch::Amdgpu, SubgroupKind::Elect) => {
                self.add_decl(String::from_str_in("declare i64 @llvm.amdgcn.ballot.i64(i1)", self.alloc));
                self.add_decl(String::from_str_in("declare i64 @llvm.cttz.i64(i64, i1 immarg)", self.alloc));
                self.add_decl(String::from_str_in("declare i32 @llvm.amdgcn.mbcnt.lo(i32, i32)", self.alloc));
                self.add_decl(String::from_str_in("declare i32 @llvm.amdgcn.mbcnt.hi(i32, i32)", self.alloc));
                let lo = self.fresh_tmp();
                let hi = self.fresh_tmp();
                let lane64 = self.fresh_tmp();
                let mask = self.fresh_tmp();
                let first = self.fresh_tmp();
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  %t").u32(lo).s(" = call i32 @llvm.amdgcn.mbcnt.lo(i32 -1, i32 0)\n");
                w.s("  %t").u32(hi).s(" = call i32 @llvm.amdgcn.mbcnt.hi(i32 -1, i32 %t").u32(lo).s(")\n");
                w.s("  %t").u32(lane64).s(" = zext i32 %t").u32(hi).s(" to i64\n");
                w.s("  %t").u32(mask).s(" = call i64 @llvm.amdgcn.ballot.i64(i1 true)\n");
                w.s("  %t").u32(first).s(" = call i64 @llvm.cttz.i64(i64 %t").u32(mask).s(", i1 true)\n");
                w.s("  %v").u32(inst).s(" = icmp eq i64 %t").u32(lane64).s(", %t").u32(first).b(b'\n');
            }
            _ => unreachable!("is_gpu checked"),
        }
        Ok(())
    }

    fn emit_amdgpu_deriv(
        &mut self,
        inst: u32,
        ty: Ty,
        kind: GpuDerivKind,
        val: Value,
    ) -> Result<(), LowerError> {
        self.add_decl(String::from_str_in(
            "declare i32 @llvm.amdgcn.mov.dpp.i32(i32, i32 immarg, i32 immarg, i32 immarg, i1 immarg)",
            self.alloc,
        ));
        let dpp_ctrl: u32 = match kind {
            GpuDerivKind::Dpdx | GpuDerivKind::DpdxFine => 0x55, // quad permute [1,1,3,3]
            GpuDerivKind::Dpdy | GpuDerivKind::DpdyFine => 0xaa, // quad permute [2,2,2,2]
            GpuDerivKind::Fwidth | GpuDerivKind::FwidthFine => 0xb1, // quad swap
        };
        if ty != Ty::F32 {
            return Err(LowerError::UnsupportedForm { inst, what: "amdgpu gpu_deriv expects f32 scalar" });
        }
        let bits = self.fresh_tmp();
        let peer_bits = self.fresh_tmp();
        let peer = self.fresh_tmp();
        let mut w = IrBuf(&mut self.block_bodies);
        w.s("  %t").u32(bits).s(" = bitcast float %v").u32(val.0).s(" to i32\n");
        w.s("  %t").u32(peer_bits).s(" = call i32 @llvm.amdgcn.mov.dpp.i32(i32 %t").u32(bits)
            .s(", i32 ").u32(dpp_ctrl).s(", i32 15, i32 15, i1 true)\n");
        w.s("  %t").u32(peer).s(" = bitcast i32 %t").u32(peer_bits).s(" to float\n");
        w.s("  %v").u32(inst).s(" = fsub float %t").u32(peer).s(", %v").u32(val.0).b(b'\n');
        Ok(())
    }

    fn emit_gpu_tex_sample(
        &mut self,
        inst: u32,
        arch: Arch,
        ty: Ty,
        kind: TexSampleKind,
        tex: Value,
        samp: Value,
        coords: blaze_lir::op::Values<'_>,
    ) -> Result<(), LowerError> {
        let view = self.view;
        let sym = match (arch, kind) {
            (Arch::Nvptx64, TexSampleKind::Implicit) => "__bz_nvvm_tex_sample",
            (Arch::Nvptx64, TexSampleKind::Lod) => "__bz_nvvm_tex_sample_lod",
            (Arch::Nvptx64, TexSampleKind::Grad) => "__bz_nvvm_tex_sample_grad",
            (Arch::Nvptx64, TexSampleKind::Load) => "__bz_nvvm_tex_load",
            (Arch::Amdgpu, TexSampleKind::Implicit) => "__bz_amdgcn_tex_sample",
            (Arch::Amdgpu, TexSampleKind::Lod) => "__bz_amdgcn_tex_sample_lod",
            (Arch::Amdgpu, TexSampleKind::Grad) => "__bz_amdgcn_tex_sample_grad",
            (Arch::Amdgpu, TexSampleKind::Load) => "__bz_amdgcn_tex_load",
            _ => unreachable!("is_gpu checked"),
        };
        let mut decl = Vec::new_in(self.alloc);
        {
            let mut dw = IrBuf(&mut decl);
            dw.s("declare ");
            write_ty(&mut dw, view, ty);
            dw.s(" @").s(sym).s("(ptr, ptr");
            for c in coords.iter() {
                dw.s(", ");
                write_ty(&mut dw, view, view.ty(c));
            }
            dw.b(b')');
        }
        if let Ok(s) = String::from_utf8(decl) {
            self.add_decl(s);
        }
        let mut w = IrBuf(&mut self.block_bodies);
        w.s("  %v").u32(inst).s(" = call ");
        write_ty(&mut w, view, ty);
        w.s(" @").s(sym).s("(ptr %v").u32(tex.0).s(", ptr %v").u32(samp.0);
        for c in coords.iter() {
            w.s(", ");
            write_ty(&mut w, view, view.ty(c));
            w.s(" %v").u32(c.0);
        }
        w.s(")\n");
        Ok(())
    }

    fn emit_gpu_ray_query(
        &mut self,
        inst: u32,
        arch: Arch,
        ty: Ty,
        kind: RayQueryKind,
        args: blaze_lir::op::Values<'_>,
    ) -> Result<(), LowerError> {
        let view = self.view;
        let sym = match (arch, kind) {
            (Arch::Nvptx64, RayQueryKind::Trace) => "__bz_nvvm_ray_query_trace",
            (Arch::Nvptx64, RayQueryKind::Occluded) => "__bz_nvvm_ray_query_occluded",
            (Arch::Amdgpu, RayQueryKind::Trace) => "__bz_amdgcn_ray_query_trace",
            (Arch::Amdgpu, RayQueryKind::Occluded) => "__bz_amdgcn_ray_query_occluded",
            _ => unreachable!("is_gpu checked"),
        };
        let mut decl = Vec::new_in(self.alloc);
        {
            let mut dw = IrBuf(&mut decl);
            dw.s("declare ");
            write_ty(&mut dw, view, ty);
            dw.s(" @").s(sym).b(b'(');
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    dw.s(", ");
                }
                write_ty(&mut dw, view, view.ty(a));
            }
            dw.b(b')');
        }
        if let Ok(s) = String::from_utf8(decl) {
            self.add_decl(s);
        }
        let mut w = IrBuf(&mut self.block_bodies);
        w.s("  %v").u32(inst).s(" = call ");
        write_ty(&mut w, view, ty);
        w.s(" @").s(sym).b(b'(');
        for (i, a) in args.iter().enumerate() {
            if i > 0 {
                w.s(", ");
            }
            write_ty(&mut w, view, view.ty(a));
            w.s(" %v").u32(a.0);
        }
        w.s(")\n");
        Ok(())
    }

    fn build_load_metadata(&mut self, ty: Ty, flags: Flags, attrs: Option<MemAttrsRec>) -> AString<'a> {
        let mut bytes = Vec::new_in(self.alloc);
        if flags.contains(Flags::NONTEMPORAL) {
            let md = self.add_md(String::from_str_in("!{i32 1}", self.alloc));
            IrBuf(&mut bytes).s(", !nontemporal !").u32(md);
        }
        if let Some(a) = attrs {
            if a.bits & MemAttrsRec::INVARIANT != 0 {
                let md = self.add_md(String::from_str_in("!{}", self.alloc));
                IrBuf(&mut bytes).s(", !invariant.load !").u32(md);
            }
            if a.bits & MemAttrsRec::NONNULL != 0 && ty == Ty::PTR {
                let md = self.add_md(String::from_str_in("!{}", self.alloc));
                IrBuf(&mut bytes).s(", !nonnull !").u32(md);
            }
            if a.bits & MemAttrsRec::NOUNDEF != 0 {
                let md = self.add_md(String::from_str_in("!{}", self.alloc));
                IrBuf(&mut bytes).s(", !noundef !").u32(md);
            }
            if a.pointee_align > 0 && ty == Ty::PTR {
                let mut mbytes = Vec::new_in(self.alloc);
                IrBuf(&mut mbytes).s("!{i64 ").u64(1u64 << u32::from(a.pointee_align)).b(b'}');
                if let Ok(s) = String::from_utf8(mbytes) {
                    let md = self.add_md(s);
                    IrBuf(&mut bytes).s(", !align !").u32(md);
                }
            }
            if let Some(range) = self.view.range(a.range) {
                if ty.is_int() && ty.is_scalar() {
                    if let Some(md_str) = format_range_md(ty, range.start, range.end, self.alloc) {
                        let md = self.add_md(md_str);
                        IrBuf(&mut bytes).s(", !range !").u32(md);
                    }
                }
            }
        }
        String::from_utf8(bytes).unwrap_or_else(|_| String::new_in(self.alloc))
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_call(
        &mut self,
        inst: u32,
        callee: CallCallee,
        sig_id: SigId,
        args: blaze_lir::op::Values<'_>,
        flags: Flags,
        ty: Ty,
        mode: CallMode,
    ) -> Result<(), LowerError> {
        let view = self.view;
        let sig = view.sig(sig_id);
        let conv = conv_llvm(sig.conv, self.input.machine.arch, Some(inst))?;
        let is_variadic = sig.bits & SigRec::VARIADIC != 0;

        let (callee_place, callee_sym) = match callee {
            CallCallee::Direct(rid) => {
                let rec = view.reference(rid);
                let kind = RefKind::from_word(rec.kind).unwrap_or(RefKind::Func);
                (Some(rec.place), Some(self.sym_for_ref(kind, rec.place)))
            }
            CallCallee::Indirect(_) => (None, None),
        };
        let cf = callee_place.and_then(|p| self.input.callee_facts.iter().find(|&&(pl, _)| pl == p).map(|&(_, f)| f));

        let is_void = sig.rets.is_empty();
        let has_result = !is_void && !ty.is_none() && !matches!(mode, CallMode::MustTail);
        let tail_res_tmp = if matches!(mode, CallMode::MustTail) && !is_void {
            Some(self.fresh_tmp())
        } else {
            None
        };

        let mut w = IrBuf(&mut self.block_bodies);
        w.s("  ");
        if has_result {
            w.s("%v").u32(inst).s(" = ");
        } else if let Some(t) = tail_res_tmp {
            w.s("%t").u32(t).s(" = ");
        }
        match mode {
            CallMode::Normal => w.s("call "),
            CallMode::MustTail => w.s("musttail call "),
            CallMode::Invoke { .. } => w.s("invoke "),
        };
        w.s(conv).b(b' ');

        // Return attrs (for single return).
        if sig.rets.len() == 1 {
            write_param_attrs(&mut w, view, &sig.rets[0], true);
            if cf.is_some_and(|f| f.noalias_ret) && Ty(sig.rets[0].ty) == Ty::PTR {
                w.s("noalias ");
            }
        }
        write_ret_ty(&mut w, view, sig);

        // Variadic calls require the explicit function signature type before the callee.
        if is_variadic {
            w.s(" (");
            for (i, p) in sig.params.iter().enumerate() {
                if i > 0 {
                    w.s(", ");
                }
                write_ty(&mut w, view, Ty(p.ty));
            }
            if !sig.params.is_empty() {
                w.s(", ");
            }
            w.s("...)");
        }

        w.b(b' ');
        match (callee, callee_sym) {
            (CallCallee::Direct(_), Some(sym)) => {
                w.b(b'@').s(sym.as_str());
            }
            (CallCallee::Indirect(v), _) => {
                w.s("%v").u32(v.0);
            }
            _ => {}
        }

        w.b(b'(');
        for (i, arg) in args.iter().enumerate() {
            if i > 0 {
                w.s(", ");
            }
            let arg_ty = view.ty(arg);
            write_ty(&mut w, view, arg_ty);
            w.b(b' ');
            if let Some(param) = sig.params.get(i) {
                write_param_attrs(&mut w, view, param, false);
            }
            w.s("%v").u32(arg.0);
        }
        w.b(b')');

        // Call-site attributes: cold + CalleeFacts (no interprocedural inference needed).
        if flags.contains(Flags::COLD) {
            w.s(" cold");
        }
        if let Some(f) = cf {
            if f.nounwind && !matches!(mode, CallMode::Invoke { .. }) {
                w.s(" nounwind");
            }
            if f.willreturn {
                w.s(" willreturn");
            }
            if f.readnone {
                w.s(" memory(none)");
            } else if f.readonly {
                w.s(" memory(read)");
            }
        }

        match mode {
            CallMode::Normal => {
                w.b(b'\n');
            }
            CallMode::Invoke { normal, unwind } => {
                w.s(" to label %b").u32(normal.0).s(" unwind label %b").u32(unwind.0).b(b'\n');
            }
            CallMode::MustTail => {
                w.b(b'\n');
                if let Some(t) = tail_res_tmp {
                    w.s("  ret ");
                    write_ret_ty(&mut w, view, sig);
                    w.s(" %t").u32(t).b(b'\n');
                } else {
                    w.s("  ret void\n");
                }
            }
        }
        Ok(())
    }

    fn emit_target_intrinsic(
        &mut self,
        inst: u32,
        intr_id: IntrinsicId,
        args: blaze_lir::op::Values<'_>,
        ty: Ty,
    ) -> Result<(), LowerError> {
        let view = self.view;
        let name = core::str::from_utf8(view.intrinsic_name(intr_id))
            .map_err(|_| LowerError::NonUtf8Text { inst })?;
        let sig_id = SigId(view.intrinsics[intr_id.index()].sig);
        let sig = view.sig(sig_id);

        // Emit declaration for this intrinsic.
        let mut dbytes = Vec::new_in(self.alloc);
        {
            let mut dw = IrBuf(&mut dbytes);
            dw.s("declare ");
            write_ret_ty(&mut dw, view, sig);
            dw.s(" @").s(name).b(b'(');
            for (i, p) in sig.params.iter().enumerate() {
                if i > 0 {
                    dw.s(", ");
                }
                write_ty(&mut dw, view, Ty(p.ty));
            }
            dw.b(b')');
        }
        if let Ok(ds) = String::from_utf8(dbytes) {
            self.add_decl(ds);
        }

        let mut w = IrBuf(&mut self.block_bodies);
        w.s("  ");
        if !sig.rets.is_empty() && !ty.is_none() {
            w.s("%v").u32(inst).s(" = ");
        }
        w.s("call ");
        write_ret_ty(&mut w, view, sig);
        w.s(" @").s(name).b(b'(');
        for (i, arg) in args.iter().enumerate() {
            if i > 0 {
                w.s(", ");
            }
            write_ty(&mut w, view, view.ty(arg));
            w.s(" %v").u32(arg.0);
        }
        w.s(")\n");
        Ok(())
    }

    fn emit_asm(
        &mut self,
        inst: u32,
        asm_id: AsmId,
        fallthrough: Option<Block>,
        labels: &[u32],
        args: blaze_lir::op::Values<'_>,
        ty: Ty,
    ) -> Result<(), LowerError> {
        let view = self.view;
        let rec = view.asms[asm_id.index()];
        let pieces = view.asm_pieces_of(asm_id);
        let operands = view.asm_operands_of(asm_id);
        let clobbers = core::str::from_utf8(view.asm_str(rec.clobbers_first, rec.clobbers_len))
            .map_err(|_| LowerError::NonUtf8Text { inst })?;

        // Build constraint list and map each LIR operand index -> LLVM operand index.
        // LLVM inline asm orders: outputs first, then inputs, then labels (for callbr), then clobbers.
        let mut out_map: AVec<'a, Option<u32>> = Vec::from_elem_in(None, operands.len(), self.alloc);
        let mut in_map: AVec<'a, Option<u32>> = Vec::from_elem_in(None, operands.len(), self.alloc);
        let mut constraints: AVec<'a, AString<'a>> = Vec::new_in(self.alloc);
        let mut llvm_args: AVec<'a, (Ty, AString<'a>)> = Vec::new_in(self.alloc);

        // Pass A: outputs (Out, InOut, LateOut, InLateOut).
        for (op_idx, op_rec) in operands.iter().enumerate() {
            let Some(kind) = AsmOperandKind::from_byte(op_rec.kind) else { continue };
            if !kind.gives() {
                continue;
            }
            let reg_txt = core::str::from_utf8(view.asm_str(op_rec.reg_first, op_rec.reg_len))
                .map_err(|_| LowerError::NonUtf8Text { inst })?;
            let llvm_c = asm_constraint_in(reg_txt, op_rec.class != 0, self.input.machine.arch, self.alloc);
            let early = matches!(kind, AsmOperandKind::Out | AsmOperandKind::InOut);
            let mut cbuf = Vec::new_in(self.alloc);
            let mut cw = IrBuf(&mut cbuf);
            cw.b(b'=');
            if early {
                cw.b(b'&');
            }
            cw.s(llvm_c.as_str());
            out_map[op_idx] = Some(constraints.len() as u32);
            constraints.push(String::from_utf8(cbuf).unwrap_or_else(|_| String::new_in(self.alloc)));
        }

        // Pass B: inputs (In, InOut, InLateOut, Sym).
        let mut in_cursor = 0usize;
        for (op_idx, op_rec) in operands.iter().enumerate() {
            let Some(kind) = AsmOperandKind::from_byte(op_rec.kind) else { continue };
            match kind {
                AsmOperandKind::In => {
                    let reg_txt = core::str::from_utf8(view.asm_str(op_rec.reg_first, op_rec.reg_len))
                        .map_err(|_| LowerError::NonUtf8Text { inst })?;
                    let llvm_c = asm_constraint_in(reg_txt, op_rec.class != 0, self.input.machine.arch, self.alloc);
                    let arg_val = args.get(in_cursor);
                    in_cursor += 1;
                    in_map[op_idx] = Some(constraints.len() as u32);
                    constraints.push(llvm_c);
                    let mut vbuf = Vec::new_in(self.alloc);
                    IrBuf(&mut vbuf).s("%v").u32(arg_val.0);
                    llvm_args.push((view.ty(arg_val), String::from_utf8(vbuf).unwrap_or_else(|_| String::new_in(self.alloc))));
                }
                AsmOperandKind::InOut | AsmOperandKind::InLateOut => {
                    let tied = out_map[op_idx].unwrap_or(0);
                    let arg_val = args.get(in_cursor);
                    in_cursor += 1;
                    in_map[op_idx] = Some(tied);
                    let mut cbuf = Vec::new_in(self.alloc);
                    IrBuf(&mut cbuf).u32(tied);
                    constraints.push(String::from_utf8(cbuf).unwrap_or_else(|_| String::new_in(self.alloc)));
                    let mut vbuf = Vec::new_in(self.alloc);
                    IrBuf(&mut vbuf).s("%v").u32(arg_val.0);
                    llvm_args.push((view.ty(arg_val), String::from_utf8(vbuf).unwrap_or_else(|_| String::new_in(self.alloc))));
                }
                AsmOperandKind::Sym => {
                    let r = view.reference(RefId(op_rec.aux));
                    let rk = RefKind::from_word(r.kind).unwrap_or(RefKind::Func);
                    let sym = self.sym_for_ref(rk, r.place);
                    in_map[op_idx] = Some(constraints.len() as u32);
                    constraints.push(String::from_str_in("s", self.alloc));
                    let mut sbuf = Vec::new_in(self.alloc);
                    IrBuf(&mut sbuf).b(b'@').s(sym.as_str());
                    llvm_args.push((Ty::PTR, String::from_utf8(sbuf).unwrap_or_else(|_| String::new_in(self.alloc))));
                }
                AsmOperandKind::Out | AsmOperandKind::LateOut | AsmOperandKind::Label => {}
            }
        }

        // Pass C: labels for `AsmBr` (`callbr` uses `!i` constraints referencing indirect labels).
        let label_base = constraints.len() as u32;
        for _ in labels {
            constraints.push(String::from_str_in("!i", self.alloc));
        }

        // Clobbers.
        if rec.options & AsmRec::PRESERVES_FLAGS == 0 {
            match self.input.machine.arch {
                Arch::Arm64 => constraints.push(String::from_str_in("~{cc}", self.alloc)),
                Arch::X86_64 => constraints.push(String::from_str_in("~{dirflag},~{fpsr},~{flags}", self.alloc)),
                Arch::Nvptx64 | Arch::Amdgpu => {}
            }
        }
        if rec.options & (AsmRec::NOMEM | AsmRec::READONLY) == 0 {
            constraints.push(String::from_str_in("~{memory}", self.alloc));
        }
        if !clobbers.is_empty() {
            // Conservative ABI clobbers when `clobber_abi` is specified.
            match self.input.machine.arch {
                Arch::Arm64 => constraints.push(String::from_str_in(
                    "~{x0},~{x1},~{x2},~{x3},~{x4},~{x5},~{x6},~{x7},~{x8},~{x9},~{x10},~{x11},~{x12},~{x13},~{x14},~{x15},~{x16},~{x17},~{x30}",
                    self.alloc,
                )),
                Arch::X86_64 => constraints.push(String::from_str_in(
                    "~{rax},~{rcx},~{rdx},~{rsi},~{rdi},~{r8},~{r9},~{r10},~{r11}",
                    self.alloc,
                )),
                Arch::Nvptx64 | Arch::Amdgpu => {}
            }
        }

        // Build template string.
        let mut tpl = Vec::new_in(self.alloc);
        {
            let mut tw = IrBuf(&mut tpl);
            for piece in pieces {
                if piece.kind == AsmPieceRec::TEXT {
                    let bytes = view.asm_str(piece.a, piece.b);
                    for &ch in bytes {
                        if ch == b'$' {
                            tw.s("$$");
                        } else {
                            tw.b(ch);
                        }
                    }
                } else {
                    let op_idx = piece.a as usize;
                    let llvm_idx = if let Some(op_rec) = operands.get(op_idx) {
                        match AsmOperandKind::from_byte(op_rec.kind) {
                            Some(AsmOperandKind::Label) => label_base + op_rec.aux,
                            _ => out_map.get(op_idx).copied().flatten().or_else(|| in_map.get(op_idx).copied().flatten()).unwrap_or(0),
                        }
                    } else {
                        0
                    };
                    if piece.b != 0 {
                        tw.s("${").u32(llvm_idx).b(b':').b(piece.b as u8).b(b'}');
                    } else {
                        tw.b(b'$').u32(llvm_idx);
                    }
                }
            }
        }

        // Assemble constraint string.
        let mut cstr = Vec::new_in(self.alloc);
        for (i, c) in constraints.iter().enumerate() {
            if i > 0 {
                cstr.push(b',');
            }
            cstr.extend_from_slice(c.as_bytes());
        }

        let mut w = IrBuf(&mut self.block_bodies);
        w.s("  ");
        if !ty.is_none() {
            w.s("%v").u32(inst).s(" = ");
        }
        if fallthrough.is_some() {
            w.s("callbr ");
        } else {
            w.s("call ");
        }
        write_ty(&mut w, view, ty);
        w.s(" asm");
        if rec.options & AsmRec::PURE == 0 {
            w.s(" sideeffect");
        }
        if self.input.machine.arch == Arch::X86_64 && rec.options & AsmRec::ATT_SYNTAX == 0 {
            w.s(" inteldialect");
        }
        if rec.options & AsmRec::MAY_UNWIND != 0 {
            w.s(" unwind");
        }
        w.b(b' ');
        w.escaped_llvm_str(tpl.as_slice());
        w.s(", ");
        w.escaped_llvm_str(cstr.as_slice());
        w.b(b'(');
        for (i, (aty, aexpr)) in llvm_args.iter().enumerate() {
            if i > 0 {
                w.s(", ");
            }
            write_ty(&mut w, view, *aty);
            w.b(b' ').s(aexpr.as_str());
        }
        w.b(b')');
        if rec.options & AsmRec::NOMEM != 0 {
            w.s(" memory(none)");
        } else if rec.options & AsmRec::READONLY != 0 {
            w.s(" memory(read)");
        }
        if rec.options & AsmRec::NORETURN != 0 {
            w.s(" noreturn");
        }
        if let Some(ft) = fallthrough {
            w.s(" to label %b").u32(ft.0).s(" [");
            for (i, &lbl_blk) in labels.iter().enumerate() {
                if i > 0 {
                    w.s(", ");
                }
                w.s("label %b").u32(lbl_blk);
            }
            w.s("]");
        }
        w.b(b'\n');
        if rec.options & AsmRec::NORETURN != 0 && fallthrough.is_none() {
            w.s("  unreachable\n");
        }
        Ok(())
    }

    fn emit_return(&mut self, sig: Sig<'_>, rets: blaze_lir::op::Values<'_>) {
        let view = self.view;
        match rets.len() {
            0 => {
                IrBuf(&mut self.block_bodies).s("  ret void\n");
            }
            1 => {
                let v = rets.get(0);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  ret ");
                write_ty(&mut w, view, view.ty(v));
                w.s(" %v").u32(v.0).b(b'\n');
            }
            n => {
                let mut cur: Option<u32> = None;
                for i in 0..n {
                    let v = rets.get(i);
                    let next = self.fresh_tmp();
                    let mut w = IrBuf(&mut self.block_bodies);
                    w.s("  %t").u32(next).s(" = insertvalue ");
                    write_ret_ty(&mut w, view, sig);
                    w.b(b' ');
                    match cur {
                        Some(p) => w.s("%t").u32(p),
                        None => w.s("poison"),
                    };
                    w.s(", ");
                    write_ty(&mut w, view, view.ty(v));
                    w.s(" %v").u32(v.0).s(", ").u32(i as u32).b(b'\n');
                    cur = Some(next);
                }
                let last = cur.unwrap_or(0);
                let mut w = IrBuf(&mut self.block_bodies);
                w.s("  ret ");
                write_ret_ty(&mut w, view, sig);
                w.s(" %t").u32(last).b(b'\n');
            }
        }
    }

    // ---- Intrinsic declaration helpers ----

    fn ensure_unary_ty_intr(&mut self, base: &str, ty: Ty, arity: usize) -> AString<'a> {
        let mut name_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut name_b);
            w.s(base).b(b'.');
            write_mangled_ty(&mut w, ty);
        }
        let name = String::from_utf8(name_b).unwrap_or_else(|_| String::new_in(self.alloc));
        let mut decl_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut decl_b);
            w.s("declare ");
            write_ty(&mut w, self.view, ty);
            w.s(" @").s(name.as_str()).b(b'(');
            for i in 0..arity {
                if i > 0 {
                    w.s(", ");
                }
                write_ty(&mut w, self.view, ty);
            }
            w.b(b')');
        }
        if let Ok(ds) = String::from_utf8(decl_b) {
            self.add_decl(ds);
        }
        name
    }

    fn ensure_overflow_intr(&mut self, base: &str, op_ty: Ty) -> AString<'a> {
        let mut name_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut name_b);
            w.s(base).b(b'.');
            write_mangled_ty(&mut w, op_ty);
        }
        let name = String::from_utf8(name_b).unwrap_or_else(|_| String::new_in(self.alloc));
        let mut decl_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut decl_b);
            w.s("declare { ");
            write_ty(&mut w, self.view, op_ty);
            w.s(", i1 } @").s(name.as_str()).b(b'(');
            write_ty(&mut w, self.view, op_ty);
            w.s(", ");
            write_ty(&mut w, self.view, op_ty);
            w.b(b')');
        }
        if let Ok(ds) = String::from_utf8(decl_b) {
            self.add_decl(ds);
        }
        name
    }

    fn ensure_count_zero_intr(&mut self, base: &str, ty: Ty) -> AString<'a> {
        let mut name_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut name_b);
            w.s(base).b(b'.');
            write_mangled_ty(&mut w, ty);
        }
        let name = String::from_utf8(name_b).unwrap_or_else(|_| String::new_in(self.alloc));
        let mut decl_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut decl_b);
            w.s("declare ");
            write_ty(&mut w, self.view, ty);
            w.s(" @").s(name.as_str()).b(b'(');
            write_ty(&mut w, self.view, ty);
            w.s(", i1 immarg)");
        }
        if let Ok(ds) = String::from_utf8(decl_b) {
            self.add_decl(ds);
        }
        name
    }

    fn ensure_two_ty_intr(&mut self, base: &str, ret_ty: Ty, arg_ty: Ty) -> AString<'a> {
        let mut name_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut name_b);
            w.s(base).b(b'.');
            write_mangled_ty(&mut w, ret_ty);
            w.b(b'.');
            write_mangled_ty(&mut w, arg_ty);
        }
        let name = String::from_utf8(name_b).unwrap_or_else(|_| String::new_in(self.alloc));
        let mut decl_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut decl_b);
            w.s("declare ");
            write_ty(&mut w, self.view, ret_ty);
            w.s(" @").s(name.as_str()).b(b'(');
            write_ty(&mut w, self.view, arg_ty);
            w.b(b')');
        }
        if let Ok(ds) = String::from_utf8(decl_b) {
            self.add_decl(ds);
        }
        name
    }

    fn ensure_bulk_copy_intr(&mut self, base: &str, len_ty: Ty) -> AString<'a> {
        let mut name_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut name_b);
            w.s(base).b(b'.');
            write_mangled_ty(&mut w, len_ty);
        }
        let name = String::from_utf8(name_b).unwrap_or_else(|_| String::new_in(self.alloc));
        let mut decl_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut decl_b);
            w.s("declare void @").s(name.as_str()).s("(ptr writeonly captures(none), ptr readonly captures(none), ");
            write_ty(&mut w, self.view, len_ty);
            w.s(", i1 immarg)");
        }
        if let Ok(ds) = String::from_utf8(decl_b) {
            self.add_decl(ds);
        }
        name
    }

    fn ensure_memset_intr(&mut self, len_ty: Ty) -> AString<'a> {
        let mut name_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut name_b);
            w.s("llvm.memset.p0.");
            write_mangled_ty(&mut w, len_ty);
        }
        let name = String::from_utf8(name_b).unwrap_or_else(|_| String::new_in(self.alloc));
        let mut decl_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut decl_b);
            w.s("declare void @").s(name.as_str()).s("(ptr writeonly captures(none), i8, ");
            write_ty(&mut w, self.view, len_ty);
            w.s(", i1 immarg)");
        }
        if let Ok(ds) = String::from_utf8(decl_b) {
            self.add_decl(ds);
        }
        name
    }

    fn ensure_reduce_intr(&mut self, base: &str, ret_ty: Ty, vec_ty: Ty, has_start: bool) -> AString<'a> {
        let mut name_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut name_b);
            w.s(base).b(b'.');
            write_mangled_ty(&mut w, vec_ty);
        }
        let name = String::from_utf8(name_b).unwrap_or_else(|_| String::new_in(self.alloc));
        let mut decl_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut decl_b);
            w.s("declare ");
            write_ty(&mut w, self.view, ret_ty);
            w.s(" @").s(name.as_str()).b(b'(');
            if has_start {
                write_ty(&mut w, self.view, ret_ty);
                w.s(", ");
            }
            write_ty(&mut w, self.view, vec_ty);
            w.b(b')');
        }
        if let Ok(ds) = String::from_utf8(decl_b) {
            self.add_decl(ds);
        }
        name
    }

    fn ensure_masked_load_intr(&mut self, val_ty: Ty, mask_ty: Ty) -> AString<'a> {
        let mut name_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut name_b);
            w.s("llvm.masked.load.");
            write_mangled_ty(&mut w, val_ty);
            w.s(".p0");
        }
        let name = String::from_utf8(name_b).unwrap_or_else(|_| String::new_in(self.alloc));
        let mut decl_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut decl_b);
            w.s("declare ");
            write_ty(&mut w, self.view, val_ty);
            w.s(" @").s(name.as_str()).s("(ptr, i32 immarg, ");
            write_ty(&mut w, self.view, mask_ty);
            w.s(", ");
            write_ty(&mut w, self.view, val_ty);
            w.b(b')');
        }
        if let Ok(ds) = String::from_utf8(decl_b) {
            self.add_decl(ds);
        }
        name
    }

    fn ensure_masked_store_intr(&mut self, val_ty: Ty, mask_ty: Ty) -> AString<'a> {
        let mut name_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut name_b);
            w.s("llvm.masked.store.");
            write_mangled_ty(&mut w, val_ty);
            w.s(".p0");
        }
        let name = String::from_utf8(name_b).unwrap_or_else(|_| String::new_in(self.alloc));
        let mut decl_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut decl_b);
            w.s("declare void @").s(name.as_str()).b(b'(');
            write_ty(&mut w, self.view, val_ty);
            w.s(", ptr, i32 immarg, ");
            write_ty(&mut w, self.view, mask_ty);
            w.b(b')');
        }
        if let Ok(ds) = String::from_utf8(decl_b) {
            self.add_decl(ds);
        }
        name
    }

    fn ensure_gather_intr(&mut self, val_ty: Ty, ptrs_ty: Ty, mask_ty: Ty) -> AString<'a> {
        let mut name_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut name_b);
            w.s("llvm.masked.gather.");
            write_mangled_ty(&mut w, val_ty);
            w.b(b'.');
            write_mangled_ty(&mut w, ptrs_ty);
        }
        let name = String::from_utf8(name_b).unwrap_or_else(|_| String::new_in(self.alloc));
        let mut decl_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut decl_b);
            w.s("declare ");
            write_ty(&mut w, self.view, val_ty);
            w.s(" @").s(name.as_str()).b(b'(');
            write_ty(&mut w, self.view, ptrs_ty);
            w.s(", i32 immarg, ");
            write_ty(&mut w, self.view, mask_ty);
            w.s(", ");
            write_ty(&mut w, self.view, val_ty);
            w.b(b')');
        }
        if let Ok(ds) = String::from_utf8(decl_b) {
            self.add_decl(ds);
        }
        name
    }

    fn ensure_scatter_intr(&mut self, val_ty: Ty, ptrs_ty: Ty, mask_ty: Ty) -> AString<'a> {
        let mut name_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut name_b);
            w.s("llvm.masked.scatter.");
            write_mangled_ty(&mut w, val_ty);
            w.b(b'.');
            write_mangled_ty(&mut w, ptrs_ty);
        }
        let name = String::from_utf8(name_b).unwrap_or_else(|_| String::new_in(self.alloc));
        let mut decl_b = Vec::new_in(self.alloc);
        {
            let mut w = IrBuf(&mut decl_b);
            w.s("declare void @").s(name.as_str()).b(b'(');
            write_ty(&mut w, self.view, val_ty);
            w.s(", ");
            write_ty(&mut w, self.view, ptrs_ty);
            w.s(", i32 immarg, ");
            write_ty(&mut w, self.view, mask_ty);
            w.b(b')');
        }
        if let Ok(ds) = String::from_utf8(decl_b) {
            self.add_decl(ds);
        }
        name
    }

    // ---- Module Assembly ----

    fn emit_module(&self, out: &mut AVec<'a, u8>, fn_features: &str) -> Result<(), LowerError> {
        let view = self.view;
        let machine = self.input.machine;
        let mut w = IrBuf(out);

        w.s("; blaze-llvm generated module (one-way LIR -> LLVM IR)\n");
        w.s("target datalayout = \"").s(target_datalayout(machine)).s("\"\n");
        w.s("target triple = \"").s(target_triple(machine)).s("\"\n\n");

        // 1. External declarations for referenced globals/functions.
        for b in self.bindings.iter() {
            match b.kind {
                BindingKind::Outside(Outside::Func(_)) | BindingKind::Offered { .. } => {
                    // Variadic opaque declaration; exact call-site signatures are carried on each call.
                    w.s("declare void @").s(b.ir_name.as_str()).s("(...)\n");
                }
                BindingKind::Outside(Outside::Static(_))
                | BindingKind::Outside(Outside::Vtable(_))
                | BindingKind::Outside(Outside::Tls(_))
                | BindingKind::Outside(Outside::TlsDesc) => {
                    w.s("@").s(b.ir_name.as_str()).s(" = external global i8\n");
                }
                BindingKind::Outside(Outside::TlsGetter) => {
                    w.s("declare ptr @__bz_tlsg(ptr, i64, ptr)\n");
                }
                BindingKind::Personality => {
                    w.s("declare i32 @__bz_pers(...)\n");
                }
                BindingKind::OwnData(_) | BindingKind::CSymbol(_) => {}
            }
        }

        // 2. Own constant data globals (`@__bz_d<row>`).
        for row in 0..view.datas.len() {
            self.emit_data_global(&mut w, row as u32);
        }
        if !self.used_datas.is_empty() {
            w.s("@llvm.used = appending global [").u32(self.used_datas.len() as u32).s(" x ptr] [");
            for (i, &row) in self.used_datas.iter().enumerate() {
                if i > 0 {
                    w.s(", ");
                }
                w.s("ptr @__bz_d").u32(row);
            }
            w.s("], section \"llvm.metadata\"\n");
        }

        // 2b. Workgroup shared memory slots (`SlotKind::WorkgroupShared` -> addrspace(3) globals).
        for (s_idx, slot) in view.slots.iter().enumerate() {
            if SlotKind::from_byte(slot.kind) == Some(SlotKind::WorkgroupShared) {
                let align = 1u64 << u32::from(slot.align);
                let size = slot.size.max(1);
                w.s("@__bz_wg_ss").u32(s_idx as u32)
                    .s(" = internal addrspace(3) global [").u32(size).s(" x i8] undef, align ")
                    .u64(align).b(b'\n');
            }
        }

        // 3. Deduplicated LLVM intrinsics / C helpers.
        for d in self.decls.iter() {
            w.s(d.as_str()).b(b'\n');
        }
        w.b(b'\n');

        // 4. Root function definition (`@__bz_root`).
        let root_sig = view.sig(SigId(view.head.sig));
        let root_conv = conv_llvm(root_sig.conv, machine.arch, None)?;
        let fn_attrs = FnAttrs(view.head.attrs);

        if machine.arch.is_gpu() {
            w.s("define ").s(root_conv).b(b' ');
        } else {
            w.s("define dso_local ").s(root_conv).b(b' ');
        }
        if root_sig.rets.len() == 1 {
            write_param_attrs(&mut w, view, &root_sig.rets[0], true);
        }
        write_ret_ty(&mut w, view, root_sig);
        w.s(" @").s(ROOT_SYMBOL).b(b'(');

        let entry_params = view.params(Block(0));
        for (i, p) in root_sig.params.iter().enumerate() {
            if i > 0 {
                w.s(", ");
            }
            write_ty(&mut w, view, Ty(p.ty));
            w.b(b' ');
            write_param_attrs(&mut w, view, p, false);
            let p_inst = entry_params.start + i;
            w.s("%v").u32(p_inst as u32);
        }
        if root_sig.bits & SigRec::VARIADIC != 0 {
            if !root_sig.params.is_empty() {
                w.s(", ");
            }
            w.s("...");
        }
        w.s(") #0");
        if self.uses_personality {
            w.s(" personality ptr @__bz_pers");
        }
        w.s(" {\n");

        // Emit blocks in layout order: entry block gets stack slot `alloca`s first.
        let alloca_as = self.alloca_addr_space();
        for b in 0..view.blocks() {
            let block = Block(b as u32);
            w.s("b").u32(b as u32).s(":\n");
            if b == 0 {
                for (s_idx, slot) in view.slots.iter().enumerate() {
                    if SlotKind::from_byte(slot.kind) == Some(SlotKind::WorkgroupShared) {
                        continue;
                    }
                    let align = 1u64 << u32::from(slot.align);
                    let size = slot.size.max(1);
                    w.s("  %ss").u32(s_idx as u32).s(" = alloca [").u32(size).s(" x i8], align ").u64(align);
                    if alloca_as != 0 {
                        w.s(", addrspace(").u32(alloca_as).b(b')');
                    }
                    w.b(b'\n');
                }
            } else {
                let kind = view.block_kind(block);
                let params = view.params(block);
                if kind.is_landing() {
                    let lp_clause = match kind {
                        BlockKind::Cleanup => "cleanup",
                        BlockKind::Catch => "catch ptr null",
                        BlockKind::Terminate => "filter [0 x ptr] zeroinitializer",
                        _ => "cleanup",
                    };
                    w.s("  %lp").u32(b as u32).s(" = landingpad { ptr, i32 } ").s(lp_clause).b(b'\n');
                    if !params.is_empty() {
                        w.s("  %v").u32(params.start as u32).s(" = extractvalue { ptr, i32 } %lp").u32(b as u32).s(", 0\n");
                    }
                } else {
                    let incomings = &self.phi_incomings[b];
                    for (p_pos, p_inst) in params.enumerate() {
                        let p_ty = Ty(view.tys[p_inst]);
                        if incomings.is_empty() {
                            w.s("  %v").u32(p_inst as u32).s(" = select i1 true, ");
                            write_ty(&mut w, view, p_ty);
                            w.s(" undef, ");
                            write_ty(&mut w, view, p_ty);
                            w.s(" undef\n");
                        } else {
                            w.s("  %v").u32(p_inst as u32).s(" = phi ");
                            write_ty(&mut w, view, p_ty);
                            for (e_idx, inc) in incomings.iter().enumerate() {
                                if e_idx > 0 {
                                    w.b(b',');
                                }
                                let arg = inc.args[p_pos];
                                w.s(" [ %v").u32(arg.0).s(", %").s(inc.pred_label.as_str()).s(" ]");
                            }
                            w.b(b'\n');
                        }
                    }
                }
            }
            let (start, end) = self.block_ranges[b];
            w.0.extend_from_slice(&self.block_bodies[start..end]);
        }

        // Edge-split trampolines and cold trap blocks.
        w.0.extend_from_slice(self.trampolines.as_slice());
        w.0.extend_from_slice(self.cold_traps.as_slice());
        w.s("}\n\n");

        // 5. Attribute group `#0`.
        w.s("attributes #0 = {");
        if fn_attrs.0 & FnAttrs::NORETURN != 0 {
            w.s(" noreturn");
        }
        if fn_attrs.0 & FnAttrs::NOUNWIND != 0 || machine.arch.is_gpu() {
            w.s(" nounwind");
        } else {
            w.s(" uwtable(sync)");
        }
        if fn_attrs.0 & FnAttrs::GPU_CONVERGENT != 0 {
            w.s(" convergent");
        }
        if fn_attrs.0 & FnAttrs::COLD != 0 {
            w.s(" cold");
        }
        if fn_attrs.0 & FnAttrs::OPT_SIZE != 0 {
            w.s(" optsize");
        }
        if fn_attrs.0 & FnAttrs::OPT_NONE != 0 {
            w.s(" optnone noinline");
        }
        if fn_attrs.0 & FnAttrs::NAKED != 0 {
            w.s(" naked");
        } else if !machine.arch.is_gpu() {
            w.s(" \"frame-pointer\"=\"all\"");
        }
        match fn_attrs.inline() {
            Inline::None => {}
            Inline::Hint => {
                w.s(" inlinehint");
            }
            Inline::Always => {
                w.s(" alwaysinline");
            }
            Inline::Never => {
                if fn_attrs.0 & FnAttrs::OPT_NONE == 0 {
                    w.s(" noinline");
                }
            }
        }
        if !self.input.cpu.is_empty() {
            w.s(" \"target-cpu\"=");
            w.escaped_llvm_str(self.input.cpu.as_bytes());
        }
        if !fn_features.is_empty() {
            w.s(" \"target-features\"=");
            w.escaped_llvm_str(fn_features.as_bytes());
        }
        w.s(" }\n");

        // 6. Metadata nodes.
        for (i, md) in self.metadata.iter().enumerate() {
            w.b(b'!').u32(i as u32).s(" = ").s(md.as_str()).b(b'\n');
        }
        Ok(())
    }

    fn emit_data_global(&self, w: &mut IrBuf<'_, 'a>, row: u32) {
        let view = self.view;
        let rec = view.datas[row as usize];
        let bytes = view.data_bytes_of(DataId(row));
        let relocs = view.data_relocs_of(DataId(row));
        let has_positions = !view.data_positions_of(DataId(row)).is_empty();
        let align = 1u64 << rec.align.min(12);

        w.s("@__bz_d").u32(row).s(" = private ");
        if !has_positions {
            w.s("unnamed_addr ");
        }
        w.s("constant ");

        if relocs.is_empty() {
            w.b(b'[').u32(bytes.len() as u32).s(" x i8] c");
            w.escaped_llvm_str(bytes);
            w.s(", align ").u64(align).b(b'\n');
            return;
        }

        // Packed struct interleaving raw byte slices and 8-byte relocated pointer fields.
        // Relocations are sorted by offset in verified LIR.
        let mut sorted: AVec<'a, blaze_lir::func::DataRelocRec> = Vec::from_slice_in(relocs, self.alloc);
        sorted.sort_unstable_by_key(|r| r.offset);

        w.s("<{ ");
        let mut cursor = 0usize;
        let mut first = true;
        for r in sorted.iter() {
            let off = r.offset as usize;
            if off > cursor {
                if !first {
                    w.s(", ");
                }
                first = false;
                w.b(b'[').u32((off - cursor) as u32).s(" x i8] c");
                w.escaped_llvm_str(&bytes[cursor..off]);
            }
            if !first {
                w.s(", ");
            }
            first = false;
            let ref_rec = view.reference(RefId(r.target));
            let kind = RefKind::from_word(ref_rec.kind).unwrap_or(RefKind::Data);
            let sym = self.sym_for_ref(kind, ref_rec.place);
            if r.addend == 0 {
                w.s("ptr @").s(sym.as_str());
            } else {
                w.s("ptr getelementptr (i8, ptr @").s(sym.as_str()).s(", i64 ").i64(r.addend).b(b')');
            }
            cursor = off.saturating_add(8);
        }
        if cursor < bytes.len() {
            if !first {
                w.s(", ");
            }
            w.b(b'[').u32((bytes.len() - cursor) as u32).s(" x i8] c");
            w.escaped_llvm_str(&bytes[cursor..]);
        }
        w.s(" }>, align ").u64(align).b(b'\n');
    }

    fn into_map(self) -> LowerMap<'a> {
        let mut offered = Vec::with_capacity_in(self.input.offer.len(), self.alloc);
        for item in self.input.offer {
            offered.push(OfferedMeta {
                instance: item.instance,
                code: item.code,
                symbol: String::from_str_in(item.symbol, self.alloc),
            });
        }
        let callee_facts = Vec::from_slice_in(self.input.callee_facts, self.alloc);
        let trap_sources = Vec::from_slice_in(self.input.trap_sources, self.alloc);
        LowerMap {
            root_symbol: ROOT_SYMBOL,
            bindings: self.bindings,
            offered,
            callee_facts,
            data_positions: self.data_positions,
            trap_sources,
        }
    }
}

#[derive(Clone, Copy)]
enum CallCallee {
    Direct(RefId),
    Indirect(Value),
}

#[derive(Clone, Copy)]
enum CallMode {
    Normal,
    MustTail,
    Invoke { normal: Block, unwind: Block },
}

// -------------------------------------------------------------------------------------------------
// Pure formatting / mapping helpers.

fn conv_llvm(conv_byte: u8, arch: Arch, inst: Option<u32>) -> Result<&'static str, LowerError> {
    match (Conv::from_byte(conv_byte), arch) {
        (Some(Conv::C), _) => Ok("ccc"),
        (Some(Conv::SysV64), _) => Ok("x86_64_sysvcc"),
        (Some(Conv::Win64), _) => Ok("win64cc"),
        (Some(Conv::Aapcs), _) => Ok("arm_aapcscc"),
        (Some(Conv::PreserveMost), _) => Ok("preserve_mostcc"),
        (Some(Conv::GpuKernel), Arch::Nvptx64) => Ok("ptx_kernel"),
        (Some(Conv::GpuKernel), Arch::Amdgpu) => Ok("amdgpu_kernel"),
        (Some(Conv::GpuDevice), Arch::Nvptx64) => Ok("ptx_device"),
        (Some(Conv::GpuDevice), Arch::Amdgpu) => Ok("ccc"),
        (Some(Conv::GpuVertex), Arch::Amdgpu) => Ok("amdgpu_vs"),
        (Some(Conv::GpuFragment), Arch::Amdgpu) => Ok("amdgpu_ps"),
        (Some(c), _) => Err(LowerError::UnsupportedConv { inst, conv: c }),
        (None, _) => Err(LowerError::UnsupportedConv { inst, conv: Conv::C }),
    }
}

fn write_llvm_ptr_as(w: &mut IrBuf<'_, '_>, addr_space: u32) {
    if addr_space == 0 {
        w.s("ptr");
    } else {
        w.s("ptr addrspace(").u32(addr_space).b(b')');
    }
}

fn write_scalar(w: &mut IrBuf<'_, '_>, s: Scalar) {
    match s {
        Scalar::None => w.s("void"),
        Scalar::I1 => w.s("i1"),
        Scalar::I8 => w.s("i8"),
        Scalar::I16 => w.s("i16"),
        Scalar::I32 => w.s("i32"),
        Scalar::I64 => w.s("i64"),
        Scalar::I128 => w.s("i128"),
        Scalar::F16 => w.s("half"),
        Scalar::F32 => w.s("float"),
        Scalar::F64 => w.s("double"),
        Scalar::F128 => w.s("fp128"),
        Scalar::Ptr | Scalar::Tex2d | Scalar::Sampler | Scalar::Tlas => w.s("ptr"),
    };
}

fn write_ty(w: &mut IrBuf<'_, '_>, view: View<'_>, ty: Ty) {
    match ty.form() {
        Form::Scalar => {
            if ty.elem() == Scalar::Ptr {
                write_llvm_ptr_as(w, llvm_addr_space(ty.addr_space()));
            } else {
                write_scalar(w, ty.elem());
            }
        }
        Form::Vector => {
            w.b(b'<').u32(ty.lanes()).s(" x ");
            if ty.elem() == Scalar::Ptr {
                write_llvm_ptr_as(w, llvm_addr_space(ty.addr_space()));
            } else {
                write_scalar(w, ty.elem());
            }
            w.b(b'>');
        }
        Form::Scalable => {
            w.s("<vscale x ").u32(ty.lanes()).s(" x ");
            if ty.elem() == Scalar::Ptr {
                write_llvm_ptr_as(w, llvm_addr_space(ty.addr_space()));
            } else {
                write_scalar(w, ty.elem());
            }
            w.b(b'>');
        }
        Form::Compound => {
            w.s("{ ");
            let members = view.members(ty);
            for (i, &m) in members.iter().enumerate() {
                if i > 0 {
                    w.s(", ");
                }
                write_ty(w, view, Ty(m));
            }
            w.s(" }");
        }
    }
}

fn write_ret_ty(w: &mut IrBuf<'_, '_>, view: View<'_>, sig: Sig<'_>) {
    match sig.rets.len() {
        0 => {
            w.s("void");
        }
        1 => write_ty(w, view, Ty(sig.rets[0].ty)),
        _ => {
            w.s("{ ");
            for (i, r) in sig.rets.iter().enumerate() {
                if i > 0 {
                    w.s(", ");
                }
                write_ty(w, view, Ty(r.ty));
            }
            w.s(" }");
        }
    }
}

fn write_mangled_ty(w: &mut IrBuf<'_, '_>, ty: Ty) {
    match ty.form() {
        Form::Scalar => write_mangled_scalar(w, ty.elem()),
        Form::Vector => {
            w.b(b'v').u32(ty.lanes());
            write_mangled_scalar(w, ty.elem());
        }
        Form::Scalable => {
            w.s("nxv").u32(ty.lanes());
            write_mangled_scalar(w, ty.elem());
        }
        Form::Compound => {}
    }
}

fn write_mangled_scalar(w: &mut IrBuf<'_, '_>, s: Scalar) {
    match s {
        Scalar::None => w.s("void"),
        Scalar::I1 => w.s("i1"),
        Scalar::I8 => w.s("i8"),
        Scalar::I16 => w.s("i16"),
        Scalar::I32 => w.s("i32"),
        Scalar::I64 => w.s("i64"),
        Scalar::I128 => w.s("i128"),
        Scalar::F16 => w.s("f16"),
        Scalar::F32 => w.s("f32"),
        Scalar::F64 => w.s("f64"),
        Scalar::F128 => w.s("f128"),
        Scalar::Ptr | Scalar::Tex2d | Scalar::Sampler | Scalar::Tlas => w.s("p0"),
    };
}

fn write_param_attrs(w: &mut IrBuf<'_, '_>, view: View<'_>, param: &ParamRec, is_ret: bool) {
    let ty = Ty(param.ty);
    match Ext::from_byte(param.ext) {
        Some(Ext::Zext) => {
            w.s("zeroext ");
        }
        Some(Ext::Sext) => {
            w.s("signext ");
        }
        _ => {}
    }
    let facts = view.facts(param);
    if !is_ret {
        match ParamKind::from_byte(param.kind) {
            Some(ParamKind::Sret) => {
                let sz = facts.map_or(0, |f| f.size);
                w.s("sret([").u32(sz).s(" x i8]) ");
            }
            Some(ParamKind::Byval) => {
                let sz = facts.map_or(0, |f| f.size);
                w.s("byval([").u32(sz).s(" x i8]) ");
            }
            _ => {}
        }
    }
    if let Some(f) = facts {
        if f.bits & blaze_lir::func::ParamFactsRec::NOUNDEF != 0 {
            w.s("noundef ");
        }
        if ty == Ty::PTR {
            if f.bits & blaze_lir::func::ParamFactsRec::NONNULL != 0 {
                w.s("nonnull ");
            }
            if f.bits & blaze_lir::func::ParamFactsRec::NOALIAS != 0 {
                w.s("noalias ");
            }
            if !is_ret {
                if f.bits & blaze_lir::func::ParamFactsRec::READONLY != 0 {
                    w.s("readonly ");
                }
                if f.bits & blaze_lir::func::ParamFactsRec::CAPTURES_NONE != 0 {
                    w.s("captures(none) ");
                }
                if f.bits & blaze_lir::func::ParamFactsRec::WRITABLE != 0 {
                    w.s("writable ");
                }
                if f.bits & blaze_lir::func::ParamFactsRec::DEAD_ON_UNWIND != 0 {
                    w.s("dead_on_unwind ");
                }
            }
            if f.deref > 0 {
                if f.bits & blaze_lir::func::ParamFactsRec::DEREF_OR_NULL != 0 {
                    w.s("dereferenceable_or_null(").u64(f.deref).s(") ");
                } else {
                    w.s("dereferenceable(").u64(f.deref).s(") ");
                }
            }
            if f.align > 0 {
                w.s("align ").u64(1u64 << u32::from(f.align)).b(b' ');
            }
        }
        if ty.is_int() && ty.is_scalar() {
            if let Some(r) = view.range(f.range) {
                write_param_range(w, ty, r.start, r.end);
            }
        }
    }
}

fn write_param_range(w: &mut IrBuf<'_, '_>, ty: Ty, start: u128, end: u128) {
    let bits = ty.elem().bits(64);
    let mask = bitmask_u128(bits);
    let lo = start & mask;
    let hi = end.wrapping_add(1) & mask;
    if lo == hi {
        return; // Full range: omit (LLVM rejects empty/full range attribute).
    }
    w.s("range(");
    write_scalar(w, ty.elem());
    w.b(b' ').u128(lo).s(", ").u128(hi).s(") ");
}

fn format_range_md<'a>(ty: Ty, start: u128, end: u128, alloc: Alloc<'a>) -> Option<AString<'a>> {
    let bits = ty.elem().bits(64);
    let mask = bitmask_u128(bits);
    let lo = start & mask;
    let hi = end.wrapping_add(1) & mask;
    if lo == hi {
        return None;
    }
    let mut bytes = Vec::new_in(alloc);
    let mut w = IrBuf(&mut bytes);
    w.s("!{");
    if lo < hi {
        write_scalar(&mut w, ty.elem());
        w.b(b' ').u128(lo).s(", ");
        write_scalar(&mut w, ty.elem());
        w.b(b' ').u128(hi);
    } else if hi == 0 {
        // `[lo, 0)` is a single wrapping interval representing `lo..=MAX`.
        write_scalar(&mut w, ty.elem());
        w.b(b' ').u128(lo).s(", ");
        write_scalar(&mut w, ty.elem());
        w.s(" 0");
    } else {
        // Wrapping range `[0, hi)` U `[lo, 0)`.
        write_scalar(&mut w, ty.elem());
        w.s(" 0, ");
        write_scalar(&mut w, ty.elem());
        w.b(b' ').u128(hi).s(", ");
        write_scalar(&mut w, ty.elem());
        w.b(b' ').u128(lo).s(", ");
        write_scalar(&mut w, ty.elem());
        w.s(" 0");
    }
    w.b(b'}');
    String::from_utf8(bytes).ok()
}

fn write_fmf(w: &mut IrBuf<'_, '_>, flags: Flags) {
    if flags.contains(Flags::NNAN) {
        w.s(" nnan");
    }
    if flags.contains(Flags::NINF) {
        w.s(" ninf");
    }
    if flags.contains(Flags::NSZ) {
        w.s(" nsz");
    }
    if flags.contains(Flags::ARCP) {
        w.s(" arcp");
    }
    if flags.contains(Flags::CONTRACT) {
        w.s(" contract");
    }
    if flags.contains(Flags::AFN) {
        w.s(" afn");
    }
    if flags.contains(Flags::REASSOC) {
        w.s(" reassoc");
    }
}

fn write_ptr_ref(w: &mut IrBuf<'_, '_>, base: Value, offset_tmp: Option<u32>) {
    match offset_tmp {
        Some(t) => w.s("%t").u32(t),
        None => w.s("%v").u32(base.0),
    };
}

fn write_zero(w: &mut IrBuf<'_, '_>, ty: Ty) {
    match ty.form() {
        Form::Scalar => match ty.elem() {
            Scalar::Ptr => w.s("null"),
            Scalar::F16 | Scalar::F32 | Scalar::F64 | Scalar::F128 => w.s("0.0"),
            _ => w.s("0"),
        },
        Form::Vector | Form::Scalable | Form::Compound => w.s("zeroinitializer"),
    };
}

fn write_all_ones(w: &mut IrBuf<'_, '_>, ty: Ty) {
    match ty.form() {
        Form::Scalar => {
            w.s("-1");
        }
        Form::Vector => {
            w.b(b'<');
            for lane in 0..ty.lanes() {
                if lane > 0 {
                    w.s(", ");
                }
                write_scalar(w, ty.elem());
                w.s(" -1");
            }
            w.b(b'>');
        }
        Form::Scalable => {
            w.s("splat (");
            write_scalar(w, ty.elem());
            w.s(" -1)");
        }
        Form::Compound => {}
    }
}

fn write_signed_min(w: &mut IrBuf<'_, '_>, ty: Ty) {
    let bits = ty.elem().bits(64);
    let min_val: i128 = match bits {
        1 => -1,
        8 => i128::from(i8::MIN),
        16 => i128::from(i16::MIN),
        32 => i128::from(i32::MIN),
        64 => i128::from(i64::MIN),
        _ => i128::MIN,
    };
    match ty.form() {
        Form::Scalar => {
            w.i128(min_val);
        }
        Form::Vector => {
            w.b(b'<');
            for lane in 0..ty.lanes() {
                if lane > 0 {
                    w.s(", ");
                }
                write_scalar(w, ty.elem());
                w.b(b' ').i128(min_val);
            }
            w.b(b'>');
        }
        Form::Scalable => {
            w.s("splat (");
            write_scalar(w, ty.elem());
            w.b(b' ').i128(min_val).b(b')');
        }
        Form::Compound => {}
    }
}

fn write_splat_u64(w: &mut IrBuf<'_, '_>, ty: Ty, val: u64) {
    match ty.form() {
        Form::Scalar => {
            w.u64(val);
        }
        Form::Vector => {
            w.b(b'<');
            for lane in 0..ty.lanes() {
                if lane > 0 {
                    w.s(", ");
                }
                write_scalar(w, ty.elem());
                w.b(b' ').u64(val);
            }
            w.b(b'>');
        }
        Form::Scalable => {
            w.s("splat (");
            write_scalar(w, ty.elem());
            w.b(b' ').u64(val).b(b')');
        }
        Form::Compound => {}
    }
}

fn sign_extend_iconst(ty: Ty, raw: u32) -> i128 {
    match ty.elem() {
        Scalar::I1 => i128::from(raw & 1),
        Scalar::I8 => i128::from(raw as u8),
        Scalar::I16 => i128::from(raw as u16),
        Scalar::I32 => i128::from(raw),
        Scalar::I64 | Scalar::I128 => i128::from(raw as i32),
        _ => i128::from(raw),
    }
}

fn write_int_const(w: &mut IrBuf<'_, '_>, ty: Ty, val: i128) {
    if ty.elem() == Scalar::I1 {
        w.s(if (val & 1) != 0 { "true" } else { "false" });
    } else {
        w.i128(val);
    }
}

fn write_int_const_u128(w: &mut IrBuf<'_, '_>, ty: Ty, bits: u128) {
    if ty.elem() == Scalar::I1 {
        w.s(if (bits & 1) != 0 { "true" } else { "false" });
    } else {
        w.u128(bits & bitmask_u128(ty.elem().bits(64)));
    }
}

fn bitmask_u128(bits: u32) -> u128 {
    if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 }
}

fn words_to_u128(words: &[u32]) -> u128 {
    let mut out = 0u128;
    for (i, &word) in words.iter().take(4).enumerate() {
        out |= u128::from(word) << (32 * i);
    }
    out
}

fn extract_bits_le(words: &[u32], bit_off: usize, bit_width: usize) -> u128 {
    let mut out = 0u128;
    for b in 0..bit_width {
        let idx = bit_off + b;
        let word = words.get(idx / 32).copied().unwrap_or(0);
        if (word >> (idx % 32)) & 1 != 0 {
            out |= 1u128 << b;
        }
    }
    out
}

fn natural_align(ty: Ty) -> u64 {
    let bytes = ty.bits(64).div_ceil(8).max(1);
    u64::from(bytes.next_power_of_two())
}

const fn llvm_ordering(ord: Ordering) -> &'static str {
    match ord {
        Ordering::Relaxed => "monotonic",
        Ordering::Acquire => "acquire",
        Ordering::Release => "release",
        Ordering::AcqRel => "acq_rel",
        Ordering::SeqCst => "seq_cst",
    }
}

const fn llvm_rmw(op: AtomicRmw) -> &'static str {
    match op {
        AtomicRmw::Xchg => "xchg",
        AtomicRmw::Add => "add",
        AtomicRmw::Sub => "sub",
        AtomicRmw::And => "and",
        AtomicRmw::Nand => "nand",
        AtomicRmw::Or => "or",
        AtomicRmw::Xor => "xor",
        AtomicRmw::Max => "max",
        AtomicRmw::Min => "min",
        AtomicRmw::Umax => "umax",
        AtomicRmw::Umin => "umin",
    }
}

fn asm_constraint_in<'a>(reg: &str, is_class: bool, arch: Arch, alloc: Alloc<'a>) -> AString<'a> {
    if !is_class {
        let mut bytes = Vec::with_capacity_in(reg.len() + 2, alloc);
        bytes.push(b'{');
        bytes.extend_from_slice(reg.as_bytes());
        bytes.push(b'}');
        return String::from_utf8(bytes).unwrap_or_else(|_| String::new_in(alloc));
    }
    let code = match (arch, reg) {
        (Arch::Arm64, "reg") => "r",
        (Arch::Arm64, "vreg") => "w",
        (Arch::Arm64, "vreg_low16") => "x",
        (Arch::Arm64, "preg") => "Upl",
        (Arch::X86_64, "reg") => "r",
        (Arch::X86_64, "reg_abcd") => "Q",
        (Arch::X86_64, "reg_byte") => "q",
        (Arch::X86_64, "xmm_reg" | "ymm_reg") => "x",
        (Arch::X86_64, "zmm_reg") => "v",
        (Arch::X86_64, "kreg") => "Yk",
        (Arch::X86_64, "x87_reg") => "t",
        _ => "r",
    };
    String::from_str_in(code, alloc)
}
