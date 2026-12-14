//! Headerless flat position-independent image exporter (`blaze_export::flat_pic`).
//!
//! Links a closed set of `bzcode10` code records and read-only data into one raw, self-contained
//! executable byte image suitable for anonymous `mmap(RW -> RX)` loaders (FFM, JIT, enclaves,
//! bare-metal, unikernels):
//! - Unconditional 16-byte entry stub at byte offset `0x0` branching directly to `laid.entry`
//!   (zero ELF/Mach-O/PE headers, zero symbols).
//! - All internal function calls resolved to direct PC-relative branches (`bl` / `call rel32`).
//! - All read-only data placed in a 4 KiB-aligned tail region reachable via PC-relative
//!   addressing (`adrp; add` / `rip`-relative).
//! - Optional caller-supplied `function_order: Option<&[Symbol]>` feeds deterministic hot-function
//!   priority order into `.text` layout (including `entry`, since offset `0x0` branches to
//!   `entry_off`).
//! - Refuses cross-architecture records, external C imports (`Space::Outside` /
//!   `Space::WeakOutside`), writable/zeroed statics, runtime fixup words, TLS, or an ELF magic
//!   prefix (`\x7fELF`) with a typed [`FlatPicError`].

use blaze_code::a64;
use blaze_code::record::{Space, Symbol};
use blaze_own::{AVec, Alloc, DropWith, LinearGuard, cap::Vec as CapVec};
use blaze_text::adapt::PutDisplay;
use blaze_text::{Put, Show, Writes};

use crate::error::ExportError;
use crate::input::{Data, DataPlace, Platform, Profile, RecordFunction};
use crate::layout::{InitPlan, Member, Plan, lay_out_with_tls_par};
use crate::par::{ExportLinkTimes, SequentialExportRunner, usize_to_u64};

/// 4 KiB page alignment for flat-PIC `rodata` placement (matches Linux `mmap` page granularity
/// on both x86-64 and 4K/64K AArch64 hosts so `adrp` page-relative deltas remain exact).
pub const FLAT_PIC_PAGE: u64 = 0x1000;
/// 16-byte unconditional entry branch stub at image offset `0x0`, branching directly to `entry_off`.
pub const ENTRY_STUB_LEN: u64 = 16;

/// Metadata returned by [`export_flat_pic`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct FlatPicExported {
    pub arch: FlatPicArch,
    pub functions: u32,
    pub entry_off: u64,
    pub code_len: u64,
    pub rodata_at: u64,
    pub rodata_len: u64,
    pub total_len: u64,
}

impl Show for FlatPicExported {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("flat_pic(")
            .show(&self.arch)
            .str(", functions=")
            .int(self.functions)
            .str(", entry=0x")
            .hex(self.entry_off)
            .str(", code=")
            .int(self.code_len)
            .str(", rodata=0x")
            .hex(self.rodata_at)
            .str("+")
            .int(self.rodata_len)
            .str(", total=")
            .int(self.total_len)
            .byte(b')');
    }
}

/// Target architecture for a headerless flat-PIC image.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FlatPicArch {
    LinuxAarch64,
    LinuxX86_64,
}

impl FlatPicArch {
    pub const fn is_x86_64(self) -> bool {
        matches!(self, Self::LinuxX86_64)
    }

    pub const fn platform(self) -> Platform {
        match self {
            Self::LinuxAarch64 => Platform::LinuxArm64,
            Self::LinuxX86_64 => Platform::LinuxX86_64,
        }
    }
}

impl Show for FlatPicArch {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str(match self {
            Self::LinuxAarch64 => "linux-aarch64",
            Self::LinuxX86_64 => "linux-x86_64",
        });
    }
}

/// Typed refusal from [`export_flat_pic`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FlatPicError {
    Export(ExportError),
    MissingEntry { symbol: Symbol },
    ArchMismatch { symbol: Symbol },
    EntryBeforeStub { actual: u64 },
    StubOutOfReach(a64::OutOfReach),
    ExternalImports { count: usize },
    RuntimeFixups { count: usize },
    WritableOrZeroData { data_len: usize, zero_len: u64 },
    UnsupportedDataPlace { place: DataPlace },
    TlsNotAllowed,
    EmptyImage,
    ElfHeaderPrefix,
    SizeOverflow,
}

impl Show for FlatPicError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Export(e) => {
                out.str("flat_pic layout error: ").put_display(e);
            }
            Self::MissingEntry { symbol } => {
                out.str("flat_pic entry symbol ")
                    .put_display(symbol)
                    .str(" not present in functions");
            }
            Self::ArchMismatch { symbol } => {
                out.str("flat_pic function ")
                    .put_display(symbol)
                    .str(" record architecture does not match target");
            }
            Self::EntryBeforeStub { actual } => {
                out.str("flat_pic entry placed at 0x")
                    .hex(*actual)
                    .str(", expected >= 0x")
                    .hex(ENTRY_STUB_LEN);
            }
            Self::StubOutOfReach(err) => {
                out.str("flat_pic entry stub out of reach: ").put_display(err);
            }
            Self::ExternalImports { count } => {
                out.str("flat_pic forbids external imports (found ")
                    .int(*count)
                    .byte(b')');
            }
            Self::RuntimeFixups { count } => {
                out.str("flat_pic forbids runtime address fixups (found ")
                    .int(*count)
                    .byte(b')');
            }
            Self::WritableOrZeroData { data_len, zero_len } => {
                out.str("flat_pic forbids writable/bss data (data=")
                    .int(*data_len)
                    .str(", zero=")
                    .int(*zero_len)
                    .byte(b')');
            }
            Self::UnsupportedDataPlace { place } => {
                out.str("flat_pic allows only ReadOnly data, got ");
                match place {
                    DataPlace::ReadOnly => {
                        out.str("ReadOnly");
                    }
                    DataPlace::Writable => {
                        out.str("Writable");
                    }
                    DataPlace::Zeroed { len } => {
                        out.str("Zeroed(").int(*len).byte(b')');
                    }
                }
            }
            Self::TlsNotAllowed => {
                out.str("flat_pic forbids thread-local statics");
            }
            Self::EmptyImage => {
                out.str("flat_pic image has zero code bytes");
            }
            Self::ElfHeaderPrefix => {
                out.str("flat_pic image begins with ELF magic");
            }
            Self::SizeOverflow => {
                out.str("flat_pic image size overflow");
            }
        }
    }
}

/// Links `functions` and read-only `data` into a headerless flat-PIC image in `out`,
/// placing an unconditional branch to `entry` at byte offset `0x0`.
///
/// When `function_order` is `Some(order)`, listed symbols are prioritized first in the
/// deterministic layout profile (unknown symbols are ignored and duplicates keep their first
/// position; remaining functions follow in canonical sorted symbol order). When `None`, functions
/// are prioritized in canonical sorted symbol order for byte-identical output.
pub fn export_flat_pic<'a>(
    functions: &[RecordFunction<'_>],
    data: &[Data<'_>],
    entry: Symbol,
    arch: FlatPicArch,
    function_order: Option<&[Symbol]>,
    out: &mut AVec<'a, u8>,
    alloc: Alloc<'a>,
) -> Result<FlatPicExported, FlatPicError> {
    let mut found_entry = false;
    for f in functions {
        if f.record.is_x86_64() != arch.is_x86_64() {
            return Err(FlatPicError::ArchMismatch { symbol: f.symbol });
        }
        if f.symbol == entry {
            found_entry = true;
        }
    }
    if !found_entry {
        return Err(FlatPicError::MissingEntry { symbol: entry });
    }
    for datum in data {
        if datum.target.space == Space::Tls {
            return Err(FlatPicError::TlsNotAllowed);
        }
        if datum.place != DataPlace::ReadOnly {
            return Err(FlatPicError::UnsupportedDataPlace { place: datum.place });
        }
    }

    with alloc = alloc {
        let mut members = LinearGuard::new(
            CapVec::<Member<'_>>::with_capacity(functions.len()),
            move |v| v.drop_with(alloc),
        );
        let mut canonical = LinearGuard::new(
            CapVec::<Symbol>::with_capacity(functions.len()),
            move |v| v.drop_with(alloc),
        );
        for f in functions {
            members.push(Member { symbol: f.symbol, record: f.record, tier: Some(f.tier) });
            canonical.push(f.symbol);
        }
        canonical.sort_unstable();

        let mut hot_order = LinearGuard::new(
            CapVec::<Symbol>::with_capacity(functions.len()),
            move |v| v.drop_with(alloc),
        );
        if let Some(order) = function_order {
            let mut seen = LinearGuard::new(
                CapVec::<bool>::from_elem(false, canonical.len()),
                move |v| v.drop_with(alloc),
            );
            for &sym in order {
                if let Ok(idx) = canonical.as_slice().binary_search(&sym)
                    && let Some(slot) = seen.get_mut(idx)
                    && !*slot
                {
                    *slot = true;
                    hot_order.push(sym);
                }
            }
            for (idx, &sym) in canonical.as_slice().iter().enumerate() {
                if seen.get(idx).copied() == Some(false) {
                    hot_order.push(sym);
                }
            }
        } else {
            for &sym in canonical.as_slice() {
                hot_order.push(sym);
            }
        }

        let profile = Profile { digest: [0u8; 32], hot: hot_order.as_slice() };
        let plan = Plan { page: FLAT_PIC_PAGE, text_at: ENTRY_STUB_LEN, const_head: 0 };
        let init_plan = InitPlan { platform: arch.platform(), ..InitPlan::default() };
        let mut times = ExportLinkTimes::default();

        let laid = lay_out_with_tls_par(
            members.as_slice(),
            data,
            entry,
            Some(profile),
            plan,
            0,
            None,
            init_plan,
            arch.is_x86_64(),
            &SequentialExportRunner,
            &mut times,
        )
        .map_err(|e| match e {
            ExportError::NoTlsRuntime { .. }
            | ExportError::TlsAddress { .. }
            | ExportError::DataTlsTarget { .. } => FlatPicError::TlsNotAllowed,
            other => FlatPicError::Export(other),
        })?;
        let laid = LinearGuard::new(laid, move |l| with alloc = alloc { l.free() });

        if !laid.imports.is_empty() {
            return Err(FlatPicError::ExternalImports { count: laid.imports.len() });
        }
        if !laid.fixups.is_empty() {
            return Err(FlatPicError::RuntimeFixups { count: laid.fixups.len() });
        }
        if !laid.data.is_empty() || laid.zero_len != 0 {
            return Err(FlatPicError::WritableOrZeroData {
                data_len: laid.data.len(),
                zero_len: laid.zero_len,
            });
        }
        if laid.text.is_empty() {
            return Err(FlatPicError::EmptyImage);
        }

        let text_len = usize_to_u64(laid.text.len());
        let code_len = ENTRY_STUB_LEN.checked_add(text_len).ok_or(FlatPicError::SizeOverflow)?;
        if laid.text_at != ENTRY_STUB_LEN || laid.entry < ENTRY_STUB_LEN {
            return Err(FlatPicError::EntryBeforeStub { actual: laid.entry });
        }
        if laid.entry >= code_len {
            return Err(FlatPicError::SizeOverflow);
        }

        let rodata_len = usize_to_u64(laid.konst.len());
        let (rodata_at, rodata_pad, total_len) = if rodata_len == 0 {
            (code_len, 0usize, code_len)
        } else {
            if (laid.const_at % FLAT_PIC_PAGE) != 0 {
                return Err(FlatPicError::SizeOverflow);
            }
            let pad_u64 = laid.const_at.checked_sub(code_len).ok_or(FlatPicError::SizeOverflow)?;
            let pad = u64_to_usize_checked(pad_u64).ok_or(FlatPicError::SizeOverflow)?;
            let total = laid.const_at.checked_add(rodata_len).ok_or(FlatPicError::SizeOverflow)?;
            (laid.const_at, pad, total)
        };
        let total_usize = u64_to_usize_checked(total_len).ok_or(FlatPicError::SizeOverflow)?;
        let fn_count = usize_to_u32_checked(laid.placed.len()).ok_or(FlatPicError::SizeOverflow)?;

        let stub = encode_entry_stub(arch, laid.entry)?;
        if stub.starts_with(b"\x7fELF") {
            return Err(FlatPicError::ElfHeaderPrefix);
        }

        out.clear();
        out.reserve_exact(total_usize);
        out.extend_from_slice(&stub);
        out.extend_from_slice(laid.text.as_slice());
        if rodata_len > 0 {
            let padded_len = out.len().checked_add(rodata_pad).ok_or(FlatPicError::SizeOverflow)?;
            out.resize(padded_len, 0);
            out.extend_from_slice(laid.konst.as_slice());
        }

        if out.as_slice().starts_with(b"\x7fELF") {
            out.clear();
            return Err(FlatPicError::ElfHeaderPrefix);
        }
        if out.len() != total_usize {
            out.clear();
            return Err(FlatPicError::SizeOverflow);
        }

        Ok(FlatPicExported {
            arch,
            functions: fn_count,
            entry_off: laid.entry,
            code_len,
            rodata_at,
            rodata_len,
            total_len,
        })
    }
}

fn u64_to_usize_checked(v: u64) -> Option<usize> {
    if v > usize_to_u64(usize::MAX) {
        None
    } else {
        let mut out = [0u8; core::mem::size_of::<usize>()];
        let src = v.to_le_bytes();
        let copy_len = out.len().min(src.len());
        if let (Some(dst), Some(bytes)) = (out.get_mut(..copy_len), src.get(..copy_len)) {
            dst.copy_from_slice(bytes);
        }
        Some(usize::from_le_bytes(out))
    }
}

fn usize_to_u32_checked(v: usize) -> Option<u32> {
    let v64 = usize_to_u64(v);
    if v64 > u64::from(u32::MAX) {
        None
    } else {
        let [b0, b1, b2, b3, ..] = v64.to_le_bytes();
        Some(u32::from_le_bytes([b0, b1, b2, b3]))
    }
}

fn u64_to_i32_checked(v: u64) -> Option<i32> {
    if v > u64::from(i32::MAX.cast_unsigned()) {
        None
    } else {
        let [b0, b1, b2, b3, ..] = v.to_le_bytes();
        Some(i32::from_le_bytes([b0, b1, b2, b3]))
    }
}

/// Encodes the 16-byte unconditional entry branch stub at image offset `0x0` jumping to `entry_off`,
/// padded with architecture trap instructions (`brk #0` on AArch64, `int3` on x86-64).
fn encode_entry_stub(arch: FlatPicArch, entry_off: u64) -> Result<[u8; 16], FlatPicError> {
    if entry_off < ENTRY_STUB_LEN {
        return Err(FlatPicError::EntryBeforeStub { actual: entry_off });
    }
    let mut stub = [0u8; 16];
    match arch {
        FlatPicArch::LinuxAarch64 => {
            let b_insn = a64::b(0, entry_off).map_err(FlatPicError::StubOutOfReach)?;
            let brk0 = a64::brk(0).to_le_bytes();
            stub[0..4].copy_from_slice(&b_insn.to_le_bytes());
            stub[4..8].copy_from_slice(&brk0);
            stub[8..12].copy_from_slice(&brk0);
            stub[12..16].copy_from_slice(&brk0);
        }
        FlatPicArch::LinuxX86_64 => {
            let disp_u64 = entry_off.checked_sub(5).ok_or(FlatPicError::SizeOverflow)?;
            let disp = u64_to_i32_checked(disp_u64).ok_or(FlatPicError::StubOutOfReach(
                a64::OutOfReach { what: "jmp rel32 (2 GiB)", from: 0, to: entry_off },
            ))?;
            stub[0] = 0xE9;
            stub[1..5].copy_from_slice(&disp.to_le_bytes());
            stub[5..16].fill(0xCC);
        }
    }
    Ok(stub)
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_code::record::Target;
    use blaze_own::testing::heap;
    use blaze_tier::record::{
        Declare, DeclaredKind, Declares, Emitted, Reloc, RelocKind, declare, encode,
        read as read_record, seal, seal_x86_64,
    };

    const STP: u32 = 0xa9bf_7bfd;
    const MOV_FP: u32 = 0x9100_03fd;
    const LDP: u32 = 0xa8c1_7bfd;
    const RET: u32 = 0xd65f_03c0;
    const ADRP_X0: u32 = 0x9000_0000;
    const ADD_X0_X0: u32 = 0x9100_0000;
    const ADRP_X16: u32 = 0x9000_0010;
    const LDR_X16: u32 = 0xf940_0210;
    const BLR_X16: u32 = 0xd63f_0200;

    struct FlatTestDeclares;
    impl Declares for FlatTestDeclares {
        fn declared(&self, t: Target) -> Option<Declare<'_>> {
            match t.space {
                Space::Func => Some(Declare { kind: DeclaredKind::Instance, item: 1, name: b"fn" }),
                Space::Static => Some(Declare { kind: DeclaredKind::Static, item: 1, name: b"" }),
                Space::Vtable => Some(Declare { kind: DeclaredKind::Vtable, item: 1, name: b"vt" }),
                Space::Tls => Some(Declare { kind: DeclaredKind::ThreadLocal, item: 1, name: b"" }),
                Space::Outside | Space::WeakOutside => None,
            }
        }
    }

    fn test_sym(tag: u8) -> Symbol {
        Symbol([tag; 32])
    }

    fn seal_a64_fn(
        imm: u16,
        callee: Option<Symbol>,
        outside: Option<&str>,
        rodata: Option<Symbol>,
    ) -> CapVec<u8> using alloc: Alloc<'_> {
        let mut r = Emitted::new_in(alloc);
        r.code.extend_from_slice(&STP.to_le_bytes());
        r.code.extend_from_slice(&MOV_FP.to_le_bytes());
        if let Some(target_sym) = callee {
            let at = u32::try_from(r.code.len()).unwrap();
            r.code.extend_from_slice(&ADRP_X16.to_le_bytes());
            r.code.extend_from_slice(&LDR_X16.to_le_bytes());
            r.code.extend_from_slice(&BLR_X16.to_le_bytes());
            let t = u32::try_from(r.targets.len()).unwrap();
            r.targets.push(Target { space: Space::Func, symbol: target_sym });
            r.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target: t, addend: 0 });
            r.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t, addend: 0 });
        } else if let Some(cname) = outside {
            let sym = test_sym(0xEE);
            let at = u32::try_from(r.code.len()).unwrap();
            r.code.extend_from_slice(&ADRP_X16.to_le_bytes());
            r.code.extend_from_slice(&LDR_X16.to_le_bytes());
            r.code.extend_from_slice(&BLR_X16.to_le_bytes());
            let t = u32::try_from(r.targets.len()).unwrap();
            r.targets.push(Target { space: Space::Outside, symbol: sym });
            let text_at = u32::try_from(r.text.len()).unwrap();
            let text_len = u32::try_from(cname.len()).unwrap();
            r.text.extend_from_slice(cname.as_bytes());
            r.names.push((sym, text_at, text_len));
            r.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target: t, addend: 0 });
            r.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t, addend: 0 });
        } else if let Some(ro_sym) = rodata {
            let at = u32::try_from(r.code.len()).unwrap();
            r.code.extend_from_slice(&ADRP_X0.to_le_bytes());
            r.code.extend_from_slice(&ADD_X0_X0.to_le_bytes());
            let t = u32::try_from(r.targets.len()).unwrap();
            r.targets.push(Target { space: Space::Static, symbol: ro_sym });
            r.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::Page21, target: t, addend: 0 });
            r.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::PageOff12 { scale: 0 }, target: t, addend: 0 });
        } else {
            let mov_imm = 0x5280_0000u32 | (u32::from(imm) << 5);
            r.code.extend_from_slice(&mov_imm.to_le_bytes());
        }
        r.code.extend_from_slice(&LDP.to_le_bytes());
        r.code.extend_from_slice(&RET.to_le_bytes());
        declare(&mut r, &FlatTestDeclares).expect("declare a64 test record");
        let sealed = seal(r).expect("seal a64 test record");
        let mut buf = AVec::new_in(alloc);
        encode(&sealed, &mut buf);
        CapVec::from_slice(&buf)
    }

    fn seal_x64_fn(
        imm: u32,
        callee: Option<Symbol>,
        rodata: Option<Symbol>,
    ) -> CapVec<u8> using alloc: Alloc<'_> {
        let mut r = Emitted::new_in(alloc);
        r.code.extend_from_slice(&[0x55, 0x48, 0x89, 0xE5]); // push rbp; mov rbp, rsp
        if let Some(target_sym) = callee {
            let call_at = u32::try_from(r.code.len()).unwrap();
            r.code.extend_from_slice(&[0xE8, 0, 0, 0, 0]); // call rel32
            let t = u32::try_from(r.targets.len()).unwrap();
            r.targets.push(Target { space: Space::Func, symbol: target_sym });
            r.relocs.push(Reloc { at: call_at + 1, in_relro: false, kind: RelocKind::Pc32, target: t, addend: -4 });
        }
        if let Some(ro_sym) = rodata {
            let lea_at = u32::try_from(r.code.len()).unwrap();
            r.code.extend_from_slice(&[0x48, 0x8D, 0x05, 0, 0, 0, 0]); // lea rax, [rip + disp32]
            let t = u32::try_from(r.targets.len()).unwrap();
            r.targets.push(Target { space: Space::Static, symbol: ro_sym });
            r.relocs.push(Reloc { at: lea_at + 3, in_relro: false, kind: RelocKind::Pc32, target: t, addend: -4 });
        } else {
            r.code.push(0xB8); // mov eax, imm32
            r.code.extend_from_slice(&imm.to_le_bytes());
        }
        r.code.extend_from_slice(&[0x5D, 0xC3]); // pop rbp; ret
        declare(&mut r, &FlatTestDeclares).expect("declare x64 test record");
        let sealed = seal_x86_64(r).expect("seal x64 test record");
        let mut buf = AVec::new_in(alloc);
        encode(&sealed, &mut buf);
        CapVec::from_slice(&buf)
    }

    #[test]
    fn flat_pic_is_deterministic_and_honors_caller_function_order() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let s_entry = test_sym(1);
            let s_h1 = test_sym(2);
            let s_h2 = test_sym(3);
            let s_h3 = test_sym(4);
            let b_entry = seal_a64_fn(0, Some(s_h1), None, None);
            let b_h1 = seal_a64_fn(11, None, None, None);
            let b_h2 = seal_a64_fn(22, None, None, None);
            let b_h3 = seal_a64_fn(33, None, None, None);

            let fns = [
                RecordFunction { symbol: s_h2, record: read_record(b_h2.as_slice()).unwrap(), tier: crate::input::Tier::Optimized },
                RecordFunction { symbol: s_entry, record: read_record(b_entry.as_slice()).unwrap(), tier: crate::input::Tier::Optimized },
                RecordFunction { symbol: s_h3, record: read_record(b_h3.as_slice()).unwrap(), tier: crate::input::Tier::Optimized },
                RecordFunction { symbol: s_h1, record: read_record(b_h1.as_slice()).unwrap(), tier: crate::input::Tier::Optimized },
            ];

            let order_a = [s_entry, s_h1, s_h2, s_h3];
            let order_b = [s_h3, s_h2, s_entry, s_h1];
            let mut out_a1 = AVec::new_in(alloc);
            let mut out_a2 = AVec::new_in(alloc);
            let mut out_b = AVec::new_in(alloc);

            let meta_a1 = export_flat_pic(&fns, &[], s_entry, FlatPicArch::LinuxAarch64, Some(&order_a), &mut out_a1, alloc).ok().unwrap();
            let meta_a2 = export_flat_pic(&fns, &[], s_entry, FlatPicArch::LinuxAarch64, Some(&order_a), &mut out_a2, alloc).ok().unwrap();
            let meta_b = export_flat_pic(&fns, &[], s_entry, FlatPicArch::LinuxAarch64, Some(&order_b), &mut out_b, alloc).ok().unwrap();

            assert_eq!(out_a1.as_slice(), out_a2.as_slice(), "same order must yield identical bytes");
            assert!(meta_a1 == meta_a2);
            assert_eq!(meta_a1.functions, 4);
            assert_eq!(meta_a1.total_len, u64::try_from(out_a1.len()).unwrap());
            assert!(meta_a1.entry_off >= ENTRY_STUB_LEN);
            assert_ne!(&out_a1.as_slice()[..4], b"\x7fELF");

            // Verify AArch64 entry stub encodes `b meta.entry_off` + 3x `brk #0`.
            let stub_b_a = u32::from_le_bytes(out_a1.as_slice()[0..4].try_into().unwrap());
            assert_eq!(a64::branch_target(stub_b_a, 0), Some(meta_a1.entry_off));
            for slot in 1..4usize {
                let word = u32::from_le_bytes(out_a1.as_slice()[slot * 4..(slot + 1) * 4].try_into().unwrap());
                assert_eq!(word, a64::brk(0));
            }

            // Distinct caller order permutes layout & updates entry stub target cleanly.
            assert_ne!(out_a1.as_slice(), out_b.as_slice());
            assert_ne!(meta_a1.entry_off, meta_b.entry_off);
            let stub_b_b = u32::from_le_bytes(out_b.as_slice()[0..4].try_into().unwrap());
            assert_eq!(a64::branch_target(stub_b_b, 0), Some(meta_b.entry_off));
            assert_eq!(meta_a1.functions, meta_b.functions);

            b_entry.free();
            b_h1.free();
            b_h2.free();
            b_h3.free();
        }
    }

    #[test]
    fn flat_pic_aarch64_rodata_is_page_aligned_and_adrp_add_exact() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let s_entry = test_sym(21);
            let s_ro = test_sym(22);
            let payload = b"flat-pic-aarch64-rodata-payload!";
            let b_entry = seal_a64_fn(0, None, None, Some(s_ro));
            let fns = [RecordFunction {
                symbol: s_entry,
                record: read_record(b_entry.as_slice()).unwrap(),
                tier: crate::input::Tier::Optimized,
            }];
            let rodata = [Data {
                target: Target { space: Space::Static, symbol: s_ro },
                bytes: payload,
                align: 16,
                words: &[],
                outside: &[],
                place: DataPlace::ReadOnly,
            }];

            let mut out = AVec::new_in(alloc);
            let meta = export_flat_pic(&fns, &rodata, s_entry, FlatPicArch::LinuxAarch64, None, &mut out, alloc).ok().unwrap();

            assert_eq!(meta.rodata_at % FLAT_PIC_PAGE, 0);
            assert!(meta.rodata_at >= meta.code_len);
            assert_eq!(meta.rodata_len, u64::try_from(payload.len()).unwrap());
            assert_eq!(meta.total_len, meta.rodata_at + meta.rodata_len);
            assert_eq!(out.len(), usize::try_from(meta.total_len).unwrap());

            let ro_start = usize::try_from(meta.rodata_at).unwrap();
            assert_eq!(&out.as_slice()[ro_start..ro_start + payload.len()], payload);

            // `adrp x0` + `add x0, x0` start at offset +8 inside `entry` (after STP + MOV_FP).
            let pc = meta.entry_off + 8;
            let pc_usize = usize::try_from(pc).unwrap();
            let adrp_insn = u32::from_le_bytes(out.as_slice()[pc_usize..pc_usize + 4].try_into().unwrap());
            let add_insn = u32::from_le_bytes(out.as_slice()[pc_usize + 4..pc_usize + 8].try_into().unwrap());
            assert_eq!(a64::adrp_add_target(adrp_insn, add_insn, pc), Some(meta.rodata_at));

            b_entry.free();
        }
    }

    #[test]
    fn flat_pic_x86_64_entry_stub_internal_call_and_rodata() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let s_entry = test_sym(31);
            let s_callee = test_sym(32);
            let s_other = test_sym(33);
            let s_ro = test_sym(34);
            let payload = b"flat-pic-x86_64-rodata-bytes";
            let b_entry = seal_x64_fn(0, Some(s_callee), Some(s_ro));
            let b_callee = seal_x64_fn(42, None, None);
            let b_other = seal_x64_fn(99, None, None);

            let fns_a = [
                RecordFunction { symbol: s_entry, record: read_record(b_entry.as_slice()).unwrap(), tier: crate::input::Tier::Optimized },
                RecordFunction { symbol: s_callee, record: read_record(b_callee.as_slice()).unwrap(), tier: crate::input::Tier::Optimized },
                RecordFunction { symbol: s_other, record: read_record(b_other.as_slice()).unwrap(), tier: crate::input::Tier::Optimized },
            ];
            let fns_rev = [fns_a[2], fns_a[1], fns_a[0]];
            let rodata = [Data {
                target: Target { space: Space::Static, symbol: s_ro },
                bytes: payload,
                align: 8,
                words: &[],
                outside: &[],
                place: DataPlace::ReadOnly,
            }];

            let mut out1 = AVec::new_in(alloc);
            let mut out2 = AVec::new_in(alloc);
            let mut out_reordered = AVec::new_in(alloc);

            let meta1 = export_flat_pic(&fns_a, &rodata, s_entry, FlatPicArch::LinuxX86_64, None, &mut out1, alloc).ok().unwrap();
            let meta2 = export_flat_pic(&fns_rev, &rodata, s_entry, FlatPicArch::LinuxX86_64, None, &mut out2, alloc).ok().unwrap();
            let order = [s_other, s_entry, s_callee];
            let meta_reordered = export_flat_pic(&fns_a, &rodata, s_entry, FlatPicArch::LinuxX86_64, Some(&order), &mut out_reordered, alloc).ok().unwrap();

            assert_eq!(out1.as_slice(), out2.as_slice(), "input slice order must not affect bytes");
            assert!(meta1 == meta2);
            assert_eq!(meta1.functions, 3);
            assert_eq!(meta1.rodata_at % FLAT_PIC_PAGE, 0);
            assert!(meta1.rodata_at >= meta1.code_len);
            assert_eq!(meta1.total_len, meta1.rodata_at + meta1.rodata_len);
            assert_eq!(out1.len(), usize::try_from(meta1.total_len).unwrap());

            // Verify x86-64 entry stub: `E9 disp32` + 11x `0xCC` (`int3`).
            let bytes = out1.as_slice();
            assert_eq!(bytes[0], 0xE9);
            let disp = i32::from_le_bytes(bytes[1..5].try_into().unwrap());
            assert_eq!(5i64 + i64::from(disp), i64::try_from(meta1.entry_off).unwrap());
            assert_eq!(&bytes[5..16], &[0xCCu8; 11]);

            // Verify rodata placement & patched `lea rax, [rip + disp32]` inside `entry`.
            // In `seal_x64_fn(0, Some(callee), Some(ro))`:
            // +0..4: push rbp; mov rbp, rsp
            // +4..9: call rel32
            // +9..12: 48 8D 05 (lea rax, [rip + disp32])
            // +12..16: disp32 (RIP-relative to entry_off + 16)
            let ro_start = usize::try_from(meta1.rodata_at).unwrap();
            assert_eq!(&bytes[ro_start..ro_start + payload.len()], payload);
            let entry_u = usize::try_from(meta1.entry_off).unwrap();
            assert_eq!(&bytes[entry_u + 9..entry_u + 12], &[0x48, 0x8D, 0x05]);
            let lea_disp = i32::from_le_bytes(bytes[entry_u + 12..entry_u + 16].try_into().unwrap());
            let resolved_ro = i64::try_from(meta1.entry_off + 16).unwrap() + i64::from(lea_disp);
            assert_eq!(resolved_ro, i64::try_from(meta1.rodata_at).unwrap());

            // Reordering updates x86-64 entry stub displacement cleanly.
            assert_ne!(meta1.entry_off, meta_reordered.entry_off);
            let disp_re = i32::from_le_bytes(out_reordered.as_slice()[1..5].try_into().unwrap());
            assert_eq!(5i64 + i64::from(disp_re), i64::try_from(meta_reordered.entry_off).unwrap());

            b_entry.free();
            b_callee.free();
            b_other.free();
        }
    }

    #[test]
    fn flat_pic_function_order_deduplicates_and_ignores_unknown_symbols() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let s_entry = test_sym(41);
            let s_h1 = test_sym(42);
            let s_h2 = test_sym(43);
            let s_unknown_a = test_sym(0xAA);
            let s_unknown_b = test_sym(0xBB);

            let b_entry = seal_a64_fn(1, None, None, None);
            let b_h1 = seal_a64_fn(2, None, None, None);
            let b_h2 = seal_a64_fn(3, None, None, None);
            let fns = [
                RecordFunction { symbol: s_entry, record: read_record(b_entry.as_slice()).unwrap(), tier: crate::input::Tier::Optimized },
                RecordFunction { symbol: s_h1, record: read_record(b_h1.as_slice()).unwrap(), tier: crate::input::Tier::Optimized },
                RecordFunction { symbol: s_h2, record: read_record(b_h2.as_slice()).unwrap(), tier: crate::input::Tier::Optimized },
            ];

            let noisy_order = [s_unknown_a, s_h2, s_h2, s_unknown_b, s_entry, s_h2];
            let clean_order = [s_h2, s_entry, s_h1];
            let mut out_noisy = AVec::new_in(alloc);
            let mut out_clean = AVec::new_in(alloc);

            let meta_noisy = export_flat_pic(&fns, &[], s_entry, FlatPicArch::LinuxAarch64, Some(&noisy_order), &mut out_noisy, alloc).ok().unwrap();
            let meta_clean = export_flat_pic(&fns, &[], s_entry, FlatPicArch::LinuxAarch64, Some(&clean_order), &mut out_clean, alloc).ok().unwrap();

            assert!(meta_noisy == meta_clean);
            assert_eq!(out_noisy.as_slice(), out_clean.as_slice());

            b_entry.free();
            b_h1.free();
            b_h2.free();
        }
    }

    #[test]
    fn flat_pic_refuses_invalid_inputs_without_corrupting_output() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let s_ext = test_sym(10);
            let b_ext = seal_a64_fn(0, None, Some("puts"), None);
            let fns_ext = [RecordFunction { symbol: s_ext, record: read_record(b_ext.as_slice()).unwrap(), tier: crate::input::Tier::Optimized }];
            let mut out = AVec::new_in(alloc);
            out.extend_from_slice(b"sentinel");

            let err_missing = export_flat_pic(&fns_ext, &[], test_sym(0x99), FlatPicArch::LinuxAarch64, None, &mut out, alloc).err().unwrap();
            assert!(matches!(err_missing, FlatPicError::MissingEntry { .. }));
            assert_eq!(out.as_slice(), b"sentinel");

            let err_arch = export_flat_pic(&fns_ext, &[], s_ext, FlatPicArch::LinuxX86_64, None, &mut out, alloc).err().unwrap();
            assert!(matches!(err_arch, FlatPicError::ArchMismatch { symbol } if symbol == s_ext));
            assert_eq!(out.as_slice(), b"sentinel");

            let err_ext = export_flat_pic(&fns_ext, &[], s_ext, FlatPicArch::LinuxAarch64, None, &mut out, alloc).err().unwrap();
            assert!(matches!(err_ext, FlatPicError::ExternalImports { count: 1 }));
            assert_eq!(out.as_slice(), b"sentinel");
            b_ext.free();

            let s_ok = test_sym(11);
            let b_ok = seal_a64_fn(7, None, None, None);
            let fns_ok = [RecordFunction { symbol: s_ok, record: read_record(b_ok.as_slice()).unwrap(), tier: crate::input::Tier::Optimized }];

            let wr_data = [Data {
                target: Target { space: Space::Static, symbol: test_sym(99) },
                bytes: &[1, 2, 3, 4],
                align: 4,
                words: &[],
                outside: &[],
                place: DataPlace::Writable,
            }];
            let err_wr = export_flat_pic(&fns_ok, &wr_data, s_ok, FlatPicArch::LinuxAarch64, None, &mut out, alloc).err().unwrap();
            assert!(matches!(err_wr, FlatPicError::UnsupportedDataPlace { place: DataPlace::Writable }));

            let zero_data = [Data {
                target: Target { space: Space::Static, symbol: test_sym(97) },
                bytes: &[],
                align: 8,
                words: &[],
                outside: &[],
                place: DataPlace::Zeroed { len: 64 },
            }];
            let err_zero = export_flat_pic(&fns_ok, &zero_data, s_ok, FlatPicArch::LinuxAarch64, None, &mut out, alloc).err().unwrap();
            assert!(matches!(err_zero, FlatPicError::UnsupportedDataPlace { place: DataPlace::Zeroed { len: 64 } }));

            let fixup_words = [crate::input::DataWord {
                at: 0,
                target: Some(Target { space: Space::Func, symbol: s_ok }),
                addend: 0,
            }];
            let fixup_data = [Data {
                target: Target { space: Space::Vtable, symbol: test_sym(96) },
                bytes: &[0u8; 8],
                align: 8,
                words: &fixup_words,
                outside: &[],
                place: DataPlace::ReadOnly,
            }];
            let err_fixup = export_flat_pic(&fns_ok, &fixup_data, s_ok, FlatPicArch::LinuxAarch64, None, &mut out, alloc).err().unwrap();
            assert!(matches!(err_fixup, FlatPicError::RuntimeFixups { count: 1 }));

            let tls_data = [Data {
                target: Target { space: Space::Tls, symbol: test_sym(98) },
                bytes: &[1, 2, 3, 4],
                align: 4,
                words: &[],
                outside: &[],
                place: DataPlace::ReadOnly,
            }];
            let err_tls = export_flat_pic(&fns_ok, &tls_data, s_ok, FlatPicArch::LinuxAarch64, None, &mut out, alloc).err().unwrap();
            assert!(matches!(err_tls, FlatPicError::TlsNotAllowed));

            let b_x64 = seal_x64_fn(5, None, None);
            let fns_x64 = [RecordFunction { symbol: s_ok, record: read_record(b_x64.as_slice()).unwrap(), tier: crate::input::Tier::Optimized }];
            let err_x64_on_a64 = export_flat_pic(&fns_x64, &[], s_ok, FlatPicArch::LinuxAarch64, None, &mut out, alloc).err().unwrap();
            assert!(matches!(err_x64_on_a64, FlatPicError::ArchMismatch { symbol } if symbol == s_ok));

            assert_eq!(out.as_slice(), b"sentinel");
            b_x64.free();
            b_ok.free();
        }
    }

    #[test]
    fn encode_entry_stub_checks_alignment_and_branch_range() {
        // AArch64: < ENTRY_STUB_LEN, unaligned, and >= 128 MiB must fail; max positive offset works.
        assert!(matches!(encode_entry_stub(FlatPicArch::LinuxAarch64, 0), Err(FlatPicError::EntryBeforeStub { actual: 0 })));
        assert!(matches!(encode_entry_stub(FlatPicArch::LinuxAarch64, 12), Err(FlatPicError::EntryBeforeStub { actual: 12 })));
        assert!(matches!(encode_entry_stub(FlatPicArch::LinuxAarch64, 18), Err(FlatPicError::StubOutOfReach(_))));
        assert!(matches!(encode_entry_stub(FlatPicArch::LinuxAarch64, 1u64 << 27), Err(FlatPicError::StubOutOfReach(_))));
        let max_a64 = (1u64 << 27) - 4;
        let stub_a64 = encode_entry_stub(FlatPicArch::LinuxAarch64, max_a64).ok().unwrap();
        let insn = u32::from_le_bytes(stub_a64[0..4].try_into().unwrap());
        assert_eq!(a64::branch_target(insn, 0), Some(max_a64));

        // x86-64: < ENTRY_STUB_LEN and disp > i32::MAX must fail; disp == i32::MAX works.
        assert!(matches!(encode_entry_stub(FlatPicArch::LinuxX86_64, 4), Err(FlatPicError::EntryBeforeStub { actual: 4 })));
        let max_x64 = u64::try_from(i32::MAX).unwrap() + 5;
        assert!(matches!(encode_entry_stub(FlatPicArch::LinuxX86_64, max_x64 + 1), Err(FlatPicError::StubOutOfReach(_))));
        let stub_x64 = encode_entry_stub(FlatPicArch::LinuxX86_64, max_x64).ok().unwrap();
        assert_eq!(stub_x64[0], 0xE9);
        assert_eq!(i32::from_le_bytes(stub_x64[1..5].try_into().unwrap()), i32::MAX);
        assert_eq!(&stub_x64[5..16], &[0xCCu8; 11]);
    }
}
