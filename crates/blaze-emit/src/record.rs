//! [`emit_record`]: one LIR function as a code record (docs/plan/design/run.md, "End
//! state", "The code record"): position-independent code that holds no address, its outside
//! references as import sites and its address-holding data as a relro part, every target named
//! by (space, symbol). The pass's side is pass/sites.rs; here its rows of reference places
//! become `blaze_code` targets through the caller's [`Names`].
//!
//! The record comes back unsealed, with its frame word and one unwind row a call (pass/unwind.rs);
//! its caller then calls `CodeRecord::seal`, which sorts the targets by (space, symbol) and the sites by offset,
//! so the same function gives the same bytes (rule 25).

use core::fmt;

use blaze_code::record::{OWN_CODE, OWN_RELRO, Space, Target, TrapRow, TrapSource, Word};
use blaze_lir::Verified;
use blaze_lir::legalize::LegalizeError;
use blaze_own::{Alloc, LinearGuard};
use blaze_tier::{Emitted, Reloc, RelocKind};

use crate::routines::{Called, RoutinePlaces};

use crate::{
    BULK_INLINE_MOST, Code, EmitError, Isa, RelocTo,
    pass::{
        self,
        sites::{Form, SiteTo, WordTo},
    },
};

/// What a function names outside itself ([`Outside`]), how the caller names it ([`Named`]) and
/// the caller's names ([`Names`]; one it lacks is refused: [`RecordEmitError::NoSymbol`]):
/// piece 0's, moved whole to crates/blaze-tier/src/names.rs (rule 30), so every tier names
/// outside references one way.
pub use blaze_tier::{Named, Names, Outside};

/// Why a function was not emitted as a code record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RecordEmitError {
    /// The pass refused it.
    Emit(EmitError),
    /// The function names `of`, and [`Names`] has no symbol for it.
    NoSymbol { of: Outside },
    /// `of` was given a C name, and only a function or a static has one.
    CName { of: Outside },
    /// A word of data holds the address of `of`, a C name, plus `addend`: a name is bound by
    /// `dlsym` alone (`blaze_code::image::ImageError::OutsideAddend` would refuse it later).
    CAddend { of: Outside, addend: i64 },
    /// blaze-lir's legalize refused the function (a vector, `f16` or `f128` form it does not
    /// make scalar, or an `f128` routine not bound).
    Legalize(LegalizeError),
    /// The build's trap source `ordinal` names an `unreachable` past the function's
    /// `unreachables` (blaze-code record.rs `TrapSource`): the build and the function disagree.
    TrapOrdinal { ordinal: u32, unreachables: u32 },
}

impl fmt::Display for RecordEmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RecordEmitError::Emit(why) => why.fmt(f),
            RecordEmitError::NoSymbol { of } => write!(f, "{of} has no symbol: a code record names every target by (space, symbol) (run.md, \"The code record\")"),
            RecordEmitError::CName { of } => write!(f, "{of} was given a C name: only a function or a static is bound by `dlsym`"),
            RecordEmitError::CAddend { of, addend } => write!(f, "data holds the address of {of}, a C name, plus {addend}: a C name is bound by `dlsym` alone, with no addend"),
            RecordEmitError::Legalize(why) => why.fmt(f),
            RecordEmitError::TrapOrdinal { ordinal, unreachables } => write!(f, "the build's trap source names `unreachable` {ordinal}, and the function has {unreachables}: the build's trap table and its function are out of step"),
        }
    }
}

impl core::error::Error for RecordEmitError {}

/// Emits `func` (the proof `blaze_lir::verify` answered: D163) as a code record in `alloc`, for the core
/// and system `isa` says: the record form of [`crate::emit`] (lib.rs, "The record form").
/// Every reference place the function names is named through `names`; no `Via` is asked, since
/// every call goes through its callee's import word.
///
/// The code is written by the pass into its own vector and copied once into the record's.
///
/// `routines` says where each compiler_builtins soft-float routine is among `names`' function
/// references (crate::routines); the answer's [`Called`] is the routines the record calls,
/// which the caller declares as its callees. [`RoutinePlaces::NONE`]: an `f128` operation is
/// refused naming its routine.
pub fn emit_record<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    routines: &RoutinePlaces,
    isa: Isa,
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, Called), RecordEmitError> {
    emit_record_up_to(func, names, routines, isa, BULK_INLINE_MOST, alloc).map(|(record, _, called)| (record, called))
}

/// [`emit_record`], inlining a bulk operation of a constant length up to `inline_most` bytes;
/// also the bytes of instructions at the code's start (what follows is the function's data
/// rows holding no address: the tests check nothing else does).
pub(crate) fn emit_record_up_to<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    routines: &RoutinePlaces,
    isa: Isa,
    inline_most: u64,
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, u32, Called), RecordEmitError> {
    emit_record_sourced(func, names, routines, isa, inline_most, &[], alloc)
}

/// Both emission paths use the Reference tier's AArch64 encoder.
pub(crate) fn check_arch(arch: crate::Arch) -> Result<(), EmitError> {
    let why = match arch {
        crate::Arch::Arm64 => return Ok(()),
        crate::Arch::X86_64 => "the Reference tier emits AArch64 only; use Optimizer (bzcode10) for x86-64",
        crate::Arch::Nvptx64 | crate::Arch::Amdgpu => "the Reference tier emits AArch64 only and cannot emit GPU code",
    };
    Err(EmitError::Record { why })
}

/// [`emit_record_up_to`] with the build's `traps`: each becomes the trap row of its
/// `unreachable`'s `brk` (blaze-code record.rs `TrapRow`); an `unreachable` no source names
/// gets no row.
pub(crate) fn emit_record_sourced<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    routines: &RoutinePlaces,
    isa: Isa,
    inline_most: u64,
    traps: &[TrapSource],
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, u32, Called), RecordEmitError> {
    check_arch(isa.arch).map_err(RecordEmitError::Emit)?;
    // Below the entry the pass reads the view; the proof was the entry's to take (D163).
    let func = func.view();
    // The Reference tier takes no vector, `f16` or `f128` arithmetic (INTRINSICS.md 3.2): a
    // function holding any is made scalar first, on a copy in `alloc`, with a reference row for
    // each routine `routines` binds (the rows legalize's calls name); one holding none is
    // emitted as it is. Which routines it calls is legalize's answer, returned to the caller.
    let (legal, called) = crate::routines::legalized(func, routines, alloc).map_err(RecordEmitError::Legalize)?;
    let func = match &legal {
        None => func,
        Some(owned) => owned.view(),
    };
    let mut out = Code::new_in(alloc);
    let mut guarded_form = LinearGuard::new(Form::new_in(alloc), Form::free);
    let form = &mut *guarded_form;
    form.windows_hosted_tls = isa.os == crate::Os::Windows
        && func.refs.iter().any(|r| r.kind == blaze_lir::func::RefKind::Tls as u32)
        && matches!(names.name(Outside::TlsDesc), Some(Named::Symbol(s)) if s == blaze_code::tls::windows_hosted_descriptor());
    pass::run(
        func,
        &[],
        isa,
        inline_most,
        &mut out,
        Some(form),
        pass::Reach::Islands,
        alloc,
    )
    .map_err(RecordEmitError::Emit)?;
    if !out.fixups.is_empty() || !out.relocs.is_empty() {
        let why = "an address word asked of placement (the record form places none)";
        return Err(RecordEmitError::Emit(EmitError::Record { why }));
    }
    with alloc = alloc {
        let mut record = Emitted::new_in(alloc);
        record.code.extend_from_slice(&out.bytes);
        record.relro.extend_from_slice(&form.relro);
        record.position_slots.extend_from_slice(&form.positions);
        // What each part asks of its placement: the most its data rows' alignments (pass/sites.rs).
        record.code_align = form.code_align;
        record.relro_align = form.relro_align;
        for row in form.sites.iter() {
            if row.at % 4 != 0 || form.insts.saturating_sub(row.at) < 8 {
                return Err(RecordEmitError::Emit(EmitError::Record { why: "relocation pair outside aligned instructions" }));
            }
            let low_at = row.at + 4;
            match row.to {
                SiteTo::Relro(index) => {
                    let Some(&offset) = form.data_at.get(crate::scalar::to_idx(index)) else {
                        return Err(RecordEmitError::Emit(EmitError::Record { why: "relro site names a missing data row" }));
                    };
                    let addend = i64::from(offset);
                    record.relocs.push(Reloc { at: row.at, in_relro: false, kind: RelocKind::Page21, target: OWN_RELRO, addend });
                    record.relocs.push(Reloc {
                        at: low_at,
                        in_relro: false,
                        kind: RelocKind::PageOff12 { scale: 0 },
                        target: OWN_RELRO,
                        addend,
                    });
                }
                SiteTo::Import(to) => {
                    let target = target_of(&mut record, names, to, 0)?;
                    record.relocs.push(Reloc { at: row.at, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
                    record.relocs.push(Reloc { at: low_at, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
                }
            }
        }
        record.relocs.sort_unstable_by_key(|r| (r.at, r.in_relro));
        for row in form.words.iter() {
            let target = match row.to {
                WordTo::OwnCode => OWN_CODE,
                WordTo::OwnRelro => OWN_RELRO,
                WordTo::Import(to) => target_of(&mut record, names, to, row.addend)?,
            };
            record.words.push(Word { at: row.at, target, addend: row.addend });
        }
        if (func.head.attrs & blaze_lir::func::FnAttrs::NAKED) == 0 {
            pass::unwind::into_record(&form.unwind, &mut record).map_err(RecordEmitError::Emit)?;
        }
        for source in traps {
            let Some(&(at, held)) = form.unreachables.get(crate::scalar::to_idx(source.ordinal)) else {
                return Err(RecordEmitError::TrapOrdinal { ordinal: source.ordinal, unreachables: crate::scalar::u32_or_max(form.unreachables.len()) });
            };
            record.traps.push(TrapRow { at, kind: source.kind, site: source.site, held, subject: source.subject });
        }
        Ok((record, form.insts, called))
    }
    record.relocs.sort_unstable_by_key(|r| (r.at, r.in_relro));
    for row in form.words.iter() {
        let target = match row.to {
            WordTo::OwnCode => OWN_CODE,
            WordTo::OwnRelro => OWN_RELRO,
            WordTo::Import(to) => target_of(&mut record, names, isa.os, to, row.addend)?,
        };
        record.words.push(Word { at: row.at, target, addend: row.addend });
    }
    // A Windows variadic frame has 64 bytes between the FP/LR pair and entry SP.
    // Frame::PLAIN would incorrectly describe entry SP as FP + 16.
    let windows_variadic = isa.os == crate::Os::Windows
        && func.sigs[func.head.sig as usize].bits & blaze_lir::func::SigRec::VARIADIC != 0;
    if (func.head.attrs & blaze_lir::func::FnAttrs::NAKED) == 0 && !windows_variadic {
        pass::unwind::into_record(&form.unwind, &mut record).map_err(RecordEmitError::Emit)?;
    }
    for source in traps {
        let Some(&(at, held)) = form.unreachables.get(source.ordinal as usize) else {
            return Err(RecordEmitError::TrapOrdinal { ordinal: source.ordinal, unreachables: form.unreachables.len() as u32 });
        };
        record.traps.push(TrapRow { at, kind: source.kind, site: source.site, held, subject: source.subject });
    }
    Ok((record, form.insts, called))
}

/// The index of `to` among `record`'s targets (added again each time: `seal` merges equal
/// targets), for a site (`addend` 0) or a word holding its address plus `addend`.
fn target_of(
    record: &mut Emitted<'_>,
    names: &dyn Names,
    os: crate::Os,
    to: RelocTo,
    addend: i64,
) -> Result<u32, RecordEmitError> {
    let (of, space) = match to {
        RelocTo::Routine(crate::Routine::UnwindResume) if os == crate::Os::Windows => {
            return Ok(record.outside(crate::WINDOWS_RAISE));
        }
        // The C library's or the compiler runtime's: the record keeps the name for `dlsym`.
        RelocTo::Routine(routine) => return Ok(record.outside(routine.symbol())),
        // A function's address is its body's: its import word holds it, and the image rewrites
        // that word when an edit moves the body, so no slot stub stands between.
        RelocTo::Func(place) | RelocTo::SlotStub(place) => (Outside::Func(place), Space::Func),
        RelocTo::Static(place) => (Outside::Static(place), Space::Static),
        RelocTo::Vtable(place) => (Outside::Vtable(place), Space::Vtable),
        RelocTo::TlsIndex(place) => (Outside::Tls(place), Space::Tls),
        RelocTo::TlsDesc => (Outside::TlsDesc, Space::Static),
        RelocTo::TlsGetter => (Outside::TlsGetter, Space::Func),
        RelocTo::Code(_) => {
            let why = "the code's own address as an import (own data is reached PC-relatively or through the relro part)";
            return Err(RecordEmitError::Emit(EmitError::Record { why }));
        }
    };
    match names.name(of) {
        None => Err(RecordEmitError::NoSymbol { of }),
        Some(Named::Symbol(symbol)) => Ok(record.target(Target { space, symbol })),
        Some(Named::C(name)) => match space {
            Space::Func | Space::Static if addend == 0 => Ok(record.outside(name)),
            Space::Func | Space::Static => Err(RecordEmitError::CAddend { of, addend }),
            Space::Vtable | Space::Tls | Space::Outside | Space::WeakOutside => Err(RecordEmitError::CName { of }),
        },
        // The descriptor is dereferenced and the getter called without a null check.
        Some(Named::WeakC(_)) if matches!(of, Outside::TlsDesc | Outside::TlsGetter) => {
            Err(RecordEmitError::Emit(EmitError::Record { why: "weak indexed TLS runtime symbol" }))
        }
        Some(Named::WeakC(name)) => match space {
            Space::Func | Space::Static if addend == 0 => Ok(record.weak_outside(name)),
            Space::Func | Space::Static => Err(RecordEmitError::CAddend { of, addend }),
            Space::Vtable | Space::Tls | Space::Outside | Space::WeakOutside => Err(RecordEmitError::CName { of }),
        },
    }
}
