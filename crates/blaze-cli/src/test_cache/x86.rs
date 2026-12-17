//! Proof for the SysV argument setup emitted by blaze-emit's x64 selectors.
//! Decode from the entry so neither literal bytes nor the middle of a longer
//! instruction can masquerade as a load or a call. Unknown encodings refuse.

use blaze_tier::record::{RecordView, RelocKind};

fn take<const N: usize>(bytes: &mut &[u8]) -> Option<[u8; N]> {
    let mut head = [0; N];
    head.copy_from_slice((*bytes).get(..N)?);
    *bytes = &(*bytes)[N..];
    Some(head)
}

fn imm32(bytes: &mut &[u8], signed: bool) -> Option<u64> {
    let word = take(bytes)?;
    Some(if signed {
        u64::from_ne_bytes(i64::from(i32::from_le_bytes(word)).to_ne_bytes())
    } else {
        u64::from(u32::from_le_bytes(word))
    })
}

/// Return the beginning of the proven window. Check the *whole* function
/// including backward edges after the call. The record reader guarantees
/// sorted, disjoint relocations. Consume every text patch as a decoded call
/// displacement, so placement cannot rewrite an opcode or a local edge.
pub(super) fn proves_call(
    view: &RecordView<'_>,
    at: usize,
    got: bool,
    check: impl Fn([Option<u64>; 3]) -> bool,
) -> Option<usize> {
    const BOUNDARY: u8 = 1;
    const TARGET: u8 = 2;
    let mut marks = [0u8; 4096];
    let code = view.code();
    let marks = marks.get_mut(..code.len())?;
    let entries = (0..view.pads()).map(|i| view.pad(i).landing)
        .chain((0..view.unwind_rows()).map(|i| view.unwind_row(i).landing))
        .chain((0..view.loops()).map(|i| view.loop_header(i).at));
    for entry in entries {
        if entry != 0 {
            *marks.get_mut(usize::try_from(entry).ok()?)? |= TARGET;
        }
    }
    let mut patches = (0..view.relocs()).map(|i| view.reloc(i)).filter(|r| !r.in_relro);
    let mut bytes = code;
    let mut proof = None;
    let mut first = None;
    let mut regs: [Option<u64>; 16] = [None; 16];
    // tpde_x64::home spills each SSA value into a disjoint eight-byte
    // RBP-relative slot. Only track full-width accesses to those exact slots.
    let mut homes = [None; 64];
    while !bytes.is_empty() {
        let pc = code.len() - bytes.len();
        *marks.get_mut(pc)? |= BOUNDARY;
        let mut op = take::<1>(&mut bytes)?[0];
        let mut rex = 0;
        if (0x40..=0x4f).contains(&op) {
            rex = op;
            op = take::<1>(&mut bytes)?[0];
        }
        let wide = rex & 8 != 0;
        let base = usize::from((rex & 1) << 3);
        let narrow = |value: u64| if wide { value } else { value & u64::from(u32::MAX) };
        match op {
            0xb8..=0xbf => {
                let value = if wide { u64::from_le_bytes(take(&mut bytes)?) } else { imm32(&mut bytes, false)? };
                let dest = base + usize::from(op & 7);
                regs[dest] = Some(value);
                if dest == 5 {
                    homes.fill(None);
                }
                first.get_or_insert(pc);
            }
            0x89 | 0x8b | 0x31 | 0x33 | 0xc7 | 0xc1 | 0x81 | 0x83 | 0x85 | 0x39 | 0x3b => {
                let rm = take::<1>(&mut bytes)?[0];
                let reg = usize::from(((rex & 4) << 1) | ((rm >> 3) & 7));
                let dest = base + usize::from(rm & 7);
                if rm < 0xc0 {
                    if !wide || dest != 5 || !matches!(op, 0x89 | 0x8b) {
                        return None;
                    }
                    let disp = match rm >> 6 {
                        1 => i32::from(i8::from_le_bytes(take(&mut bytes)?)),
                        2 => i32::from_le_bytes(take(&mut bytes)?),
                        _ => return None,
                    };
                    if disp >= 0 || disp % 8 != 0 {
                        return None;
                    }
                    let slot = homes.get_mut(usize::try_from(disp.unsigned_abs() / 8 - 1).ok()?)?;
                    if op == 0x89 {
                        *slot = regs[reg];
                    } else {
                        regs[reg] = *slot;
                    }
                } else {
                    match op {
                        0x89 => regs[dest] = regs[reg].map(narrow),
                        0x8b => regs[reg] = regs[dest].map(narrow),
                        0x31 | 0x33 if dest == reg => {
                            regs[dest] = Some(0);
                            first.get_or_insert(pc);
                        }
                        0xc7 if reg == 0 => {
                            regs[dest] = Some(imm32(&mut bytes, wide)?);
                            first.get_or_insert(pc);
                        }
                        // tpde_x64::send_gpr sign-extends i32 with shl/sar.
                        0xc1 if wide && matches!(reg, 4 | 7) => {
                            if take::<1>(&mut bytes)? != [32] {
                                return None;
                            }
                            regs[dest] = regs[dest].map(|v| {
                                if reg == 4 {
                                    v << 32
                                } else {
                                    let signed = i64::from_ne_bytes(v.to_ne_bytes()) >> 32;
                                    u64::from_ne_bytes(signed.to_ne_bytes())
                                }
                            });
                        }
                        0x81 | 0x83 => {
                            let width = if op == 0x81 { 4 } else { 1 };
                            bytes = bytes.get(width..)?;
                            regs[dest] = None;
                        }
                        0x85 | 0x39 | 0x3b => {}
                        _ => return None,
                    }
                }
                // Any write to the frame base invalidates the slot identities.
                if (dest == 5 && rm >= 0xc0) || (reg == 5 && op == 0x8b) {
                    homes.fill(None);
                }
            }
            0x90 if rex == 0 => {}
            0xe8 | 0xff if rex == 0 => {
                let indirect = op == 0xff;
                if indirect && take::<1>(&mut bytes)? != [0x15] {
                    return None;
                }
                let disp = code.len() - bytes.len();
                let patch = patches.next()?;
                let kind = if indirect { RelocKind::GotPc32 } else { RelocKind::Pc32 };
                if usize::try_from(patch.at).ok()? != disp || patch.kind != kind || patch.addend != -4 {
                    return None;
                }
                bytes = bytes.get(4..)?;
                if disp == at {
                    if got != indirect || !check([regs[7], regs[8], regs[9]]) {
                        return None;
                    }
                    proof = first;
                }
                regs.fill(None);
                homes.fill(None);
                first = None;
            }
            0x70..=0x7f | 0xeb | 0xe9 | 0x0f if rex == 0 => {
                let delta = if op == 0xe9 || op == 0x0f {
                    if op == 0x0f && !(0x80..=0x8f).contains(&take::<1>(&mut bytes)?[0]) {
                        return None;
                    }
                    isize::try_from(i32::from_le_bytes(take(&mut bytes)?)).ok()?
                } else {
                    isize::from(i8::from_le_bytes(take(&mut bytes)?))
                };
                let target = (code.len() - bytes.len()).checked_add_signed(delta)?;
                *marks.get_mut(target)? |= TARGET;
                regs.fill(None);
                homes.fill(None);
                first = None;
            }
            0x50..=0x5f | 0xc3 => {
                regs.fill(None);
                homes.fill(None);
                first = None;
            }
            _ => return None,
        }
    }
    let start = proof?;
    if patches.next().is_some() || marks.contains(&TARGET)
        || marks.get(start..at + 4)?.iter().any(|&mark| mark & TARGET != 0)
    {
        return None;
    }
    Some(start)
}

#[cfg(all(test, any(target_os = "linux", target_os = "macos")))]
mod tests {
    use super::super::{NotKept, PurityDetail, StdPurityGrant, check_record_purity_with_grant};
    use blaze_sys::posix::thread::{_SC_NPROCESSORS_ONLN, _SC_PAGESIZE};
    use blaze_tier::record::{Emitted, Reloc, RelocKind, encoded, seal};

    fn check(name: &str, before_disp: &[u8], after_disp: &[u8], kind: RelocKind, pure: bool) {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut rec = Emitted::new_in(alloc);
            rec.code.extend_from_slice(before_disp);
            rec.code.extend_from_slice(&[0; 4]);
            rec.code.extend_from_slice(after_disp);
            let target = rec.outside(name);
            let Ok(at) = u32::try_from(before_disp.len()) else {
                panic!("call fixture offset exceeds u32: {}", before_disp.len());
            };
            rec.relocs.push(Reloc { at, kind, in_relro: false, target, addend: -4 });
            let sealed = match seal(rec) {
                Ok(sealed) => sealed,
                Err(error) => panic!("invalid x86 call record for {name}: {error}"),
            };
            let bytes = encoded(&sealed, alloc);
            let expected = if pure { Ok(()) } else { Err((NotKept::Foreign, PurityDetail::Symbol(name))) };
            assert_eq!(check_record_purity_with_grant(bytes.as_slice(), StdPurityGrant::None), expected);
        }
    }

    #[test]
    fn sysconf_needs_a_constant_on_every_path_to_the_call() {
        for selector in [_SC_PAGESIZE, _SC_NPROCESSORS_ONLN] {
            let Ok(n) = u8::try_from(selector) else {
                panic!("sysconf selector does not fit in one byte: {selector}");
            };
            check("sysconf", &[0xbf, n, 0, 0, 0, 0xe8], &[0xc3], RelocKind::Pc32, true);
            check("sysconf", &[0xb8, n, 0, 0, 0, 0x89, 0xc7, 0xff, 0x15], &[0xc3], RelocKind::GotPc32, true);
            // Single-pass selector: mov r10d, n; spill to [rbp-8]; load rdi.
            check("sysconf", &[
                0x41, 0xba, n, 0, 0, 0, 0x4c, 0x89, 0x55, 0xf8, 0x48, 0x8b, 0x7d, 0xf8, 0xe8,
            ], &[0xc3], RelocKind::Pc32, true);
            // Forward edge skips the mov. Backward edge re-enters at the call.
            check("sysconf", &[0x74, 5, 0xbf, n, 0, 0, 0, 0xe8], &[], RelocKind::Pc32, false);
            check("sysconf", &[0xbf, n, 0, 0, 0, 0xe8], &[0xeb, 0xf9], RelocKind::Pc32, false);
            // A fake mov edi,n embedded in the immediate of movabs rax,imm64.
            check("sysconf", &[0x48, 0xb8, 0, 0, 0, 0xbf, n, 0, 0, 0, 0xe8], &[], RelocKind::Pc32, false);
        }
        check("sysconf", &[0x89, 0xc7, 0xe8], &[], RelocKind::Pc32, false);
        check("sysconf", &[0xbf, 99, 0, 0, 0, 0xe8], &[], RelocKind::Pc32, false);
    }

    #[test]
    fn mmap_requires_minus_one_and_the_full_offset_zero() {
        // mov r8,-1; xor r9d,r9d; call [rip+disp32]
        check("mmap", &[0x49, 0xc7, 0xc0, 255, 255, 255, 255, 0x45, 0x31, 0xc9, 0xff, 0x15],
            &[0xc3], RelocKind::GotPc32, true);
        check("mmap", &[0x45, 0x31, 0xc9, 0xe8], &[], RelocKind::Pc32, false);
        check("mmap", &[0x41, 0xb8, 3, 0, 0, 0, 0x45, 0x31, 0xc9, 0xe8], &[], RelocKind::Pc32, false);
        check("mmap", &[
            0x41, 0xb8, 255, 255, 255, 255, 0x49, 0xb9, 0, 0, 0, 0, 1, 0, 0, 0, 0xe8,
        ], &[], RelocKind::Pc32, false);
    }
}
