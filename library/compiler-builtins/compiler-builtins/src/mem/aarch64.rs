// Keep loads and stores opaque to LLVM to avoid recursive builtin calls.
#[cfg(target_feature = "neon")]
use core::arch::aarch64::{
    uint8x16_t, vceqq_u8, vdupq_n_u8, veorq_u8, vget_lane_u64, vmaxvq_u8, vorrq_u8,
    vreinterpret_u64_u8, vreinterpretq_u16_u8, vshrn_n_u16,
};
use core::arch::asm;
use core::ffi::{c_char, c_int};

// Cover the range with two possibly overlapping windows. Fetch both
// before writing either, even for one-byte displacements.
#[inline(always)]
unsafe fn copy_small(d: *mut u8, s: *const u8, n: usize) {
    macro_rules! pair {
        ($size:literal, $ld:literal, $st:literal, $a:literal, $b:literal) => {{
            let off = n - $size;
            asm!(
                concat!($ld, " ", $a, ", [{s}]"), concat!($ld, " ", $b, ", [{t}]"),
                concat!($st, " ", $a, ", [{d}]"), concat!($st, " ", $b, ", [{e}]"),
                s = in(reg) s,
                t = in(reg) s.wrapping_add(off),
                d = in(reg) d,
                e = in(reg) d.wrapping_add(off),
                out("x4") _,
                out("x5") _,
                out("x6") _,
                out("x7") _,
                options(nostack, preserves_flags),
            );
        }};
    }
    match n {
        0 => {}
        1 => asm!(
            "ldrb w4, [{s}]",
            "strb w4, [{d}]",
            s = in(reg) s,
            d = in(reg) d,
            out("x4") _,
            options(nostack, preserves_flags),
        ),
        2..=3 => pair!(2, "ldrh", "strh", "w4", "w5"),
        4..=7 => pair!(4, "ldr", "str", "w4", "w5"),
        8..=15 => pair!(8, "ldr", "str", "x4", "x5"),
        16..=31 => pair!(16, "ldp", "stp", "x4, x5", "x6, x7"),
        _ => copy_pair(d, s, n - 32),
    }
}

#[inline(always)]
unsafe fn copy_pair(d: *mut u8, s: *const u8, off: usize) {
    #[cfg(target_feature = "neon")]
    asm!(
        "ldp q0, q1, [{s}]",
        "ldp q2, q3, [{t}]",
        "stp q0, q1, [{d}]",
        "stp q2, q3, [{e}]",
        s = in(reg) s,
        t = in(reg) s.wrapping_add(off),
        d = in(reg) d,
        e = in(reg) d.wrapping_add(off),
        out("v0") _,
        out("v1") _,
        out("v2") _,
        out("v3") _,
        options(nostack, preserves_flags),
    );
    #[cfg(not(target_feature = "neon"))]
    asm!(
        "ldp x4, x5, [{s}]",
        "ldp x6, x7, [{s}, #16]",
        "ldp x8, x9, [{t}]",
        "ldp x10, x11, [{t}, #16]",
        "stp x4, x5, [{d}]",
        "stp x6, x7, [{d}, #16]",
        "stp x8, x9, [{e}]",
        "stp x10, x11, [{e}, #16]",
        s = in(reg) s,
        t = in(reg) s.wrapping_add(off),
        d = in(reg) d,
        e = in(reg) d.wrapping_add(off),
        out("x4") _,
        out("x5") _,
        out("x6") _,
        out("x7") _,
        out("x8") _,
        out("x9") _,
        out("x10") _,
        out("x11") _,
        options(nostack, preserves_flags),
    );
}

#[inline(always)]
pub unsafe fn copy_forward(mut dest: *mut u8, mut src: *const u8, mut n: usize) {
    if n <= 64 {
        return copy_small(dest, src, n);
    }
    let overlap = (src as usize).wrapping_sub(dest as usize) < 64;
    if !overlap {
        copy_small(dest, src, 16);
        let step = 16 - (dest as usize & 15);
        dest = dest.wrapping_add(step);
        src = src.wrapping_add(step);
        n -= step;
    }
    while n >= 64 {
        copy_pair(dest, src, 32);
        dest = dest.wrapping_add(64);
        src = src.wrapping_add(64);
        n -= 64;
    }
    if overlap {
        // Repeating the tail could read bytes already overwritten by the loop.
        copy_small(dest, src, n);
    } else if n != 0 {
        copy_pair(dest.wrapping_sub(64 - n), src.wrapping_sub(64 - n), 32);
    }
}

#[inline(always)]
pub unsafe fn copy_backward(dest: *mut u8, src: *const u8, mut n: usize) {
    while n > 64 {
        n -= 64;
        copy_pair(dest.wrapping_add(n), src.wrapping_add(n), 32);
    }
    copy_small(dest, src, n);
}

#[inline(always)]
unsafe fn fill_pair(p: *mut u8, off: usize, w: u64) {
    #[cfg(target_feature = "neon")]
    asm!(
        "stp q0, q0, [{p}]",
        "stp q0, q0, [{t}]",
        p = in(reg) p,
        t = in(reg) p.wrapping_add(off),
        in("v0") vdupq_n_u8(w as u8),
        options(nostack, preserves_flags),
    );
    #[cfg(not(target_feature = "neon"))]
    asm!(
        "stp {w}, {w}, [{p}]",
        "stp {w}, {w}, [{p}, #16]",
        "stp {w}, {w}, [{t}]",
        "stp {w}, {w}, [{t}, #16]",
        p = in(reg) p,
        t = in(reg) p.wrapping_add(off),
        w = in(reg) w,
        options(nostack, preserves_flags),
    );
}

#[inline(always)]
unsafe fn fill(mut p: *mut u8, w: u64, mut n: usize) {
    macro_rules! pair {
        ($size:literal, $store:literal) => {asm!(
            concat!($store, ", [{p}]"), concat!($store, ", [{t}]"),
            p = in(reg) p,
            t = in(reg) p.wrapping_add(n - $size),
            w = in(reg) w,
            options(nostack, preserves_flags),
        )};
    }
    if n > 64 {
        asm!(
            "stp {w}, {w}, [{p}]",
            p = in(reg) p,
            w = in(reg) w,
            options(nostack, preserves_flags),
        );
        let step = 16 - (p as usize & 15);
        p = p.wrapping_add(step);
        n -= step;
        while n >= 64 {
            fill_pair(p, 32, w);
            p = p.wrapping_add(64);
            n -= 64;
        }
        if n != 0 {
            fill_pair(p.wrapping_sub(64 - n), 32, w);
        }
        return;
    }
    match n {
        0 => {}
        1 => asm!(
            "strb {w:w}, [{p}]",
            p = in(reg) p,
            w = in(reg) w,
            options(nostack, preserves_flags),
        ),
        2..=3 => pair!(2, "strh {w:w}"),
        4..=7 => pair!(4, "str {w:w}"),
        8..=15 => pair!(8, "str {w}"),
        16..=31 => pair!(16, "stp {w}, {w}"),
        _ => fill_pair(p, n - 32, w),
    }
}

#[inline(always)]
pub unsafe fn set_bytes(mut s: *mut u8, c: u8, mut n: usize) {
    if n == 0 {
        return;
    }
    // Use `stp` for L1-resident buffers (faster than DC ZVA on Apple Silicon)
    // and switch to DC ZVA at 32 KiB+ to avoid cache-line write-allocate on L2/DRAM.
    if c == 0 && n >= 32 * 1024 {
        let dczid: u64;
        asm!(
            "mrs {out}, dczid_el0",
            out = out(reg) dczid,
            options(nomem, nostack, preserves_flags),
        );
        let block = 4usize << (dczid & 15);
        if dczid & 16 == 0 && block >= 64 && block <= 256 && n >= block * 4 {
            // ZVA clears the containing block. Peel to its boundary first.
            let lead = (s as usize).wrapping_neg() & (block - 1);
            fill(s, 0, lead);
            s = s.wrapping_add(lead);
            n -= lead;
            while n >= block {
                asm!(
                    "dc zva, {p}",
                    p = in(reg) s,
                    options(nostack, preserves_flags),
                );
                s = s.wrapping_add(block);
                n -= block;
            }
        }
    }
    fill(s, (c as u64) * 0x0101010101010101, n);
}

#[inline(always)]
unsafe fn scalar(mut a: *const u8, mut b: *const u8, mut n: usize) -> c_int {
    macro_rules! compare {
        ($size:literal, $load:literal) => {{
            let (x, y): (u64, u64);
            asm!(
                concat!($load, ", [{p}]"),
                p = in(reg) a,
                r = out(reg) x,
                options(nostack, readonly, preserves_flags),
            );
            asm!(
                concat!($load, ", [{p}]"),
                p = in(reg) b,
                r = out(reg) y,
                options(nostack, readonly, preserves_flags),
            );
            if x != y {
                let shift = (x ^ y).trailing_zeros() & !7;
                return ((x >> shift) & 255) as c_int - ((y >> shift) & 255) as c_int;
            }
            a = a.wrapping_add($size);
            b = b.wrapping_add($size);
            n -= $size;
        }};
    }
    while n >= 8 {
        compare!(8, "ldr {r}");
    }
    if n >= 4 {
        compare!(4, "ldr {r:w}");
    }
    if n >= 2 {
        compare!(2, "ldrh {r:w}");
    }
    if n != 0 {
        let (x, y): (c_int, c_int);
        asm!(
            "ldrb {x:w}, [{a}]",
            "ldrb {y:w}, [{b}]",
            x = out(reg) x,
            y = out(reg) y,
            a = in(reg) a,
            b = in(reg) b,
            options(nostack, readonly, preserves_flags),
        );
        return x - y;
    }
    0
}

#[cfg(target_feature = "neon")]
#[inline(always)]
unsafe fn load16(p: *const u8) -> uint8x16_t {
    let v;
    asm!(
        "ldr {v:q}, [{p}]",
        v = out(vreg) v,
        p = in(reg) p,
        options(nostack, readonly, preserves_flags),
    );
    v
}

#[cfg(target_feature = "neon")]
#[inline(always)]
unsafe fn difference(a: *const u8, b: *const u8, offset: usize) -> uint8x16_t {
    veorq_u8(
        load16(a.wrapping_add(offset)),
        load16(b.wrapping_add(offset)),
    )
}

#[inline(always)]
pub unsafe fn compare_bytes(s1: *const u8, s2: *const u8, n: usize) -> c_int {
    #[cfg(target_feature = "neon")]
    if n >= 16 {
        let (mut a, mut b, mut rem) = (s1, s2, n);
        while rem >= 64 {
            let x = difference(a, b, 0);
            let y = difference(a, b, 16);
            let z = difference(a, b, 32);
            let w = difference(a, b, 48);
            if vmaxvq_u8(vorrq_u8(vorrq_u8(x, y), vorrq_u8(z, w))) != 0 {
                let off = if vmaxvq_u8(x) != 0 {
                    0
                } else if vmaxvq_u8(y) != 0 {
                    16
                } else if vmaxvq_u8(z) != 0 {
                    32
                } else {
                    48
                };
                return scalar(a.wrapping_add(off), b.wrapping_add(off), 16);
            }
            a = a.wrapping_add(64);
            b = b.wrapping_add(64);
            rem -= 64;
        }
        while rem >= 16 {
            if vmaxvq_u8(difference(a, b, 0)) != 0 {
                return scalar(a, b, 16);
            }
            a = a.wrapping_add(16);
            b = b.wrapping_add(16);
            rem -= 16;
        }
        if rem != 0 && vmaxvq_u8(difference(s1, s2, n - 16)) != 0 {
            return scalar(s1.wrapping_add(n - 16), s2.wrapping_add(n - 16), 16);
        }
        return 0;
    }
    scalar(s1, s2, n)
}

// An aligned load cannot cross a page boundary. Keep it in assembly:
// bytes before the string or after its terminator may be outside the
// allocation or uninitialized, so a Rust typed load would be unsound.
#[inline(always)]
pub unsafe fn c_string_length(s: *const c_char) -> usize {
    #[cfg(target_feature = "neon")]
    const WIDTH: usize = 16;
    #[cfg(not(target_feature = "neon"))]
    const WIDTH: usize = 8;
    let mut skip = s as usize & (WIDTH - 1);
    let mut p = s.cast::<u8>().wrapping_sub(skip);
    loop {
        #[cfg(target_feature = "neon")]
        let index = {
            let zeros = vceqq_u8(load16(p), vdupq_n_u8(0));
            let mask = vshrn_n_u16::<4>(vreinterpretq_u16_u8(zeros));
            let bits = vget_lane_u64::<0>(vreinterpret_u64_u8(mask)) >> (skip * 4);
            skip + bits.trailing_zeros() as usize / 4
        };
        #[cfg(not(target_feature = "neon"))]
        let index = {
            let word: u64;
            asm!(
                "ldr {r}, [{p}]",
                r = out(reg) word,
                p = in(reg) p,
                options(nostack, preserves_flags),
            );
            // Exclude leading bytes before subtraction so borrows cannot
            // propagate from a preceding zero into the first string byte.
            let x = word | !(!0u64 << (skip * 8));
            let bits = x.wrapping_sub(0x0101010101010101) & !x & 0x8080808080808080;
            bits.trailing_zeros() as usize / 8
        };
        if index < WIDTH {
            return (p.wrapping_add(index) as usize).wrapping_sub(s as usize);
        }
        skip = 0;
        p = p.wrapping_add(WIDTH);
    }
}
