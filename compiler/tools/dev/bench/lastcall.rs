//! Apple silicon only. See /compiler/design/lastcall-bench.md for the protocol.
use std::hint::black_box;
use std::time::Instant;

pub fn vm_loop(s: &[u8]) -> u64 {
    let mut a = 0u64;
    for &b in s {
        a = match b & 3 {
            0 => a.wrapping_add(1),
            1 => a << 1,
            2 => !a,
            _ => a >> 1,
        };
    }
    a
}

pub fn vm_fn(s: &[u8]) -> u64 { fetch(s, 0, 0) }

fn fetch(s: &[u8], i: usize, a: u64) -> u64 {
    if i == s.len() { return a; }
    match s[i] & 3 {
        0 => inc(s, i + 1, a),
        1 => twice(s, i + 1, a),
        2 => invert(s, i + 1, a),
        _ => half(s, i + 1, a),
    }
}
fn inc(s: &[u8], i: usize, a: u64) -> u64 { fetch(s, i, a.wrapping_add(1)) }
fn twice(s: &[u8], i: usize, a: u64) -> u64 { fetch(s, i, a << 1) }
fn invert(s: &[u8], i: usize, a: u64) -> u64 { fetch(s, i, !a) }
fn half(s: &[u8], i: usize, a: u64) -> u64 { fetch(s, i, a >> 1) }

core::arch::global_asm!(r#"
.text
.p2align 2
.globl _vm_asm
_vm_asm:
    mov x2, #0
    adr x3, Lops
    cbz x1, Lvm_end
    ldrb w4, [x0], #1
    sub x1, x1, #1
    and w4, w4, #3
    ldrb w4, [x3, x4]
    add x4, x3, x4
    br x4
Lops:
    .byte 4, 36, 68, 100
Linc:
    add x2, x2, #1
    cbz x1, Lvm_end
    ldrb w4, [x0], #1
    sub x1, x1, #1
    and w4, w4, #3
    ldrb w4, [x3, x4]
    add x4, x3, x4
    br x4
Ltwice:
    lsl x2, x2, #1
    cbz x1, Lvm_end
    ldrb w4, [x0], #1
    sub x1, x1, #1
    and w4, w4, #3
    ldrb w4, [x3, x4]
    add x4, x3, x4
    br x4
Linvert:
    mvn x2, x2
    cbz x1, Lvm_end
    ldrb w4, [x0], #1
    sub x1, x1, #1
    and w4, w4, #3
    ldrb w4, [x3, x4]
    add x4, x3, x4
    br x4
Lhalf:
    lsr x2, x2, #1
    cbz x1, Lvm_end
    ldrb w4, [x0], #1
    sub x1, x1, #1
    and w4, w4, #3
    ldrb w4, [x3, x4]
    add x4, x3, x4
    br x4
Lvm_end:
    mov x0, x2
    ret
"#);

fn punct(b: u8) -> usize {
    match b {
        b'[' | b']' | b'{' | b'}' | b',' | b':' => 1,
        _ => 0,
    }
}

pub fn json_loop(s: &[u8]) -> usize {
    let mut state = 0;
    let mut n = 0;
    for &b in s {
        state = match state {
            0 if b == b'"' => 1,
            0 => { n += punct(b); 0 }
            1 if b == b'\\' => 2,
            1 if b == b'"' => { n += 1; 0 }
            _ => 1,
        };
    }
    n
}

pub fn json_fn(s: &[u8]) -> usize { outside(s, 0, 0) }

fn outside(s: &[u8], i: usize, n: usize) -> usize {
    if i == s.len() { return n; }
    if s[i] == b'"' { return inside(s, i + 1, n); }
    outside(s, i + 1, n + punct(s[i]))
}

fn inside(s: &[u8], i: usize, n: usize) -> usize {
    if i == s.len() { return n; }
    match s[i] {
        b'"' => outside(s, i + 1, n + 1),
        b'\\' if i + 1 == s.len() => n,
        b'\\' => inside(s, i + 2, n),
        _ => inside(s, i + 1, n),
    }
}

core::arch::global_asm!(r#"
.globl _json_asm
_json_asm:
    mov x2, #0
    add x1, x0, x1
    mov w5, #125
    mov w6, #44
    mov w7, #58
Lout:
    cmp x0, x1
    b.eq Ljson_end
    ldrb w3, [x0], #1
    cmp w3, #34
    b.eq Lin
    orr w4, w3, #32
    cmp w4, #123
    ccmp w4, w5, #4, ne
    ccmp w3, w6, #4, ne
    ccmp w3, w7, #4, ne
    cinc x2, x2, eq
    b Lout
Lin:
    cmp x0, x1
    b.eq Ljson_end
    ldrb w3, [x0], #1
    cmp w3, #34
    b.eq Lclose
    cmp w3, #92
    b.ne Lin
    cmp x0, x1
    cinc x0, x0, ne
    b Lin
Lclose:
    add x2, x2, #1
    b Lout
Ljson_end:
    mov x0, x2
    ret
"#);

pub fn re_loop(s: &[u8]) -> usize {
    let mut active = false;
    let mut n = 0;
    for &b in s {
        active = match b {
            b'a' => true,
            b'b' => active,
            b'c' if active => { n += 1; false }
            _ => false,
        };
    }
    n
}

pub fn re_fn(s: &[u8]) -> usize { seek(s, 0, 0) }

fn seek(s: &[u8], i: usize, n: usize) -> usize {
    if i == s.len() { return n; }
    if s[i] == b'a' { return candidate(s, i + 1, n); }
    seek(s, i + 1, n)
}

fn candidate(s: &[u8], i: usize, n: usize) -> usize {
    if i == s.len() { return n; }
    match s[i] {
        b'a' | b'b' => candidate(s, i + 1, n),
        b'c' => seek(s, i + 1, n + 1),
        _ => seek(s, i + 1, n),
    }
}

core::arch::global_asm!(r#"
.globl _re_asm
_re_asm:
    mov x2, #0
    add x1, x0, x1
Lseek:
    cmp x0, x1
    b.eq Lre_end
    ldrb w3, [x0], #1
    cmp w3, #97
    b.ne Lseek
Lcandidate:
    cmp x0, x1
    b.eq Lre_end
    ldrb w3, [x0], #1
    sub w3, w3, #97
    cmp w3, #1
    b.ls Lcandidate
    cmp w3, #2
    cinc x2, x2, eq
    b Lseek
Lre_end:
    mov x0, x2
    ret
"#);

unsafe extern "C" {
    fn vm_asm(p: *const u8, len: usize) -> u64;
    fn json_asm(p: *const u8, len: usize) -> u64;
    fn re_asm(p: *const u8, len: usize) -> u64;
}

type Kernel = fn(&[u8]) -> u64;

// Each assembly entry takes the same read-only span, checks its length before
// every load and writes only volatile registers. The VM masks its index to
// two bits. Its four table offsets are 4 + 32*k, one eight-word handler each.
const CASES: [(&str, &[u8], u64, [Kernel; 3]); 3] = [
    ("vm", &[0, 1, 0, 2, 3], 0x7fff_ffff_ffff_fffe, [
        vm_loop, vm_fn, |s| unsafe { vm_asm(s.as_ptr(), s.len()) },
    ]),
    ("json", br#"{"k":["a\",b",42]}"#, 8, [
        |s| json_loop(s) as u64, |s| json_fn(s) as u64,
        |s| unsafe { json_asm(s.as_ptr(), s.len()) },
    ]),
    ("regex", b"aabbcacxabbbd", 2, [
        |s| re_loop(s) as u64, |s| re_fn(s) as u64,
        |s| unsafe { re_asm(s.as_ptr(), s.len()) },
    ]),
];

fn agree(kernels: &[Kernel; 3], input: &[u8]) -> u64 {
    let answer = kernels[0](input);
    assert_eq!(answer, kernels[1](input));
    assert_eq!(answer, kernels[2](input));
    answer
}

fn measure(name: &str, kind: &str, kernels: &[Kernel; 3], input: &[u8]) {
    let expected = agree(kernels, input).wrapping_mul(256);
    let mut samples = [[0u128; 9]; 3];
    for round in 0..9 {
        for turn in 0..3 {
            let k = (round + turn) % 3;
            let run = black_box(kernels[k]);
            let mut sum = 0u64;
            let start = Instant::now();
            for _ in 0..256 {
                sum = sum.wrapping_add(run(black_box(input)));
            }
            samples[k][round] = start.elapsed().as_nanos();
            assert_eq!(sum, expected);
        }
    }
    for (label, row) in ["loop", "functions", "assembly"].iter().zip(&mut samples) {
        row.sort_unstable();
        println!("{}\t{}\t{}\t{}\t{}\t{}", name, kind, label, row[4], input.len() * 256, expected);
    }
}

fn main() {
    // Large recursive calls require prior inspection of the generated code.
    let long = std::env::args().any(|arg| arg == "--long");
    let mut random = vec![0u8; 65536];
    let mut seed = 1u32;
    for b in &mut random {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        *b = (seed >> 24) as u8;
    }
    for (name, period, expected, kernels) in CASES {
        assert_eq!(agree(&kernels, period), expected);
        for end in 0..period.len() {
            agree(&kernels, &period[..end]);
        }
        for byte in 0..=255u8 {
            agree(&kernels, &[byte]);
        }
        for i in 0..64 {
            agree(&kernels, &random[i..i + 257]);
        }
        if long {
            let repeated: Vec<u8> = period.iter().copied().cycle().take(random.len()).collect();
            measure(name, "period", &kernels, &repeated);
            measure(name, "random", &kernels, &random);
        }
    }
}
