# Three state machines on Apple silicon

These are benchmark inputs. No timings or compilation results yet. Each pair uses
the same read-only byte slice. The assembly takes its address in x0 and byte count
in x1 and returns the answer in x0. Concatenate blocks of each language separately.

## Bytecode

The low two bits select increment, double, invert or shift right. Arithmetic wraps
at 64 bits. Each handler in the assembly has its own indirect jump. The table
stores byte offsets from its start and stays within 256 bytes.

```bl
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
```

```asm
.text
.p2align 2
.macro fetch_op
    cbz x1, Lvm_end
    ldrb w4, [x0], #1
    sub x1, x1, #1
    and w4, w4, #3
    ldrb w4, [x3, x4]
    add x4, x3, x4
    br x4
.endm
.globl _vm_asm
_vm_asm:
    mov x2, #0
    adr x3, Lops
    fetch_op
Lops:
    .byte Linc-Lops, Ltwice-Lops, Linvert-Lops, Lhalf-Lops
Linc:
    add x2, x2, #1
    fetch_op
Ltwice:
    lsl x2, x2, #1
    fetch_op
Linvert:
    mvn x2, x2
    fetch_op
Lhalf:
    lsr x2, x2, #1
    fetch_op
Lvm_end:
    mov x0, x2
    ret
```

## JSON structural lexer

Count completed strings and the six punctuation tokens outside strings. An
escape consumes one following byte. Ignore all other bytes and incomplete
strings. This measures structural scanning only. It omits validation and
scalar tokenization.

```bl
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
```

```asm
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
```

## Regular expression

Count matches of `ab*c` anywhere. An `a` in the middle starts a new candidate.

```bl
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
```

```asm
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
```

## Measurement protocol

Generate 65,536 bytes per machine by repeating its row and truncating.
Also run each machine on the same random stream. Start with unsigned 32-bit
state 1. Before each byte update it to `1664525 * state + 1013904223`
modulo 2³² and take the high byte.

| Machine | One period | Answer for one period |
|---|---|---|
| Bytecode | hex `00 01 00 02 03` | `0x7ffffffffffffffe` |
| JSON | ASCII `{"k":["a\",b",42]}` | 8 |
| Expression | ASCII `aabbcacxabbbd` | 2 |

Check the three answers against one another on every prefix of a period,
empty input, each single byte, and overlapping 257-byte windows starting at
offsets 0 through 63 of the random stream. All writes are local. Check the
full inputs separately. First inspect generated code for stack growth across
a cycle. If present, record the failure and skip large recursive runs.

Use a single thread and speed optimization. Pass runtime inputs through an
opaque call boundary and consume every answer in a wrapping sum. Warm each
variant once. Rotate loop, functions and assembly through first place over
nine rounds of 256 calls each. Report the median cycles and instructions per
byte, peak resident memory, code size including tables, checksum, CPU and
compiler revision. Inspect the hot path for stack traffic, calls and distinct
dispatch sites. Leave unavailable counters blank.
