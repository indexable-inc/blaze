//! isa_floor: refuse a release arm64 binary whose code uses an instruction past the portable
//! baseline every supported machine runs (issue #3167: a v0.20261203.1 macOS `blaze` built with
//! the building Mac's `FEAT_CSSC` died with SIGILL on an M4, which has no CSSC).
//!
//!     blaze run -q -p scripts-release --bin isa_floor -- '{"files": ["<bin>", ...]}'
//!     blaze run -q -p scripts-release --bin isa_floor -- selftest

const DOC: &str = r#"isa_floor: check arm64 release binaries hold no instruction past the portable baseline.

    blaze run -q -p scripts-release --bin isa_floor -- '{"files": ["<bin>", ...]}'
    blaze run -q -p scripts-release --bin isa_floor -- selftest

The input is one JSON object:

    files   arm64 Mach-O or ELF64 executables to check (required)

Every executable section is read as AArch64 words. A word that encodes a FEAT_CSSC instruction
(`smin`/`smax`/`umin`/`umax` register or immediate, `abs`, `cnt`, `ctz` on a general register) is
refused: Apple M1 to M4 and Graviton 2/3 have no CSSC, and `portable_opt_machine` never enables
it. Each file's count and first offending addresses are printed; any one fails the check.
"#;

use std::{fs, path::Path};

use blaze_script::{
    fail,
    input::{self, Fields, Input, InputError},
};

const SCRIPT: &str = "isa_floor";

struct Args {
    files: Vec<String>,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["files"];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        Ok(Args { files: f.strs_required("files")? })
    }
}

/// A FEAT_CSSC encoding: `word & mask == value`, with the size bit (31) left out of `mask`.
struct Pattern {
    name: &'static str,
    mask: u32,
    value: u32,
}

/// FEAT_CSSC (Armv8.9 / Armv9.4) on general registers, as `blaze-emit`'s `enc::cssc_*` writes it.
const CSSC: [Pattern; 5] = [
    // `smax`/`umax`/`smin`/`umin Rd, Rn, Rm`: data-processing (2 source), opcode 0110xx.
    Pattern { name: "min/max (register)", mask: 0x7fe0_f000, value: 0x1ac0_6000 },
    // `smax`/`umax`/`smin`/`umin Rd, Rn, #imm8`: opc 00xx after `100011 1`.
    Pattern { name: "min/max (immediate)", mask: 0x7ff0_0000, value: 0x11c0_0000 },
    Pattern { name: "ctz", mask: 0x7fff_fc00, value: 0x5ac0_1800 },
    Pattern { name: "cnt", mask: 0x7fff_fc00, value: 0x5ac0_1c00 },
    Pattern { name: "abs", mask: 0x7fff_fc00, value: 0x5ac0_2000 },
];

/// One executable section: its virtual address and its bytes in the file.
struct Code<'a> {
    addr: u64,
    bytes: &'a [u8],
}

fn u32_at(b: &[u8], at: usize) -> Result<u32, String> {
    b.get(at..at + 4)
        .map(|s| u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
        .ok_or_else(|| format!("truncated at byte {at}"))
}

fn u64_at(b: &[u8], at: usize) -> Result<u64, String> {
    Ok(u64::from(u32_at(b, at)?) | (u64::from(u32_at(b, at + 4)?) << 32))
}

fn u16_at(b: &[u8], at: usize) -> Result<u16, String> {
    b.get(at..at + 2)
        .map(|s| u16::from_le_bytes([s[0], s[1]]))
        .ok_or_else(|| format!("truncated at byte {at}"))
}

fn slice(b: &[u8], offset: u64, size: u64) -> Result<&[u8], String> {
    let start = usize::try_from(offset).map_err(|_| format!("offset {offset} too large"))?;
    let len = usize::try_from(size).map_err(|_| format!("size {size} too large"))?;
    b.get(start..start.checked_add(len).ok_or("section end overflows")?).ok_or_else(|| {
        format!("section {offset:#x}+{size:#x} runs past the file's {} bytes", b.len())
    })
}

/// The executable sections of a thin arm64 Mach-O 64 image.
fn macho_code(b: &[u8]) -> Result<Vec<Code<'_>>, String> {
    const CPU_TYPE_ARM64: u32 = 0x0100_000c;
    const LC_SEGMENT_64: u32 = 0x19;
    const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x8000_0000;
    const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x0000_0400;
    const S_ZEROFILL: u32 = 0x1;
    if u32_at(b, 4)? != CPU_TYPE_ARM64 {
        return Err(format!("Mach-O cputype {:#x} is not arm64", u32_at(b, 4)?));
    }
    let ncmds = u32_at(b, 16)?;
    let mut at = 32usize;
    let mut out = Vec::new();
    for _ in 0..ncmds {
        let cmd = u32_at(b, at)?;
        let cmdsize = usize::try_from(u32_at(b, at + 4)?).map_err(|_| "cmdsize too large")?;
        if cmdsize < 8 {
            return Err(format!("load command at {at} has size {cmdsize}"));
        }
        if cmd == LC_SEGMENT_64 {
            let nsects = usize::try_from(u32_at(b, at + 64)?).map_err(|_| "nsects too large")?;
            for i in 0..nsects {
                let s = at + 72 + i * 80;
                let flags = u32_at(b, s + 64)?;
                if flags & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS) == 0
                    || flags & 0xff == S_ZEROFILL
                {
                    continue;
                }
                let addr = u64_at(b, s + 32)?;
                let size = u64_at(b, s + 40)?;
                let offset = u64::from(u32_at(b, s + 48)?);
                out.push(Code { addr, bytes: slice(b, offset, size)? });
            }
        }
        at += cmdsize;
    }
    Ok(out)
}

/// The executable sections of a little-endian AArch64 ELF64 image.
fn elf_code(b: &[u8]) -> Result<Vec<Code<'_>>, String> {
    const EM_AARCH64: u16 = 183;
    const SHT_NOBITS: u32 = 8;
    const SHF_EXECINSTR: u64 = 0x4;
    if b.get(4) != Some(&2) || b.get(5) != Some(&1) {
        return Err("ELF is not 64-bit little-endian".to_owned());
    }
    if u16_at(b, 18)? != EM_AARCH64 {
        return Err(format!("ELF e_machine {} is not AArch64", u16_at(b, 18)?));
    }
    let shoff = usize::try_from(u64_at(b, 0x28)?).map_err(|_| "e_shoff too large")?;
    let shentsize = usize::from(u16_at(b, 0x3a)?);
    let shnum = usize::from(u16_at(b, 0x3c)?);
    let mut out = Vec::new();
    for i in 0..shnum {
        let s = shoff + i * shentsize;
        if u32_at(b, s + 4)? == SHT_NOBITS || u64_at(b, s + 8)? & SHF_EXECINSTR == 0 {
            continue;
        }
        out.push(Code {
            addr: u64_at(b, s + 16)?,
            bytes: slice(b, u64_at(b, s + 24)?, u64_at(b, s + 32)?)?,
        });
    }
    Ok(out)
}

fn code_of(b: &[u8]) -> Result<Vec<Code<'_>>, String> {
    match b.get(..4) {
        Some([0xcf, 0xfa, 0xed, 0xfe]) => macho_code(b),
        Some([0x7f, b'E', b'L', b'F']) => elf_code(b),
        Some([0xca, 0xfe, 0xba, 0xbe]) => {
            Err("universal (fat) Mach-O: release binaries are thin arm64".to_owned())
        }
        _ => Err("neither a Mach-O 64 nor an ELF image".to_owned()),
    }
}

/// What one file holds past the baseline: per pattern, the count and up to 4 addresses.
#[derive(Default)]
struct Found {
    count: [usize; CSSC.len()],
    first: Vec<(u64, u32, &'static str)>,
}

fn scan(code: &[Code<'_>]) -> Found {
    let mut found = Found::default();
    for sec in code {
        for (i, w) in sec.bytes.chunks_exact(4).enumerate() {
            let word = u32::from_le_bytes([w[0], w[1], w[2], w[3]]);
            for (p, pat) in CSSC.iter().enumerate() {
                if word & pat.mask == pat.value {
                    found.count[p] += 1;
                    if found.first.len() < 4 {
                        found.first.push((
                            sec.addr + 4 * u64::try_from(i).unwrap_or(u64::MAX),
                            word,
                            pat.name,
                        ));
                    }
                }
            }
        }
    }
    found
}

fn check(path: &Path) -> Result<usize, String> {
    let bytes = fs::read(path).map_err(|e| format!("reading {}: {e}", path.display()))?;
    let code = code_of(&bytes).map_err(|e| format!("{}: {e}", path.display()))?;
    let scanned: usize = code.iter().map(|c| c.bytes.len()).sum();
    let found = scan(&code);
    let total: usize = found.count.iter().sum();
    if total == 0 {
        println!("{}: ok, {scanned} bytes of code, no FEAT_CSSC", path.display());
        return Ok(0);
    }
    let kinds: Vec<String> = CSSC
        .iter()
        .zip(found.count)
        .filter(|(_, n)| *n > 0)
        .map(|(p, n)| format!("{n} {}", p.name))
        .collect();
    let first: Vec<String> =
        found.first.iter().map(|(a, w, n)| format!("{a:#x}: {w:#010x} ({n})")).collect();
    eprintln!(
        "::error::{} holds {total} FEAT_CSSC instruction(s) ({}), which SIGILL on Apple M1-M4 and Graviton 2/3 \
         (issue #3167): build it with the portable machine (`portable_opt_machine`), not the building CPU's. \
         First: {}",
        path.display(),
        kinds.join(", "),
        first.join("; ")
    );
    Ok(total)
}

/// A minimal arm64 Mach-O with one `__TEXT,__text` section holding `words`.
#[cfg_attr(not(test), allow(dead_code))]
fn macho_with(words: &[u32]) -> Vec<u8> {
    let mut b = Vec::new();
    let text_off = 32 + 72 + 80;
    for v in [0xfeed_facfu32, 0x0100_000c, 0, 2, 1, 72 + 80, 0, 0] {
        b.extend_from_slice(&v.to_le_bytes());
    }
    // LC_SEGMENT_64, one section.
    b.extend_from_slice(&0x19u32.to_le_bytes());
    b.extend_from_slice(&(72u32 + 80).to_le_bytes());
    b.extend_from_slice(b"__TEXT\0\0\0\0\0\0\0\0\0\0");
    b.extend_from_slice(&[0u8; 32]); // vmaddr, vmsize, fileoff, filesize
    b.extend_from_slice(&[0u8; 8]); // maxprot, initprot
    b.extend_from_slice(&1u32.to_le_bytes());
    b.extend_from_slice(&0u32.to_le_bytes());
    // section_64
    b.extend_from_slice(b"__text\0\0\0\0\0\0\0\0\0\0");
    b.extend_from_slice(b"__TEXT\0\0\0\0\0\0\0\0\0\0");
    b.extend_from_slice(&0x1_0000_0000u64.to_le_bytes());
    b.extend_from_slice(&(4 * u64::try_from(words.len()).expect("few words")).to_le_bytes());
    b.extend_from_slice(&u32::try_from(text_off).expect("small offset").to_le_bytes());
    b.extend_from_slice(&[0u8; 12]); // align, reloff, nreloc
    b.extend_from_slice(&0x8000_0400u32.to_le_bytes());
    b.extend_from_slice(&[0u8; 12]); // reserved1..3
    assert_eq!(b.len(), text_off);
    for w in words {
        b.extend_from_slice(&w.to_le_bytes());
    }
    b
}

fn selftest() -> Result<(), String> {
    // From the #3167 crash: `umin x12, x9, x10`, then baseline `cmp`, `b.lo`, `ret`, `cnt v0.8b`.
    let crashing = macho_with(&[0x9aca_6d2c, 0xf101_019f, 0x5400_0463, 0xd65f_03c0, 0x0e20_5800]);
    let found = scan(&code_of(&crashing)?);
    if found.count != [1, 0, 0, 0, 0] || found.first.first().map(|f| f.0) != Some(0x1_0000_0000) {
        return Err(format!("expected one register min/max at 0x100000000, got {:?}", found.count));
    }
    // Every CSSC form `blaze-emit` writes, in 32- and 64-bit.
    let cssc = [
        0x1ac0_6000u32,
        0x9ac0_6c00,
        0x11c0_0400,
        0x91cc_0000,
        0xdac0_1800,
        0x5ac0_1c00,
        0xdac0_2000,
    ];
    let found = scan(&code_of(&macho_with(&cssc))?);
    if found.count.iter().sum::<usize>() != cssc.len() {
        return Err(format!("expected {} CSSC forms, got {:?}", cssc.len(), found.count));
    }
    // Neighbours that are not CSSC: `udiv`, `lslv`, `add #imm`, `addg`, `rbit`, `clz`, `rev`.
    let base = [
        0x9ac2_0820u32,
        0x9ac2_2020,
        0x9100_0400,
        0x9180_0000,
        0xdac0_0000,
        0xdac0_1000,
        0xdac0_0c00,
    ];
    let found = scan(&code_of(&macho_with(&base))?);
    if found.count.iter().sum::<usize>() != 0 {
        return Err(format!("baseline instructions counted as CSSC: {:?}", found.count));
    }
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() != 1 {
        eprint!("usage: {SCRIPT} '<json>' | selftest\n\n{DOC}");
        std::process::exit(1);
    }
    if args[0] == "selftest" {
        if let Err(e) = selftest() {
            fail(SCRIPT, &e);
        }
        println!("{SCRIPT} selftest: ok");
        return;
    }
    let given: Args = input::read(&args[0])
        .and_then(|v| input::of(&v, ""))
        .unwrap_or_else(|e| fail(SCRIPT, &e.0));
    let mut bad = 0usize;
    for file in &given.files {
        match check(Path::new(file)) {
            Ok(n) => bad += n,
            Err(e) => fail(SCRIPT, &e),
        }
    }
    if bad > 0 {
        fail(SCRIPT, &format!("{bad} instruction(s) past the portable arm64 baseline"));
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn selftest() {
        super::selftest().expect("isa_floor selftest must pass");
    }
}
