//! The compiler a script spawns, answered by blaze inside the sandbox (rule 1: never the real
//! rustc). A script is told `RUSTC=rustc`; the runner's process host hands each spawn here.
//!
//! - `rustc --version`, `-V`, `-vV`, `-Vv` (evm2), `--version --verbose` (either order), `-V -v`: the pinned
//!   nightly's text, `host:` the build's host. Every version probe of tempo's scripts is one of
//!   these.
//! - A try-compile (a snippet given by file or stdin, with `--emit`, `--crate-type` and the
//!   like): read by [`crate::probe_ask::classify`], keyed by what its verdict depends on
//!   ([`crate::probe_ask::Compile::key`]) and answered by [`crate::probe_ask::answer`]: decided
//!   by blaze from the snippet where it can, else by a table of answers for the pinned nightly
//!   ([`Table`]). A probe neither answers is the runtime's `CannotAnswerYet`, which fails that
//!   one script naming the probe.
//! - `cargo -V` (`--version`, `version`): the pinned nightly's cargo line ([`blaze_pins::CARGO_V`]),
//!   a fact of the pin keyed with the rustc text ([`answers_id`]); any other cargo command is
//!   routed like any other program.
//! - Any other program (a C compiler, `git`, `cmake`, `pkg-config`) is routed by the runner
//!   (blaze-proc-macro `spawn_route`): answered by the C mode or refused. A spawn is never
//!   answered with an error the script could swallow: a version probe that fails is taken by
//!   most scripts as "an old compiler" (`.output().ok()?`).

#![blaze::sans_io]

use blaze_ids::{ContentId, Hasher};
use blaze_own::Alloc;

use blaze_pins::{CARGO_V, COMMIT_DATE, COMMIT_HASH, RELEASE, RUSTC_LLVM, RUSTC_V};

use crate::guarded::{GuardedString, GuardedVec, Scratch};
use crate::probe_ask::{Ask, classify};

// The version answers are the pin's facts (tools/pins/rust.txt and the recorded `rustc -vV` in
// tools/pins/answers/rustc.json, read at compile time by blaze-pins): what `rustc -V` and `cargo -V`
// print, the commit and release, and the `LLVM version:` portable-atomic reads. A script that
// asks the toolchain's cargo for its version (codspeed) is told `CARGO_V`, a fact of the pin,
// never a program run.

/// Whether a spawn of `cargo` with `args` is a version question the pin answers: `-V`,
/// `--version` or the `version` command, alone. `-vV` and `version --verbose` print the
/// host's libgit2, curl and OS lines, which are no fact of the pin: not answered here.
pub fn is_cargo_version(program: &str, args: &[&str]) -> bool {
    let name = program.rsplit('/').next().unwrap_or(program);
    name == "cargo" && matches!(args, ["-V"] | ["--version"] | ["version"])
}

/// The text `cargo -V` prints.
pub fn cargo_version<'a>(alloc: Alloc<'a>) -> GuardedString<'a> {
    with alloc = alloc {
        let mut out = GuardedString::from_str(CARGO_V);
        out.push('\n');
        out
    }
}

/// The programs of a C toolchain a script spawns through `cc`, `cmake` or by hand: answered
/// by the C mode ([`crate::key::CMode`]), never refused, never run in `check`.
pub const C_TOOLS: &[&str] = &[
    "ar", "as", "c++", "cc", "clang", "clang++", "cmake", "cpp", "g++", "gcc", "ld", "llvm-ar", "nasm", "pkg-config", "ranlib", "xcrun",
];

/// Whether `program` (a path or a name) is a C toolchain program.
pub fn is_c_tool(program: &str) -> bool {
    let name = program.rsplit('/').next().unwrap_or(program);
    C_TOOLS.contains(&name)
}

/// Native tools other than the C toolchain that make a script's native code or its inputs
/// (`perl` for sha3-asm's assembly, `make` after a `configure`): deferred in `check` like the C
/// toolchain (D53), refused in a build until they run as sandboxed tools.
pub const NATIVE_TOOLS: &[&str] = &["gmake", "make", "perl"];

/// Whether the spawn of `program` with `args` is one `check` defers: a C toolchain program, a
/// [`NATIVE_TOOLS`] one, or a shell running a `configure` script (tikv-jemalloc-sys).
pub fn is_deferred_tool(program: &str, args: &[&str]) -> bool {
    let name = program.rsplit('/').next().unwrap_or(program);
    (is_c_tool(name) && !crate::c_tasks_probe::is_probe(program, args))
        || NATIVE_TOOLS.contains(&name)
        || (matches!(name, "sh" | "bash") && args.first().is_some_and(|script| script.rsplit('/').next() == Some("configure")))
}

/// The text `rustc` prints for a version request.
pub fn version<'a>(verbose: bool, host: &str, alloc: Alloc<'a>) -> GuardedString<'a> {
    with alloc = alloc { version_text(verbose, host) }
}

fn version_text<'a>(verbose: bool, host: &str) -> GuardedString<'a> using alloc: Alloc<'a> {
    let mut out = GuardedString::from_str(RUSTC_V);
    out.push('\n');
    if verbose {
        for (key, value) in [
            ("binary", "rustc"),
            ("commit-hash", COMMIT_HASH),
            ("commit-date", COMMIT_DATE),
            ("host", host),
            ("release", RELEASE),
            ("LLVM version", RUSTC_LLVM),
        ] {
            out.push_str(key);
            out.push_str(": ");
            out.push_str(value);
            out.push('\n');
        }
    }
    out
}

/// First-section target feature names accepted by the pinned nightly `rustc` (`1.101.0-nightly`,
/// `16d1ffac1`) for `--print target-features --target <triple>`, keyed by target architecture.
/// One canonical sans-IO home shared by `blaze-fact-shim`, `facts`, `BlazeProbeChecker`, and
/// `answer_rustc_print` (Rule 1, Rule 30).
const TARGET_FEATURES_AARCH64: &[&str] = &[
    "aes", "bf16", "bti", "crc", "crt-static", "cssc", "dit", "dotprod", "dpb", "dpb2", "ecv",
    "f32mm", "f64mm", "faminmax", "fcma", "fhm", "flagm", "flagm2", "fp16", "fp8", "fp8dot2",
    "fp8dot4", "fp8fma", "frintts", "hbc", "i8mm", "jsconv", "lor", "lse", "lse128", "lse2",
    "lut", "mops", "mte", "neon", "outline-atomics", "paca", "pacg", "pan", "pauth-lr", "pmuv3",
    "rand", "ras", "rcpc", "rcpc2", "rcpc3", "rdm", "sb", "sha2", "sha3", "sm4", "sme",
    "sme-b16b16", "sme-f16f16", "sme-f64f64", "sme-f8f16", "sme-f8f32", "sme-fa64", "sme-i16i64",
    "sme-lutv2", "sme2", "sme2p1", "spe", "ssbs", "ssve-fp8dot2", "ssve-fp8dot4", "ssve-fp8fma",
    "sve", "sve-b16b16", "sve2", "sve2-aes", "sve2-bitperm", "sve2-sha3", "sve2-sm4", "sve2p1",
    "v8.1a", "v8.2a", "v8.3a", "v8.4a", "v8.5a", "v8.6a", "v8.7a", "v8.8a", "v8.9a", "v9.1a",
    "v9.2a", "v9.3a", "v9.4a", "v9.5a", "v9a", "vh", "wfxt",
];

const TARGET_FEATURES_X86: &[&str] = &[
    "adx", "aes", "amx-avx512", "amx-bf16", "amx-complex", "amx-fp16", "amx-fp8", "amx-int8",
    "amx-movrs", "amx-tile", "apxf", "avx", "avx10.1", "avx10.2", "avx2", "avx512bf16",
    "avx512bitalg", "avx512bw", "avx512cd", "avx512dq", "avx512f", "avx512fp16", "avx512ifma",
    "avx512vbmi", "avx512vbmi2", "avx512vl", "avx512vnni", "avx512vp2intersect", "avx512vpopcntdq",
    "avxifma", "avxneconvert", "avxvnni", "avxvnniint16", "avxvnniint8", "bmi1", "bmi2",
    "clflushopt", "cmpxchg16b", "crt-static", "ermsb", "f16c", "fma", "fma4", "fxsr", "gfni",
    "kl", "lahfsahf", "lzcnt", "movbe", "movdir64b", "movdiri", "movrs", "pclmulqdq", "popcnt",
    "prfchw", "rdrand", "rdseed", "rtm", "sha", "sha512", "sm3", "sm4", "sse", "sse2", "sse3",
    "sse4.1", "sse4.2", "sse4a", "ssse3", "tbm", "vaes", "vpclmulqdq", "widekl", "x87", "xop",
    "xsave", "xsavec", "xsaveopt", "xsaves",
];

const TARGET_FEATURES_WASM: &[&str] = &[
    "atomics", "bulk-memory", "crt-static", "exception-handling", "extended-const", "gc",
    "multivalue", "mutable-globals", "nontrapping-fptoint", "reference-types", "relaxed-simd",
    "sign-ext", "simd128", "tail-call", "wide-arithmetic",
];

const TARGET_FEATURES_RISCV: &[&str] = &[
    "a", "b", "c", "crt-static", "d", "e", "f", "m", "relax", "rva23u64", "supm",
    "unaligned-scalar-mem", "unaligned-vector-mem", "v", "za128rs", "za64rs", "zaamo", "zabha",
    "zacas", "zalrsc", "zama16b", "zawrs", "zba", "zbb", "zbc", "zbkb", "zbkc", "zbkx", "zbs",
    "zca", "zcb", "zcmop", "zdinx", "zfa", "zfbfmin", "zfh", "zfhmin", "zfinx", "zhinx",
    "zhinxmin", "zic64b", "zicbom", "zicbop", "zicboz", "ziccamoa", "ziccif", "zicclsm",
    "ziccrse", "zicntr", "zicond", "zicsr", "zifencei", "zihintntl", "zihintpause", "zihpm",
    "zimop", "zk", "zkn", "zknd", "zkne", "zknh", "zkr", "zks", "zksed", "zksh", "zkt", "zmmul",
    "ztso", "zvbb", "zvbc", "zve32f", "zve32x", "zve64d", "zve64f", "zve64x", "zvfbfmin",
    "zvfbfwma", "zvfh", "zvfhmin", "zvkb", "zvkg", "zvkn", "zvknc", "zvkned", "zvkng", "zvknha",
    "zvknhb", "zvks", "zvksc", "zvksed", "zvksg", "zvksh", "zvkt", "zvl1024b", "zvl128b",
    "zvl16384b", "zvl2048b", "zvl256b", "zvl32768b", "zvl32b", "zvl4096b", "zvl512b", "zvl64b",
    "zvl65536b", "zvl8192b",
];

const TARGET_FEATURES_ARM: &[&str] = &[
    "aclass", "acquire-release", "aes", "bf16", "crc", "crt-static", "d32", "dotprod", "dsp",
    "fp-armv8", "fp16", "fp64", "fpregs", "i8mm", "mclass", "mve", "mve.fp", "neon", "rclass",
    "sha2", "soft-float", "thumb-mode", "thumb2", "trustzone", "v5te", "v6", "v6k", "v6m",
    "v6t2", "v7", "v8", "v8.1m.main", "v8m", "v8m.main", "vfp2", "vfp2sp", "vfp3", "vfp4",
    "virtualization",
];

const TARGET_FEATURES_POWERPC: &[&str] = &[
    "altivec", "crt-static", "msync", "partword-atomics", "power10-vector", "power8-altivec",
    "power8-crypto", "power8-vector", "power9-altivec", "power9-vector", "quadword-atomics",
    "vsx",
];

const TARGET_FEATURES_S390X: &[&str] = &[
    "backchain", "concurrent-functions", "crt-static", "deflate-conversion", "enhanced-sort",
    "guarded-storage", "high-word", "message-security-assist-extension12",
    "message-security-assist-extension3", "message-security-assist-extension4",
    "message-security-assist-extension5", "message-security-assist-extension8",
    "message-security-assist-extension9", "miscellaneous-extensions-2",
    "miscellaneous-extensions-3", "miscellaneous-extensions-4", "nnp-assist",
    "transactional-execution", "vector", "vector-enhancements-1", "vector-enhancements-2",
    "vector-enhancements-3", "vector-packed-decimal", "vector-packed-decimal-enhancement",
    "vector-packed-decimal-enhancement-2", "vector-packed-decimal-enhancement-3",
];

const TARGET_FEATURES_LOONGARCH: &[&str] = &[
    "32s", "crt-static", "d", "div32", "f", "frecipe", "lam-bh", "lamcas", "lasx", "lbt",
    "ld-seq-sa", "lsx", "lvz", "relax", "scq", "ual",
];

/// Header printed before the first-section feature list of `rustc --print target-features`.
pub const TARGET_FEATURES_HEADER: &str = "Features supported by rustc for this target:\n";

/// Canonical sorted first-section feature list accepted by the pinned nightly `rustc` for
/// `target` (`--print target-features`), or `None` for an unrecognized target architecture.
pub fn target_features_list(target: &str) -> Option<&'static [&'static str]> {
    // These feature-only cross targets have no downloadable archive here.
    // Keep them exact: an architecture prefix alone is not evidence of a target.
    const FEATURE_ONLY: &[&str] = &[
        "i686-unknown-linux-gnu", "armv7-unknown-linux-gnueabihf", "thumbv7em-none-eabihf",
        "riscv64gc-unknown-linux-gnu", "riscv32imac-unknown-none-elf", "powerpc64le-unknown-linux-gnu",
        "s390x-unknown-linux-gnu", "loongarch64-unknown-linux-gnu",
    ];
    let (arch, _) = target.split_once('-')?;
    if !FEATURE_ONLY.contains(&target)
        && !blaze_pins::ARCHIVES.iter().any(|row| row.host == target || row.target == target)
        && ![crate::key::RUSTC_ANSWERS, crate::key::OWN_TARGET_ANSWERS].iter().any(|answers| {
            crate::toolchain::object(answers, "targets", 0)
                .and_then(|(rows, _)| crate::toolchain::object(rows, target, 0))
                .is_some()
        })
    {
        return None;
    }
    let features: &'static [&'static str] = if matches!(arch, "aarch64" | "aarch64_be" | "aarch64_32" | "arm64ec" | "arm64e") {
        TARGET_FEATURES_AARCH64
    } else if matches!(arch, "x86_64" | "x86_64h" | "i686" | "i586" | "i386" | "x86") {
        TARGET_FEATURES_X86
    } else if matches!(arch, "wasm32" | "wasm64") {
        TARGET_FEATURES_WASM
    } else if arch.strip_prefix("riscv32").or_else(|| arch.strip_prefix("riscv64"))
        .is_some_and(|suffix| suffix.bytes().all(|b| b"iemafdcg".contains(&b))) {
        TARGET_FEATURES_RISCV
    } else if matches!(arch, "arm" | "armeb")
        || arch.strip_prefix("armv").or_else(|| arch.strip_prefix("thumbv")).or_else(|| arch.strip_prefix("armebv"))
            .is_some_and(|v| v.as_bytes().first().is_some_and(u8::is_ascii_digit) && v.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'.')) {
        TARGET_FEATURES_ARM
    } else if matches!(arch, "powerpc" | "powerpc64" | "powerpc64le" | "powerpc64le_elfv2") {
        TARGET_FEATURES_POWERPC
    } else if arch == "s390x" {
        TARGET_FEATURES_S390X
    } else if matches!(arch, "loongarch32" | "loongarch64") {
        TARGET_FEATURES_LOONGARCH
    } else {
        return None;
    };
    Some(features)
}

/// Returns the deterministic `rustc --print target-features --target <target>` output for the
/// pinned nightly compiler, or `None` for an unrecognized target architecture (Rule 3: never guess).
pub fn target_features<'a>(target: &str) -> Option<GuardedString<'a>> using alloc: Alloc<'a> {
    let features = target_features_list(target)?;
    let mut out = GuardedString::from_str(TARGET_FEATURES_HEADER);
    for &feat in features {
        out.push_str("    ");
        out.push_str(feat);
        out.push('\n');
    }
    out.push('\n');
    Some(out)
}

/// One answer of the table: did the pinned nightly accept the snippet.
#[derive(Clone, Copy, Debug)]
pub struct Row {
    pub key: ContentId,
    pub accepted: bool,
}

/// One try-compile tempo's scripts make, answered for the pinned nightly by reading, with the
/// reason it is true for this compiler. Never by running rustc (rule 1).
#[derive(Clone, Copy, Debug)]
pub struct Known {
    /// The script and the question, for people.
    pub probe: &'static str,
    /// The arguments its verdict depends on, as the script gives them, without the input, the
    /// output paths and `--target`: the row is keyed for the target it is made for
    /// ([`pinned_rows`]), so its reason must hold for any target that ships [`Known::needs`].
    pub args: &'static [&'static str],
    pub snippet: &'static str,
    pub accepted: bool,
    pub why: &'static str,
    /// The toolchain crates the reason rests on (`core`, `std`, `proc_macro`): the row is made
    /// for a target only when its sysroot holds each.
    pub needs: &'static [&'static str],
}

/// The table's rows for `target`, sorted by key: each known probe's key as
/// [`crate::probe_ask::Compile::key`] makes it for a probe of `target` with its arguments.
///
/// Arguments that do not describe a try-compile contribute no answer. The shipped rows
/// are checked by `pinned_rows_read_as_try_compiles` (tests.rs).
pub fn pinned_rows<'a>(target: &str, known: &[Known]) -> GuardedVec<'a, Row> using alloc: Alloc<'a> {
    let mut rows = GuardedVec::from_iter(known.iter().filter_map(|k| pinned_row(target, k)));
    rows.sort_unstable_by_key(|row| row.key);
    rows
}

fn pinned_row(target: &str, known: &Known) -> Option<Row> using alloc: Alloc<'_> {
    let mut args = Scratch::with_capacity(known.args.len().saturating_add(1));
    args.extend_from_slice(known.args);
    args.push("-");
    let Ok(Ask::Compile(compile)) = classify(args.as_slice(), alloc) else { return None };
    let key = compile.key(target, known.snippet.as_bytes());
    Some(Row { key, accepted: known.accepted })
}

/// The answers for the pinned nightly, sorted by key: [`pinned_rows`] of the known probes and
/// the [`crate::probe_ask::ships_key`] facts of the side's sysroot. A try-compile neither blaze
/// nor a row answers is the runtime's `CannotAnswerYet`.
#[derive(Clone, Copy, Debug)]
pub struct Table<'t> {
    pub rows: &'t [Row],
}

impl Table<'_> {
    pub const EMPTY: Table<'static> = Table { rows: &[] };

    pub fn answer(&self, key: &ContentId) -> Option<bool> {
        let Ok(at) = self.rows.binary_search_by(|row| row.key.cmp(key)) else { return None };
        self.rows.get(at).map(|row| row.accepted)
    }

    /// What the base key holds of the answers: the version text and the rows.
    pub fn id(&self) -> ContentId {
        answers_id(self)
    }
}

/// The identity of everything a spawn can be answered with.
pub fn answers_id(table: &Table<'_>) -> ContentId {
    let mut hasher = Hasher::new("blaze v2 build-script answers 4");
    hasher.part(RUSTC_V.as_bytes()).part(COMMIT_HASH.as_bytes()).part(RUSTC_LLVM.as_bytes()).part(CARGO_V.as_bytes());
    hasher.part(crate::probe_ask::DECIDER.as_bytes());
    hasher.part(COMMIT_DATE.as_bytes()).part(RELEASE.as_bytes());
    for row in table.rows {
        hasher.id(&row.key).update(&[u8::from(row.accepted)]);
    }
    hasher.finish()
}
