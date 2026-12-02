//! Binary wire protocol between `blaze-llvm` and the confined `blaze-opt` child helper,
//! version 1 (`helper/wire.h` is the C++ side, held byte-equal by `tests.rs`).
//!
//! Every message travels over descriptor 3 behind a 4-byte big-endian body length prefix
//! (`PREFIX = 4`, matching `bstd::procs::PREFIX`). Every integer inside a body is big-endian.
//! Unlike `blaze-cfront`, `blaze-opt` opens zero files and serves many compile jobs over one
//! confined process, creating and destroying a fresh `llvm::LLVMContext` per job.
//!
//! | tag    | direction      | body                                                               |
//! |--------|----------------|--------------------------------------------------------------------|
//! | `0x01` | helper -> host | `Hello`: `magic[8]`, `u16 version`, `u8 confinement`,              |
//! |        |                | `u16 llvm_major`, `u16 llvm_minor`, `u16 llvm_patch`               |
//! | `0x02` | helper -> host | `Out`: `u32 job_id`, `u8 kind` (1 Obj, 2 Remarks, 3 Bc), `bytes`   |
//! | `0x03` | helper -> host | `Done`: `u32 job_id`, `u8 status` (0 Ok, 1 Verify, 2 Pipe, 3 Cg),  |
//! |        |                | `message` (UTF-8)                                                  |
//! | `0x81` | host -> helper | `Compile`: `magic[8]`, `u32 job_id`, `u8 opt_level`,               |
//! |        |                | `u8 emit_bitcode`, `u16 triple_len + triple`, `u16 cpu_len + cpu`, |
//! |        |                | `u32 features_len + features`, `u16 pipeline_len + pipeline`,      |
//! |        |                | `u16 root_sym_len + root_sym`, `u32 ir_len + ir_bytes`,            |
//! |        |                | `u32 offered_count`, each (`u16 sym_len + sym`, `u32 bc_len + bc`) |
//! | `0x82` | host -> helper | `Shutdown`: `magic[8]`                                             |

#![blaze::sans_io]

use blaze_own::{AString, AVec, Alloc, Vec};

/// Protocol magic bytes (`"BZOP01\0\0"`).
pub const MAGIC: [u8; 8] = *b"BZOP01\0\0";

/// Protocol version spoken by both sides.
pub const VERSION: u16 = 1;

/// 4-byte big-endian length prefix (`bstd::procs::PREFIX`).
pub const PREFIX: usize = 4;

/// Maximum bytes in a single `Out` chunk sent by the helper (1 MiB).
pub const MOST_OUT_PIECE: usize = 1 << 20;

/// Maximum offered callee bitcode slices accepted in a single `Compile` request (rule 18).
pub const MOST_OFFERED: u32 = 4096;

/// Confinement applied by the helper before sending `Hello`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum Confinement {
    /// No OS sandbox applied (refused wherever the OS provides one).
    None = 0,
    /// macOS Seatbelt `(deny default)` profile.
    Seatbelt = 1,
    /// Linux seccomp-BPF filter denying filesystem/socket/exec/fork/ptrace syscalls.
    Seccomp = 2,
    /// Linux seccomp-BPF filter plus zero-path Landlock ruleset.
    SeccompLandlock = 3,
}

impl Confinement {
    pub const fn from_byte(byte: u8) -> Option<Confinement> {
        match byte {
            0 => Some(Confinement::None),
            1 => Some(Confinement::Seatbelt),
            2 => Some(Confinement::Seccomp),
            3 => Some(Confinement::SeccompLandlock),
            _ => None,
        }
    }

    /// Whether `self` covers the confinement `want` required by the host platform.
    pub const fn covers(self, want: Confinement) -> bool {
        (self as u8) == (want as u8)
            || (matches!(want, Confinement::Seccomp) && matches!(self, Confinement::SeccompLandlock))
    }
}

/// Optimization level sent in a [`CompileRequest`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum OptLevel {
    O0 = 0,
    O1 = 1,
    O2 = 2,
    O3 = 3,
    Os = 4,
    Oz = 5,
}

impl OptLevel {
    pub const fn from_byte(byte: u8) -> Option<OptLevel> {
        match byte {
            0 => Some(OptLevel::O0),
            1 => Some(OptLevel::O1),
            2 => Some(OptLevel::O2),
            3 => Some(OptLevel::O3),
            4 => Some(OptLevel::Os),
            5 => Some(OptLevel::Oz),
            _ => None,
        }
    }
}

/// Which output buffer an `Out` chunk appends to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum OutKind {
    /// Relocatable native object (Mach-O or ELF).
    Object = 1,
    /// LLVM YAML optimization remarks (`inline|always-inline`).
    Remarks = 2,
    /// Post-simplification LLVM bitcode for downstream offer sets.
    Bitcode = 3,
    /// Target assembly text (e.g. `.ptx` for NVPTX or `.s` for AMDGPU).
    Assembly = 4,
}

impl OutKind {
    pub const fn from_byte(byte: u8) -> Option<OutKind> {
        match byte {
            1 => Some(OutKind::Object),
            2 => Some(OutKind::Remarks),
            3 => Some(OutKind::Bitcode),
            4 => Some(OutKind::Assembly),
            _ => None,
        }
    }
}

/// Completion status of a single compile job reported in `Done`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum DoneStatus {
    /// Succeeded; object bytes (and optional remarks/bitcode) were emitted.
    Ok = 0,
    /// Input `.ll` / offered bitcode failed parsing or LLVM IR verification.
    VerifyErr = 1,
    /// Optimization pipeline failed or named an unknown pipeline.
    PipelineErr = 2,
    /// Target lookup, TargetMachine setup, or object emission failed.
    CodegenErr = 3,
}

impl DoneStatus {
    pub const fn from_byte(byte: u8) -> Option<DoneStatus> {
        match byte {
            0 => Some(DoneStatus::Ok),
            1 => Some(DoneStatus::VerifyErr),
            2 => Some(DoneStatus::PipelineErr),
            3 => Some(DoneStatus::CodegenErr),
            _ => None,
        }
    }
}

/// One offered callee bitcode slice attached to a [`CompileRequest`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OfferedBc<'a> {
    /// Canonical symbol name (`__bz_o<64-hex>`).
    pub symbol: &'a str,
    /// Pre-simplified LLVM bitcode bytes.
    pub bitcode: &'a [u8],
}

/// Host -> helper compile request body.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CompileRequest<'a> {
    pub job_id: u32,
    pub opt_level: OptLevel,
    pub emit_bitcode: bool,
    pub triple: &'a str,
    pub cpu: &'a str,
    pub features: &'a str,
    pub pipeline: &'a str,
    pub root_sym: &'a str,
    pub ir_bytes: &'a [u8],
    pub offered_bc: &'a [OfferedBc<'a>],
}

/// Assembled response for one completed compile job.
#[derive(Debug)]
pub struct CompileResponse<'a> {
    pub job_id: u32,
    pub status: DoneStatus,
    pub object: AVec<'a, u8>,
    pub remarks: AVec<'a, u8>,
    pub bitcode: AVec<'a, u8>,
    pub assembly: AVec<'a, u8>,
    pub error: AString<'a>,
}

/// One message decoded from the helper (borrows the frame body).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FromHelper<'b> {
    Hello {
        version: u16,
        confinement: Confinement,
        llvm_major: u16,
        llvm_minor: u16,
        llvm_patch: u16,
    },
    Out {
        job_id: u32,
        kind: OutKind,
        bytes: &'b [u8],
    },
    Done {
        job_id: u32,
        status: DoneStatus,
        message: &'b str,
    },
}

/// Why a wire message was refused during decoding.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WireFault {
    Empty,
    BadMagic,
    UnknownTag(u8),
    Short { tag: u8 },
    Long { tag: u8 },
    UnknownConfinement(u8),
    UnknownOptLevel(u8),
    UnknownOut(u8),
    UnknownStatus(u8),
    InvalidBool { tag: u8, byte: u8 },
    TooManyOffered { count: u32 },
    NotUtf8 { tag: u8 },
}

/// Why a host -> helper message could not be encoded.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EncodeFault {
    FieldTooLong { field: &'static str },
    TooManyOffered { count: usize },
    MessageTooLong,
}

/// Decodes one helper -> host message body (after its 4-byte length prefix).
pub fn decode_from_helper(body: &[u8]) -> Result<FromHelper<'_>, WireFault> {
    let (&tag, rest) = body.split_first().ok_or(WireFault::Empty)?;
    let short = WireFault::Short { tag };
    let exact = |slice: &[u8], len: usize| match slice.len() {
        n if n < len => Err(WireFault::Short { tag }),
        n if n > len => Err(WireFault::Long { tag }),
        _ => Ok(()),
    };
    match tag {
        0x01 => {
            exact(rest, 8 + 2 + 1 + 2 + 2 + 2)?;
            if rest[..8] != MAGIC {
                return Err(WireFault::BadMagic);
            }
            let version = u16::from_be_bytes([rest[8], rest[9]]);
            let confinement = Confinement::from_byte(rest[10]).ok_or(WireFault::UnknownConfinement(rest[10]))?;
            let llvm_major = u16::from_be_bytes([rest[11], rest[12]]);
            let llvm_minor = u16::from_be_bytes([rest[13], rest[14]]);
            let llvm_patch = u16::from_be_bytes([rest[15], rest[16]]);
            Ok(FromHelper::Hello { version, confinement, llvm_major, llvm_minor, llvm_patch })
        }
        0x02 => {
            let (job_id, rest) = rest.split_first_chunk::<4>().ok_or(short)?;
            let (&kind, bytes) = rest.split_first().ok_or(short)?;
            let kind = OutKind::from_byte(kind).ok_or(WireFault::UnknownOut(kind))?;
            Ok(FromHelper::Out { job_id: u32::from_be_bytes(*job_id), kind, bytes })
        }
        0x03 => {
            let (job_id, rest) = rest.split_first_chunk::<4>().ok_or(short)?;
            let (&status, message) = rest.split_first().ok_or(short)?;
            let status = DoneStatus::from_byte(status).ok_or(WireFault::UnknownStatus(status))?;
            let message = utf8(tag, message)?;
            Ok(FromHelper::Done { job_id: u32::from_be_bytes(*job_id), status, message })
        }
        other => Err(WireFault::UnknownTag(other)),
    }
}

/// Encodes a framed `Compile` request (`0x81`) with its 4-byte length prefix onto `out`.
pub fn encode_compile(out: &mut AVec<'_, u8>, req: &CompileRequest<'_>) -> Result<(), EncodeFault> {
    if req.offered_bc.len() > MOST_OFFERED as usize {
        return Err(EncodeFault::TooManyOffered { count: req.offered_bc.len() });
    }
    let offered_count = u32::try_from(req.offered_bc.len())
        .map_err(|_| EncodeFault::TooManyOffered { count: req.offered_bc.len() })?;
    let start = open(out);
    out.push(0x81);
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&req.job_id.to_be_bytes());
    out.push(req.opt_level as u8);
    out.push(u8::from(req.emit_bitcode));
    put_str16(out, req.triple, "triple")?;
    put_str16(out, req.cpu, "cpu")?;
    put_str32(out, req.features, "features")?;
    put_str16(out, req.pipeline, "pipeline")?;
    put_str16(out, req.root_sym, "root_sym")?;
    put_bytes32(out, req.ir_bytes, "ir_bytes")?;
    out.extend_from_slice(&offered_count.to_be_bytes());
    for item in req.offered_bc {
        put_str16(out, item.symbol, "offered_bc.symbol")?;
        put_bytes32(out, item.bitcode, "offered_bc.bitcode")?;
    }
    close(out, start)
}

/// Encodes a framed `Shutdown` message (`0x82`) onto `out`.
pub fn encode_shutdown(out: &mut AVec<'_, u8>) -> Result<(), EncodeFault> {
    let start = open(out);
    out.push(0x82);
    out.extend_from_slice(&MAGIC);
    close(out, start)
}

/// Encodes a helper `Hello` body (without length prefix) for tests and conformance checks.
pub fn encode_hello_body(
    out: &mut AVec<'_, u8>,
    version: u16,
    confinement: Confinement,
    llvm: (u16, u16, u16),
) {
    out.push(0x01);
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&version.to_be_bytes());
    out.push(confinement as u8);
    out.extend_from_slice(&llvm.0.to_be_bytes());
    out.extend_from_slice(&llvm.1.to_be_bytes());
    out.extend_from_slice(&llvm.2.to_be_bytes());
}

/// Encodes a helper `Out` body (without length prefix) for tests and conformance checks.
pub fn encode_out_body(out: &mut AVec<'_, u8>, job_id: u32, kind: OutKind, bytes: &[u8]) {
    out.push(0x02);
    out.extend_from_slice(&job_id.to_be_bytes());
    out.push(kind as u8);
    out.extend_from_slice(bytes);
}

/// Encodes a helper `Done` body (without length prefix) for tests and conformance checks.
pub fn encode_done_body(out: &mut AVec<'_, u8>, job_id: u32, status: DoneStatus, message: &str) {
    out.push(0x03);
    out.extend_from_slice(&job_id.to_be_bytes());
    out.push(status as u8);
    out.extend_from_slice(message.as_bytes());
}

/// Decoded view of a host -> helper `Compile` message (used by tests and conformance checks).
#[derive(Debug, PartialEq, Eq)]
pub struct DecodedCompile<'b, 'a> {
    pub job_id: u32,
    pub opt_level: OptLevel,
    pub emit_bitcode: bool,
    pub triple: &'b str,
    pub cpu: &'b str,
    pub features: &'b str,
    pub pipeline: &'b str,
    pub root_sym: &'b str,
    pub ir_bytes: &'b [u8],
    pub offered_bc: AVec<'a, OfferedBc<'b>>,
}

/// Decodes a `Compile` (`0x81`) body as the C++ helper reads it, with strict bounds checks.
pub fn decode_compile<'b, 'a>(
    body: &'b [u8],
    alloc: Alloc<'a>,
) -> Result<DecodedCompile<'b, 'a>, WireFault> {
    let (&tag, rest) = body.split_first().ok_or(WireFault::Empty)?;
    if tag != 0x81 {
        return Err(WireFault::UnknownTag(tag));
    }
    let short = WireFault::Short { tag };
    let (magic, rest) = rest.split_first_chunk::<8>().ok_or(short)?;
    if *magic != MAGIC {
        return Err(WireFault::BadMagic);
    }
    let (job_id, rest) = rest.split_first_chunk::<4>().ok_or(short)?;
    let (&opt_byte, rest) = rest.split_first().ok_or(short)?;
    let opt_level = OptLevel::from_byte(opt_byte).ok_or(WireFault::UnknownOptLevel(opt_byte))?;
    let (&emit_byte, mut rest) = rest.split_first().ok_or(short)?;
    let emit_bitcode = match emit_byte {
        0 => false,
        1 => true,
        other => return Err(WireFault::InvalidBool { tag, byte: other }),
    };
    let triple = take_str16(&mut rest, tag)?;
    let cpu = take_str16(&mut rest, tag)?;
    let features = take_str32(&mut rest, tag)?;
    let pipeline = take_str16(&mut rest, tag)?;
    let root_sym = take_str16(&mut rest, tag)?;
    let ir_bytes = take_bytes32(&mut rest, tag)?;
    let (count_bytes, more) = rest.split_first_chunk::<4>().ok_or(short)?;
    rest = more;
    let count = u32::from_be_bytes(*count_bytes);
    if count > MOST_OFFERED {
        return Err(WireFault::TooManyOffered { count });
    }
    let mut offered_bc = Vec::with_capacity_in(count as usize, alloc);
    for _ in 0..count {
        let symbol = take_str16(&mut rest, tag)?;
        let bitcode = take_bytes32(&mut rest, tag)?;
        offered_bc.push(OfferedBc { symbol, bitcode });
    }
    if !rest.is_empty() {
        return Err(WireFault::Long { tag });
    }
    Ok(DecodedCompile {
        job_id: u32::from_be_bytes(*job_id),
        opt_level,
        emit_bitcode,
        triple,
        cpu,
        features,
        pipeline,
        root_sym,
        ir_bytes,
        offered_bc,
    })
}

/// Checks whether `body` is a valid `Shutdown` (`0x82`) message.
pub fn decode_shutdown(body: &[u8]) -> Result<(), WireFault> {
    let (&tag, rest) = body.split_first().ok_or(WireFault::Empty)?;
    if tag != 0x82 {
        return Err(WireFault::UnknownTag(tag));
    }
    match rest.len() {
        n if n < 8 => Err(WireFault::Short { tag }),
        n if n > 8 => Err(WireFault::Long { tag }),
        _ if rest != MAGIC => Err(WireFault::BadMagic),
        _ => Ok(()),
    }
}

fn utf8(tag: u8, bytes: &[u8]) -> Result<&str, WireFault> {
    core::str::from_utf8(bytes).map_err(|_| WireFault::NotUtf8 { tag })
}

fn take_bytes16<'b>(rest: &mut &'b [u8], tag: u8) -> Result<&'b [u8], WireFault> {
    let (len_bytes, more) = rest.split_first_chunk::<2>().ok_or(WireFault::Short { tag })?;
    let len = usize::from(u16::from_be_bytes(*len_bytes));
    if more.len() < len {
        return Err(WireFault::Short { tag });
    }
    let (head, tail) = more.split_at(len);
    *rest = tail;
    Ok(head)
}

fn take_bytes32<'b>(rest: &mut &'b [u8], tag: u8) -> Result<&'b [u8], WireFault> {
    let (len_bytes, more) = rest.split_first_chunk::<4>().ok_or(WireFault::Short { tag })?;
    let len = usize::try_from(u32::from_be_bytes(*len_bytes)).map_err(|_| WireFault::Short { tag })?;
    if more.len() < len {
        return Err(WireFault::Short { tag });
    }
    let (head, tail) = more.split_at(len);
    *rest = tail;
    Ok(head)
}

fn take_str16<'b>(rest: &mut &'b [u8], tag: u8) -> Result<&'b str, WireFault> {
    utf8(tag, take_bytes16(rest, tag)?)
}

fn take_str32<'b>(rest: &mut &'b [u8], tag: u8) -> Result<&'b str, WireFault> {
    utf8(tag, take_bytes32(rest, tag)?)
}

fn put_str16(out: &mut AVec<'_, u8>, text: &str, field: &'static str) -> Result<(), EncodeFault> {
    let len = u16::try_from(text.len()).map_err(|_| EncodeFault::FieldTooLong { field })?;
    out.extend_from_slice(&len.to_be_bytes());
    out.extend_from_slice(text.as_bytes());
    Ok(())
}

fn put_str32(out: &mut AVec<'_, u8>, text: &str, field: &'static str) -> Result<(), EncodeFault> {
    let len = u32::try_from(text.len()).map_err(|_| EncodeFault::FieldTooLong { field })?;
    out.extend_from_slice(&len.to_be_bytes());
    out.extend_from_slice(text.as_bytes());
    Ok(())
}

fn put_bytes32(out: &mut AVec<'_, u8>, bytes: &[u8], field: &'static str) -> Result<(), EncodeFault> {
    let len = u32::try_from(bytes.len()).map_err(|_| EncodeFault::FieldTooLong { field })?;
    out.extend_from_slice(&len.to_be_bytes());
    out.extend_from_slice(bytes);
    Ok(())
}

fn open(out: &mut AVec<'_, u8>) -> usize {
    let start = out.len();
    out.extend_from_slice(&[0; PREFIX]);
    start
}

fn close(out: &mut AVec<'_, u8>, start: usize) -> Result<(), EncodeFault> {
    let len = u32::try_from(out.len() - start - PREFIX).map_err(|_| EncodeFault::MessageTooLong)?;
    out.as_mut_slice()[start..start + PREFIX].copy_from_slice(&len.to_be_bytes());
    Ok(())
}
