const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa.zig");
const BlockId = ssa.BlockId;
const FnId = ssa.FnId;

pub const CodegenMode = enum {
    native,
    sfi_aarch64_v1,
    /// `indexable-inc/standard-compute` `sc-sfi-verify` (`GuardPage4GiB`) wire-compatible ARM64 SFI.
    sc_sfi_guard4g,

    pub inline fn isSfi(self: CodegenMode) bool {
        return self == .sfi_aarch64_v1 or self == .sc_sfi_guard4g;
    }
};

pub const CodegenError = error{
    SyscallForbiddenInSfi,
    UnconfinedMemForbiddenInSfi,
    BranchOutOfRange,
    AdrOutOfRange,
    FrameTooLarge,
    TooManyCallArgs,
    UnsupportedOp,
    UnallocatedValue,
    WorkerPoolUnavailable,
    OutOfMemory,
};

// AArch64 condition codes
pub const Cond = enum(u4) {
    eq = 0x0,
    ne = 0x1,
    cs = 0x2, // unsigned >=
    cc = 0x3, // unsigned <
    mi = 0x4,
    pl = 0x5,
    hi = 0x8, // unsigned >
    ls = 0x9, // unsigned <=
    ge = 0xA, // signed >=
    lt = 0xB, // signed <
    gt = 0xC, // signed >
    le = 0xD, // signed <=

    pub inline fn invert(self: Cond) Cond {
        return @fromBackingInt(@intCast(@backingInt(self) ^ 1));
    }
};

pub const FP: u5 = 29;
pub const LR: u5 = 30;
pub const SP: u5 = 31;
pub const XZR: u5 = 31;

// Reserved scratch registers (never allocated to SSA values)
pub const SCR0: u5 = 16; // x16
pub const SCR1: u5 = 17; // x17
pub const SCR2: u5 = 8; // x8

// Pinned SFI ABI registers
pub const SFI_HOSTCALL_REG: u5 = 23;
pub const SFI_LEN_REG: u5 = 24;
pub const SFI_MASK_REG: u5 = 25;
pub const SFI_BASE_REG: u5 = 26;
pub const SFI_FUEL_REG: u5 = 27;
// ============================================================================
// Compiled Artifact (Flat AArch64 Machine Words + Rodata + Entry Offsets)
// ============================================================================

pub const GlobalPatch = struct {
    word_idx: u32,
    offset: u32,
    rd: u5,
};

pub const ExternPatch = struct {
    word_idx: u32,
    sym_id: u32,
    rd: u5,
};

pub const CompiledModule = struct {
    /// Machine code words followed by aligned embedded rodata words.
    words: std.ArrayListUnmanaged(u32) = .empty,
    /// Word count strictly belonging to executable code (rodata starts at `code_words * 4`).
    code_words: u32 = 0,
    /// Byte offset of each function in the flat image (always 4-byte aligned).
    fn_byte_offsets: std.ArrayListUnmanaged(u32) = .empty,
    fn_frame_sizes: std.ArrayListUnmanaged(u32) = .empty,
    /// Patch sites for `.global_addr` (4 reserved instruction words each).
    global_patches: std.ArrayListUnmanaged(GlobalPatch) = .empty,
    extern_syms: std.ArrayListUnmanaged([]u8) = .empty,
    extern_patches: std.ArrayListUnmanaged(ExternPatch) = .empty,

    pub fn deinit(self: *CompiledModule, allocator: Allocator) void {
        self.words.deinit(allocator);
        self.fn_byte_offsets.deinit(allocator);
        self.fn_frame_sizes.deinit(allocator);
        self.global_patches.deinit(allocator);
        for (self.extern_syms.items) |sym| allocator.free(sym);
        self.extern_syms.deinit(allocator);
        self.extern_patches.deinit(allocator);
    }

    pub fn asBytes(self: *const CompiledModule) []const u8 {
        return std.mem.sliceAsBytes(self.words.items);
    }
};

// ============================================================================
// Linear-Scan Register Allocation & Frame Layout
// ============================================================================

pub const LocTag = enum(u8) {
    none = 0,
    reg = 1,
    spill = 2,
    stack_obj = 3,
    remat = 4,
};

pub const Loc = struct {
    tag: LocTag = .none,
    /// Register number, byte offset from SP, or constant instruction index (.remat).
    val: u32 = 0,
};

pub const CallPatch = struct {
    word_idx: u32,
    callee: FnId,
};

pub const FnAddrPatch = struct {
    word_idx: u32,
    target_fn: FnId,
    rd: u5,
};

pub const RodataPatch = struct {
    word_idx: u32,
    rodata_offset: u32,
    rd: u5,
};

pub const BranchPatchKind = enum { b, b_cond, cbz, cbnz };

pub const BranchPatch = struct {
    word_idx: u32,
    target_block: BlockId,
    kind: BranchPatchKind,
    cond: Cond = .eq,
    rt: u5 = 0,
};

pub const Move = struct {
    dst: Loc,
    src: Loc,
};
