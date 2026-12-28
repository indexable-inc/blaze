const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa/mod.zig");
const BlockId = ssa.BlockId;
const common = @import("../common.zig");
const tables = @import("../unwind_tables.zig");

pub const AtomicWidth = ssa.IrType.AtomicWidth;
/// What the machine that runs the code may execute. Emitters never ask the host.
pub const CpuFeatures = @import("../../cpu_features.zig").CpuFeatures;
const ArrayListUnmanaged = std.ArrayListUnmanaged;

pub const CodegenMode = enum {
    native,
    sfi_aarch64_v1,
    /// `indexable-inc/standard-compute` `sc-sfi-verify` (`GuardPage4GiB`) wire-compatible ARM64 SFI.
    sc_sfi_guard4g,
    linux,

    pub inline fn isSfi(self: CodegenMode) bool {
        return self == .sfi_aarch64_v1 or self == .sc_sfi_guard4g;
    }
};

pub const CodegenError = error{
    UnsupportedDarwinSyscall,
    SyscallForbiddenInSfi,
    UnconfinedMemForbiddenInSfi,
    BranchOutOfRange,
    AdrOutOfRange,
    FrameTooLarge,
    TooManyCallArgs,
    UnsupportedOp,
    /// A call has a landing pad, but its module names no personality, or its image format or loader has no
    /// place for the tables that lead the unwinder to the pad.
    NoUnwindTables,
    UnallocatedValue,
    /// A tail call whose jump would need what lies in the frame, or a marked `ret` without its call.
    TailCallLost,
    WrongAllocation,
    WrongPeephole,
    InvalidRewrite,
    WorkerPoolUnavailable,
    InvalidFunctionReference,
    OutOfMemory,
};

/// Where a branch or a select finds what it asks.
pub const Asked = union(enum) {
    /// The truth value is in the place of its value.
    value,
    /// The comparison, or the tree of comparisons, is made here.
    comparison: u32,
    /// An earlier instruction left the flags.
    flags: Cond,
};

// AArch64 condition codes
pub const Cond = enum(u4) {
    eq = 0x0,
    ne = 0x1,
    cs = 0x2, // unsigned >=
    cc = 0x3, // unsigned <
    mi = 0x4,
    pl = 0x5,
    vs = 0x6, // signed overflow
    vc = 0x7,
    hi = 0x8, // unsigned >
    ls = 0x9, // unsigned <=
    ge = 0xA, // signed >=
    lt = 0xB, // signed <
    gt = 0xC, // signed >
    le = 0xD, // signed <=

    pub inline fn invert(self: Cond) Cond {
        return @fromBackingInt(@intCast(@backingInt(self) ^ 1));
    }

    /// The condition that says the same after the two sides of a comparison of integers have traded places.
    pub fn swap(self: Cond) Cond {
        return switch (self) {
            .eq, .ne => self,
            .cs => .ls,
            .cc => .hi,
            .hi => .cc,
            .ls => .cs,
            .ge => .le,
            .lt => .gt,
            .gt => .lt,
            .le => .ge,
            .mi, .pl, .vs, .vc => unreachable,
        };
    }

    /// Flags under which it holds: N is 8, Z is 4, C is 2 and V is 1.
    pub fn example(self: Cond) u4 {
        return switch (self) {
            .mi, .lt => 8,
            .eq, .le => 4,
            .cs, .hi => 2,
            .vs => 1,
            .ne, .cc, .pl, .vc, .ls, .ge, .gt => 0,
        };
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

pub const GlobalPatch = common.GlobalPatch;

pub const ExternPatch = common.ExternPatch;

pub const CompiledModule = struct {
    /// Machine code words followed by aligned embedded rodata words.
    words: ArrayListUnmanaged(u32) = .empty,
    /// Word count strictly belonging to executable code (rodata starts at `code_words * 4`).
    code_words: u32 = 0,
    /// Byte offset of each function in the flat image (always 4-byte aligned).
    fn_byte_offsets: ArrayListUnmanaged(u32) = .empty,
    /// Exact compiled byte length of each function (0 if absent).
    fn_byte_lens: ArrayListUnmanaged(u32) = .empty,
    fn_frame_sizes: ArrayListUnmanaged(u32) = .empty,
    /// One for each function, or none at all. The caller keeps them.
    names: []const []const u8 = &.{},
    /// What the image loads besides what its imports name: paths for macOS, and for Linux files of
    /// `fast/system_libraries.zig`, of which it names those that it uses. The caller keeps them.
    libraries: []const []const u8 = &.{},
    /// The libraries of Linux that the image loads besides the C library's. The caller keeps them.
    needed: []const common.Needed = &.{},
    globals: []const u8 = &.{},
    globals_alignment: u32 = 1,
    threads: ssa.Threads = .{},
    sections: []const ssa.Section = &.{},
    /// Sorted by slot. `image` counts bytes from the first instruction.
    data_pointers: []const common.DataPointer = &.{},

    /// Patch sites for `.global_addr` and `.thread_addr`, each of `GlobalPatch.words` reserved words.
    global_patches: ArrayListUnmanaged(GlobalPatch) = .empty,
    extern_syms: ArrayListUnmanaged([]u8) = .empty,
    extern_patches: ArrayListUnmanaged(ExternPatch) = .empty,
    /// Behind the literals in `words`, if a panic of the module unwinds.
    unwind: tables.Tables = .{},

    pub fn copyGlobals(self: *CompiledModule, allocator: Allocator, module: *const ssa.Module) !void {
        self.globals = try allocator.dupe(u8, module.globals.items);
        self.globals_alignment = module.globals_alignment;
        self.threads = try module.threads.dupe(allocator);
        self.sections = try ssa.Section.dupe(module.sections.items, allocator);
    }

    /// `fn_byte_offsets` are final. `rodata_at` is where the literals lie in the image.
    pub fn linkData(self: *CompiledModule, allocator: Allocator, module: *const ssa.Module, rodata_at: usize) !void {
        const pointers = try allocator.alloc(common.DataPointer, module.data_pointers.items.len);
        allocator.free(self.data_pointers);
        self.data_pointers = pointers;
        for (pointers, module.data_pointers.items) |*to, from| to.* = .{ .at = from.at, .target = switch (from.target) {
            .rodata => |offset| .{ .image = @intCast(rodata_at + offset) },
            .global => |offset| .{ .global = offset },
            .external => |place| .{ .external = place },
            .function => |id| .{
                .image = if (id < self.fn_byte_offsets.items.len)
                    self.fn_byte_offsets.items[id]
                else
                    return error.InvalidFunctionReference,
            },
        } };
    }

    pub fn deinit(self: *CompiledModule, allocator: Allocator) void {
        allocator.free(self.globals);
        allocator.free(self.data_pointers);
        allocator.free(self.threads.offsets);
        ssa.Section.free(self.sections, allocator);
        allocator.free(self.unwind.entries);
        self.words.deinit(allocator);
        self.fn_byte_offsets.deinit(allocator);
        self.fn_byte_lens.deinit(allocator);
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

pub const LocTag = common.LocTag;

pub const Loc = common.Loc;

pub const CallPatch = common.CallPatch;

pub const Landing = common.Landing;

/// What the unwinder has to know about one function.
pub const Unwind = struct {
    landings: ArrayListUnmanaged(Landing) = .empty,
    /// None if the function makes no call.
    frame: ?tables.Frame = null,
    /// How many of the function's last words are constants, not instructions. Only a new compilation says so.
    literals: u32 = 0,
};

pub const FnAddrPatch = common.FnAddrPatch;

pub const RodataPatch = common.RodataPatch;

pub const BranchPatchKind = enum { b, b_cond, cbz, cbnz };

pub const BranchPatch = struct {
    word_idx: u32,
    target_block: BlockId,
    kind: BranchPatchKind,
    cond: Cond = .eq,
    rt: u5 = 0,
};

pub const Move = common.Move;
