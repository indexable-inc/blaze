//! The C calling conventions, one row each. Argument placement, thunks and both code
//! generators read the row; nothing else may ask which target it is.
const std = @import("std");
const builtin = @import("builtin");

pub const Target = enum { apple_arm64, aapcs64, sysv, win64, wasm32 };

/// The convention of C code on the machine that runs this compiler. An x86-64 Mac runs our tests alone:
/// its routines between f16 and f32 or f64 take the f16 as a u16, unlike `sysv`, and no program is made for it.
pub const host: ?Target = switch (builtin.cpu.arch) {
    .aarch64 => if (builtin.os.tag.isDarwin()) .apple_arm64 else if (builtin.os.tag == .windows) null else .aapcs64,
    .x86_64 => if (builtin.os.tag == .windows) .win64 else .sysv,
    else => null,
};

/// The convention of a function or of one call. `system` is what C means on the system that the code is for.
pub const Choice = enum(u8) {
    system,
    sysv,
    win64,

    pub fn target(c: Choice, system: Target) Target {
        return switch (c) {
            .system => system,
            .sysv => .sysv,
            .win64 => .win64,
        };
    }

    /// Null if code for `system` cannot follow `wanted`.
    pub fn of(wanted: Target, system: Target) ?Choice {
        if (wanted == system) return .system;
        return switch (wanted) {
            .sysv => if (system == .win64) .sysv else null,
            .win64 => if (system == .sysv) .win64 else null,
            .apple_arm64, .aapcs64, .wasm32 => null,
        };
    }
};

// No field may have a default: a new rule must be decided for every row.
pub const Convention = struct {
    /// Argument registers in passing order, by machine number.
    gp: []const u5,
    fp: []const u5,
    /// The nth argument takes the nth register of its class, so both classes share one count.
    positional: bool,
    result_gp: []const u5,
    result_fp: []const u5,
    /// Bytes the caller reserves for the callee below the stack arguments.
    shadow: u8,
    /// Smallest size and alignment of a stack argument. 1 packs them at their natural size.
    slot: u8,
    stack_alignment: u8,
    /// An argument that does not fit ends its register class for every later one.
    closes: bool,
    /// A 128-bit integer argument.
    wide: enum { pair, even_pair, pointer },
    /// A 128-bit integer result: `result_gp`, or all of the first vector register.
    wide_result: enum { gp, vector },
    /// A 128-bit float: all of one vector register, or behind an address like a large record.
    quad: enum { vector, pointer },
    /// Whether the baseline machine converts a 16-bit float to the wider ones and back itself.
    /// If not, library routines do. They travel in vector registers either way.
    half: enum { instruction, routine },
    /// Registers of a record of at most 16 bytes: vector ones if all members are one float type,
    /// a class for each 8 bytes, or one integer register for 1, 2, 4 and 8 bytes and memory otherwise.
    records: enum { homogeneous, eightbytes, integer },
    /// Where a record goes that no registers hold.
    large: enum { pointer, stack },
    /// Who carries the address of a result in memory. `argument` is the first one, and comes back in `result_gp`.
    indirect: union(enum) { register: u5, argument },
    /// Unnamed arguments: all on the stack in 8-byte slots, as if named, as if named with the number of
    /// vector registers in rax, or with floats also in the integer register.
    variadic: enum { stack, named, vector_count, mirrored },
    /// Registers a call may change, as bit sets.
    clobbers: struct { gp: u32, fp: u32 },

    /// Bytes that hold the integer argument registers of a variadic function. Vector ones follow, 16 bytes each.
    pub fn savedGp(row: *const Convention) u32 {
        return @intCast(row.gp.len * 8);
    }

    pub fn saved(row: *const Convention) u32 {
        return row.savedGp() + if (row.positional) 0 else @as(u32, @intCast(row.fp.len * 16));
    }
};

const first8: []const u5 = &.{ 0, 1, 2, 3, 4, 5, 6, 7 };
const first15: []const u5 = &.{ 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14 };

const table = std.EnumArray(Target, Convention).init(.{
    .apple_arm64 = .{
        .gp = first8,
        .fp = first8,
        .positional = false,
        .result_gp = &.{ 0, 1 },
        .result_fp = &.{ 0, 1, 2, 3 },
        .shadow = 0,
        .slot = 1,
        .stack_alignment = 16,
        .closes = true,
        .wide = .pair,
        .wide_result = .gp,
        .quad = .vector,
        .half = .instruction,
        .records = .homogeneous,
        .large = .pointer,
        .indirect = .{ .register = 8 },
        .variadic = .stack,
        .clobbers = .{ .gp = 0x3ffff, .fp = 0xffff00ff },
    },
    .aapcs64 = .{
        .gp = first8,
        .fp = first8,
        .positional = false,
        .result_gp = &.{ 0, 1 },
        .result_fp = &.{ 0, 1, 2, 3 },
        .shadow = 0,
        .slot = 8,
        .stack_alignment = 16,
        .closes = true,
        .wide = .even_pair,
        .wide_result = .gp,
        .quad = .vector,
        .half = .instruction,
        .records = .homogeneous,
        .large = .pointer,
        .indirect = .{ .register = 8 },
        .variadic = .named,
        .clobbers = .{ .gp = 0x3ffff, .fp = 0xffff00ff },
    },
    .sysv = .{
        .gp = &.{ 7, 6, 2, 1, 8, 9 },
        .fp = first8,
        .positional = false,
        .result_gp = &.{ 0, 2 },
        .result_fp = &.{ 0, 1 },
        .shadow = 0,
        .slot = 8,
        .stack_alignment = 16,
        .closes = false,
        .wide = .pair,
        .wide_result = .gp,
        .quad = .vector,
        .half = .routine,
        .records = .eightbytes,
        .large = .stack,
        .indirect = .argument,
        .variadic = .vector_count,
        .clobbers = .{ .gp = 0xfc7, .fp = 0xffff },
    },
    .win64 = .{
        .gp = &.{ 1, 2, 8, 9 },
        .fp = &.{ 0, 1, 2, 3 },
        .positional = true,
        .result_gp = &.{0},
        .result_fp = &.{0},
        .shadow = 32,
        .slot = 8,
        .stack_alignment = 16,
        .closes = false,
        .wide = .pointer,
        .wide_result = .vector,
        .quad = .pointer,
        .half = .routine,
        .records = .integer,
        .large = .pointer,
        .indirect = .argument,
        .variadic = .mirrored,
        .clobbers = .{ .gp = 0xf07, .fp = 0x3f },
    },
    // WebAssembly has no registers. The numbers count the parameters that a signature names, so they are as many
    // as an SSA header holds. A result of two words is a result of two values.
    .wasm32 = .{
        .gp = first15,
        .fp = first15,
        .positional = false,
        .result_gp = &.{ 0, 1 },
        .result_fp = &.{0},
        .shadow = 0,
        .slot = 8,
        .stack_alignment = 16,
        .closes = false,
        .wide = .pointer,
        .wide_result = .gp,
        .quad = .pointer,
        .half = .routine,
        .records = .integer,
        .large = .pointer,
        .indirect = .argument,
        .variadic = .stack,
        .clobbers = .{ .gp = 0xffffffff, .fp = 0xffffffff },
    },
});

pub fn of(target: Target) *const Convention {
    return table.getPtrConst(target);
}

pub fn set(regs: []const u5) u32 {
    var bits: u32 = 0;
    for (regs) |r| bits |= @as(u32, 1) << r;
    return bits;
}

comptime {
    for (@typeInfo(Convention).@"struct".field_names, @typeInfo(Convention).@"struct".field_attrs) |name, attrs| {
        if (attrs.default_value_ptr != null) {
            @compileError("convention rule " ++ name ++ " has a default, so a row could leave it out");
        }
    }
    for (std.enums.values(Target)) |target| {
        const row = of(target);
        const bad: ?[]const u8 = if (row.positional and row.gp.len != row.fp.len)
            "positional classes differ in length"
        else if ((set(row.gp) | set(row.result_gp)) & ~row.clobbers.gp != 0 or
            (set(row.fp) | set(row.result_fp)) & ~row.clobbers.fp != 0)
            "an argument or result register survives a call"
        else if (row.indirect == .register and set(row.gp) & set(&.{row.indirect.register}) != 0)
            "the indirect result register is also an argument"
        else if (row.shadow % row.stack_alignment != 0 or !std.math.isPowerOfTwo(row.slot) or row.slot > 8)
            "stack slots do not fit the stack alignment"
        else if (row.records == .integer and row.large == .stack)
            "no rule for a 16-byte record on the stack"
        else
            null;
        if (bad) |why| @compileError(@tagName(target) ++ ": " ++ why);
    }
}
