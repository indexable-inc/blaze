//! The content of SSA, independent of backing memory. Code generation
//! also needs the target, options and any callee masks it reads.
const std = @import("std");
const ssa = @import("mod.zig");
const Hash = std.hash.Wyhash;
const mem = std.mem;
const meta = std.meta;

pub fn of(x: anytype) u64 {
    var h: Hash = .init(0);
    add(&h, x.*);
    return h.final();
}

/// The data of a module: everything but its functions.
pub fn data(m: *const ssa.Module) u64 {
    var h: Hash = .init(0);
    inline for (comptime meta.fieldNames(ssa.Module)) |name| {
        if (comptime !mem.eql(u8, name, "functions") and !mem.eql(u8, name, "extern_sym_map")) add(&h, @field(m, name));
    }
    return h.final();
}

/// `h` is a hasher with `update`.
pub fn add(h: anytype, x: anytype) void {
    const V = @TypeOf(x);
    // A per-build observer is never part of the module content.
    if (V == @FieldType(ssa.Module, "traces")) return;
    switch (@typeInfo(V)) {
        .void => {},
        .bool, .int, .float, .@"enum" => std.hash.autoHash(
            h,
            if (@typeInfo(V) == .float) @as(@Int(.unsigned, @bitSizeOf(V)), @bitCast(x)) else x,
        ),
        .pointer => |p| switch (p.size) {
            .slice => {
                add(h, x.len);
                if (comptime meta.hasUniqueRepresentation(p.child)) return h.update(mem.sliceAsBytes(x));
                for (x) |item| add(h, item);
            },
            .one => add(h, x.*),
            else => @compileError("no digest of " ++ @typeName(V)),
        },
        .optional => {
            add(h, x != null);
            if (x) |inner| add(h, inner);
        },
        .array => |p| {
            if (comptime meta.hasUniqueRepresentation(p.child)) return h.update(mem.asBytes(&x));
            for (x) |item| add(h, item);
        },
        .@"union" => {
            add(h, meta.activeTag(x));
            switch (x) {
                inline else => |inner| add(h, inner),
            }
        },
        .@"struct" => |s| {
            if (s.layout == .@"packed") return add(h, @as(s.backing_integer.?, @bitCast(x)));
            // Room to grow says nothing.
            if (@hasField(V, "items") and @hasField(V, "capacity")) return add(h, x.items);
            if (V == Instructions) return instructions(h, x, false);
            inline for (comptime meta.fieldNames(V)) |name| add(h, @field(x, name));
        },
        else => @compileError("no digest of " ++ @typeName(V)),
    }
}

const Instructions = @FieldType(ssa.Function, "insts");

/// Only the native store rebinds module references by instruction site on read.
pub fn nativeBody(h: anytype, f: *const ssa.Function) void {
    inline for (comptime meta.fieldNames(ssa.Function)) |name| {
        if (comptime mem.eql(u8, name, "name")) continue;
        if (comptime mem.eql(u8, name, "insts")) {
            instructions(h, f.insts, true);
        } else add(h, @field(f, name));
    }
}

fn instructions(h: anytype, x: Instructions, comptime relocate: bool) void {
    const columns = x.slice();
    add(h, x.len);
    inline for (comptime std.enums.values(meta.FieldEnum(ssa.Inst))) |field| {
        if (comptime relocate and field == .aux) {
            // The op column fixes the boundaries. Hash contiguous runs without copying.
            const aux = columns.items(.aux);
            var start: usize = 0;
            for (columns.items(.op), 0..) |op, i| {
                if (op != .call and op != .fn_ptr) continue;
                if (i > start) h.update(mem.sliceAsBytes(aux[start..i]));
                start = i + 1;
            }
            if (start < aux.len) h.update(mem.sliceAsBytes(aux[start..]));
            continue;
        }
        if (comptime relocate and field == .lhs) {
            const lhs = columns.items(.lhs);
            var start: usize = 0;
            for (columns.items(.op), 0..) |op, i| {
                if (op != .str_ptr and op != .global_addr and op != .extern_addr and op != .thread_addr) continue;
                if (i > start) h.update(mem.sliceAsBytes(lhs[start..i]));
                start = i + 1;
            }
            if (start < lhs.len) h.update(mem.sliceAsBytes(lhs[start..]));
            continue;
        }
        const T = @FieldType(ssa.Inst, @tagName(field));
        add(h, @as([]const T, columns.items(field)));
    }
}
