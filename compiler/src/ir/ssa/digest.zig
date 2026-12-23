//! The content of SSA, independent of backing memory. Code generation
//! also needs the target, options and any callee masks it reads.
const std = @import("std");
const ssa = @import("mod.zig");
const Hash = std.hash.Wyhash;

pub fn of(x: anytype) u64 {
    var h: Hash = .init(0);
    add(&h, x.*);
    return h.final();
}

/// The data of a module: everything but its functions.
pub fn data(m: *const ssa.Module) u64 {
    var h: Hash = .init(0);
    inline for (comptime std.meta.fieldNames(ssa.Module)) |name| if (comptime !std.mem.eql(u8, name, "functions") and !std.mem.eql(u8, name, "extern_sym_map") and !std.mem.eql(u8, name, "callee_attrs")) add(&h, @field(m, name));
    return h.final();
}

/// `h` is a hasher with `update`.
pub fn add(h: anytype, x: anytype) void {
    const V = @TypeOf(x);
    // A per-build observer is never part of the module content.
    if (V == @FieldType(ssa.Module, "traces")) return;
    switch (@typeInfo(V)) {
        .void => {},
        .bool, .int, .float, .@"enum" => std.hash.autoHash(h, if (@typeInfo(V) == .float) @as(@Int(.unsigned, @bitSizeOf(V)), @bitCast(x)) else x),
        .pointer => |p| switch (p.size) {
            .slice => {
                add(h, x.len);
                if (comptime std.meta.hasUniqueRepresentation(p.child)) return h.update(std.mem.sliceAsBytes(x));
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
            if (comptime std.meta.hasUniqueRepresentation(p.child)) return h.update(std.mem.asBytes(&x));
            for (x) |item| add(h, item);
        },
        .@"union" => {
            add(h, std.meta.activeTag(x));
            switch (x) {
                inline else => |inner| add(h, inner),
            }
        },
        .@"struct" => |s| {
            if (s.layout == .@"packed") return add(h, @as(s.backing_integer.?, @bitCast(x)));
            // Room to grow says nothing.
            if (@hasField(V, "items") and @hasField(V, "capacity")) return add(h, x.items);
            if (V == @FieldType(ssa.Function, "insts")) {
                const columns = x.slice();
                add(h, x.len);
                inline for (comptime std.enums.values(std.meta.FieldEnum(ssa.Inst))) |field| add(h, @as([]const @FieldType(ssa.Inst, @tagName(field)), columns.items(field)));
                return;
            }
            inline for (comptime std.meta.fieldNames(V)) |name| add(h, @field(x, name));
        },
        else => @compileError("no digest of " ++ @typeName(V)),
    }
}
