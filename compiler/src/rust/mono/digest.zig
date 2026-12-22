//! One number for all that a function or a module says, whatever memory holds it. The native code of a function is made
//! from its `ssa.Function` and the options of the target alone, so two equal numbers mean the same bytes.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const Hash = std.hash.Wyhash;

pub fn function(f: *const ssa.Function) u64 {
    var h: Hash = .init(0);
    add(&h, f.*);
    return h.final();
}

/// The data of a module: everything but its functions.
pub fn data(m: *const ssa.Module) u64 {
    var h: Hash = .init(0);
    inline for (comptime std.meta.fieldNames(ssa.Module)) |name| if (comptime !std.mem.eql(u8, name, "functions") and !std.mem.eql(u8, name, "extern_sym_map")) add(&h, @field(m, name));
    return h.final();
}

fn add(h: *Hash, x: anytype) void {
    const V = @TypeOf(x);
    switch (@typeInfo(V)) {
        .void => {},
        .bool, .int, .float, .@"enum" => std.hash.autoHash(h, if (@typeInfo(V) == .float) @as(@Int(.unsigned, @bitSizeOf(V)), @bitCast(x)) else x),
        .pointer => |p| switch (p.size) {
            .slice => {
                add(h, x.len);
                if (p.child == u8) return h.update(x);
                for (x) |item| add(h, item);
            },
            .one => add(h, x.*),
            else => @compileError("no digest of " ++ @typeName(V)),
        },
        .optional => {
            add(h, x != null);
            if (x) |inner| add(h, inner);
        },
        .array => for (x) |item| add(h, item),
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
                inline for (comptime std.enums.values(std.meta.FieldEnum(ssa.Inst))) |field| for (columns.items(field)) |item| add(h, item);
                return;
            }
            inline for (comptime std.meta.fieldNames(V)) |name| add(h, @field(x, name));
        },
        else => @compileError("no digest of " ++ @typeName(V)),
    }
}
