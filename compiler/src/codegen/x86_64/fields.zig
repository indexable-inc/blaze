//! Evaluate object relocations once the image has addresses. Keep the intermediate
//! wide enough for a full unsigned address plus a signed addend and a subtraction.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const Field = ssa.Machine.Field;

pub const Layout = struct {
    failed: ?*?Field.Origin = null,
    base: u64 = 0,
    code: u64,
    data: u64,
    threads: ssa.Threads = .{},
    tls_index: ?u64 = null,
    tp: i64 = 0,
    // ELF slots are consecutive. PE groups them by DLL.
    got: u64 = 0,
    slots: []const u32 = &.{},
    rdata_rva: u32 = 0,

    pub fn apply(l: Layout, fields: []const Field, code: []u8, data: []u8) !void {
        for (fields) |f| {
            errdefer if (l.failed) |origin| {
                origin.* = f.origin;
            };
            const bytes = if (f.data) data else code;
            if (f.at > bytes.len or f.width() > bytes.len - f.at) return error.InvalidPatch;
            const out = bytes[f.at..];
            const p = @as(i128, if (f.data) l.data else l.code) + f.at;
            const offset: i128 = switch (f.target) {
                .code, .global => |v| v,
                .absolute => |v| v,
                .symbol => |id| if (l.slots.len == 0)
                    @as(u64, id) * 8
                else if (id < l.slots.len)
                    l.slots[id]
                else
                    return error.InvalidPatch,
                .thread => |v| @as(u64, try l.threads.offset(v.number)) + v.offset,
                .tls_index => (l.tls_index orelse return error.InvalidPatch) - l.data,
            };
            const start: i128 = switch (f.target) {
                .code => l.code,
                .global, .tls_index => l.data,
                .symbol => l.got,
                .thread => l.tp,
                .absolute => 0,
            };
            const value = start + offset + f.addend;
            switch (f.kind) {
                .pointer => try write(u64, out, value),
                .signed32, .tpoff32 => try write(i32, out, value),
                .unsigned32 => try write(u32, out, value),
                .pc32 => try write(i32, out, value - p),
                .pc64 => try write(i64, out, value - p),
                .tpoff64 => try write(i64, out, value),
                .rva => try write(u32, out, value - l.base),
                .secrel => try write(u32, out, offset + f.addend - if (f.target == .symbol) l.rdata_rva else 0),
                .section => {
                    const number: i128 = switch (f.target) {
                        .code => 1,
                        .symbol => 2,
                        .global, .thread, .tls_index => 3,
                        .absolute => return error.InvalidPatch,
                    };
                    try write(u16, out, number + f.addend);
                },
            }
        }
    }
};

fn write(comptime T: type, out: []u8, value: i128) !void {
    std.mem.writeInt(
        T,
        out[0..@sizeOf(T)],
        std.math.cast(T, value) orelse return error.ObjectRelocationOverflow,
        .little,
    );
}
