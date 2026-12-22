//! A 128-bit identity of a type, for `TypeId`. It hashes structure, because term and symbol numbers depend on
//! the order in which threads intern. A definition's number is the same in the whole program, not between two.
const std = @import("std");
const ty = @import("ty.zig");
const ids = @import("../ids.zig");
const IdMap = @import("../map.zig").Map;
const Term = ty.Term;
const Hash = std.crypto.hash.Blake3;

/// Each term is hashed once, from its children's digests, so shared parts cost nothing extra.
/// `t` has its free lifetimes erased. Needs `text` of an item query.
pub fn of(a: std.mem.Allocator, ts: ty.Types, q: anytype, t: Term) !u128 {
    var walk: Walk(@TypeOf(q)) = .{ .a = a, .ts = ts, .q = q };
    defer walk.known.deinit(a);
    return walk.term(t);
}

fn Walk(comptime Q: type) type {
    return struct {
        a: std.mem.Allocator,
        ts: ty.Types,
        q: Q,
        known: IdMap(Term, u128) = .empty,
        depth: u32 = 0,

        const Self = @This();

        fn term(s: *Self, t: Term) error{ OutOfMemory, TypeTooDeep }!u128 {
            if (s.known.get(t)) |found| return found;
            if (s.depth == 512) return error.TypeTooDeep;
            s.depth += 1;
            defer s.depth -= 1;
            var h: Hash = .init(.{});
            const kind = s.ts.get(t);
            word(&h, @backingInt(std.meta.activeTag(kind)));
            switch (kind) {
                inline else => |payload| try s.value(&h, payload),
            }
            var out: [16]u8 = undefined;
            h.final(&out);
            const digest = std.mem.readInt(u128, &out, .little);
            try s.known.put(s.a, t, digest);
            return digest;
        }

        fn value(s: *Self, h: *Hash, v: anytype) !void {
            const V = @TypeOf(v);
            if (V == Term) return h.update(std.mem.asBytes(&std.mem.nativeToLittle(u128, try s.term(v))));
            if (V == ty.Arg) {
                word(h, @backingInt(v.sort));
                return s.value(h, v.term());
            }
            if (V == ids.Def) return word(h, v.raw());
            if (V == ids.Symbol) {
                const text = s.q.text(v);
                word(h, text.len);
                return h.update(text);
            }
            switch (@typeInfo(V)) {
                .pointer => {
                    word(h, v.len);
                    for (v) |x| try s.value(h, x);
                },
                .@"struct" => |info| if (info.layout == .@"packed") word(h, @as(info.backing_integer.?, @bitCast(v))) else inline for (comptime std.meta.fieldNames(V)) |name| try s.value(h, @field(v, name)),
                .@"enum" => word(h, @backingInt(v)),
                .int => word(h, v),
                .bool => word(h, @intFromBool(v)),
                else => comptime unreachable,
            }
        }

        fn word(h: *Hash, n: u64) void {
            h.update(std.mem.asBytes(&std.mem.nativeToLittle(u64, n)));
        }
    };
}
