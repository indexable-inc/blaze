//! Walks every path of an elaborated body, also those where a call or a drop
//! unwinds, and asks that each owned part ends exactly once. Tests run it on
//! every body they lower, because no test program can run an unwind path.
const std = @import("std");
const dense = @import("../../../store/dense.zig");
const g = @import("../graph.zig");
const ty = @import("../../types/ty.zig");
const Key = paths.Key;
const Run = paths.Run;
const count = paths.count;
const IdMap = @import("../../map.zig").Map;
const A = std.mem.Allocator;
const assert = std.debug.assert;
const mem = std.mem;
const paths = @import("../paths.zig");
const none = std.math.maxInt(u32);

const Node = struct {
    t: ty.Ty,
    parent: u32,
    step: g.Projection,
    first: u32 = none,
    next: u32 = none,
    own: bool = true,
    ruled: Bits = .{},
};
/// The words of `Audit.ruled` that have a bit for each variant of an enum.
const Bits = struct { start: u32 = 0, len: u32 = 0 };
/// The node of a place, or the elements of it that the place is a run of.
const Found = struct { id: u32, run: ?Run = null };
/// What a path knows of one node. `known` is the variant that an enum is in.
const Part = extern struct { live: u32 = 0, known: u32 = none };
/// A flag's value, or the enum whose discriminant a local holds.
const Value = extern struct { tag: enum(u32) { unknown, flag, enumeration } = .unknown, v: u32 = 0 };

/// States that one body may take. A test of the cost of a large body sets less.
pub threadlocal var most: usize = 20_000;

/// Why a body, or the rest of its paths, was not checked.
pub const Reason = enum { states, drop_with };
pub const Counts = std.enums.EnumFieldStruct(Reason, u32, 0);
/// Since the last `expect`. The test runner fails a test that ends with any left here.
var unaudited: [std.enums.values(Reason).len]std.atomic.Value(u32) = @splat(.init(0));

/// For a test whose number of such bodies depends on the system.
pub fn allow(reason: Reason) void {
    unaudited[@backingInt(reason)].store(0, .monotonic);
}

pub fn skip(reason: Reason) void {
    _ = unaudited[@backingInt(reason)].fetchAdd(1, .monotonic);
    // `zig build check` compiles the tests with Zig's own runner, which runs none of them.
    const root = @import("root");
    if (@hasDecl(root, "after")) root.after.store(&settle, .monotonic);
}

fn settle() anyerror!void {
    try expect(.{});
}

/// A test whose bodies cannot all be checked says how many cannot, and why.
pub fn expect(expected: Counts) !void {
    var found: Counts = .{};
    inline for (comptime std.meta.fieldNames(Reason)) |name| {
        @field(found, name) = unaudited[@backingInt(@field(Reason, name))].swap(0, .monotonic);
    }
    if (std.meta.eql(found, expected)) return;
    std.debug.print("audit: bodies not checked for drops: {any}, expected {any}\n", .{ found, expected });
    return error.UnauditedBodies;
}

/// `pass` answers what a type holds; `flags` is the first local it added.
pub fn run(pass: anytype, b: *const g.Body, flags: usize) !void {
    var s = Audit(@TypeOf(pass)){ .pass = pass, .ts = pass.ts, .a = pass.a, .b = b, .flags = flags };
    try s.collect();
    try s.walk();
}

fn Audit(comptime Pass: type) type {
    return struct {
        pass: Pass,
        ts: ty.Types,
        a: A,
        b: *const g.Body,
        flags: usize,
        roots: []u32 = &.{},
        nodes: std.ArrayList(Node) = .empty,
        ids: IdMap(Key, u32) = .empty,
        parts: []Part = &.{},
        /// The variants that each enum is not in.
        ruled: []u32 = &.{},
        values: []Value = &.{},
        seen: std.StringHashMapUnmanaged(void) = .empty,
        work: std.ArrayList(struct { block: g.Block, state: []const u8 }) = .empty,

        const S = @This();

        fn collect(s: *S) !void {
            s.roots = try s.a.alloc(u32, s.b.locals.len);
            for (s.roots, s.b.locals) |*root, info| {
                root.* = none;
                if (!s.pass.droppable(info.ty)) continue;
                root.* = @intCast(s.nodes.items.len);
                try s.nodes.append(s.a, .{ .t = info.ty, .parent = none, .step = .deref });
            }
            for (s.b.statements) |stmt| try s.places(stmt);
            for (s.b.operands) |op| try s.places(op);
            for (s.b.blocks) |block| {
                if (block.terminator == .drop) _ = try s.find(block.terminator.drop.place, true);
                try s.places(block.terminator);
            }
            var words: u32 = 0;
            for (s.nodes.items, 0..) |*n, i| {
                if (n.first != none) {
                    n.own = try s.owns(@intCast(i));
                    if (!s.opened(@intCast(i))) continue;
                    n.ruled = .{
                        .start = words,
                        .len = try std.math.divCeil(u32, try s.variants(n.t) orelse continue, 32),
                    };
                    words += n.ruled.len;
                }
            }
            s.ruled = try s.a.alloc(u32, words);
            s.parts = try s.a.alloc(Part, s.nodes.items.len);
            s.values = try s.a.alloc(Value, s.b.locals.len);
        }

        /// Whether a part of the node that needs dropping has no node of its own.
        fn owns(s: *S, id: u32) !bool {
            const n = s.nodes.items[id];
            switch (s.nodes.items[n.first].step) {
                .deref => return true,
                .downcast => return false,
                .constant_index => {
                    const len = count(s.ts, n.t).?;
                    for (0..len) |i| {
                        if (!s.ids.contains(.{ .parent = id, .index = @intCast(i), .kind = .element })) return true;
                    }
                    return false;
                },
                .field, .index, .subslice => {},
            }
            const owner = if (n.step == .downcast) s.nodes.items[n.parent].t else n.t;
            for (try s.pass.fields(owner, if (n.step == .downcast) n.step.downcast else 0), 0..) |field, i| {
                if (s.pass.droppable(field.term()) and
                    !s.ids.contains(.{ .parent = id, .index = @intCast(i), .kind = .field }))
                {
                    return true;
                }
            }
            return false;
        }

        fn places(s: *S, value: anytype) anyerror!void {
            const T = @TypeOf(value);
            if (T == g.Operand) {
                if (value == .move and
                    s.pass.droppable(try g.placeType(s.ts, s.b.locals, s.b.projections, value.move)))
                {
                    _ = try s.find(value.move, true);
                }
                return;
            }
            switch (@typeInfo(T)) {
                .@"union" => switch (value) {
                    inline else => |payload| try s.places(payload),
                },
                .@"struct" => inline for (comptime std.meta.fieldNames(T)) |name| try s.places(@field(value, name)),
                else => {},
            }
        }

        fn find(s: *S, p: g.Place, create: bool) !?Found {
            var id = s.roots[@backingInt(p.local)];
            if (id == none) return null;
            for (s.b.projection(p)) |step| {
                const t = s.nodes.items[id].t;
                if (Run.of(s.ts, t, step)) |reach| {
                    if (create) {
                        for (reach.from..reach.to) |i| _ = try s.down(id, paths.element(s.ts, t, i), true);
                    }
                    return .{ .id = id, .run = reach };
                }
                id = try s.down(id, step, create) orelse return null;
            }
            return .{ .id = id };
        }

        /// `find`, for what ends or is written as one value. No run does: the graph validator refuses it.
        fn findValue(s: *S, p: g.Place) !?u32 {
            const found = try s.find(p, false) orelse return null;
            assert(found.run == null);
            return found.id;
        }

        fn down(s: *S, id: u32, step: g.Projection, create: bool) !?u32 {
            const n = s.nodes.items[id];
            const key = Key.of(s.ts, n.t, id, step) orelse return null;
            if (s.ids.get(key)) |known| return known;
            if (!create) return null;
            const t = try g.stepType(s.ts, n.t, step);
            // A reference on the way to what it points at owes nothing.
            if (!s.pass.droppable(t)) return null;
            const new: u32 = @intCast(s.nodes.items.len);
            try s.ids.put(s.a, key, new);
            try s.nodes.append(s.a, .{ .t = t, .parent = id, .step = step, .next = n.first });
            s.nodes.items[id].first = new;
            return new;
        }

        fn opened(s: *const S, id: u32) bool {
            const first = s.nodes.items[id].first;
            return first != none and s.nodes.items[first].step == .downcast;
        }

        fn set(s: *S, id: u32, live: bool) void {
            s.parts[id] = .{ .live = @intFromBool(live) };
            @memset(s.ruledOut(id), 0);
            var child = s.nodes.items[id].first;
            while (child != none) : (child = s.nodes.items[child].next) s.set(child, live);
        }

        fn whole(s: *const S, id: u32) bool {
            const part = s.parts[id];
            if (part.live == 0) return false;
            if (s.opened(id) and part.known == none) return true;
            var child = s.nodes.items[id].first;
            while (child != none) : (child = s.nodes.items[child].next) {
                const step = s.nodes.items[child].step;
                if (step == .downcast and step.downcast != part.known) continue;
                if (!s.whole(child)) return false;
            }
            return true;
        }

        fn owed(s: *S, id: u32) !bool {
            const n = s.nodes.items[id];
            const part = s.parts[id];
            if (s.opened(id)) {
                if (part.live == 0) return false;
                if (part.known == none) return try s.others(id);
                if (s.ids.get(.{ .parent = id, .index = part.known, .kind = .variant })) |child| return s.owed(child);
                for (try s.pass.fields(n.t, part.known)) |field| if (s.pass.droppable(field.term())) return true;
                return false;
            }
            if (part.live != 0 and n.own) return true;
            var child = n.first;
            while (child != none) : (child = s.nodes.items[child].next) if (try s.owed(child)) return true;
            return false;
        }

        fn write(s: *S, p: g.Place) !void {
            if (p.path.len == 0) s.values[@backingInt(p.local)] = .{};
            const id = try s.findValue(p) orelse return;
            if (try s.owed(id)) return error.DropLeak;
            s.set(id, true);
        }

        fn take(s: *S, p: g.Place) !void {
            const found = try s.find(p, false) orelse return;
            const reach = found.run orelse return s.takePart(found.id);
            for (reach.from..reach.to) |i| try s.takePart(s.ids.get(Run.key(found.id, i)).?);
        }

        fn takePart(s: *S, part: u32) !void {
            var id = part;
            if (!s.whole(id)) return error.DropTwice;
            s.set(id, false);
            // Only the variant that a value is in can lose a part.
            while (s.nodes.items[id].parent != none) : (id = s.nodes.items[id].parent) {
                const n = s.nodes.items[id];
                if (n.step == .downcast) s.parts[n.parent].known = n.step.downcast;
            }
        }

        fn use(s: *S, op: g.Operand) !void {
            if (op == .move) try s.take(op.move);
        }

        fn list(s: *S, r: g.Range) !void {
            for (s.b.operands[r.start..][0..r.len]) |op| try s.use(op);
        }

        fn statement(s: *S, stmt: g.Statement) !void {
            switch (stmt) {
                .assign => |x| {
                    switch (x.value) {
                        .use => |op| try s.use(op),
                        inline .repeat, .cast, .unary => |v| try s.use(v.value),
                        inline .checked, .unchecked, .binary => |v| {
                            try s.use(v.lhs);
                            try s.use(v.rhs);
                        },
                        .aggregate => |v| try s.list(v.fields),
                        .ref => |v| if (v.kind != .shared and v.kind != .fake) try s.lend(v.place),
                        .raw_ref => |v| try s.lend(v.place),
                        .thread_local, .discriminant, .size_of, .align_of, .runtime_check => {},
                    }
                    try s.write(x.place);
                    if (x.place.path.len != 0) return;
                    const l = @backingInt(x.place.local);
                    if (x.value == .discriminant) {
                        if (try s.findValue(x.value.discriminant)) |id| {
                            s.values[l] = .{ .tag = .enumeration, .v = id };
                        }
                    }
                    if (l >= s.flags and
                        s.b.locals[l].ty == ty.Ty.bool and
                        x.value == .use and
                        x.value.use == .constant)
                    {
                        s.values[l] = .{
                            .tag = .flag,
                            .v = @intCast(s.ts.get(x.value.use.constant.value.term).ct_int.w0),
                        };
                    }
                },
                .storage_live, .storage_dead => |l| if (s.roots[@backingInt(l)] != none) {
                    if (try s.owed(s.roots[@backingInt(l)])) return error.DropLeak;
                    s.set(s.roots[@backingInt(l)], false);
                },
                .assume => |op| try s.use(op),
                .copy_nonoverlapping => |x| {
                    try s.use(x.from);
                    try s.use(x.to);
                    try s.use(x.count);
                },
                .set_discriminant, .ascribe, .mention, .fake_read => {},
            }
        }

        fn save(s: *S) ![]const u8 {
            return mem.concat(s.a, u8, &.{ dense.bytes(s.parts), dense.bytes(s.ruled), dense.bytes(s.values) });
        }

        fn load(s: *S, state: []const u8) void {
            var rest = state;
            inline for (.{ s.parts, s.ruled, s.values }) |into| {
                const bytes = mem.sliceAsBytes(into);
                @memcpy(bytes, rest[0..bytes.len]);
                rest = rest[bytes.len..];
            }
        }

        fn to(s: *S, block: g.Block) !void {
            const state = try s.save();
            const slot = try s.seen.getOrPut(s.a, try mem.concat(s.a, u8, &.{ dense.one(&block), state }));
            if (!slot.found_existing) try s.work.append(s.a, .{ .block = block, .state = state });
        }

        fn unwind(s: *S, u: g.Unwind) !void {
            switch (u) {
                .cleanup => |block| try s.to(block),
                .resume_ => try s.end(),
                .terminate, .unreachable_ => {},
            }
        }

        fn end(s: *S) !void {
            // Nothing ends a finished result when a later drop unwinds. rustc 1.102 leaks it there too.
            for (s.roots[1..], 1..) |root, l| {
                if (root != none and try s.owed(root)) {
                    std.debug.print("audit: local {d} is still owed\n", .{l});
                    return error.DropLeak;
                }
            }
        }

        fn walk(s: *S) !void {
            @memset(s.parts, .{});
            @memset(s.ruled, 0);
            @memset(s.values, .{});
            for (s.roots, 0..) |root, l| if (root != none) s.set(root, l > 0 and l <= s.b.args);
            try s.to(.entry);
            for (0..most) |_| {
                const next = s.work.pop() orelse return;
                s.load(next.state);
                const block = s.b.blocks[@backingInt(next.block)];
                errdefer std.debug.print("audit: block {d} of {any}\n", .{ @backingInt(next.block), s.b.owner });
                for (s.b.statements[block.statements.start..][0..block.statements.len]) |stmt| try s.statement(stmt);
                switch (block.terminator) {
                    .goto => |x| try s.to(x),
                    .switch_int => |x| try s.branch(x),
                    .assert => |x| {
                        try s.use(x.cond);
                        try s.to(x.target);
                        try s.unwind(x.unwind);
                    },
                    .drop => |x| {
                        if (x.shell) {
                            const id = (try s.findValue(x.place)).?;
                            if (s.parts[id].live == 0) return error.DropTwice;
                            s.parts[id].live = 0;
                            if (try s.owed(id)) return error.DropLeak;
                        } else try s.take(x.place);
                        try s.to(x.target);
                        try s.unwind(x.unwind);
                    },
                    .call => |x| {
                        try s.use(x.callee);
                        try s.list(x.args);
                        try s.unwind(x.unwind);
                        if (x.target) |target| {
                            try s.write(x.dest);
                            try s.to(target);
                        }
                    },
                    .return_, .canceled => try s.end(),
                    .unwind_resume => try s.end(),
                    .unwind_terminate, .unreachable_ => {},
                    .yield => |x| {
                        try s.use(x.value);
                        if (x.on_drop) |block_| try s.to(block_);
                        try s.write(x.resume_arg);
                        try s.to(x.resume_at);
                    },
                    .tail_call => |x| {
                        try s.use(x.callee);
                        try s.list(x.args);
                        try s.end();
                    },
                    .false_edge, .false_unwind => return error.ExpectedLoweredBody,
                }
            }
            if (s.work.items.len != 0) skip(.states);
        }

        /// Whether a variant that is not ruled out has something to drop.
        fn others(s: *S, id: u32) !bool {
            if (mem.allEqual(u32, s.ruledOut(id), 0)) return true;
            const t = s.nodes.items[id].t;
            for (0..(try s.variants(t)).?) |i| {
                if (s.excluded(id, i)) continue;
                for (try s.pass.fields(t, @intCast(i))) |f| if (s.pass.droppable(f.term())) return true;
            }
            return false;
        }

        fn variants(s: *S, t: ty.Ty) !?u32 {
            if (comptime @TypeOf(s.pass.solver) == void) return null;
            if (s.ts.tag(t) != .adt) return null;
            return @intCast((try s.pass.solver.q.adt(s.ts.get(t).adt.def)).variants.len);
        }

        fn ruledOut(s: *const S, id: u32) []u32 {
            const at = s.nodes.items[id].ruled;
            return s.ruled[at.start..][0..at.len];
        }

        fn excluded(s: *const S, id: u32, variant: u128) bool {
            const words = s.ruledOut(id);
            return variant < words.len * 32 and words[@intCast(variant / 32)] >> @intCast(variant % 32) & 1 != 0;
        }

        /// Who borrows a place to change it can put it in any variant.
        fn lend(s: *S, p: g.Place) !void {
            const found = try s.find(p, false) orelse return;
            const reach = found.run orelse return s.forget(found.id);
            const array = s.nodes.items[found.id];
            var part = array.first;
            while (part != none) : (part = s.nodes.items[part].next) {
                if (reach.has(Key.of(s.ts, array.t, found.id, s.nodes.items[part].step).?.index)) s.forget(part);
            }
        }

        fn forget(s: *S, id: u32) void {
            if (s.parts[id].live == 0) return;
            s.parts[id] = .{ .live = 1 };
            @memset(s.ruledOut(id), 0);
            var child = s.nodes.items[id].first;
            while (child != none) : (child = s.nodes.items[child].next) s.forget(child);
        }

        fn branch(s: *S, x: @FieldType(g.Terminator, "switch_int")) !void {
            const value: Value = if (x.value == .copy and x.value.copy.path.len == 0)
                s.values[@backingInt(x.value.copy.local)]
            else
                .{};
            const targets = s.b.targets[x.targets.start..][0..x.targets.len];
            if (value.tag == .flag) {
                for (targets) |t| if (t.value == value.v) return s.to(t.block);
                return s.to(x.otherwise.?);
            }
            if (value.tag == .unknown and
                x.value == .copy and
                @backingInt(x.value.copy.local) >= s.flags and
                s.b.locals[@backingInt(x.value.copy.local)].ty == ty.Ty.bool)
            {
                return error.UnsetDropFlag;
            }
            const id = if (value.tag == .enumeration and x.names == .variants) value.v else {
                for (targets) |t| try s.to(t.block);
                if (x.otherwise) |t| try s.to(t);
                return;
            };
            const was = s.parts[id];
            for (targets) |t| {
                if ((was.known == none or was.known == t.value) and !s.excluded(id, t.value)) {
                    s.parts[id].known = @intCast(t.value);
                    try s.to(t.block);
                }
            }
            for (targets) |t| if (t.value == was.known) return;
            s.parts[id] = was;
            const words = s.ruledOut(id);
            for (targets) |t| {
                if (t.value < words.len * 32) {
                    words[@intCast(t.value / 32)] |= @as(u32, 1) << @intCast(t.value % 32);
                }
            }
            if (x.otherwise) |t| try s.to(t);
        }
    };
}
