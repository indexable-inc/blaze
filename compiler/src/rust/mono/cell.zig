//! Cut the checked graph before listing the instance's questions. Old calls
//! must never enter the code queue.
const std = @import("std");
const g = @import("../flow/graph.zig");
const ty = @import("../types/ty.zig");
const numbers = @import("../types/numbers.zig");
const Queue = @import("mod.zig").Queue;
const Def = @import("../ids.zig").Def;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const math = std.math;

pub const Slot = struct { id: u32, size: usize, alignment: usize };
pub const Binding = struct { name: S, type_name: S, id: u32 };
const Flag = struct { owner: u32, path: []const u64, id: u32 };
pub const Record = struct {
    slots: []const Slot = &.{},
    bindings: []const Binding = &.{},
    flags: []const Flag = &.{},

    pub fn copy(r: Record, a: A) !Record {
        const bindings = try a.dupe(Binding, r.bindings);
        for (bindings) |*b| {
            b.name = try a.dupe(u8, b.name);
            b.type_name = try a.dupe(u8, b.type_name);
        }
        const flags = try a.dupe(Flag, r.flags);
        for (flags) |*f| f.path = try a.dupe(u64, f.path);
        return .{ .slots = try a.dupe(Slot, r.slots), .bindings = bindings, .flags = flags };
    }
};

pub const Cell = struct {
    fallible: bool = false,
    before: Record = .{},
    after: Record = .{},
    entry: Def = Def.none,
    begin: Def = Def.none,
    end: Def = Def.none,
    show: Def = Def.none,
    shown_type: ?S = null,
    shown_size: ?usize = null,
    slots: []const ?u32 = &.{},

    pub fn make(c: *Cell, q: *Queue, workers: anytype) !void {
        const root = q.root.?;
        var wrapper: Def = Def.none;
        c.entry = q.q.db.session_body;
        if (c.entry == Def.none) return error.MissingRoot;
        for ([_]S{
            "cell",
            "__blaze_begin",
            "__blaze_end",
            "__blaze_show",
        }, [_]*Def{ &wrapper, &c.begin, &c.end, &c.show }) |name, dest| {
            const path = [_]@import("../ids.zig").Symbol{try root.intern(name)};
            const found = root.table.resolve(root.table.root, .values, &path, .scope) orelse return error.MissingRoot;
            if (found.unresolved != 0 or found.res != .def or q.q.kind(found.res.def) != .fn_) return error.InvalidRoot;
            dest.* = found.res.def;
        }
        const key = try q.ts.make(.{ .fn_def = .{ .def = wrapper, .args = .no_args } });
        try q.demand(key, 1);
        q.out.entry = try q.ids.get(key).?.pointer();
        try q.finish(workers);
        if (q.sections.begins()) return error.GapLinkSection;
        if (c.slots.len == 0) return error.InvalidBody;
    }

    fn allocate(c: *Cell, q: *Queue, b: g.Body, init: *ArrayList(g.Statement)) !void {
        const a = q.a;
        var slots: ArrayList(Slot) = .empty;
        try slots.appendSlice(a, c.before.slots);
        var bindings: ArrayList(Binding) = .empty;
        var flags: ArrayList(Flag) = .empty;
        const ids = try a.alloc(?u32, b.locals.len);
        @memset(ids, null);
        c.slots = ids;
        const by_slot = try a.alloc(g.Local, c.before.slots.len + b.session.len);
        for (b.session) |item| {
            const i = @backingInt(item.local);
            const l = b.locals[i];
            if (item.flag_of) |place| {
                const owner = ids[@backingInt(place.local)] orelse return error.InvalidBody;
                const path = try a.alloc(u64, place.path.len);
                var parent = b.locals[@backingInt(place.local)].ty;
                for (path, b.projection(place)) |*part, step| {
                    const key = @import("../flow/paths.zig").Key.of(q.ts, parent, 0, step) orelse
                        return error.InvalidBody;
                    part.* = (@as(u64, @backingInt(key.kind)) << 32) | key.index;
                    parent = try g.stepType(q.ts, parent, step);
                }
                // A later partial move may introduce a field of an old value.
                const id = find(c.before.flags, owner, path) orelse blk: {
                    const fresh = try append(a, &slots, 1, 1);
                    const value: g.Operand = if (owner < c.before.slots.len and path.len != 0)
                        .{
                            .copy = .of(by_slot[
                                find(flags.items, owner, path[0 .. path.len - 1]) orelse
                                    return error.InvalidBody
                            ]),
                        }
                    else
                        try zero(q.ts, .bool);
                    try init.append(a, assignment(item.local, value));
                    break :blk fresh;
                };
                ids[i] = id;
                by_slot[id] = item.local;
                try flags.append(a, .{ .owner = owner, .path = path, .id = id });
                continue;
            }
            const t = try q.represent(l.ty, .no_args);
            const layout = try q.layout.get(t);
            var text: std.Io.Writer.Allocating = .init(a);
            try @import("../types/show.zig").writePaths(&text.writer, q.ts, q.q, t);
            const name = try a.dupe(u8, q.q.text(l.name));
            const n = bindings.items.len;
            const id = if (n < c.before.bindings.len) blk: {
                const old = c.before.bindings[n];
                const slot = slots.items[old.id];
                if (!std.mem.eql(u8, old.name, name) or !std.mem.eql(u8, old.type_name, text.written()) or
                    slot.size != layout.size or slot.alignment != layout.alignment)
                {
                    q.out.said.fault = try std.fmt.allocPrint(
                        a,
                        "This cell changes the type of `{s}` from `{s}` to `{s}`. Give it a type in its original cell.",
                        .{ name, old.type_name, text.written() },
                    );
                    return error.InvalidRootType;
                }
                break :blk old.id;
            } else try append(a, &slots, @intCast(layout.size), layout.alignment);
            ids[i] = id;
            try bindings.append(a, .{ .id = id, .name = name, .type_name = text.written() });
        }
        if (bindings.items.len < c.before.bindings.len) return error.InvalidBody;
        for (c.before.flags) |f| if (find(flags.items, f.owner, f.path) == null) return error.InvalidBody;
        c.after = .{ .slots = slots.items, .bindings = bindings.items, .flags = flags.items };
    }

    pub fn slice(c: *Cell, q: *Queue, b: *g.Body) !void {
        const a = q.scratch;
        const storage = try a.alloc(g.BlockInfo, b.blocks.len + @as(usize, @intFromBool(c.fallible)));
        const blocks = storage[0..b.blocks.len];
        @memcpy(blocks, b.blocks);
        var first: ?g.Block = null;
        var last: ?*g.BlockInfo = null;
        for (blocks) |*block| {
            if (block.terminator != .call) continue;
            const call = block.terminator.call;
            if (call.callee != .constant) continue;
            const t = q.ts.get(call.callee.constant.ty);
            if (t != .fn_def) continue;
            if (t.fn_def.def == c.begin) {
                if (first != null) return error.InvalidBody;
                first = call.target orelse return error.InvalidBody;
            }
            if (t.fn_def.def == c.end) {
                if (last != null) return error.InvalidBody;
                last = block;
            }
        }
        var stmts: ArrayList(g.Statement) = .empty;
        try stmts.appendSlice(a, b.statements);
        const start = stmts.items.len;
        try c.allocate(q, b.*, &stmts);
        // Drop elaboration initializes temporary flags in the original prologue.
        const entry = blocks[0].statements;
        for (b.statements[entry.start..][0..entry.len]) |stmt| {
            if (stmt != .assign) break;
            const i = @backingInt(stmt.assign.place.local);
            if (i < b.owing) break;
            if (c.slots[i] == null) try stmts.append(a, stmt);
        }
        blocks[0].statements = try range(start, stmts.items.len - start);
        blocks[0].terminator = .{ .goto = first orelse return error.InvalidBody };
        // A cell that always panics has no reachable end marker.
        if (last) |end| {
            if (c.fallible) {
                // Only the marker sets the wrapper's completion flag. A ? or
                // explicit return takes the normal exit and loses the trial.
                end.terminator.call.dest = .of(.ret);
                end.terminator.call.target = @as(
                    g.Block,
                    @fromBackingInt(math.cast(u32, blocks.len) orelse return error.GapBodySize),
                );
                storage[blocks.len] = .{ .statements = .{}, .origin = end.origin, .terminator = .return_ };
            } else {
                const at = stmts.items.len;
                const r = end.statements;
                try stmts.appendSlice(a, b.statements[r.start..][0..r.len]);
                try stmts.append(a, assignment(.ret, try zero(q.ts, .prim(.u32))));
                end.statements = try range(at, stmts.items.len - at);
                end.terminator = .return_;
            }
        }
        b.blocks = if (c.fallible and last != null) storage else blocks;
        b.statements = stmts.items;
        // An early return would commit a prefix and run the session's destructors.
        const order = try @import("../flow/order.zig").Order.init(a, b);
        for (order.blocks) |id| {
            const block = &storage[@backingInt(id)];
            if (!c.fallible and block != last and (block.terminator == .return_ or block.terminator == .tail_call)) {
                q.out.said.fault = "A return here would end the session. Leave the result as the last expression.";
                return error.InvalidBody;
            }
        }
        const tidy = @import("../flow/drops/tidy.zig");
        b.* = try tidy.tidy(a, b.*);
        // Keep local numbers stable without reserving stack space for arrays
        // or loading addresses for bindings used only in earlier cells.
        const uses = try tidy.mentions(a, b.*);
        const locals = try a.dupe(g.LocalInfo, b.locals);
        const slots = try q.a.dupe(?u32, c.slots[0..locals.len]);
        for (locals, slots, uses, 0..) |*local, *slot, count, i| {
            if (i <= b.args or count != 0) continue;
            local.ty = .unit;
            slot.* = null;
        }
        b.locals = locals;
        c.slots = slots;
        for (b.blocks) |block| {
            if (block.terminator != .call) continue;
            const callee = block.terminator.call.callee;
            if (callee != .constant) continue;
            const kind = q.ts.get(callee.constant.ty);
            if (kind != .fn_def or kind.fn_def.def != c.show) continue;
            const args = q.ts.items(kind.fn_def.args);
            if (args.len != 1 or c.shown_type != null) return error.InvalidBody;
            const t = try q.represent(args[0].term(), .no_args);
            var text: std.Io.Writer.Allocating = .init(q.a);
            try @import("../types/show.zig").writePaths(&text.writer, q.ts, q.q, t);
            c.shown_type = text.written();
            c.shown_size = @intCast((try q.layout.get(t)).size);
        }
    }
};

fn range(start: usize, len: usize) !g.Range {
    return .{
        .start = math.cast(u32, start) orelse return error.GapBodySize,
        .len = math.cast(u32, len) orelse return error.GapBodySize,
    };
}

fn find(flags: []const Flag, owner: u32, path: []const u64) ?u32 {
    for (flags) |f| if (f.owner == owner and std.mem.eql(u64, f.path, path)) return f.id;
    return null;
}

fn append(a: A, slots: *ArrayList(Slot), size: usize, alignment: usize) !u32 {
    const id = math.cast(u32, slots.items.len) orelse return error.GapBodySize;
    try slots.append(a, .{ .id = id, .size = size, .alignment = alignment });
    return id;
}

fn assignment(local: g.Local, value: g.Operand) g.Statement {
    return .{ .assign = .{ .place = .of(local), .value = .{ .use = value } } };
}

fn zero(ts: ty.Types, t: ty.Ty) !g.Operand {
    const k = try numbers.integerTerm(ts, t, 0);
    return .{ .constant = .{ .ty = t, .value = .{ .term = k } } };
}
