//! Only freshly elided input regions may be merged. Written lifetimes retain their identity.
const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const Error = @import("../types/query.zig").Error;
const Def = ids.Def;
const Said = @import("elision.zig").Said;

pub fn select(
    q: anytype,
    d: Def,
    params: []const tree.Index,
    args: []ty.Arg,
    from: tree.List,
    first: u32,
    count: *u32,
    lent: Said,
    said: Said,
    carried: ?[]const ?ty.Region,
) Error!?ty.Region {
    const has_self = params.len != 0 and q.source(d).tree.tag(params[0]) == .param_self;
    if (from.len == 0) switch (lent) {
        .unique => |region| return region,
        // The borrow of the receiver is the default even where its type does not say `Self`.
        .none => if (has_self and q.types.tag(args[0].term()) == .ref)
            return q.types.field(args[0].term(), .ref, .region),
        .unusable => {},
    };
    var buf: [16]bool = undefined;
    const selected = if (count.* <= buf.len) buf[0..count.*] else try q.a.alloc(bool, count.*);
    defer if (selected.len > buf.len) q.a.free(selected);
    @memset(selected, false);
    var fixed: Said = .none;
    if (from.len == 0) {
        var outer: Said = .none;
        for (args) |arg| {
            const k = q.types.get(arg.term());
            if (k != .ref) continue;
            try outer.add(q, k.ref.region, 0);
            if (fresh(q.types, first, k.ref.region)) |i| selected[i] = true;
        }
        if (outer == .none) @memset(selected[first..], true);
        if (std.mem.findScalar(bool, selected, true) == null) {
            return outer.orElse(said).output();
        }
    } else {
        const src = q.source(d);
        for (src.tree.list(from)) |n| {
            const source = src.tree.as(.from_source, n);
            const name = src.tokens.text.at(@backingInt(source.name));
            const i = for (params, 0..) |p, i| {
                if (parameterName(q, d, p) == name) break i;
            } else return refuse(q, d, name, null, "Name a parameter of this function.");
            const input = args[i].term();
            const self = has_self and i == 0;
            const region = if (source.field.unwrap()) |token|
                try held(
                    q,
                    d,
                    if (self) try @import("lower.zig").selfType(q, d) else input,
                    name,
                    src.tokens.text.at(@backingInt(token)),
                )
            else if (self and lent == .unique)
                lent.unique
            else if (q.types.tag(input) == .ref)
                q.types.field(input, .ref, .region)
            else if (carried.?[i]) |r|
                r
            else
                try held(q, d, input, name, null);
            if (fresh(q.types, first, region)) |index| {
                selected[index] = true;
            } else try fixed.add(q, region, 0);
        }
        if (fixed == .unusable) return q.fail(d, "give the parameters in `from` the same written lifetime");
    }
    return merge(q, d, args, selected, count, fixed.output());
}

fn parameterName(q: anytype, d: Def, n: tree.Index) ?ids.Symbol {
    const src = q.source(d);
    const tr = &src.tree;
    const tok = if (tr.tag(n) == .param_self) tr.as(.param_self, n).name else blk: {
        const pat = tr.as(.param, n).pat;
        if (pat == .none or tr.tag(pat) != .pat_bind) return null;
        break :blk tr.as(.pat_bind, pat).name;
    };
    return src.tokens.text.at(@backingInt(tok));
}

fn fresh(ts: ty.Types, first: u32, region: ty.Region) ?u32 {
    const k = ts.get(region);
    if (k != .re_bound or k.re_bound.index < first) return null;
    return k.re_bound.index;
}

fn refuse(q: anytype, d: Def, name: ids.Symbol, field: ?ids.Symbol, advice: []const u8) Error {
    const message = try std.fmt.allocPrint(q.a, "invalid `from {s}{s}{s}`. {s}", .{
        q.text(name), if (field != null) "." else "", if (field) |f| q.text(f) else "",
        advice,
    });
    defer q.a.free(message);
    return q.fail(d, message);
}

fn held(q: anytype, d: Def, input: ty.Ty, param: ids.Symbol, field: ?ids.Symbol) Error!ty.Region {
    const ts = q.types;
    var k = ts.get(input);
    if (k == .ref) k = ts.get(k.ref.ty);
    const missing = "Name a borrowed parameter or a value carrying one lifetime.";
    const unknown = "Name a field of this parameter.";
    const absent = "Name a field that holds the type's only lifetime.";
    if (k != .adt) return refuse(q, d, param, field, if (field == null) missing else unknown);
    const adt = k.adt;
    const member: ?Def = if (field) |name| for (q.children(adt.def)) |child| {
        if (q.kind(child) == .field and q.name(child) == name) break child;
    } else return refuse(q, d, param, field, unknown) else null;
    const args = ts.items(adt.args);
    if (args.len == 0 or args[0].sort != .region or (args.len > 1 and args[1].sort == .region))
        return refuse(q, d, param, field, if (field == null) missing else absent);
    if (member) |m| {
        // Test the declaration before substitution can make two arguments identical.
        const formal = ts.items(try q.identity(adt.def))[0].term();
        const original = try q.typeOf(m);
        const erased = fold.replaceFree(ts, original, formal, .of(.region, .re_erased)) catch |err|
            return q.failed(d, err);
        if (original == erased) return refuse(q, d, param, field, absent);
    }
    return args[0].term();
}

/// Compact the binder too. Unused slots change trait signature equality
/// and the arguments captured by an opaque result.
fn merge(q: anytype, d: Def, args: []ty.Arg, selected: []const bool, count: *u32, fixed: ?ty.Region) Error!?ty.Region {
    const first = std.mem.findScalar(bool, selected, true) orelse return fixed;
    const shared = fixed orelse try bound(q.types, @intCast(first));
    if (fixed == null and std.mem.findScalar(bool, selected[first + 1 ..], true) == null) return shared;
    var buf: [16]ty.Arg = undefined;
    const map = if (selected.len <= buf.len) buf[0..selected.len] else try q.a.alloc(ty.Arg, selected.len);
    defer if (map.len > buf.len) q.a.free(map);
    var next: u32 = 0;
    for (map, selected, 0..) |*arg, take, i| {
        arg.* = .of(.region, if (take) shared else try bound(q.types, next));
        if (!take or (fixed == null and i == first)) next += 1;
    }
    const regions = try q.types.list(map);
    for (args) |*arg| {
        const mapped = fold.open(q.types, arg.term(), regions) catch |err| return q.failed(d, err);
        arg.* = .of(.ty, mapped);
    }
    count.* = next;
    return shared;
}

fn bound(ts: ty.Types, index: u32) ty.Error!ty.Region {
    return ts.make(.{ .re_bound = .{ .index = index, .depth = 0 } });
}
