//! Ground, argument-free obligations keyed by canonical session IDs.
const std = @import("std");
const ty = @import("../typeck/types.zig");
const S = []const u8;
const Answer = enum { proven, rejected, unknown };

pub const Cache = struct {
    // Publish the full key and verdict in one word. Racing writers can
    // evict one another, but readers cannot see another goal's verdict.
    slots: [512]u64 = @splat(0),

    fn solve(cache: *Cache, b: anytype, t: u32, trait: ty.SymId, decl: ?u32) Answer {
        if (t == ty.TY_ERROR or t >= b.ctx.types.len or t >= 0x80000000) return .unknown;
        // The distinguished prelude Copy goal uses the reserved no-item ID.
        const id = decl orelse ty.NONE;
        const key = (@as(u64, id) << 32) | (@as(u64, t) << 1);
        const slot = &cache.slots[(t ^ (id *% 16777619)) & 511];
        const word = @atomicLoad(u64, slot, .monotonic);
        if (key != 0 and word >> 1 == key >> 1) return if (word & 1 != 0) .proven else .rejected;
        const answer = ground(b, t, trait, decl == null);
        if (key != 0 and answer != .unknown) @atomicStore(u64, slot, key | @as(u64, @intFromBool(answer == .proven)), .monotonic);
        return answer;
    }
};

fn ground(b: anytype, t: u32, trait: ty.SymId, copy: bool) Answer {
    const a = b.ctx.types.items(.a)[t];
    const id = switch (b.ctx.types.items(.tag)[t]) {
        .via => {
            const witness = b.res.witnesses.items[b.ctx.types.items(.b)[t]];
            if (witness.trait == trait) return .proven;
            return ground(b, a, trait, copy);
        },
        .struct_ty => b.ctx.structs.items(.item_id)[a],
        .enum_ty => b.ctx.enums.items(.item_id)[a],
        .ref_imm, .ptr_const, .ptr_mut, .fn_ptr => return if (copy) .proven else .unknown,
        .ref_mut => return if (copy) .rejected else .unknown,
        .prim => {
            if (copy and (t <= ty.TY_F64 or t == ty.TY_CHAR or t == ty.TY_U128 or t == ty.TY_I128)) return .proven;
            if (b.ctx.builtinOwner(t)) |name| if (b.ws.interner.lookup(name)) |owner| {
                if (b.res.hasTraitImpl(owner, trait)) return .proven;
            };
            return .unknown;
        },
        else => return .unknown,
    };
    if (id >= b.res.items.len) return .unknown;
    const fi = b.res.items.items(.file_id)[id];
    const ast = &b.ws.files.items(.ast)[fi];
    const node = b.res.items.items(.ast_node)[id];
    const lex = &b.ws.files.items(.lexed)[fi];
    const start = ast.nodes.items(.main_tok)[node] + 2;
    if (start < lex.tokens.len and lex.tokens.items(.tag)[start] == .lt) return .unknown;
    if (trait != .empty and b.res.hasItemTraitImpl(id, trait)) return .proven;
    if (copy) {
        if (ast.derive_flags.get(node)) |d| if (d.copy) return .proven;
    }
    // No executable blanket rules remain, and the concrete owner has
    // neither a type argument nor any external source of implementations.
    if (b.closed and (copy or b.res.trait_index.blankets.items.len == 0)) return .rejected;
    return .unknown;
}

pub fn require(b: anytype, arg: u32, actual: u32, name: S, scope: u32) error{OutOfMemory}!void {
    const trait = b.ws.interner.lookup(name) orelse ty.SymId.empty;
    const decl = if (trait != .empty) b.res.lookupInScope(scope, trait) else null;
    const t = b.infer.defaultType(actual);
    const answer = if (t >= 0x40000000 or (t < b.ctx.types.len and b.ctx.types.items(.tag)[t] == .generic_param))
        assumed(b, t, name)
    else if (if (decl) |id| b.res.items.items(.kind)[id] == .trait_def else std.mem.eql(u8, name, "Copy"))
        b.goals.solve(b, t, trait, decl)
    else
        Answer.unknown;
    switch (answer) {
        .proven => {},
        .unknown => _ = b.unknown("trait obligation"),
        .rejected => {
            const found = if (b.ctx.structNameSym(t)) |s| b.ws.interner.get(s) else b.ctx.builtinOwner(t) orelse "argument type";
            try b.fail(b.tok[arg], "E0277", try std.fmt.allocPrint(b.a, "expected `{s}`, found `{s}` which does not implement `{s}`", .{ name, found, name }));
        },
    }
}

fn implies(b: anytype, bound: S, required: S) bool {
    if (std.mem.eql(u8, bound, required)) return true;
    const supers = &b.res.trait_index.supers;
    const sub = b.res.lookupInScope(b.scope, b.ws.interner.lookup(bound) orelse return false) orelse return false;
    const sup = b.res.lookupInScope(b.scope, b.ws.interner.lookup(required) orelse return false) orelse return false;
    const row = supers.dense(sub) orelse return false;
    const col = supers.dense(sup) orelse return false;
    return supers.rows[row] & (@as(u128, 1) << col) != 0;
}

fn bounds(b: anytype, t: u32) ?struct { begin: u32, end: u32 } {
    const info = b.ast.fnInfo(b.res.items.items(.ast_node)[b.item]);
    var i = info.name_tok + 1;
    if (!b.is(i, "<")) return null;
    i += 1;
    while (i < b.lex.tokens.len) {
        const matched = if (t < b.ctx.types.len)
            b.is(i, b.ws.interner.get(@fromBackingInt(b.ctx.types.items(.a)[t])))
        else
            b.generic(b.text(i)) == t;
        i += 1;
        if (b.is(i, ":")) {
            const begin = i + 1;
            while (true) {
                i += 2;
                if (!b.is(i, "+") and !b.is(i, ",") and !b.is(i, ">")) return null;
                if (!b.is(i, "+")) break;
            }
            if (matched) return .{ .begin = begin, .end = i };
        }
        if (!b.is(i, ",")) break;
        i += 1;
    }
    return null;
}

pub fn singleBound(b: anytype, t: u32) ?ty.SymId {
    const span = bounds(b, t) orelse return null;
    if (span.end != span.begin + 1) return null;
    return b.ws.interner.lookup(b.text(span.begin));
}

fn assumed(b: anytype, t: u32, name: S) Answer {
    const span = bounds(b, t) orelse return .unknown;
    var i = span.begin;
    while (i < span.end) : (i += 2) if (implies(b, b.text(i), name)) return .proven;
    return .unknown;
}
