//! Witnesses have identity independent of their spelling. Only explicit via
//! types enter this table. Ordinary trait search never sees named impls.
const std = @import("std");
const A = std.mem.Allocator;
const Workspace = @import("../workspace/mod.zig").Workspace;
const Resolve = @import("../resolve/mod.zig").ResolveResult;
const Context = @import("context.zig").TypeContext;
const t = @import("types.zig");
const intern = @import("intern.zig");
const parser = @import("../../front/parser/mod.zig");
const text = @import("../resolve/mod.zig").tokText;

const fixed = std.StaticStringMap(void).initComptime(.{
    .{ "Copy", {} }, .{ "Drop", {} }, .{ "Sized", {} }, .{ "Send", {} }, .{ "Sync", {} },
});

fn diagnostic(ctx: *Context, a: A, ws: *const Workspace, file: u32, token: u32, comptime fmt: []const u8, args: anytype) !void {
    const message = try std.fmt.allocPrint(a, fmt, args);
    defer a.free(message);
    try intern.recordError(ctx, a, ws, file, token, "E0658", message);
}

pub fn register(a: A, ws: *Workspace, res: *const Resolve, ctx: *Context) !void {
    var count: usize = 0;
    for (ws.files.items(.ast)) |*tree| count += tree.via_tokens.count();
    if (count != 0) try ctx.via_sites.ensureTotalCapacity(a, @intCast(count));
    for (ws.files.items(.ast), 0..) |*tree, i| {
        const file: u32 = @intCast(i);
        var tokens = tree.via_tokens.keyIterator();
        while (tokens.next()) |tok| ctx.via_sites.putAssumeCapacity(.{ .file = file, .token = tok.* }, false);
        const src = ws.files.items(.src)[file];
        const lex = &ws.files.items(.lexed)[file];
        var scopes = tree.witness_scopes.iterator();
        while (scopes.next()) |entry| {
            const first = entry.key_ptr.* + 1;
            const last, const function = entry.value_ptr.*;
            if (last != first) {
                try diagnostic(ctx, a, ws, file, first, "selection of {s} in the same with scope is not supported yet", .{src[lex.tokens.items(.start)[first] .. lex.tokens.items(.start)[last] + lex.tokens.items(.len)[last]]});
            } else if (function != parser.null_node and function >= 2 and lex.tokens.items(.tag)[function - 2] == .kw_pub) {
                try diagnostic(ctx, a, ws, file, first, "with {s} is not supported yet. Write the witness explicitly in the public signature of {s}", .{ text(src, lex, first), text(src, lex, function) });
            } else {
                try diagnostic(ctx, a, ws, file, first, "with {s} is not supported yet", .{text(src, lex, first)});
            }
        }
        var caps = tree.impl_capabilities.iterator();
        while (caps.next()) |entry| {
            const node = entry.key_ptr.*;
            const name = tree.named_impls.get(node) orelse tree.nodes.items(.main_tok)[node] + 1;
            try diagnostic(ctx, a, ws, file, name, "impl {s} using {s} is not supported yet", .{ text(src, lex, name), text(src, lex, entry.value_ptr.*) });
        }
    }
    ctx.witness_types = try a.alloc(t.TypeId, res.witnesses.items.len);
    @memset(ctx.witness_types, t.TY_ERROR);
    for (res.witnesses.items, 0..) |w, i| {
        const tree = &ws.files.items(.ast)[w.file];
        const info = tree.implInfo(w.node);
        const token = info.name_tok.?;
        const name = ws.interner.get(w.name);
        const trait = ws.interner.get(w.trait);
        if (res.witness(w.scope, w.name) != @as(Resolve.WitnessId, @fromBackingInt(@intCast(i)))) {
            try diagnostic(ctx, a, ws, w.file, token, "duplicate named impl `{s}` for `{s}`", .{ name, trait });
            continue;
        }
        const trait_node = info.trait_ty;
        if (trait_node == parser.null_node or tree.nodes.items(.tag)[trait_node] != .ty_path) {
            try diagnostic(ctx, a, ws, w.file, token, "expected a trait for named impl {s}", .{name});
            continue;
        }
        const path = @import("../resolve/paths.zig").implPath(ws, w.file, trait_node);
        const decl = res.pathItem(ws, w.file, w.scope, path.first, path.head, w.trait, null);
        if (decl) |item| if (res.items.items(.kind)[item] != .trait_def) {
            try diagnostic(ctx, a, ws, w.file, token, "named impl {s} requires a trait, found {s}", .{ name, trait });
            continue;
        };
        const unsafe_trait = if (decl) |item| blk: {
            const fi = res.items.items(.file_id)[item];
            const kw = ws.files.items(.ast)[fi].nodes.items(.main_tok)[res.items.items(.ast_node)[item]];
            break :blk kw != 0 and ws.files.items(.lexed)[fi].tokens.items(.tag)[kw - 1] == .kw_unsafe;
        } else false;
        if (fixed.has(trait) or unsafe_trait) {
            try diagnostic(ctx, a, ws, w.file, token, "named impl `{s}` cannot override `{s}`", .{ name, trait });
            continue;
        }
        if (decl == null and !std.mem.eql(u8, trait, "Ord") and !std.mem.eql(u8, trait, "Display")) {
            try diagnostic(ctx, a, ws, w.file, token, "cannot resolve trait `{s}` for named impl `{s}`", .{ trait, name });
            continue;
        }
        if (info.self_ty == parser.null_node or tree.nodes.items(.tag)[info.self_ty] != .ty_path) {
            try diagnostic(ctx, a, ws, w.file, token, "this receiver for `{s}: {s}` is not supported yet", .{ name, trait });
            continue;
        }
        const base = try @import("nodes.zig").resolveTypeNodeWithSubst(a, ws, res, ctx, w.file, info.self_ty, &.{ .scope = w.scope });
        if (base == t.TY_ERROR or ctx.types.items(.tag)[base] == .generic_param or ctx.types.items(.tag)[base] == .via) {
            try diagnostic(ctx, a, ws, w.file, token, "unresolved receiver for `{s}: {s}`", .{ name, trait });
            continue;
        }
        ctx.witness_types[i] = try intern.internRaw(ctx, a, .via, base, @intCast(i));
    }
}

pub fn apply(a: A, ws: *Workspace, res: *const Resolve, ctx: *Context, file: u32, scope: u32, base: u32, via: u32, end: u32) A.Error!u32 {
    // Signature workers share the frozen map. Only this bit is published.
    if (ctx.via_sites.getPtr(.{ .file = file, .token = via })) |used| @atomicStore(bool, used, true, .monotonic);
    const lex = &ws.files.items(.lexed)[file];
    const src = ws.files.items(.src)[file];
    if (end != via + 2) {
        try intern.recordError(ctx, a, ws, file, via, "E0658", "qualified or compound via witnesses are not supported yet");
        return t.TY_ERROR;
    }
    const name = text(src, lex, via + 1);
    const id = if (ws.interner.lookup(name)) |sym| res.witness(scope, sym) else null;
    const actual = text(src, lex, via - 1);
    const index = @backingInt(id orelse {
        try diagnostic(ctx, a, ws, file, via, "unknown named impl `{s}` for `{s}`", .{ name, actual });
        return t.TY_ERROR;
    });
    const ty = ctx.witness_types[index];
    if (ty == t.TY_ERROR) return ty;
    if (ctx.types.items(.a)[ty] != base) {
        const w = res.witnesses.items[index];
        const ast = &ws.files.items(.ast)[w.file];
        const expected = ast.nodes.items(.main_tok)[ast.implInfo(w.node).self_ty];
        try diagnostic(ctx, a, ws, file, via, "impl `{s}` is for `{s}`, cannot apply it to `{s}`", .{ name, text(ws.files.items(.src)[w.file], &ws.files.items(.lexed)[w.file], expected), actual });
        return t.TY_ERROR;
    }
    return ty;
}

pub fn checkUses(a: A, ws: *const Workspace, ctx: *Context) !void {
    var sites = ctx.via_sites.iterator();
    while (sites.next()) |site| {
        if (!site.value_ptr.*) try intern.recordError(ctx, a, ws, site.key_ptr.file, site.key_ptr.token, "E0658", "via in this position is not supported yet");
    }
}

pub fn refuseEmission(a: A, ws: *const Workspace, ctx: *Context) !void {
    for (ws.files.items(.ast), 0..) |*ast, fi| {
        var uses = ast.via_tokens.keyIterator();
        if (uses.next()) |token| {
            try intern.recordError(ctx, a, ws, @intCast(fi), token.*, "E0658", "code generation for `T via W` is not supported yet");
            return;
        }
    }
}
