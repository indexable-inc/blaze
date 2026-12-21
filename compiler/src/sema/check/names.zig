//! A failed lowering lookup isn't proof of a missing name. In particular,
//! signature registration represents unknown uppercase names as generic IDs.
const std = @import("std");
const Workspace = @import("../workspace/mod.zig").Workspace;
const resolve = @import("../resolve/mod.zig");
const TypeContext = @import("../typeck/context.zig").TypeContext;
const types = @import("../typeck/types.zig");
const none = @import("../../front/parser/mod.zig").null_node;
const Allocator = std.mem.Allocator;

/// Only make negative name claims when the root has no unresolved sources
/// of bindings. Block-local imports and item macros need their own scopes.
pub fn closed(ws: *const Workspace, _: *const resolve.ResolveResult) bool {
    for (ws.files.items(.ast), ws.files.items(.crate_id)) |*ast, cid| {
        if (cid != 0) continue;
        if (ast.summary.macro_call_count != 0) return false;
        for (ast.nodes.items(.tag)) |tag| switch (tag) {
            .item_mod, .item_use, .item_extern_crate, .item_macro_call => return false,
            else => {},
        };
    }
    return true;
}

// The native sysroot provides only a subset of core. A miss there doesn't
// rule out a public Rust module. Top-level module exports of library/core
// (Rust 1.99), including re-exported integer modules.
const core_modules = std.StaticStringMap(void).initComptime(.{
    .{"prelude"},
    .{"from"},
    .{"autodiff"},
    .{"offload"},
    .{"contracts"},
    .{"f128"},
    .{"f16"},
    .{"f32"},
    .{"f64"},
    .{"num"},
    .{"hint"},
    .{"intrinsics"},
    .{"mem"},
    .{"profiling"},
    .{"ptr"},
    .{"ub_checks"},
    .{"borrow"},
    .{"clone"},
    .{"cmp"},
    .{"convert"},
    .{"default"},
    .{"error"},
    .{"field"},
    .{"index"},
    .{"marker"},
    .{"ops"},
    .{"any"},
    .{"array"},
    .{"ascii"},
    .{"asserting"},
    .{"async_iter"},
    .{"bstr"},
    .{"cell"},
    .{"char"},
    .{"ffi"},
    .{"io"},
    .{"iter"},
    .{"net"},
    .{"option"},
    .{"os"},
    .{"panic"},
    .{"panicking"},
    .{"pat"},
    .{"pin"},
    .{"process"},
    .{"random"},
    .{"range"},
    .{"result"},
    .{"sync"},
    .{"unsafe_binder"},
    .{"fmt"},
    .{"hash"},
    .{"slice"},
    .{"str"},
    .{"time"},
    .{"wtf8"},
    .{"unicode"},
    .{"future"},
    .{"task"},
    .{"alloc"},
    .{"view"},
    .{"primitive"},
    .{"arch"},
    .{"simd"},
    .{"i8"},
    .{"i16"},
    .{"i32"},
    .{"i64"},
    .{"i128"},
    .{"isize"},
    .{"u8"},
    .{"u16"},
    .{"u32"},
    .{"u64"},
    .{"u128"},
    .{"usize"},
});

pub fn imports(a: Allocator, ws: *const Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, _: bool) !void {
    for (res.items.items(.kind), 0..) |kind, i| {
        // Sysroot-free resolution accepts arbitrary namespace aliases.
        // Its resolved bit proves binding, not existence in core.
        if (kind != .use_import) continue;
        const fi = res.items.items(.file_id)[i];
        if (ws.files.items(.crate_id)[fi] != 0) continue;
        const ast = &ws.files.items(.ast)[fi];
        const n = res.items.items(.ast_node)[i];
        const start = ast.nodes.items(.lhs)[n];
        const end = ast.nodes.items(.rhs)[n];
        const lex = &ws.files.items(.lexed)[fi];
        const tags = lex.tokens.items(.tag);
        const src = ws.files.items(.src)[fi];
        if (start >= end or end > tags.len) continue;
        const first = start + @as(u32, @intFromBool(tags[start] == .colon_colon));
        if (first + 3 >= end or tags[first + 1] != .colon_colon or tags[first + 2] != .ident or tags[first + 3] != .colon_colon) continue;
        const root = resolve.tokText(src, lex, first);
        if (!std.mem.eql(u8, root, "core")) continue;
        if (ws.interner.lookup(root)) |sym| {
            const scope = res.items.items(.scope)[i];
            if (res.lookupInScope(scope, sym) != null or res.lookupBuiltinAlias(scope, sym) != null or res.externalScope(ws, fi, sym) != null) continue;
        }
        const segment = resolve.tokText(src, lex, first + 2);
        if (core_modules.has(segment) or std.mem.startsWith(u8, segment, "r#")) continue;
        try @import("../typeck/intern.zig").recordError(ctx, a, ws, fi, first + 2, "E0432", try importMessage(a, ctx, segment));
    }
}

pub fn signature(b: anytype, fn_node: u32) Allocator.Error!void {
    const info = b.ast.fnInfo(fn_node);
    const sig = b.ctx.fn_sigs.rows[b.item] orelse {
        _ = b.unknown("missing signature");
        return;
    };
    const params = b.ctx.fnSigParams(sig);
    if (params.len != info.params.len) {
        _ = b.unknown("variadic signature");
        return;
    }
    for (params, info.params) |param, p| {
        try checkType(b, info.name_tok, b.right[p], param.ty);
        if (!known(b, param.ty, 0)) _ = b.unknown("unresolved parameter component");
    }
    if (info.ret_ty != none and b.tag[info.ret_ty] == .ty_impl_trait) return;
    try checkType(b, info.name_tok, info.ret_ty, sig.ret_ty);
    if (!known(b, sig.ret_ty, 0)) _ = b.unknown("unresolved return component");
}

// Registration can intern Option<error> and treats unknown capitalized
// identifiers as generic placeholders. Neither is a proven signature.
fn known(b: anytype, id: u32, depth: u8) bool {
    if (id == types.TY_ERROR or id >= b.ctx.types.len or depth == 48) return false;
    const row = b.ctx.types.get(id);
    switch (row.tag) {
        .type_var => return false,
        .generic_param => return b.generic(b.ws.interner.get(@fromBackingInt(row.a))) == id,
        .via, .ref_imm, .ref_mut, .ptr_const, .ptr_mut, .array, .slice, .option_ty, .vec_ty, .box_ty, .set_ty, .range_ty, .cow_ty, .cell_ty, .mutex_ty, .weak_ty, .once_lock_ty, .lazy_lock_ty, .atomic_ty, .dyn_callable => return known(b, row.a, depth + 1),
        .result_ty, .map_ty => return known(b, row.a, depth + 1) and known(b, row.b, depth + 1),
        .tuple, .fn_ptr => {
            const len = row.b + @as(u32, @intFromBool(row.tag == .fn_ptr));
            for (b.ctx.extra_types.items[row.a..][0..len]) |elem| if (!known(b, elem, depth + 1)) return false;
        },
        .struct_ty, .enum_ty => if (b.ctx.nominalSubst(id)) |subst| {
            for (subst.args[0..subst.len]) |arg| if (!known(b, arg, depth + 1)) return false;
        },
        .prim, .string_ty, .dyn_trait, .dir_entry_ty, .metadata_ty, .read_dir_ty, .closure_ty => {},
    }
    return true;
}

fn checkType(b: anytype, fn_name: u32, node: u32, id: u32) Allocator.Error!void {
    var n = node;
    var ty = id;
    while (n != none) {
        const kind = b.ctx.types.items(.tag)[ty];
        switch (b.tag[n]) {
            .ty_ref, .ty_ptr, .ty_slice, .ty_array => switch (kind) {
                .ref_mut, .ref_imm, .ptr_const, .ptr_mut, .slice, .array => {
                    n = b.left[n];
                    ty = b.ctx.types.items(.a)[ty];
                    continue;
                },
                else => {},
            },
            .ty_path => if (kind == .generic_param or ty == types.TY_ERROR) {
                const t = b.left[n];
                if (b.right[n] == t + 1 and b.lex.tokens.items(.tag)[t] == .ident) {
                    const name = b.text(t);
                    if (b.is(t, "Self") or b.is(t, "_")) return;
                    if (kind == .generic_param and declared(b, fn_name, name)) return;
                    if (b.closed and b.res.items.items(.kind)[b.item] == .fn_def) {
                        if (b.ws.interner.lookup(name)) |sym| {
                            if (b.res.lookupInScope(b.scope, sym) != null) {
                                _ = b.unknown("unresolved type declaration");
                                return;
                            }
                        }
                        try b.fail(t, "E0412", try std.fmt.allocPrint(b.a, "expected a type, found undeclared name `{s}`", .{name}));
                        return;
                    }
                }
                _ = b.unknown("unresolved signature type");
                return;
            },
            else => {},
        }
        if (ty == types.TY_ERROR) _ = b.unknown("unresolved signature type");
        return;
    }
}

// The resolver already interned the generic ID. Read the declaration without
// growing the shared string interner from a worker.
pub fn declared(b: anytype, fn_name: u32, name: []const u8) bool {
    var t = fn_name + 1;
    const tags = b.lex.tokens.items(.tag);
    if (t >= tags.len or tags[t] != .lt) return false;
    var depth: u32 = 1;
    var head = true;
    t += 1;
    while (t < tags.len and depth != 0) : (t += 1) {
        switch (tags[t]) {
            .lt => depth += 1,
            .gt => depth -= 1,
            .shr => depth -|= 2,
            .comma => head = depth == 1,
            .ident => {
                if (head and depth == 1 and b.is(t, name)) return true;
                head = false;
            },
            else => head = false,
        }
    }
    return false;
}

pub fn near(a: []const u8, c: []const u8) bool {
    const short, const long = if (a.len <= c.len) .{ a, c } else .{ c, a };
    if (short.len < 2 or long.len - short.len > 1) return false;
    var i: usize = 0;
    while (i < short.len and short[i] == long[i]) : (i += 1) {}
    if (i == short.len) return short.len != long.len;
    return std.mem.eql(u8, short[i + @as(usize, @intFromBool(short.len == long.len)) ..], long[i + 1 ..]);
}

fn importMessage(a: Allocator, ctx: *TypeContext, segment: []const u8) Allocator.Error![]const u8 {
    var arena = ctx.diag_strings.promote(a);
    defer ctx.diag_strings = arena.state;
    var candidate: ?[]const u8 = null;
    for (core_modules.keys()) |key| {
        if (!near(key, segment)) continue;
        if (candidate != null) {
            candidate = null;
            break;
        }
        candidate = key;
    }
    const base = "expected a module exported by core, found unknown module `{s}`";
    if (candidate) |name| return std.fmt.allocPrint(arena.allocator(), base ++ ". Did you mean `{s}`?", .{ segment, name });
    return std.fmt.allocPrint(arena.allocator(), base, .{segment});
}
