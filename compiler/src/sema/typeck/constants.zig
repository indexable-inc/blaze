const std = @import("std");
const Allocator = std.mem.Allocator;
const lexer = @import("../../front/lexer.zig");
const parser = @import("../../front/parser/mod.zig");
const workspace = @import("../workspace/mod.zig");
const resolve = @import("../resolve/mod.zig");
const types_mod = @import("types.zig");
const ItemId = types_mod.ItemId;
const FileId = types_mod.FileId;
const NodeIndex = types_mod.NodeIndex;
const TypeId = types_mod.TypeId;
const TY_F64 = types_mod.TY_F64;
const TY_ERROR = types_mod.TY_ERROR;
const TypeSubst = types_mod.TypeSubst;
const builtins_mod = @import("builtins.zig");
const primitiveFromName = builtins_mod.primitiveFromName;
const intern_mod = @import("intern.zig");
const recordError = intern_mod.recordError;
const context_mod = @import("context.zig");
const TypeContext = context_mod.TypeContext;
const generics_mod = @import("generics.zig");
const nextGenericArg = generics_mod.nextGenericArg;
const projection_mod = @import("projection.zig");
const blanketSubst = projection_mod.blanketSubst;

pub fn associatedConstSubst(res: *const resolve.ResolveResult, ctx: *const TypeContext, item: ItemId, ty: TypeId) TypeSubst {
    if (res.items.items(.flags)[item].is_blanket) return blanketSubst(res, ctx, item, ty);
    var bindings = if (ctx.nominalSubst(ty)) |args| args.* else TypeSubst{};
    bindings.self_ty = ty;
    bindings.self_owner_sym = res.items.items(.owner_type)[item];
    bindings.setItemScope(res, item);
    return bindings;
}

fn constType(ws: *const workspace.Workspace, res: *const resolve.ResolveResult, ctx: *const TypeContext, subst: ?*const TypeSubst, name: []const u8) TypeId {
    if (primitiveFromName(name)) |ty| return ty;
    const sym = ws.interner.lookup(name) orelse return TY_ERROR;
    if (subst) |s| {
        if (std.mem.eql(u8, name, "Self")) return s.self_ty;
        if (s.lookup(sym)) |ty| return ty;
    }
    return ctx.item_to_type.get(res.lookupType(sym) orelse return TY_ERROR) orelse TY_ERROR;
}

pub fn evalConstArrayLen(gpa: Allocator, ast: *const parser.Ast, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, file_id: FileId, node: NodeIndex, subst: ?*const TypeSubst) Allocator.Error!u32 {
    const raw = evalConstInAst(ast, ws, res, ctx, file_id, node, subst, 0) orelse return 0;
    if (std.math.cast(u32, raw)) |n| return n;
    try recordError(ctx, gpa, ws, file_id, ast.nodes.items(.main_tok)[node], "array_length_overflow", "array length exceeds u32");
    return 0;
}

pub fn evalConstU64(ws: *const workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, file_id: FileId, node: NodeIndex, subst: ?*const TypeSubst, depth: u32) ?u64 {
    return evalConstInAst(&ws.files.items(.ast)[file_id], ws, res, ctx, file_id, node, subst, depth);
}

pub fn evalConstInAst(ast: *const parser.Ast, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, file_id: FileId, node: NodeIndex, subst: ?*const TypeSubst, depth: u32) ?u64 {
    return evalInt(u64, ast, ws, res, ctx, file_id, node, subst, depth);
}

pub const IntegerLog = struct {
    checked: bool,
    base: ?u8,

    pub fn parse(name: []const u8, argc: usize) ?IntegerLog {
        const prefix = "checked_";
        const checked = std.mem.startsWith(u8, name, prefix);
        const op = if (checked) name[prefix.len..] else name;
        if (argc == 1 and std.mem.eql(u8, op, "ilog")) return .{ .checked = checked, .base = null };
        if (argc != 0) return null;
        if (std.mem.eql(u8, op, "ilog2")) return .{ .checked = checked, .base = 2 };
        if (std.mem.eql(u8, op, "ilog10")) return .{ .checked = checked, .base = 10 };
        return null;
    }

    // Outer null means evaluation failed. A missing value represents Option::None.
    const Result = struct { value: ?u32 };

    fn eval(self: IntegerLog, ast: *const parser.Ast, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, file_id: FileId, node: NodeIndex, subst: ?*const TypeSubst, depth: u32) ?Result {
        // Keep unsigned 128-bit maxima and negative signed operands distinct.
        const operand = evalInt(i256, ast, ws, res, ctx, file_id, ast.nodes.items(.lhs)[node], subst, depth + 1) orelse return null;
        const radix: i256 = self.base orelse (evalInt(i256, ast, ws, res, ctx, file_id, ast.methodCallArgs(node)[0], subst, depth + 1) orelse return null);
        if (operand <= 0 or radix < 2) return .{ .value = null };
        var x = std.math.cast(u128, operand) orelse return null;
        const base = std.math.cast(u128, radix) orelse return null;
        var exponent: u32 = 0;
        while (x >= base) : (exponent += 1) x /= base;
        return .{ .value = exponent };
    }
};

// Integer const contexts consume at most 128 bits. Ordinary aggregate constants
// and statics use lowerExprWithHint and the same typed stores as runtime values.
fn constBits(ast: *const parser.Ast, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, file_id: FileId, node: NodeIndex, subst: ?*const TypeSubst, depth: u32, size: u32) ?i256 {
    if (depth > 32 or node == parser.null_node or size == 0 or size > 16) return null;
    const lhs = ast.nodes.items(.lhs)[node];
    const rhs = ast.nodes.items(.rhs)[node];
    const src = ws.files.items(.src)[file_id];
    const lexed = &ws.files.items(.lexed)[file_id];
    const tag = ast.nodes.items(.tag)[node];
    switch (tag) {
        .expr_paren, .expr_unsafe_block, .expr_const_block => return constBits(ast, ws, res, ctx, file_id, lhs, subst, depth + 1, size),
        .expr_block => {
            if (rhs != lhs + 1) return null;
            const stmt = ast.extra_data.items[lhs];
            if (ast.nodes.items(.tag)[stmt] != .stmt_expr) return null;
            return constBits(ast, ws, res, ctx, file_id, ast.nodes.items(.lhs)[stmt], subst, depth + 1, size);
        },
        .expr_array, .expr_array_repeat => {
            const repeat = tag == .expr_array_repeat;
            const count = if (repeat) std.math.cast(u32, evalInt(u64, ast, ws, res, ctx, file_id, rhs, subst, depth + 1) orelse return null) orelse return null else rhs - lhs;
            if (count == 0 or size % count != 0) return null;
            const stride = size / count;
            var bits: i256 = 0;
            for (0..count) |i| {
                const elem = if (repeat) lhs else ast.extra_data.items[lhs + i];
                const value = constBits(ast, ws, res, ctx, file_id, elem, subst, depth + 1, stride) orelse return null;
                bits |= value << @intCast(i * stride * 8);
            }
            return bits;
        },
        .expr_struct_lit => {
            const ty = constType(ws, res, ctx, subst, resolve.tokText(src, lexed, ast.nodes.items(.main_tok)[node]));
            if (ty == TY_ERROR or ctx.layoutOf(ty).size != size) return null;
            var bits: i256 = 0;
            var filled: u32 = 0;
            for (ast.extra_data.items[lhs..rhs]) |field| {
                if (ast.nodes.items(.tag)[field] != .expr_struct_field) return null;
                const name = resolve.tokText(src, lexed, ast.nodes.items(.main_tok)[field]);
                const loc = ctx.lookupStructField(ty, ws.interner.lookup(name) orelse return null) orelse return null;
                const width = ctx.layoutOf(loc.ty).size;
                if (loc.offset > size or width > size - loc.offset) return null;
                const value = constBits(ast, ws, res, ctx, file_id, ast.nodes.items(.rhs)[field], subst, depth + 1, width) orelse return null;
                bits |= value << @intCast(loc.offset * 8);
                filled += width;
            }
            // Padding cannot be read as initialized integer bits.
            return if (filled == size) bits else null;
        },
        .expr_path => if (rhs == lhs + 1) {
            if (ws.interner.lookup(resolve.tokText(src, lexed, lhs))) |sym| {
                if (res.lookupConst(sym)) |item| {
                    const fi = res.items.items(.file_id)[item];
                    const tree = &ws.files.items(.ast)[fi];
                    return constBits(tree, ws, res, ctx, fi, tree.nodes.items(.rhs)[res.items.items(.ast_node)[item]], subst, depth + 1, size);
                }
            }
        },
        else => {},
    }
    const value = evalInt(i256, ast, ws, res, ctx, file_id, node, subst, depth + 1) orelse return null;
    return value & ((@as(i256, 1) << @intCast(size * 8)) - 1);
}

fn evalInt(comptime T: type, ast: *const parser.Ast, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, ctx: *TypeContext, file_id: FileId, node: NodeIndex, subst: ?*const TypeSubst, depth: u32) ?T {
    if (node == parser.null_node or depth > 32) return null;
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tag = ast.nodes.items(.tag)[node];
    const main_tok = ast.nodes.items(.main_tok)[node];
    const lhs = ast.nodes.items(.lhs)[node];
    const rhs = ast.nodes.items(.rhs)[node];
    switch (tag) {
        .expr_if => {
            const parts = ast.extra_data.items[lhs..rhs];
            if (parts.len != 3) return null;
            const cond = evalInt(T, ast, ws, res, ctx, file_id, parts[0], subst, depth + 1) orelse return null;
            if (cond != 0 and cond != 1) return null;
            return evalInt(T, ast, ws, res, ctx, file_id, if (cond == 1) parts[1] else parts[2], subst, depth + 1);
        },
        .expr_const_block, .expr_unsafe_block => return evalInt(T, ast, ws, res, ctx, file_id, lhs, subst, depth + 1),
        .expr_block => {
            if (rhs != lhs + 1) return null;
            const stmt = ast.extra_data.items[lhs];
            if (ast.nodes.items(.tag)[stmt] != .stmt_expr) return null;
            return evalInt(T, ast, ws, res, ctx, file_id, ast.nodes.items(.lhs)[stmt], subst, depth + 1);
        },
        .expr_call => {
            if (ast.nodes.items(.tag)[lhs] != .expr_path) return null;
            const start = ast.nodes.items(.lhs)[lhs];
            const end = ast.nodes.items(.rhs)[lhs];
            const tags = lexed.tokens.items(.tag);
            const args = ast.callArgs(node);
            if (args.len == 1) {
                if (end == start + 1) {
                    const sym = ws.interner.lookup(resolve.tokText(src, lexed, start)) orelse return null;
                    const scope = if (subst) |s| s.scope orelse res.file_scopes.items[file_id] else res.file_scopes.items[file_id];
                    const item = res.lookupInScope(scope, sym) orelse return null;
                    if (res.items.items(.kind)[item] != .fn_def) return null;
                    const fi = res.items.items(.file_id)[item];
                    const f = &ws.files.items(.ast)[fi];
                    const decl = res.items.items(.ast_node)[item];
                    const tok = f.nodes.items(.main_tok)[decl];
                    const tokens = &ws.files.items(.lexed)[fi];
                    if (tok == 0 or tokens.tokens.items(.tag)[tok - 1] != .kw_const) return null;
                    const info = f.fnInfo(decl);
                    if (info.params.len != 1 or info.body == parser.null_node) return null;
                    const param = info.params[0];
                    const pat = f.nodes.items(.lhs)[param];
                    const ty = f.nodes.items(.rhs)[param];
                    if (pat == parser.null_node or ty == parser.null_node or f.nodes.items(.tag)[ty] != .ty_path) return null;
                    const source = ws.files.items(.src)[fi];
                    const arg_ty = primitiveFromName(resolve.tokText(source, tokens, f.nodes.items(.lhs)[ty])) orelse return null;
                    if (!ctx.isInt(arg_ty) or ctx.layoutOf(arg_ty).size > 8) return null;
                    // Fold a single-expression signed-to-unsigned conversion at the
                    // parameter's declared width, including negative arguments.
                    if (!ctx.isSigned(arg_ty)) return null;
                    const ftags = f.nodes.items(.tag);
                    const left = f.nodes.items(.lhs);
                    const right = f.nodes.items(.rhs);
                    const toks = f.nodes.items(.main_tok);
                    if (ftags[info.body] != .expr_block or right[info.body] != left[info.body] + 1) return null;
                    const stmt = f.extra_data.items[left[info.body]];
                    if (ftags[stmt] != .stmt_expr) return null;
                    const call = left[stmt];
                    if (ftags[call] != .expr_method_call or f.methodCallArgs(call).len != 0 or
                        !std.mem.eql(u8, resolve.tokText(source, tokens, toks[call]), "cast_unsigned")) return null;
                    const recv = left[call];
                    if (ftags[recv] != .expr_path or right[recv] != left[recv] + 1 or
                        !std.mem.eql(u8, resolve.tokText(source, tokens, left[recv]), resolve.tokText(source, tokens, toks[pat]))) return null;
                    const value = evalInt(i256, ast, ws, res, ctx, file_id, args[0], subst, depth + 1) orelse return null;
                    const mask = (@as(i256, 1) << @intCast(ctx.layoutOf(arg_ty).size * 8)) - 1;
                    return @intCast(value & mask);
                }
                var mem = start;

                if (end >= start + 2 and (std.mem.eql(u8, resolve.tokText(src, lexed, start), "core") or std.mem.eql(u8, resolve.tokText(src, lexed, start), "std"))) mem += 2;
                if (end < mem + 7 or !std.mem.eql(u8, resolve.tokText(src, lexed, mem), "mem") or
                    !std.mem.eql(u8, resolve.tokText(src, lexed, mem + 2), "transmute") or
                    tags[mem + 4] != .lt or tags[end - 1] != .gt) return null;
                var cursor = mem + 5;
                const first = nextGenericArg(tags, &cursor, end - 1) orelse return null;
                const second = nextGenericArg(tags, &cursor, end - 1);
                const dest = second orelse first;
                if (dest[0] + 1 != dest[1] or nextGenericArg(tags, &cursor, end - 1) != null) return null;
                const dst = constType(ws, res, ctx, subst, resolve.tokText(src, lexed, dest[0]));
                if (second != null and first[0] + 1 == first[1]) {
                    const from = constType(ws, res, ctx, subst, resolve.tokText(src, lexed, first[0]));
                    if (from != TY_ERROR and dst != TY_ERROR and ctx.layoutOf(from).size != ctx.layoutOf(dst).size) return null;
                }
                if (!ctx.isInt(dst)) return null;
                const size = ctx.layoutOf(dst).size;
                const bits = constBits(ast, ws, res, ctx, file_id, args[0], subst, depth + 1, size) orelse return null;
                const modulus = @as(i256, 1) << @intCast(size * 8);
                if (T == i256 and ctx.isSigned(dst) and bits >= modulus >> 1) return bits - modulus;
                return std.math.cast(T, bits);
            }
            if (args.len != 0) return null;
            if (end < start + 5 or tags[end - 1] != .gt or tags[end - 3] != .lt or tags[end - 4] != .colon_colon) return null;
            const name = resolve.tokText(src, lexed, end - 5);
            const query_size = std.mem.eql(u8, name, "size_of");
            if (!query_size and !std.mem.eql(u8, name, "align_of")) return null;
            const ty = constType(ws, res, ctx, subst, resolve.tokText(src, lexed, end - 2));
            if (ty == TY_ERROR) return null;
            const layout = ctx.layoutOf(ty);
            return if (query_size) layout.size else layout.@"align";
        },
        .expr_method_call => {
            const name = resolve.tokText(src, lexed, main_tok);
            const args = ast.methodCallArgs(node);
            if (IntegerLog.parse(name, args.len)) |log| {
                // An Option cannot be represented by a scalar array length.
                if (log.checked) return null;
                const result = log.eval(ast, ws, res, ctx, file_id, node, subst, depth) orelse return null;
                return result.value orelse return null;
            }
            if (ast.nodes.items(.tag)[lhs] != .expr_method_call) return null;
            const inner = resolve.tokText(src, lexed, ast.nodes.items(.main_tok)[lhs]);
            const log = IntegerLog.parse(inner, ast.methodCallArgs(lhs).len) orelse return null;
            if (!log.checked) return null;
            const result = log.eval(ast, ws, res, ctx, file_id, lhs, subst, depth + 1) orelse return null;
            if (args.len == 0) {
                if (std.mem.eql(u8, name, "unwrap")) return result.value orelse return null;
                if (std.mem.eql(u8, name, "is_some")) return @intFromBool(result.value != null);
                if (std.mem.eql(u8, name, "is_none")) return @intFromBool(result.value == null);
            }
            if (args.len == 1 and std.mem.eql(u8, name, "unwrap_or")) {
                const fallback = evalInt(T, ast, ws, res, ctx, file_id, args[0], subst, depth + 1) orelse return null;
                return result.value orelse fallback;
            }
            return null;
        },
        .expr_literal => return switch (lexed.tokens.items(.tag)[main_tok]) {
            .kw_true => 1,
            .kw_false => 0,
            .char_lit, .byte_lit => lexer.charValue(resolve.tokText(src, lexed, main_tok)) orelse null,
            else => parseIntLiteral(T, resolve.tokText(src, lexed, main_tok)),
        },
        .expr_paren => return evalInt(T, ast, ws, res, ctx, file_id, lhs, subst, depth + 1),
        .expr_cast => {
            const value = evalInt(T, ast, ws, res, ctx, file_id, lhs, subst, depth + 1) orelse return null;
            if (T == i256 and ast.nodes.items(.tag)[rhs] == .ty_path) {
                const ty = constType(ws, res, ctx, subst, resolve.tokText(src, lexed, ast.nodes.items(.lhs)[rhs]));
                if (ctx.isInt(ty)) {
                    const modulus = @as(i256, 1) << @intCast(ctx.layoutOf(ty).size * 8);
                    const raw = value & (modulus - 1);
                    return if (ctx.isSigned(ty) and raw >= (modulus >> 1)) raw - modulus else raw;
                }
            }
            return value;
        },
        .expr_unary => {
            const v = evalInt(T, ast, ws, res, ctx, file_id, lhs, subst, depth + 1) orelse return null;
            return switch (lexed.tokens.items(.tag)[main_tok]) {
                .minus => 0 -% v,
                .bang => ~v,
                else => null,
            };
        },
        .expr_path => {
            if (rhs > lhs) {
                const last_name = resolve.tokText(src, lexed, rhs - 1);
                if (rhs >= lhs + 3) {
                    const owner_name = resolve.tokText(src, lexed, lhs);
                    const ty = constType(ws, res, ctx, subst, owner_name);
                    if (ctx.isInt(ty)) {
                        const bits = ctx.layoutOf(ty).size * 8;
                        const magnitude = bits - @as(u32, @intFromBool(ctx.isSigned(ty)));
                        const limit = @as(i256, 1) << @intCast(magnitude);
                        if (std.mem.eql(u8, last_name, "MAX")) return std.math.cast(T, limit - 1);
                        if (std.mem.eql(u8, last_name, "MIN")) return std.math.cast(T, if (ctx.isSigned(ty)) -limit else 0);
                        if (std.mem.eql(u8, last_name, "BITS")) return std.math.cast(T, bits);
                    }
                    if (ctx.isFloat(ty)) {
                        const is_f64 = ty == TY_F64;
                        if (std.mem.eql(u8, last_name, "MANTISSA_DIGITS")) return std.math.cast(T, @as(u32, if (is_f64) 53 else 24));
                        if (std.mem.eql(u8, last_name, "DIGITS")) return std.math.cast(T, @as(u32, if (is_f64) 15 else 6));
                        if (std.mem.eql(u8, last_name, "RADIX")) return std.math.cast(T, @as(u32, 2));
                        if (std.mem.eql(u8, last_name, "MIN_EXP")) return std.math.cast(T, @as(i32, if (is_f64) -1021 else -125));
                        if (std.mem.eql(u8, last_name, "MAX_EXP")) return std.math.cast(T, @as(i32, if (is_f64) 1024 else 128));
                        if (std.mem.eql(u8, last_name, "MIN_10_EXP")) return std.math.cast(T, @as(i32, if (is_f64) -307 else -37));
                        if (std.mem.eql(u8, last_name, "MAX_10_EXP")) return std.math.cast(T, @as(i32, if (is_f64) 308 else 38));
                    }
                    const osym = ctx.structNameSym(ty) orelse ws.interner.lookup(ctx.builtinOwner(ty) orelse owner_name) orelse .empty;
                    const oitem: ?ItemId = if (ty < ctx.types.len and ctx.types.items(.tag)[ty] == .struct_ty)
                        ctx.structs.items(.item_id)[ctx.types.items(.a)[ty]]
                    else if (ty < ctx.types.len and ctx.types.items(.tag)[ty] == .enum_ty)
                        ctx.enums.items(.item_id)[ctx.types.items(.a)[ty]]
                    else
                        null;
                    if (ws.interner.lookup(last_name)) |csym| {
                        if (res.lookupAssocConstWithTraits(ws, oitem, osym, csym) orelse
                            (if (ty != TY_ERROR) res.lookupBlanket(csym, null) else null)) |item|
                        {
                            if (res.items.items(.kind)[item] != .const_def) return null;
                            const cfi = res.items.items(.file_id)[item];
                            const cnode = res.items.items(.ast_node)[item];
                            const init_expr = ws.files.items(.ast)[cfi].nodes.items(.rhs)[cnode];
                            const bindings = associatedConstSubst(res, ctx, item, ty);
                            return evalInt(T, &ws.files.items(.ast)[cfi], ws, res, ctx, cfi, init_expr, &bindings, depth + 1);
                        }
                    }
                }
                if (ws.interner.lookup(last_name)) |sym| {
                    if (rhs == lhs + 1) {
                        if (subst) |s| if (s.lookupConst(sym)) |cv| return cv;
                    }
                    const scope = if (subst) |s| s.scope orelse res.file_scopes.items[file_id] else res.file_scopes.items[file_id];
                    const root = if (subst) |s| s.lookupBlockUse(ws.interner.lookup(resolve.tokText(src, lexed, lhs)) orelse .empty) else null;
                    const item = (if (rhs == lhs + 1) root else null) orelse res.pathItem(ws, file_id, scope, lhs, rhs - 1, sym, root) orelse blk: {
                        // A cfg-expanded glob can leave a re-export unbound. Require
                        // the candidate's declaring module and crate to agree.
                        if (rhs != lhs + 3 or root != null) return null;
                        const module = ws.interner.lookup(resolve.tokText(src, lexed, lhs)) orelse return null;
                        if (res.lookupInScope(scope, module) != null) return null;
                        const candidate = res.lookupConst(sym) orelse return null;
                        const owner = res.module_items.get(res.items.items(.scope)[candidate]) orelse return null;
                        if (res.items.items(.name)[owner] != module or ws.files.items(.crate_id)[res.items.items(.file_id)[candidate]] != ws.files.items(.crate_id)[file_id]) return null;
                        break :blk candidate;
                    };
                    if (res.items.items(.kind)[item] != .const_def) return null;
                    const fi = res.items.items(.file_id)[item];
                    const decl = res.items.items(.ast_node)[item];
                    const f = &ws.files.items(.ast)[fi];
                    var bindings = TypeSubst{};
                    bindings.setItemScope(res, item);
                    return evalInt(T, f, ws, res, ctx, fi, f.nodes.items(.rhs)[decl], &bindings, depth + 1);
                }
            }
            return null;
        },
        .expr_binary => {
            const a = evalInt(T, ast, ws, res, ctx, file_id, lhs, subst, depth + 1) orelse return null;
            const b = evalInt(T, ast, ws, res, ctx, file_id, rhs, subst, depth + 1) orelse return null;
            return switch (lexed.tokens.items(.tag)[main_tok]) {
                .plus => a +% b,
                .minus => a -% b,
                .star => a *% b,
                .slash, .percent => blk: {
                    if (b == 0) return null;
                    const divide = lexed.tokens.items(.tag)[main_tok] == .slash;
                    if (T == u64) break :blk if (divide) a / b else a % b;
                    const left = std.math.cast(u128, @abs(a)) orelse return null;
                    const right = std.math.cast(u128, @abs(b)) orelse return null;
                    const magnitude: i256 = if (divide) left / right else left % right;
                    const negative = if (divide) (a < 0) != (b < 0) else a < 0;
                    break :blk if (negative) -magnitude else magnitude;
                },
                .shl => if (b >= 0 and b < @bitSizeOf(T)) a << @intCast(b) else 0,
                .shr => if (b >= 0 and b < @bitSizeOf(T)) a >> @intCast(b) else 0,
                .amp => a & b,
                .pipe => a | b,
                .caret => a ^ b,
                else => null,
            };
        },
        else => return null,
    }
}

pub fn parseRustInt(raw: []const u8) ?u64 {
    return parseIntLiteral(u64, raw);
}

fn parseIntLiteral(comptime T: type, raw: []const u8) ?T {
    if (raw.len == 0) return null;
    // Strip optional integer type suffix (u8, u16, u32, u64, usize, i8, i16, i32, i64, isize).
    var s = raw;
    const suffixes = [_][]const u8{ "usize", "isize", "u128", "i128", "u64", "i64", "u32", "i32", "u16", "i16", "u8", "i8" };
    for (suffixes) |suf| {
        if (s.len > suf.len and std.mem.endsWith(u8, s, suf)) {
            s = s[0 .. s.len - suf.len];
            break;
        }
    }
    var base: T = 10;
    if (s.len >= 2 and s[0] == '0') {
        if (s[1] == 'x' or s[1] == 'X') {
            base = 16;
            s = s[2..];
        } else if (s[1] == 'b' or s[1] == 'B') {
            base = 2;
            s = s[2..];
        } else if (s[1] == 'o' or s[1] == 'O') {
            base = 8;
            s = s[2..];
        }
    }
    var acc: T = 0;
    var any = false;
    for (s) |c| {
        if (c == '_') continue;
        const digit: T = switch (c) {
            '0'...'9' => c - '0',
            'a'...'f' => c - 'a' + 10,
            'A'...'F' => c - 'A' + 10,
            else => return null,
        };
        if (digit >= base) return null;
        acc = acc *% base +% digit;
        any = true;
    }
    return if (any) acc else null;
}
