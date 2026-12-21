const std = @import("std");
const Allocator = std.mem.Allocator;
const parser = @import("../../front/parser/mod.zig");
const workspace = @import("../workspace/mod.zig");
const resolve = @import("../resolve/mod.zig");
const types_mod = @import("types.zig");
const SymId = types_mod.SymId;
const ItemId = types_mod.ItemId;
const FileId = types_mod.FileId;
const TypeId = types_mod.TypeId;
const TY_VOID = types_mod.TY_VOID;
const TY_BOOL = types_mod.TY_BOOL;
const TY_U8 = types_mod.TY_U8;
const TY_U16 = types_mod.TY_U16;
const TY_U32 = types_mod.TY_U32;
const TY_U64 = types_mod.TY_U64;
const TY_USIZE = types_mod.TY_USIZE;
const TY_I8 = types_mod.TY_I8;
const TY_I16 = types_mod.TY_I16;
const TY_I32 = types_mod.TY_I32;
const TY_I64 = types_mod.TY_I64;
const TY_ISIZE = types_mod.TY_ISIZE;
const TY_F32 = types_mod.TY_F32;
const TY_F64 = types_mod.TY_F64;
const TY_STR = types_mod.TY_STR;
const TY_ERROR = types_mod.TY_ERROR;
const TY_U128 = types_mod.TY_U128;
const TY_I128 = types_mod.TY_I128;
const TY_CHAR = types_mod.TY_CHAR;
const TY_INSTANT = types_mod.TY_INSTANT;
const TY_DURATION = types_mod.TY_DURATION;
const TY_ORDERING = types_mod.TY_ORDERING;
const TY_FP_CATEGORY = types_mod.TY_FP_CATEGORY;
const TY_ATOMIC_ORDERING = types_mod.TY_ATOMIC_ORDERING;
const RangeKind = types_mod.RangeKind;
const Layout = types_mod.Layout;
const TypeSubst = types_mod.TypeSubst;
const builtins_mod = @import("builtins.zig");
const atomicScalarType = builtins_mod.atomicScalarType;

const intern_mod = @import("intern.zig");
const recordError = intern_mod.recordError;
const internRaw = intern_mod.internRaw;
const context_mod = @import("context.zig");
const TypeContext = context_mod.TypeContext;
const nodes_mod = @import("nodes.zig");
const resolveTypeNodeWithSubst = nodes_mod.resolveTypeNodeWithSubst;
const resolveTypePathTokens = nodes_mod.resolveTypePathTokens;
const generics_mod = @import("generics.zig");
const instantiateGenericTypeFromTokens = generics_mod.instantiateGenericTypeFromTokens;
const constants_mod = @import("constants.zig");
const evalConstArrayLen = constants_mod.evalConstArrayLen;
const parseRustInt = constants_mod.parseRustInt;
const projection_mod = @import("projection.zig");
const iteratorItem = projection_mod.iteratorItem;
const associatedTypeRhs = projection_mod.associatedTypeRhs;
const projectAssociatedType = projection_mod.projectAssociatedType;

pub fn resolveTypeTokensUncached(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    ctx: *TypeContext,
    file_id: FileId,
    start_tok: u32,
    end_tok: u32,
    subst: *const TypeSubst,
    bare_sym: ?SymId,
) Allocator.Error!TypeId {
    const lexed = &ws.files.items(.lexed)[file_id];
    const src = ws.files.items(.src)[file_id];
    const tok_tags = lexed.tokens.items(.tag);

    // Handle composite type syntax nested inside generic arguments (e.g. `Option<&[u8]>`, `Option<[u64; 4]>`, `Option<()>`).
    switch (tok_tags[start_tok]) {
        .amp => {
            var k = start_tok + 1;
            if (k < end_tok and tok_tags[k] == .lifetime) k += 1;
            var is_mut = false;
            if (k < end_tok and tok_tags[k] == .kw_mut) {
                is_mut = true;
                k += 1;
            }
            const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, k, end_tok, subst);
            if (inner == TY_STR and k < end_tok and std.mem.eql(u8, resolve.tokText(src, lexed, end_tok - 1), "Path"))
                return ctx.internPathRef(gpa, is_mut);
            return ctx.internRef(gpa, inner, is_mut);
        },
        .star => {
            var k = start_tok + 1;
            var is_mut = false;
            if (k < end_tok and tok_tags[k] == .kw_mut) {
                is_mut = true;
                k += 1;
            } else if (k < end_tok and tok_tags[k] == .kw_const) {
                k += 1;
            }
            const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, k, end_tok, subst);
            return ctx.internPtr(gpa, inner, is_mut);
        },
        .l_bracket => {
            const inner_end = if (end_tok > start_tok + 1 and tok_tags[end_tok - 1] == .r_bracket) end_tok - 1 else end_tok;
            var semi_pos: ?u32 = null;
            var depth: u32 = 0;
            var k = start_tok + 1;
            while (k < inner_end) : (k += 1) {
                if (tok_tags[k] == .l_bracket or tok_tags[k] == .l_paren or tok_tags[k] == .lt) depth += 1 else if ((tok_tags[k] == .r_bracket or tok_tags[k] == .r_paren or tok_tags[k] == .gt) and depth > 0) depth -= 1 else if (tok_tags[k] == .semi and depth == 0) {
                    semi_pos = k;
                    break;
                }
            }
            if (semi_pos) |sp| {
                const elem = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, start_tok + 1, sp, subst);
                // Turbofish arguments retain token spans. Evaluate the entire length
                // with the same const evaluator used for parsed array types.
                if (sp + 2 == inner_end) {
                    if (parseRustInt(resolve.tokText(src, lexed, sp + 1))) |v| {
                        if (std.math.cast(u32, v)) |n| return ctx.internArray(gpa, elem, n);
                        try recordError(ctx, gpa, ws, file_id, sp + 1, "array_length_overflow", "array length exceeds u32");
                        return TY_ERROR;
                    }
                }
                var parsed = try parser.parseExprsFromTokens(gpa, src, &lexed.tokens, sp + 1, inner_end, &ws.files.items(.ast)[file_id].cfg_env);
                defer parsed.deinit(gpa);
                if (parsed.ast.summary.error_count != 0 or parsed.args.items.len != 1) {
                    try recordError(ctx, gpa, ws, file_id, sp + 1, "invalid_array_length", "expected one array length expression");
                    return TY_ERROR;
                }
                const len = try evalConstArrayLen(gpa, &parsed.ast, ws, res, ctx, file_id, parsed.args.items[0], subst);
                return ctx.internArray(gpa, elem, len);
            }
            const elem = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, start_tok + 1, inner_end, subst);
            return ctx.internSlice(gpa, elem);
        },
        .l_paren => {
            if (start_tok + 1 < end_tok and tok_tags[start_tok + 1] == .r_paren) return TY_VOID;
            const inner_end = if (end_tok > start_tok + 1 and tok_tags[end_tok - 1] == .r_paren) end_tok - 1 else end_tok;
            var elems: std.ArrayListUnmanaged(TypeId) = .empty;
            defer elems.deinit(gpa);
            var seg_s = start_tok + 1;
            var k = seg_s;
            var depth: u32 = 0;
            while (k < inner_end and k < tok_tags.len) : (k += 1) {
                switch (tok_tags[k]) {
                    .l_paren, .l_bracket, .lt => depth += 1,
                    .r_paren, .r_bracket, .gt => depth -|= 1,
                    .shr => depth -|= 2,
                    .comma => {
                        if (depth == 0) {
                            if (k > seg_s) {
                                try elems.append(gpa, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, seg_s, k, subst));
                            }
                            seg_s = k + 1;
                        }
                    },
                    else => {},
                }
            }
            if (inner_end > seg_s) {
                try elems.append(gpa, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, seg_s, inner_end, subst));
            }
            if (elems.items.len == 1) return elems.items[0];
            if (elems.items.len > 1) return ctx.internTuple(gpa, elems.items);
        },
        else => {},
    }

    // Project substituted parameters before interpreting the leaf as a named type.
    // A qualified path retains the angle brackets in its token span.
    if (start_tok + 2 < end_tok) {
        var base: ?TypeId = null;
        var trait: SymId = .empty;
        var sep = start_tok + 1;
        if (tok_tags[start_tok] == .lt and start_tok + 6 < end_tok and tok_tags[start_tok + 2] == .kw_as) {
            var close = start_tok + 3;
            while (close < end_tok and tok_tags[close] != .gt) : (close += 1) {}
            if (close + 2 < end_tok and tok_tags[close + 1] == .colon_colon) {
                base = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, start_tok + 1, start_tok + 2, subst);
                trait = try ws.interner.intern(gpa, resolve.tokText(src, lexed, close - 1));
                sep = close + 1;
            }
        } else if (tok_tags[sep] == .colon_colon and tok_tags[start_tok] == .ident) {
            const spelling = resolve.tokText(src, lexed, start_tok);
            if (ws.interner.lookup(spelling)) |root| base = subst.lookup(root);
            if (base == null and std.meta.stringToEnum(resolve.NeonType, spelling) != null)
                base = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, start_tok, sep, subst);
        }
        if (base) |initial| {
            var ty = initial;
            while (sep < end_tok) : (sep += 2) {
                if (sep + 1 >= end_tok or tok_tags[sep] != .colon_colon) {
                    @branchHint(.unlikely);
                    return TY_ERROR;
                }
                ty = try projectAssociatedType(gpa, ws, res, ctx, ty, trait, resolve.tokText(src, lexed, sep + 1));
                if (ty == TY_ERROR) {
                    @branchHint(.unlikely);
                    return TY_ERROR;
                }
                trait = .empty;
            }
            return ty;
        }
    }

    // The owner name alone cannot distinguish impls for different trait or
    // reference receivers. Expand the active impl's alias with its own bindings.
    if (tok_tags[start_tok] == .kw_Self and start_tok + 2 < end_tok and tok_tags[start_tok + 1] == .colon_colon) {
        const assoc_name = resolve.tokText(src, lexed, start_tok + 2);
        if (ctx.alias_depth >= 64) {
            @branchHint(.unlikely);
            return TY_ERROR;
        }
        ctx.alias_depth += 1;
        defer ctx.alias_depth -= 1;
        if (subst.impl_item) |item| {
            const fi = res.items.items(.file_id)[item];
            const impl_node = res.items.items(.impl_node)[item];
            if (associatedTypeRhs(ws, fi, impl_node, assoc_name)) |rhs| {
                if (rhs == parser.null_node) {
                    @branchHint(.unlikely);
                    return TY_ERROR;
                }
                var bindings = subst.*;
                bindings.setItemScope(res, item);
                return try resolveTypeNodeWithSubst(gpa, ws, res, ctx, fi, rhs, &bindings);
            }
        }
        const assoc_sym = try ws.interner.intern(gpa, assoc_name);
        if (subst.self_owner_sym != .empty) {
            if (res.lookupAssocType(subst.self_owner_sym, assoc_sym)) |alias_item| {
                const afi = res.items.items(.file_id)[alias_item];
                const anode = res.items.items(.ast_node)[alias_item];
                const target_node = ws.files.items(.ast)[afi].nodes.items(.rhs)[anode];
                if (target_node != parser.null_node) {
                    return resolveTypeNodeWithSubst(gpa, ws, res, ctx, afi, target_node, subst);
                }
            }
        }
        if (subst.self_ty != TY_ERROR)
            return projectAssociatedType(gpa, ws, res, ctx, subst.self_ty, .empty, assoc_name);
        return TY_VOID;
    }

    // Token-only type defaults and dyn callables share signature parsing.
    const fn_start = start_tok + @as(u32, @intFromBool(tok_tags[start_tok] == .kw_unsafe));
    const bare_fn = fn_start < end_tok and tok_tags[fn_start] == .kw_fn;
    if (bare_fn or tok_tags[start_tok] == .kw_dyn) {
        var open = fn_start + 1;
        while (!bare_fn and open < end_tok and (tok_tags[open].isIdentLike() or tok_tags[open] == .colon_colon)) : (open += 1) {}
        if (open < end_tok and tok_tags[open] == .l_paren) {
            const principal = resolve.tokText(src, lexed, open - 1);
            if (bare_fn or std.mem.eql(u8, principal, "Fn") or std.mem.eql(u8, principal, "FnMut") or std.mem.eql(u8, principal, "FnOnce")) {
                var inputs: std.ArrayListUnmanaged(TypeId) = .empty;
                defer inputs.deinit(gpa);
                var begin = open + 1;
                var cursor = begin;
                var nesting: u32 = 0;
                while (cursor < end_tok) : (cursor += 1) {
                    const token = tok_tags[cursor];
                    if (nesting == 0 and (token == .comma or token == .r_paren)) {
                        if (begin < cursor) {
                            if (bare_fn and begin + 1 < cursor and tok_tags[begin].isIdentLike() and tok_tags[begin + 1] == .colon) begin += 2;
                            if (begin == cursor) return TY_ERROR;
                            const input = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, begin, cursor, subst);
                            if (input == TY_ERROR) {
                                @branchHint(.unlikely);
                                return TY_ERROR;
                            }
                            try inputs.append(gpa, input);
                        }
                        if (token == .r_paren) break;
                        begin = cursor + 1;
                    }
                    switch (token) {
                        .l_paren, .l_bracket, .lt => nesting += 1,
                        .r_paren, .r_bracket, .gt => nesting -|= 1,
                        .shr => nesting -|= 2,
                        else => {},
                    }
                }
                if (cursor == end_tok) {
                    @branchHint(.unlikely);
                    return TY_ERROR;
                }
                var output: TypeId = TY_VOID;
                if (cursor + 1 < end_tok and tok_tags[cursor + 1] == .arrow) {
                    begin = cursor + 2;
                    cursor = begin;
                    while (cursor < end_tok) : (cursor += 1) {
                        switch (tok_tags[cursor]) {
                            .plus => if (nesting == 0) break,
                            .l_paren, .l_bracket, .lt => nesting += 1,
                            .r_paren, .r_bracket, .gt => nesting -|= 1,
                            .shr => nesting -|= 2,
                            else => {},
                        }
                    }
                    output = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, begin, cursor, subst);
                    if (output == TY_ERROR) {
                        @branchHint(.unlikely);
                        return TY_ERROR;
                    }
                }
                const signature = try ctx.internFnPtr(gpa, output, inputs.items);
                if (bare_fn) return signature;
                return internRaw(ctx, gpa, .dyn_callable, signature, (try ws.interner.intern(gpa, principal)).index());
            }
        }
    }
    var head_tok: ?u32 = null;
    var gen_open: ?u32 = null;
    var angle: u32 = 0;
    var t = start_tok;
    while (t < end_tok and t < tok_tags.len) : (t += 1) {
        switch (tok_tags[t]) {
            .lt => {
                if (angle == 0) gen_open = t;
                angle += 1;
            },
            .gt => {
                if (angle > 0) angle -= 1;
            },
            .shr => {
                angle = if (angle >= 2) angle - 2 else 0;
            },
            // Auto traits and lifetime bounds do not replace the principal trait.
            .plus => if (angle == 0 and (tok_tags[start_tok] == .kw_dyn or tok_tags[start_tok] == .kw_impl)) break,
            else => {
                if (angle == 0 and (tok_tags[t].isIdentLike() or tok_tags[t] == .kw_Self)) {
                    head_tok = t;
                    gen_open = null;
                }
            },
        }
    }

    // In e.g. Arc<BTreeMap<K, Vec<V>>> the caller may already have
    // consumed both closing angles in one >> token. Keep the last argument
    // intact when this span ends inside the generic list.
    const args_end = if (angle == 0) t - 1 else t;
    const htok = head_tok orelse {
        @branchHint(.unlikely);
        return TY_ERROR;
    };
    const spelling = resolve.tokText(src, lexed, htok);
    // Keep the enclosing constructor while leaving the placeholder inferred.
    if (std.mem.eql(u8, spelling, "_")) {
        @branchHint(.unlikely);
        return TY_ERROR;
    }
    const name_sym = bare_sym orelse try ws.interner.intern(gpa, spelling);
    const type_scope = subst.scope orelse res.file_scopes.items[file_id];
    const local: ?ItemId = if (htok != start_tok) null else blk: {
        if (subst.lookupBlockUse(name_sym)) |item| {
            const kind = res.items.items(.kind)[item];
            if (kind == .struct_def or kind == .union_def or kind == .enum_def or kind == .type_alias) break :blk item;
        }
        break :blk if (subst.block != parser.null_node) res.blockType(file_id, subst.block, name_sym) else null;
    };
    const imported = if (htok == start_tok and local == null)
        subst.lookupBlockBuiltin(name_sym) orelse res.lookupBuiltinAlias(type_scope, name_sym)
    else
        null;
    const sym = if (imported) |alias| alias.name else name_sym;
    const name = ws.interner.get(sym);

    // The signature supplies an input hint. Lowering specializes the implicit
    // type parameter using the actual argument, including any reference.
    if (tok_tags[start_tok] == .kw_impl) {
        // Opaque iterator results cross the function boundary as owned cursors.
        // Input impl Trait parameters are specialized to the caller's type.
        if (std.mem.eql(u8, name, "Iterator")) {
            const go = gen_open orelse {
                @branchHint(.unlikely);
                return TY_ERROR;
            };
            if (go + 3 >= args_end or tok_tags[go + 2] != .eq or
                !std.mem.eql(u8, resolve.tokText(src, lexed, go + 1), "Item"))
            {
                @branchHint(.unlikely);
                return TY_ERROR;
            }
            const item = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 3, args_end, subst);
            if (item == TY_ERROR) {
                @branchHint(.unlikely);
                return TY_ERROR;
            }
            return ctx.internVecIter(gpa, item);
        }
        if (!std.mem.eql(u8, name, "Borrow")) {
            @branchHint(.unlikely);
            return TY_ERROR;
        }
        const go = gen_open orelse {
            @branchHint(.unlikely);
            return TY_ERROR;
        };
        return resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
    }
    if (tok_tags[start_tok] == .kw_dyn) {
        const is_io_read = std.mem.eql(u8, name, "Read") and
            ((htok >= start_tok + 3 and tok_tags[htok - 1] == .colon_colon and std.mem.eql(u8, resolve.tokText(src, lexed, htok - 2), "io")) or
                (htok == start_tok + 1 and res.lookupInScope(type_scope, sym) == null));
        const trait_sym = try ws.interner.intern(gpa, if (is_io_read) "std::io::Read" else name);
        // Keep the associated item across erasure, excluding trailing lifetime bounds.
        if (std.mem.eql(u8, name, "Iterator")) {
            if (gen_open) |go| {
                if (go + 3 < args_end and std.mem.eql(u8, resolve.tokText(src, lexed, go + 1), "Item") and tok_tags[go + 2] == .eq) {
                    const item = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 3, args_end, subst);
                    if (item == TY_ERROR) {
                        @branchHint(.unlikely);
                        return TY_ERROR;
                    }
                    ctx.iterator_sym = trait_sym;
                    return internRaw(ctx, gpa, .dyn_trait, trait_sym.index(), item + 1);
                }
            }
        }
        if (!is_io_read and !std.mem.eql(u8, name, "Iterator")) {
            const first = start_tok + 1;
            const root = if (first == htok) subst.lookupBlockUse(sym) else null;
            if (root orelse res.pathItem(ws, file_id, type_scope, first, htok, sym, null)) |decl| {
                if (res.items.items(.kind)[decl] == .trait_def)
                    return ctx.internDynTrait(gpa, res.items.items(.name)[decl], decl);
            }
        }
        return ctx.internDynTrait(gpa, trait_sym, null);
    }
    if (htok == start_tok) {
        if (subst.lookup(name_sym)) |sub_ty| return sub_ty;
        if (std.mem.eql(u8, name, "Error")) {
            if (ws.interner.lookup("anyhow")) |crate_sym| {
                if (local == null and imported == null and res.crate_scopes.get(crate_sym) == type_scope)
                    return ctx.internAnyhowError(gpa, ws);
            }
        }
    }
    const qualifier = if (imported) |alias| ws.interner.get(alias.namespace) else blk: {
        if (htok < start_tok + 2 or tok_tags[htok - 1] != .colon_colon) break :blk "";
        const prefix = resolve.tokText(src, lexed, htok - 2);
        if (htok == start_tok + 2 and std.mem.eql(u8, name, "Take")) {
            const module = ws.interner.lookup(prefix) orelse break :blk prefix;
            if (subst.lookupBlockBuiltin(module) orelse res.lookupBuiltinAlias(type_scope, module)) |alias|
                break :blk ws.interner.get(alias.name);
        }
        break :blk prefix;
    };
    if (std.mem.eql(u8, qualifier, "anyhow") and std.mem.eql(u8, name, "Error"))
        return ctx.internAnyhowError(gpa, ws);
    const first = start_tok + @as(u32, @intFromBool(tok_tags[start_tok] == .colon_colon));
    const root = resolve.tokText(src, lexed, first);
    const block_root: ?ItemId = blk: {
        if (first != start_tok or first >= htok or !tok_tags[first].isIdentLike()) break :blk null;
        const root_sym = ws.interner.lookup(root) orelse break :blk null;
        break :blk subst.lookupBlockUse(root_sym);
    };
    const roots = std.StaticStringMap(enum { standard, other }).initComptime(.{
        .{ "std", .standard }, .{ "core", .standard }, .{ "fs", .standard }, .{ "io", .standard },
    });
    const standard = imported != null or (block_root == null and htok > first and
        switch (roots.get(root) orelse .other) {
            .standard => true,
            .other => false,
        });
    // Resolve the declaration before interpreting its spelling as a builtin.
    const scoped: ?ItemId = local orelse if (standard) null else if (first == htok) res.scopedType(type_scope, sym) else res.pathType(ws, file_id, type_scope, first, htok, sym, block_root);
    if (scoped) |decl| {
        // Bare type paths can omit all parameters when each has a default.
        const begin = if (gen_open) |go| go + 1 else args_end;
        if (try instantiateGenericTypeFromTokens(gpa, ws, res, ctx, decl, file_id, begin, args_end, subst)) |inst| return inst;
        return ctx.item_to_type.get(decl) orelse TY_ERROR;
    }
    if (htok == start_tok or std.mem.eql(u8, qualifier, "x86_64") or std.mem.eql(u8, qualifier, "aarch64") or std.mem.eql(u8, qualifier, "arch")) {
        if (try ctx.x86Vector(gpa, ws, name)) |ty| return ty;
        if (try ctx.neonType(gpa, ws, name)) |ty| return ty;
    }
    // C void pointers advance in bytes, but their pointee is distinct from u8.
    const is_c_ffi_ns = std.mem.eql(u8, qualifier, "libc") or
        (standard and (std.mem.eql(u8, qualifier, "ffi") or std.mem.eql(u8, qualifier, "raw")));
    if (is_c_ffi_ns) {
        if (std.mem.eql(u8, name, "c_void")) {
            if (ctx.ffi_void) |ty| return ty;
            const ty = try ctx.createAnonStruct(gpa, try ws.interner.intern(gpa, "$core::ffi::c_void"), &.{.empty}, &.{TY_U8});
            ctx.ffi_void = ty;
            return ty;
        }
        const c_prims = std.StaticStringMap(TypeId).initComptime(.{
            .{ "c_char", TY_I8 },
            .{ "c_schar", TY_I8 },
            .{ "c_uchar", TY_U8 },
            .{ "c_short", TY_I16 },
            .{ "c_ushort", TY_U16 },
            .{ "c_int", TY_I32 },
            .{ "c_uint", TY_U32 },
            .{ "c_long", TY_I64 },
            .{ "c_ulong", TY_U64 },
            .{ "c_longlong", TY_I64 },
            .{ "c_ulonglong", TY_U64 },
            .{ "c_float", TY_F32 },
            .{ "c_double", TY_F64 },
        });
        if (c_prims.get(name)) |ty| return ty;
    }
    if (namedRangeKind(name)) |kind| {
        if (kind == .full) return ctx.internRangeKind(gpa, TY_VOID, kind);
        const go = gen_open orelse {
            @branchHint(.unlikely);
            return TY_ERROR;
        };
        const elem = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
        return ctx.internRangeKind(gpa, elem, kind);
    }
    if (std.mem.eql(u8, qualifier, "io")) {
        if (std.meta.stringToEnum(TypeContext.IoAdapter, name)) |kind| return ctx.internIoAdapter(gpa, ws, kind);
    }
    if (std.meta.stringToEnum(resolve.HostType, name)) |kind| {
        if (qualifier.len == 0 or resolve.HostType.matches(qualifier, name)) return ctx.internHost(gpa, ws, kind);
    }
    if (atomicScalarType(name)) |inner| return ctx.internAtomic(gpa, inner);
    if (builtin_types.get(name)) |builtin| switch (builtin) {
        .PhantomData => if (qualifier.len == 0 or std.mem.eql(u8, qualifier, "marker")) return TY_VOID,
        .Error => if (std.mem.eql(u8, qualifier, "io")) return ctx.internIoError(gpa),
        .Bound => if (qualifier.len == 0 or std.mem.eql(u8, qualifier, "ops")) {
            const go = gen_open orelse {
                @branchHint(.unlikely);
                return TY_ERROR;
            };
            return ctx.internBound(gpa, ws, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst));
        },
        .ErrorKind => if (std.mem.eql(u8, qualifier, "io")) return TY_I64,
        .Arguments => if (std.mem.eql(u8, qualifier, "fmt")) return ctx.internString(gpa),
        .String => return ctx.internString(gpa),
        .Self => if (htok == start_tok) return subst.self_ty,
        .RawFd => if (qualifier.len == 0 or std.mem.eql(u8, qualifier, "io") or std.mem.eql(u8, qualifier, "fd")) return TY_I32,
        .u128 => return TY_U128,
        .i128 => return TY_I128,
        .bool => return TY_BOOL,
        .u8 => return TY_U8,
        .u16 => return TY_U16,
        .u32 => return TY_U32,
        .u64 => return TY_U64,
        .usize => return TY_USIZE,
        .i8 => return TY_I8,
        .i16 => return TY_I16,
        .i32 => return TY_I32,
        .i64 => return TY_I64,
        .isize => return TY_ISIZE,
        .f32 => return TY_F32,
        .f64 => return TY_F64,
        .char => return TY_CHAR,
        .Instant => return TY_INSTANT,
        .Ordering => return if (std.mem.eql(u8, qualifier, "atomic")) TY_ATOMIC_ORDERING else TY_ORDERING,
        .FpCategory => return TY_FP_CATEGORY,
        .Duration => return TY_DURATION,
        .str => return TY_STR,
        .VarError => return ctx.internVarError(gpa, ws),
        .ReadDir => return ctx.internReadDir(gpa),
        .DirEntry => return ctx.internDirEntry(gpa),
        .Metadata => return ctx.internMetadata(gpa),
        .FileType => return ctx.internFileType(gpa),
        .SystemTime => return ctx.internSystemTime(gpa),
        .NonZeroUsize => if (qualifier.len == 0 or std.mem.eql(u8, qualifier, "num")) return ctx.internNonZeroUsize(gpa, ws),
        .ParseIntError => if (qualifier.len == 0 or std.mem.eql(u8, qualifier, "num")) return ctx.internGenericParam(gpa, try ws.interner.intern(gpa, name)),
        .Ipv6Addr => if (qualifier.len == 0 or std.mem.eql(u8, qualifier, "net")) return ctx.internIpv6Addr(gpa, ws),
        .Layout => if (qualifier.len == 0 or std.mem.eql(u8, qualifier, "alloc")) return ctx.internAllocLayout(gpa, ws),
        .Chars => if (qualifier.len == 0 or std.mem.eql(u8, qualifier, "str")) return ctx.internChars(gpa, ws),
        .CharIndices => if (qualifier.len == 0 or std.mem.eql(u8, qualifier, "str")) return ctx.internCharIndices(gpa, ws),
        .PathBuf => return ctx.internOwnedBuffer(gpa, try ws.interner.intern(gpa, name)),
        .Borrow => {
            if (gen_open) |go| {
                return resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
            }
            return TY_ERROR;
        },
        .Sender => if (std.mem.eql(u8, qualifier, "mpsc")) {
            const go = gen_open orelse {
                @branchHint(.unlikely);
                return TY_ERROR;
            };
            const elem = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
            return ctx.channelEndpoint(gpa, ws, name, elem);
        },
        .IntoIter => if (htok >= start_tok + 2 and std.mem.eql(u8, resolve.tokText(src, lexed, htok - 2), "vec")) {
            const go = gen_open orelse {
                @branchHint(.unlikely);
                return TY_ERROR;
            };
            return ctx.internVecIter(gpa, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst));
        },
        .Iter, .IterMut => if (std.mem.eql(u8, qualifier, "slice") or std.mem.eql(u8, qualifier, "vec")) {
            const go = gen_open orelse {
                @branchHint(.unlikely);
                return TY_ERROR;
            };
            var begin = go + 1;
            if (begin + 1 < args_end and tok_tags[begin] == .lifetime and tok_tags[begin + 1] == .comma) begin += 2;
            if (begin >= args_end) {
                @branchHint(.unlikely);
                return TY_ERROR;
            }
            const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, begin, args_end, subst);
            return ctx.internVecIter(gpa, try ctx.internRef(gpa, inner, builtin == .IterMut));
        },
        .Drain => if (std.mem.eql(u8, qualifier, "vec")) {
            const go = gen_open orelse {
                @branchHint(.unlikely);
                return TY_ERROR;
            };
            var begin = go + 1;
            if (begin + 1 < args_end and tok_tags[begin] == .lifetime and tok_tags[begin + 1] == .comma) begin += 2;
            if (begin >= args_end) {
                @branchHint(.unlikely);
                return TY_ERROR;
            }
            return ctx.internVecIter(gpa, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, begin, args_end, subst));
        },
        .Enumerate, .Copied, .Rev, .Take, .Once, .Empty => {
            if ((std.mem.eql(u8, qualifier, "iter") or (qualifier.len == 0 and builtin != .Take)) and gen_open != null) {
                const go = gen_open.?;
                const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
                if (builtin == .Once or builtin == .Empty) return ctx.internVecIter(gpa, inner);
                const inner_elem: TypeId = if (inner < ctx.types.len and (ctx.types.items(.tag)[inner] == .vec_ty or ctx.types.items(.tag)[inner] == .range_ty))
                    ctx.types.items(.a)[inner]
                else
                    inner;
                const elem: TypeId = if (builtin == .Enumerate)
                    try ctx.internTuple(gpa, &.{ TY_USIZE, inner_elem })
                else if (builtin == .Copied)
                    ctx.derefType(inner_elem)
                else
                    inner_elem;
                return ctx.internVecIter(gpa, elem);
            }
            if (builtin == .Once and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "sync"))) return ctx.internSyncOnce(gpa, ws);
            if (builtin == .Take and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "io"))) {
                if (gen_open) |go| {
                    const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
                    return ctx.internTake(gpa, ws, inner);
                }
            }
        },
        .Vec, .VecDeque => {
            const elem = if (gen_open) |go|
                try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst)
            else
                TY_U8;
            return if (builtin == .VecDeque) ctx.internDeque(gpa, elem) else ctx.internVec(gpa, elem);
        },
        .JoinHandle => if (qualifier.len == 0 or std.mem.eql(u8, qualifier, "thread")) {
            const go = gen_open orelse {
                @branchHint(.unlikely);
                return TY_ERROR;
            };
            var begin = go + 1;
            if (begin + 1 < args_end and tok_tags[begin] == .lifetime and tok_tags[begin + 1] == .comma) begin += 2;
            if (begin >= args_end) {
                @branchHint(.unlikely);
                return TY_ERROR;
            }
            return ctx.internJoinHandle(gpa, ws, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, begin, args_end, subst));
        },
        .Box, .Arc => {
            const inner = if (gen_open) |go|
                try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst)
            else
                TY_U64;
            return if (builtin != .Box) ctx.internArc(gpa, inner) else ctx.internBox(gpa, inner);
        },
        .BTreeMap, .BTreeSet, .Result => {
            if (gen_open == null and htok >= start_tok + 2 and builtin == .Result and
                std.mem.eql(u8, resolve.tokText(src, lexed, htok - 2), "fmt"))
                return ctx.internResult(gpa, TY_VOID, TY_I64);
            const is_map = builtin == .BTreeMap;
            const is_set = builtin == .BTreeSet;
            if (gen_open) |go| {
                // The collection layout stores only K and V. Keep the optional
                // hasher out of the type path passed to substitution.
                var second_end = args_end;
                var split: ?u32 = null;
                var depth: u32 = 0;
                var k = go + 1;
                while (k < args_end and k < tok_tags.len) : (k += 1) {
                    switch (tok_tags[k]) {
                        .lt, .l_paren, .l_bracket => depth += 1,
                        .gt, .r_paren, .r_bracket => depth -|= 1,
                        .shr => depth -|= 2,
                        .comma => if (depth == 0) {
                            if (split == null) {
                                split = k;
                                if (!is_map) break;
                                continue;
                            }
                            second_end = k;
                            break;
                        },
                        else => {},
                    }
                }
                const first_ty = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, split orelse args_end, subst);
                if (is_set) return ctx.internSet(gpa, first_ty);
                const second_ty = if (split) |sp|
                    try resolveTypePathTokens(gpa, ws, res, ctx, file_id, sp + 1, second_end, subst)
                else if (!is_map and std.mem.eql(u8, qualifier, "anyhow"))
                    try ctx.internAnyhowError(gpa, ws)
                else if (!is_map and std.mem.eql(u8, qualifier, "io"))
                    try ctx.internIoError(gpa)
                else
                    TY_U64;
                return if (is_map) ctx.internMap(gpa, first_ty, second_ty) else ctx.internResult(gpa, first_ty, second_ty);
            }
            if (is_set) return ctx.internSet(gpa, TY_U64);
            return if (is_map) ctx.internMap(gpa, TY_U64, TY_U64) else ctx.internResult(gpa, TY_U64, TY_U64);
        },
        .Wrapping => if ((qualifier.len == 0 or std.mem.eql(u8, qualifier, "num")) and gen_open != null) {
            const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, gen_open.? + 1, args_end, subst);
            return ctx.internWrapping(gpa, ws, inner);
        },
        .Peekable => if (qualifier.len == 0 or std.mem.eql(u8, qualifier, "iter")) {
            const go = gen_open orelse {
                @branchHint(.unlikely);
                return TY_ERROR;
            };
            const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
            if (inner == TY_ERROR) {
                @branchHint(.unlikely);
                return TY_ERROR;
            }
            const item = try iteratorItem(gpa, ws, res, ctx, inner);
            if (item == TY_ERROR) {
                @branchHint(.unlikely);
                return TY_ERROR;
            }
            return ctx.internPeekable(gpa, ws, inner, item);
        },
        .BufReader, .BufWriter => if (qualifier.len == 0 or std.mem.eql(u8, qualifier, "io")) {
            if (gen_open) |go| {
                const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
                if (builtin == .BufWriter) return ctx.internBufWriter(gpa, ws, inner);
                return ctx.internBufReader(gpa, ws, inner);
            }
        },
        .Cow => {
            if (gen_open) |go| {
                var k = go + 1;
                const limit = args_end;
                while (k < limit and k < tok_tags.len and (tok_tags[k] == .lifetime or tok_tags[k] == .comma)) : (k += 1) {}
                const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, k, limit, subst);
                if (inner == TY_STR) return ctx.internCow(gpa, TY_STR);
                if (ctx.sliceElemType(inner)) |elem| return ctx.internCow(gpa, elem);
                return ctx.internCowScalar(gpa, inner);
            }
            return ctx.internCow(gpa, TY_U8);
        },
        .Option => {
            const inner = if (gen_open) |go|
                try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst)
            else
                TY_U64;
            return ctx.internOption(gpa, inner);
        },
    };
    if (wrapper_types.get(name)) |wrapper| {
        const go = gen_open orelse {
            @branchHint(.unlikely);
            return TY_ERROR;
        };
        const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
        return switch (wrapper) {
            .MaybeUninit => ctx.internMaybeUninit(gpa, inner),
            .ManuallyDrop => ctx.internManuallyDrop(gpa, inner),
            .AtomicPtr => ctx.internAtomic(gpa, try ctx.internPtr(gpa, inner, true)),
            .OnceLock => ctx.internOnce(gpa, inner),
            .LazyLock => internRaw(ctx, gpa, .lazy_lock_ty, inner, 0),
            .Mutex => ctx.internLock(gpa, inner, false),
            .RwLock => ctx.internLock(gpa, inner, true),
            .RefCell => ctx.internRefCell(gpa, inner),
            .Weak => ctx.internWeak(gpa, inner),
            .Cell => ctx.internCell(gpa, inner, false),
            .UnsafeCell => ctx.internCell(gpa, inner, true),
        };
    }
    // A missing qualified declaration cannot be a global alias or a type parameter.
    if (htok != start_tok) {
        @branchHint(.unlikely);
        return TY_ERROR;
    }
    if (!standard) {
        if (res.lookupType(sym)) |item_id| {
            const begin = if (gen_open) |go| go + 1 else args_end;
            if (try instantiateGenericTypeFromTokens(gpa, ws, res, ctx, item_id, file_id, begin, args_end, subst)) |inst| return inst;
            if (ctx.item_to_type.get(item_id)) |tid| return tid;
        }
    }
    // Single-uppercase-letter or unknown type param (e.g. `F`, `E`, `A`, `N`, `T`) -> generic_param.
    if (name.len > 0 and name[0] >= 'A' and name[0] <= 'Z') {
        return ctx.internGenericParam(gpa, sym);
    }
    return TY_ERROR;
}

const BuiltinType = enum {
    PhantomData,
    Error,
    Bound,
    ErrorKind,
    Arguments,
    String,
    Self,
    RawFd,
    u128,
    i128,
    bool,
    u8,
    u16,
    u32,
    u64,
    usize,
    i8,
    i16,
    i32,
    i64,
    isize,
    f32,
    f64,
    char,
    Instant,
    Ordering,
    FpCategory,
    Duration,
    str,
    VarError,
    ReadDir,
    DirEntry,
    Metadata,
    FileType,
    SystemTime,
    NonZeroUsize,
    ParseIntError,
    Ipv6Addr,
    Layout,
    Chars,
    CharIndices,
    PathBuf,
    Borrow,
    Sender,
    IntoIter,
    Iter,
    IterMut,
    Drain,
    Enumerate,
    Copied,
    Rev,
    Take,
    Once,
    Empty,
    Vec,
    VecDeque,
    JoinHandle,
    Box,
    Arc,
    BTreeMap,
    BTreeSet,
    Result,
    Wrapping,
    Peekable,
    BufReader,
    BufWriter,
    Cow,
    Option,
};
const builtin_types = std.StaticStringMap(BuiltinType).initComptime(.{
    .{ "PhantomData", .PhantomData },
    .{ "Error", .Error },
    .{ "Bound", .Bound },
    .{ "ErrorKind", .ErrorKind },
    .{ "Arguments", .Arguments },
    .{ "String", .String },
    .{ "Formatter", .String },
    .{ "Self", .Self },
    .{ "RawFd", .RawFd },
    .{ "u128", .u128 },
    .{ "i128", .i128 },
    .{ "bool", .bool },
    .{ "u8", .u8 },
    .{ "ExitCode", .u8 },
    .{ "u16", .u16 },
    .{ "u32", .u32 },
    .{ "u64", .u64 },
    .{ "usize", .usize },
    .{ "i8", .i8 },
    .{ "i16", .i16 },
    .{ "i32", .i32 },
    .{ "i64", .i64 },
    .{ "isize", .isize },
    .{ "f32", .f32 },
    .{ "f64", .f64 },
    .{ "char", .char },
    .{ "Instant", .Instant },
    .{ "Ordering", .Ordering },
    .{ "FpCategory", .FpCategory },
    .{ "Duration", .Duration },
    .{ "str", .str },
    .{ "Path", .str },
    .{ "OsStr", .str },
    .{ "VarError", .VarError },
    .{ "ReadDir", .ReadDir },
    .{ "DirEntry", .DirEntry },
    .{ "Metadata", .Metadata },
    .{ "FileType", .FileType },
    .{ "SystemTime", .SystemTime },
    .{ "NonZeroUsize", .NonZeroUsize },
    .{ "ParseIntError", .ParseIntError },
    .{ "ParseFloatError", .ParseIntError },
    .{ "Ipv6Addr", .Ipv6Addr },
    .{ "Layout", .Layout },
    .{ "Chars", .Chars },
    .{ "CharIndices", .CharIndices },
    .{ "PathBuf", .PathBuf },
    .{ "OsString", .PathBuf },
    .{ "Borrow", .Borrow },
    .{ "AsRef", .Borrow },
    .{ "AsMut", .Borrow },
    .{ "Sender", .Sender },
    .{ "Receiver", .Sender },
    .{ "IntoIter", .IntoIter },
    .{ "Iter", .Iter },
    .{ "IterMut", .IterMut },
    .{ "Drain", .Drain },
    .{ "Enumerate", .Enumerate },
    .{ "Copied", .Copied },
    .{ "Cloned", .Copied },
    .{ "Rev", .Rev },
    .{ "Skip", .Rev },
    .{ "Fuse", .Rev },
    .{ "Take", .Take },
    .{ "Once", .Once },
    .{ "Empty", .Empty },
    .{ "Repeat", .Empty },
    .{ "Vec", .Vec },
    .{ "VecDeque", .VecDeque },
    .{ "JoinHandle", .JoinHandle },
    .{ "ScopedJoinHandle", .JoinHandle },
    .{ "Box", .Box },
    .{ "Arc", .Arc },
    .{ "Rc", .Arc },
    .{ "BTreeMap", .BTreeMap },
    .{ "HashMap", .BTreeMap },
    .{ "BTreeSet", .BTreeSet },
    .{ "HashSet", .BTreeSet },
    .{ "Result", .Result },
    .{ "Wrapping", .Wrapping },
    .{ "Peekable", .Peekable },
    .{ "BufReader", .BufReader },
    .{ "BufWriter", .BufWriter },
    .{ "Cow", .Cow },
    .{ "Option", .Option },
});

const WrapperType = enum { MaybeUninit, ManuallyDrop, AtomicPtr, OnceLock, LazyLock, Mutex, RwLock, RefCell, Weak, Cell, UnsafeCell };
const wrapper_types = std.StaticStringMap(WrapperType).initComptime(.{
    .{ "MaybeUninit", .MaybeUninit },
    .{ "ManuallyDrop", .ManuallyDrop },
    .{ "AtomicPtr", .AtomicPtr },
    .{ "OnceLock", .OnceLock },
    .{ "OnceCell", .OnceLock },
    .{ "LazyLock", .LazyLock },
    .{ "Mutex", .Mutex },
    .{ "RwLock", .RwLock },
    .{ "RefCell", .RefCell },
    .{ "Weak", .Weak },
    .{ "Cell", .Cell },
    .{ "UnsafeCell", .UnsafeCell },
});

fn namedRangeKind(name: []const u8) ?RangeKind {
    const ranges = std.StaticStringMap(RangeKind).initComptime(.{
        .{ "Range", .exclusive }, .{ "RangeInclusive", .inclusive }, .{ "RangeFull", .full }, .{ "RangeFrom", .from }, .{ "RangeTo", .to }, .{ "RangeToInclusive", .to_inclusive },
    });
    return ranges.get(name);
}
