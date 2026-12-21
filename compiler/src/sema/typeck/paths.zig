const std = @import("std");
const Allocator = std.mem.Allocator;
const parser = @import("../../front/parser.zig");
const workspace = @import("../workspace.zig");
const resolve = @import("../resolve.zig");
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
const isOnceType = builtins_mod.isOnceType;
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
                if (sep + 1 >= end_tok or tok_tags[sep] != .colon_colon) return TY_ERROR;
                ty = try projectAssociatedType(gpa, ws, res, ctx, ty, trait, resolve.tokText(src, lexed, sep + 1));
                if (ty == TY_ERROR) return TY_ERROR;
                trait = .empty;
            }
            return ty;
        }
    }

    // The owner name alone cannot distinguish impls for different trait or
    // reference receivers. Expand the active impl's alias with its own bindings.
    if (tok_tags[start_tok] == .kw_Self and start_tok + 2 < end_tok and tok_tags[start_tok + 1] == .colon_colon) {
        const assoc_name = resolve.tokText(src, lexed, start_tok + 2);
        if (ctx.alias_depth >= 64) return TY_ERROR;
        ctx.alias_depth += 1;
        defer ctx.alias_depth -= 1;
        if (subst.impl_item) |item| {
            const fi = res.items.items(.file_id)[item];
            const impl_node = res.items.items(.impl_node)[item];
            if (associatedTypeRhs(ws, fi, impl_node, assoc_name)) |rhs| {
                if (rhs == parser.null_node) return TY_ERROR;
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
    const bare_fn = tok_tags[start_tok] == .kw_fn;
    if (bare_fn or tok_tags[start_tok] == .kw_dyn) {
        var open = start_tok + 1;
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
                            const input = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, begin, cursor, subst);
                            if (input == TY_ERROR) return TY_ERROR;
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
                if (cursor == end_tok) return TY_ERROR;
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
                    if (output == TY_ERROR) return TY_ERROR;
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
            .plus => if (angle == 0 and tok_tags[start_tok] == .kw_dyn) break,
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
    const args_end = if (angle == 0) end_tok - 1 else end_tok;
    const htok = head_tok orelse return TY_ERROR;
    const spelling = resolve.tokText(src, lexed, htok);
    // Keep the enclosing constructor while leaving the placeholder inferred.
    if (std.mem.eql(u8, spelling, "_")) return TY_ERROR;
    const name_sym = try ws.interner.intern(gpa, spelling);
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
            const go = gen_open orelse return TY_ERROR;
            if (go + 3 >= args_end or tok_tags[go + 2] != .eq or
                !std.mem.eql(u8, resolve.tokText(src, lexed, go + 1), "Item")) return TY_ERROR;
            const item = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 3, args_end, subst);
            if (item == TY_ERROR) return TY_ERROR;
            return ctx.internVecIter(gpa, item);
        }
        if (!std.mem.eql(u8, name, "Borrow")) return TY_ERROR;
        const go = gen_open orelse return TY_ERROR;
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
                const item_end = if (angle == 0) t - 1 else t;
                if (go + 3 < item_end and std.mem.eql(u8, resolve.tokText(src, lexed, go + 1), "Item") and tok_tags[go + 2] == .eq) {
                    const item = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 3, item_end, subst);
                    if (item == TY_ERROR) return TY_ERROR;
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
    const standard = imported != null or (block_root == null and htok > first and
        (std.mem.eql(u8, root, "std") or std.mem.eql(u8, root, "core") or
            std.mem.eql(u8, root, "fs") or std.mem.eql(u8, root, "io")));
    // Resolve the declaration before interpreting its spelling as a builtin.
    const scoped: ?ItemId = local orelse if (standard) null else res.pathType(ws, file_id, type_scope, first, htok, sym, block_root);
    if (scoped) |decl| {
        // Bare type paths can omit all parameters when each has a default.
        const begin = if (gen_open) |go| go + 1 else args_end;
        if (try instantiateGenericTypeFromTokens(gpa, ws, res, ctx, decl, file_id, begin, args_end, subst)) |inst| return inst;
        return ctx.item_to_type.get(decl) orelse TY_ERROR;
    }
    if (htok == start_tok or std.mem.eql(u8, qualifier, "aarch64") or std.mem.eql(u8, qualifier, "arch")) {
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
    // PhantomData carries no runtime payload, even for unsized parameters.
    if (std.mem.eql(u8, name, "PhantomData") and
        (qualifier.len == 0 or std.mem.eql(u8, qualifier, "marker"))) return TY_VOID;
    if (std.mem.eql(u8, name, "u128")) return TY_U128;
    if (std.mem.eql(u8, name, "i128")) return TY_I128;
    if (std.mem.eql(u8, name, "Error")) {
        if (std.mem.eql(u8, qualifier, "io")) return ctx.internIoError(gpa);
    }
    if (std.mem.eql(u8, name, "Bound") and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "ops"))) {
        const go = gen_open orelse return TY_ERROR;
        return ctx.internBound(gpa, ws, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst));
    }
    if (std.mem.eql(u8, name, "ErrorKind") and std.mem.eql(u8, qualifier, "io")) return TY_I64;
    // format_args! materializes its output in the same buffer as format!.
    if (std.mem.eql(u8, name, "Arguments") and std.mem.eql(u8, qualifier, "fmt")) return ctx.internString(gpa);
    // Formatter borrows the destination String header directly.
    if (std.mem.eql(u8, name, "String") or std.mem.eql(u8, name, "Formatter")) return ctx.internString(gpa);
    if (gen_open == null and htok >= start_tok + 2 and std.mem.eql(u8, name, "Result") and
        std.mem.eql(u8, resolve.tokText(src, lexed, htok - 2), "fmt"))
        return ctx.internResult(gpa, TY_VOID, TY_I64);
    if (namedRangeKind(name)) |kind| {
        if (kind == .full) return ctx.internRangeKind(gpa, TY_VOID, kind);
        const go = gen_open orelse return TY_ERROR;
        const elem = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
        return ctx.internRangeKind(gpa, elem, kind);
    }
    if (htok == start_tok and std.mem.eql(u8, name, "Self")) return subst.self_ty;
    if (std.mem.eql(u8, name, "RawFd") and
        (qualifier.len == 0 or std.mem.eql(u8, qualifier, "io") or std.mem.eql(u8, qualifier, "fd"))) return TY_I32;
    if (std.mem.eql(u8, name, "bool")) return TY_BOOL;
    if (std.mem.eql(u8, name, "u8")) return TY_U8;
    if (std.mem.eql(u8, name, "u16")) return TY_U16;
    if (std.mem.eql(u8, name, "u32")) return TY_U32;
    if (std.mem.eql(u8, name, "u64")) return TY_U64;
    if (std.mem.eql(u8, name, "usize")) return TY_USIZE;
    if (std.mem.eql(u8, name, "NonZeroUsize") and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "num")))
        return ctx.internNonZeroUsize(gpa, ws);
    if ((std.mem.eql(u8, name, "ParseIntError") or std.mem.eql(u8, name, "ParseFloatError")) and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "num")))
        return ctx.internGenericParam(gpa, try ws.interner.intern(gpa, name));
    if (std.mem.eql(u8, name, "i8")) return TY_I8;
    if (std.mem.eql(u8, name, "i16")) return TY_I16;
    if (std.mem.eql(u8, name, "i32")) return TY_I32;
    if (std.mem.eql(u8, name, "i64")) return TY_I64;
    if (std.mem.eql(u8, name, "isize")) return TY_ISIZE;
    if (std.mem.eql(u8, name, "f32")) return TY_F32;
    if (std.mem.eql(u8, name, "f64")) return TY_F64;
    if (std.mem.eql(u8, name, "char")) return TY_CHAR;
    if (std.mem.eql(u8, name, "Instant")) return TY_INSTANT;
    if (std.mem.eql(u8, name, "Ordering")) return if (std.mem.eql(u8, qualifier, "atomic")) TY_ATOMIC_ORDERING else TY_ORDERING;
    if (std.mem.eql(u8, name, "FpCategory")) return TY_FP_CATEGORY;
    if (std.mem.eql(u8, name, "Duration")) return TY_DURATION;
    if (std.mem.eql(u8, name, "str") or std.mem.eql(u8, name, "Path") or std.mem.eql(u8, name, "OsStr")) return TY_STR;
    if (std.mem.eql(u8, name, "VarError")) return ctx.internVarError(gpa, ws);
    if (std.mem.eql(u8, name, "Ipv6Addr") and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "net")))
        return ctx.internIpv6Addr(gpa, ws);
    if (std.mem.eql(u8, name, "PathBuf") or std.mem.eql(u8, name, "OsString")) return ctx.internOwnedBuffer(gpa, try ws.interner.intern(gpa, name));
    if (std.mem.eql(u8, qualifier, "io")) {
        if (std.meta.stringToEnum(TypeContext.IoAdapter, name)) |kind| return ctx.internIoAdapter(gpa, ws, kind);
    }
    if (std.meta.stringToEnum(resolve.HostType, name)) |kind| {
        if (qualifier.len == 0 or resolve.HostType.matches(qualifier, name)) return ctx.internHost(gpa, ws, kind);
    }
    if (std.mem.eql(u8, name, "ReadDir")) return ctx.internReadDir(gpa);
    if (std.mem.eql(u8, name, "DirEntry")) return ctx.internDirEntry(gpa);
    if (std.mem.eql(u8, name, "Metadata")) return ctx.internMetadata(gpa);
    if (std.mem.eql(u8, name, "FileType")) return ctx.internFileType(gpa);
    if (std.mem.eql(u8, name, "SystemTime")) return ctx.internSystemTime(gpa);

    if (std.mem.eql(u8, name, "Borrow") or std.mem.eql(u8, name, "AsRef") or std.mem.eql(u8, name, "AsMut")) {
        if (gen_open) |go| {
            return resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
        }
        return TY_ERROR;
    }

    if (std.mem.eql(u8, qualifier, "mpsc") and (std.mem.eql(u8, name, "Sender") or std.mem.eql(u8, name, "Receiver"))) {
        const go = gen_open orelse return TY_ERROR;
        const elem = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
        return ctx.channelEndpoint(gpa, ws, name, elem);
    }
    if (std.mem.eql(u8, name, "MaybeUninit")) {
        const go = gen_open orelse return TY_ERROR;
        return ctx.internMaybeUninit(gpa, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst));
    }
    if (std.mem.eql(u8, name, "ManuallyDrop")) {
        const go = gen_open orelse return TY_ERROR;
        return ctx.internManuallyDrop(gpa, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst));
    }
    if (atomicScalarType(name)) |inner| return ctx.internAtomic(gpa, inner);
    if (std.mem.eql(u8, name, "AtomicPtr") or std.mem.eql(u8, name, "Cell") or std.mem.eql(u8, name, "UnsafeCell") or std.mem.eql(u8, name, "RefCell") or isOnceType(name) or std.mem.eql(u8, name, "RwLock") or std.mem.eql(u8, name, "Weak") or std.mem.eql(u8, name, "LazyLock") or std.mem.eql(u8, name, "Mutex")) {
        const go = gen_open orelse return TY_ERROR;
        const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
        if (std.mem.eql(u8, name, "AtomicPtr")) return ctx.internAtomic(gpa, try ctx.internPtr(gpa, inner, true));
        if (isOnceType(name)) return ctx.internOnce(gpa, inner);
        if (std.mem.eql(u8, name, "LazyLock")) return internRaw(ctx, gpa, .lazy_lock_ty, inner, 0);
        if (std.mem.eql(u8, name, "Mutex")) return ctx.internLock(gpa, inner, false);
        if (std.mem.eql(u8, name, "RwLock")) return ctx.internLock(gpa, inner, true);
        if (std.mem.eql(u8, name, "RefCell")) return ctx.internRefCell(gpa, inner);
        if (std.mem.eql(u8, name, "Weak")) return ctx.internWeak(gpa, inner);
        return ctx.internCell(gpa, inner, std.mem.eql(u8, name, "UnsafeCell"));
    }

    if (std.mem.eql(u8, name, "ExitCode")) return TY_U8;
    if (std.mem.eql(u8, name, "IntoIter") and htok >= start_tok + 2 and
        std.mem.eql(u8, resolve.tokText(src, lexed, htok - 2), "vec"))
    {
        const go = gen_open orelse return TY_ERROR;
        return ctx.internVecIter(gpa, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst));
    }
    if ((std.mem.eql(u8, name, "Iter") or std.mem.eql(u8, name, "IterMut")) and
        (std.mem.eql(u8, qualifier, "slice") or std.mem.eql(u8, qualifier, "vec")))
    {
        const go = gen_open orelse return TY_ERROR;
        var begin = go + 1;
        if (begin + 1 < args_end and tok_tags[begin] == .lifetime and tok_tags[begin + 1] == .comma) begin += 2;
        if (begin >= args_end) return TY_ERROR;
        const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, begin, args_end, subst);
        return ctx.internVecIter(gpa, try ctx.internRef(gpa, inner, std.mem.eql(u8, name, "IterMut")));
    }
    if (std.mem.eql(u8, name, "Drain") and std.mem.eql(u8, qualifier, "vec")) {
        const go = gen_open orelse return TY_ERROR;
        var begin = go + 1;
        if (begin + 1 < args_end and tok_tags[begin] == .lifetime and tok_tags[begin + 1] == .comma) begin += 2;
        if (begin >= args_end) return TY_ERROR;
        return ctx.internVecIter(gpa, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, begin, args_end, subst));
    }
    if (std.mem.eql(u8, qualifier, "iter") or qualifier.len == 0) {
        const is_enum = std.mem.eql(u8, name, "Enumerate");
        const is_deref = std.mem.eql(u8, name, "Copied") or std.mem.eql(u8, name, "Cloned");
        const is_pass = std.mem.eql(u8, name, "Rev") or
            (std.mem.eql(u8, qualifier, "iter") and std.mem.eql(u8, name, "Take")) or
            std.mem.eql(u8, name, "Skip") or std.mem.eql(u8, name, "Fuse");
        const is_direct = std.mem.eql(u8, name, "Once") or std.mem.eql(u8, name, "Empty") or std.mem.eql(u8, name, "Repeat");
        if ((is_enum or is_deref or is_pass or is_direct) and gen_open != null) {
            const go = gen_open.?;
            const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
            if (is_direct) return ctx.internVecIter(gpa, inner);
            const inner_elem: TypeId = if (inner < ctx.types.len and (ctx.types.items(.tag)[inner] == .vec_ty or ctx.types.items(.tag)[inner] == .range_ty))
                ctx.types.items(.a)[inner]
            else
                inner;
            const elem: TypeId = if (is_enum)
                try ctx.internTuple(gpa, &.{ TY_USIZE, inner_elem })
            else if (is_deref)
                ctx.derefType(inner_elem)
            else
                inner_elem;
            return ctx.internVecIter(gpa, elem);
        }
    }
    const is_deque = std.mem.eql(u8, name, "VecDeque");
    if (is_deque or std.mem.eql(u8, name, "Vec")) {
        const elem = if (gen_open) |go|
            try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst)
        else
            TY_U8;
        return if (is_deque) ctx.internDeque(gpa, elem) else ctx.internVec(gpa, elem);
    }

    if ((qualifier.len == 0 or std.mem.eql(u8, qualifier, "thread")) and
        (std.mem.eql(u8, name, "JoinHandle") or std.mem.eql(u8, name, "ScopedJoinHandle")))
    {
        const go = gen_open orelse return TY_ERROR;
        var begin = go + 1;
        if (begin + 1 < args_end and tok_tags[begin] == .lifetime and tok_tags[begin + 1] == .comma) begin += 2;
        if (begin >= args_end) return TY_ERROR;
        return ctx.internJoinHandle(gpa, ws, try resolveTypePathTokens(gpa, ws, res, ctx, file_id, begin, args_end, subst));
    }

    if ((qualifier.len == 0 or std.mem.eql(u8, qualifier, "alloc")) and std.mem.eql(u8, name, "Layout"))
        return ctx.internAllocLayout(gpa, ws);

    if (std.mem.eql(u8, name, "Box") or std.mem.eql(u8, name, "Arc") or std.mem.eql(u8, name, "Rc")) {
        const inner = if (gen_open) |go|
            try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst)
        else
            TY_U64;
        return if (!std.mem.eql(u8, name, "Box")) ctx.internArc(gpa, inner) else ctx.internBox(gpa, inner);
    }

    const is_map = std.mem.eql(u8, name, "BTreeMap") or std.mem.eql(u8, name, "HashMap");
    const is_set = std.mem.eql(u8, name, "BTreeSet") or std.mem.eql(u8, name, "HashSet");
    if (is_map or is_set or std.mem.eql(u8, name, "Result")) {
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
    }

    if (std.mem.eql(u8, name, "Chars") and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "str")))
        return ctx.internChars(gpa, ws);
    if (std.mem.eql(u8, name, "CharIndices") and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "str")))
        return ctx.internCharIndices(gpa, ws);
    if (std.mem.eql(u8, name, "Once") and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "sync")))
        return ctx.internSyncOnce(gpa, ws);
    if (std.mem.eql(u8, name, "Wrapping") and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "num")) and gen_open != null) {
        const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, gen_open.? + 1, args_end, subst);
        return ctx.internWrapping(gpa, ws, inner);
    }
    if (std.mem.eql(u8, name, "Peekable") and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "iter"))) {
        const go = gen_open orelse return TY_ERROR;
        const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
        if (inner == TY_ERROR) return TY_ERROR;
        const item = try iteratorItem(gpa, ws, res, ctx, inner);
        if (item == TY_ERROR) return TY_ERROR;
        return ctx.internPeekable(gpa, ws, inner, item);
    }

    if ((std.mem.eql(u8, name, "BufReader") or std.mem.eql(u8, name, "BufWriter") or std.mem.eql(u8, name, "Take")) and (qualifier.len == 0 or std.mem.eql(u8, qualifier, "io"))) {
        if (gen_open) |go| {
            const inner = try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst);
            if (std.mem.eql(u8, name, "Take")) return ctx.internTake(gpa, ws, inner);
            if (std.mem.eql(u8, name, "BufWriter")) return ctx.internBufWriter(gpa, ws, inner);
            return ctx.internBufReader(gpa, ws, inner);
        }
    }

    if (std.mem.eql(u8, name, "Cow")) {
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
    }

    if (std.mem.eql(u8, name, "Option")) {
        const inner = if (gen_open) |go|
            try resolveTypePathTokens(gpa, ws, res, ctx, file_id, go + 1, args_end, subst)
        else
            TY_U64;
        return ctx.internOption(gpa, inner);
    }

    // A missing qualified declaration cannot be a global alias or a type parameter.
    if (htok != start_tok) return TY_ERROR;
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

fn namedRangeKind(name: []const u8) ?RangeKind {
    inline for (.{ "Range", "RangeInclusive", "RangeFull", "RangeFrom", "RangeTo", "RangeToInclusive" }, 0..) |spelling, index| {
        if (std.mem.eql(u8, name, spelling)) return @fromBackingInt(@intCast(index));
    }
    return null;
}
