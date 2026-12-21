const root = @import("../../lower.zig");
const std = root.std;
const resolve = root.resolve;
const typeck = root.typeck;
const FileId = root.FileId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const substWithUses = root.substWithUses;
const resolveFnSpec = root.resolveFnSpec;
const FnLowerer = root.FnLowerer;
const floatQueryType = FnLowerer.floatQueryType;
const pathSegments = FnLowerer.pathSegments;
const primitiveFromName = root.primitiveFromName;
const reverseType = @import("construct.zig").reverseType;
const InferenceContext = @import("inference.zig").InferenceContext;
const InferredBinding = @import("inference.zig").InferredBinding;

pub fn inferCall(self: *FnLowerer, fi: FileId, node: NodeIndex, ctx: *const InferenceContext, bindings: *std.ArrayListUnmanaged(InferredBinding)) anyerror!TypeId {
    const a = ctx.macro_ast orelse &self.ws.files.items(.ast)[fi];
    const l = &self.ws.files.items(.lexed)[fi];
    const s = self.ws.files.items(.src)[fi];
    const lhs = a.nodes.items(.lhs)[node];
    const args = a.callArgs(node);
    if (a.nodes.items(.tag)[lhs] == .expr_path) {
        const ps = a.nodes.items(.lhs)[lhs];
        const pe = a.nodes.items(.rhs)[lhs];
        if (pe > ps) {
            const segments = pathSegments(l, ps, pe);
            const variant_name = resolve.tokText(s, l, if (segments.len == 0) pe - 1 else segments.toks[segments.len - 1]);
            if (args.len == 0 and segments.len >= 2 and std.mem.eql(u8, resolve.tokText(s, l, segments.toks[segments.len - 2]), "io")) {
                for (@import("../stdlib.zig").standard_streams) |stream| {
                    if (std.mem.eql(u8, variant_name, stream.name)) return self.tctx.internHost(self.gpa, self.ws, stream.handle);
                }
            }
            if (args.len == 1 and segments.len >= 2 and std.mem.eql(u8, resolve.tokText(s, l, segments.toks[segments.len - 2]), "Bound") and
                (std.mem.eql(u8, variant_name, "Included") or std.mem.eql(u8, variant_name, "Excluded")))
            {
                const inner = try self.inferAstExprType(fi, args[0], ctx, bindings);
                return self.variantHint(segments, pe, try self.tctx.internBound(self.gpa, self.ws, inner), .enum_ty, .{ .file = fi, .ctx = ctx });
            }
            if (args.len == 1 and std.mem.eql(u8, variant_name, "Reverse") and
                (segments.len == 1 or (segments.len >= 2 and std.mem.eql(u8, resolve.tokText(s, l, segments.toks[segments.len - 2]), "cmp"))))
                return reverseType(self, try self.inferAstExprType(fi, args[0], ctx, bindings));
            const scope = substWithUses(ctx.subst, &ctx.use_aliases);
            const module = scope.scope orelse self.res.file_scopes.items[fi];
            const constructor = blk: {
                if (segments.len != 1) break :blk variant_name;
                const binding = self.ws.interner.lookup(variant_name) orelse break :blk variant_name;
                if (scope.lookupBlockUse(binding) != null) break :blk variant_name;
                const alias = scope.lookupBlockBuiltin(binding) orelse self.res.lookupBuiltinAlias(module, binding) orelse break :blk variant_name;
                break :blk self.ws.interner.get(alias.name);
            };
            if (args.len == 1 and std.mem.eql(u8, constructor, "Wrapping")) {
                const inner = try self.inferAstExprType(fi, args[0], ctx, bindings);
                return self.tctx.internWrapping(self.gpa, self.ws, inner);
            }
            const Variant = enum { Ok, Err, Some };
            const registry = @import("registry.zig");
            if (registry.narrow(Variant, registry.operation(variant_name))) |variant| {
                if (segments.len >= 2) {
                    const end = segments.toks[segments.len - 1] - 1;
                    const ty = try typeck.resolveTypePathTokens(self.gpa, self.ws, self.res, self.tctx, fi, ps, end, &scope);
                    if (self.tctx.types.items(.tag)[ty] == .enum_ty) {
                        if (self.ws.interner.lookup(variant_name)) |sym| {
                            if (self.tctx.lookupEnumVariant(ty, sym) != null) return ty;
                        }
                    }
                }
                const payload = if (args.len != 0) try self.inferAstExprType(fi, args[0], ctx, bindings) else if (variant == .Some) typeck.TY_USIZE else typeck.TY_VOID;
                const hint = switch (variant) {
                    .Ok => try self.tctx.internResult(self.gpa, payload, typeck.TY_ERROR),
                    .Err => try self.tctx.internResult(self.gpa, typeck.TY_ERROR, payload),
                    .Some => try self.tctx.internOption(self.gpa, payload),
                };
                return switch (variant) {
                    .Ok, .Err => self.variantHint(segments, pe, hint, .result_ty, .{ .file = fi, .ctx = ctx }),
                    .Some => self.variantHint(segments, pe, hint, .option_ty, .{ .file = fi, .ctx = ctx }),
                };
            }
            const last_nm = resolve.tokText(s, l, pe - 1);
            const nm_sym = try self.ws.interner.intern(self.gpa, last_nm);
            if (pe >= ps + 3) {
                const owner_nm = resolve.tokText(s, l, pe - 3);
                if (std.mem.eql(u8, owner_nm, "Command") and std.mem.eql(u8, last_nm, "new"))
                    return self.tctx.internHost(self.gpa, self.ws, .Command);
                if (std.mem.eql(u8, owner_nm, "fs") and std.mem.eql(u8, last_nm, "metadata"))
                    return self.tctx.internResult(self.gpa, try self.tctx.internMetadata(self.gpa), try self.tctx.internIoError(self.gpa));
                if (std.mem.eql(u8, owner_nm, "String") and (std.mem.eql(u8, last_nm, "new") or std.mem.eql(u8, last_nm, "from")))
                    return self.tctx.internString(self.gpa);
                if (primitiveFromName(owner_nm)) |pty| {
                    if (self.libraryMethod(pty, last_nm)) |item| {
                        if (self.tctx.fn_sigs.get(item)) |sig| return sig.ret_ty;
                    }
                    return floatQueryType(pty, last_nm) orelse pty;
                }
                const owner = try self.ws.interner.intern(self.gpa, owner_nm);
                const shadowed = scope.lookupBlockUse(owner) != null or self.res.scopedType(module, owner) != null;
                const local_alias: ?TypeId = if (!shadowed and fi == self.file_id and segments.len == 2 and ctx.macro_ast == null and self.importedOwner(segments) == null) blk: {
                    const resolved = try self.associatedOwner(segments, owner);
                    break :blk if (resolved == typeck.TY_ERROR) null else resolved;
                } else null;
                if (!shadowed and local_alias == null and args.len == 1 and std.mem.eql(u8, last_nm, "finish") and std.mem.eql(u8, owner_nm, "Hasher") and
                    (segments.len == 2 or (segments.len >= 3 and std.mem.eql(u8, resolve.tokText(s, l, segments.toks[segments.len - 3]), "hash")))) return typeck.TY_U64;
                const ty = local_alias orelse try typeck.resolveTypePathTokens(self.gpa, self.ws, self.res, self.tctx, fi, ps, pe - 2, &scope);
                if (std.mem.eql(u8, last_nm, "new") or std.mem.eql(u8, last_nm, "with_capacity")) switch (self.tctx.types.items(.tag)[ty]) {
                    .vec_ty => return if (self.isDeque(ty))
                        self.tctx.internDeque(self.gpa, typeck.TY_ERROR)
                    else
                        self.tctx.internVec(self.gpa, typeck.TY_ERROR),
                    .map_ty, .set_ty => return ty,
                    else => {},
                };
                if (self.lookupReceiverMethod(ty, owner, nm_sym)) |method| {
                    const spec = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, method, ty, @splat(typeck.TY_ERROR), @splat(0), false);
                    return spec.ret_ty;
                }
                return if (ctx.closure == null) typeck.TY_ERROR else typeck.TY_U64;
            }
            const callable_ty = self.tctx.derefAll(try self.inferAstExprType(fi, lhs, ctx, bindings));
            if (self.tctx.types.items(.tag)[callable_ty] == .fn_ptr)
                return self.tctx.extra_types.items[self.tctx.types.items(.a)[callable_ty]];
            if (self.tctx.types.items(.tag)[callable_ty] == .closure_ty) {
                const inner_cid = self.tctx.types.items(.a)[callable_ty];
                const inner_args = try self.gpa.alloc(TypeId, args.len);
                defer self.gpa.free(inner_args);
                for (args, inner_args) |arg, *ty| ty.* = try self.inferAstExprType(fi, arg, ctx, bindings);
                return self.inferClosureRetType(inner_cid, inner_args, typeck.TY_ERROR);
            }
            if (self.res.blockType(fi, ctx.subst.block, nm_sym) orelse self.res.lookupType(nm_sym)) |item| {
                if (self.tctx.item_to_type.get(item)) |ty| return ty;
            }
            if (self.res.lookupFn(nm_sym)) |f_item| {
                if (self.tctx.fn_sigs.get(f_item)) |fsig| return fsig.ret_ty;
            }
        }
    }
    return if (ctx.closure == null) typeck.TY_ERROR else typeck.TY_U64;
}
