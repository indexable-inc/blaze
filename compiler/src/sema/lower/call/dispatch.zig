const emitCall = @import("abi.zig").emitCall;
const registry = @import("registry.zig");
const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const resolve = root.resolve;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const ItemId = root.ItemId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const BoundTag = FnLowerer.BoundTag;
const PathSegs = FnLowerer.PathSegs;
const lowerArgument = @import("construct.zig").lowerArgument;
const unknownFunction = @import("construct.zig").unknownFunction;
const reverseType = @import("construct.zig").reverseType;

pub fn lowerCall(self: *FnLowerer, call_node: NodeIndex, callee_expr: NodeIndex, hint_ty: TypeId) anyerror!Val {
    const a = self.ast();
    const args = a.callArgs(call_node);
    var callee_node = callee_expr;
    while (a.nodes.items(.tag)[callee_node] == .expr_paren) callee_node = a.nodes.items(.lhs)[callee_node];
    if (a.nodes.items(.tag)[callee_node] != .expr_path) {
        // Parenthesized callable fields, e.g. (self.visitor)(entry).
        const callee = (try lowerArgument(self, callee_node, typeck.TY_ERROR) orelse return self.poisonVal());
        if (callee.ty >= self.tctx.types.len) return error.UnsupportedConstruct;
        return switch (self.tctx.types.items(.tag)[self.tctx.derefAll(callee.ty)]) {
            .closure_ty => self.emitClosureCall(self.tctx.derefAll(callee.ty), try self.loadThroughRefs(callee), args, hint_ty),
            .fn_ptr, .dyn_callable => self.emitFnPointerCall(callee, args),
            else => error.UnsupportedConstruct,
        };
    }

    const path_end = a.nodes.items(.rhs)[callee_node];
    const segs = self.collectPathSegments(a.nodes.items(.lhs)[callee_node], path_end);
    if (segs.len == 0) return unknownFunction(self, call_node, segs);

    const last_str = self.tokSlice(segs.toks[segs.len - 1]);

    // Only the final path segment supplies generic arguments to the callee.
    const path_tags = self.lexed().tokens.items(.tag);
    const path_turbofish = self.pathTurbofish(segs, path_end);
    if (segs.len == 1 and segs.start == segs.toks[0]) {
        if (self.lookupLocal(try self.ws.interner.intern(self.gpa, last_str))) |loc| {
            if (self.recovering and loc.ty == typeck.TY_ERROR) return self.poisonVal();
            const ty = self.tctx.derefAll(loc.ty);
            const resolved = if (ty == loc.ty) try @import("resolve_call.zig").resolveBlockAlias(self, ty) else ty;
            switch (self.tctx.types.items(.tag)[resolved]) {
                .fn_ptr, .dyn_callable => {
                    var ptr = try self.readLocal(loc);
                    if (resolved != ty) ptr.ty = resolved;
                    return self.emitFnPointerCall(ptr, args);
                },
                .closure_ty => return self.emitClosureCall(ty, try self.loadThroughRefs(try self.readLocal(loc)), args, hint_ty),
                else => {},
            }
        }
    }
    if (path_tags[segs.start] != .lt) {
        if (try @import("construct.zig").scopedFunction(self, segs)) |item|
            return self.emitGenericItemCall(item, typeck.TY_ERROR, null, args, path_turbofish, hint_ty);
    }
    const declared_owner = try self.scopedOwner(segs);
    const local_alias: ?TypeId = if (declared_owner == null and segs.len == 2 and segs.start == segs.toks[0] and self.importedOwner(segs) == null) blk: {
        const owner = self.ws.interner.lookup(self.tokSlice(segs.toks[0])) orelse break :blk null;
        if (self.subst.lookup(owner) != null or std.mem.eql(u8, self.tokSlice(segs.toks[0]), "Self")) break :blk null;
        break :blk try self.associatedOwner(segs, owner);
    } else null;
    const imported_fn: ?resolve.ResolveResult.BuiltinAlias = if (segs.len == 1) blk: {
        const binding = self.ws.interner.lookup(last_str) orelse break :blk null;
        if (self.lookupLocal(binding) != null or self.lookupBlockUse(binding) != null) break :blk null;
        break :blk self.localSubst().lookupBlockBuiltin(binding) orelse self.res.lookupBuiltinAlias(self.scope, binding);
    } else null;
    // Resolve the declaration in its scope and substitute any call-site arguments.
    // Nominal aliases retain their item identity for variant and impl lookup.
    const alias_ty = local_alias orelse if (declared_owner != null and self.res.items.items(.kind)[declared_owner.?] == .type_alias)
        try resolveAliasOwner(self, segs, declared_owner.?)
    else
        typeck.TY_ERROR;
    const builtin_alias: ?Owner = switch (self.tctx.types.items(.tag)[alias_ty]) {
        .map_ty => .HashMap,
        .set_ty => .HashSet,
        .atomic_ty => .Atomic,
        .vec_ty => if (self.isDeque(alias_ty)) .VecDeque else if (self.tctx.types.items(.b)[alias_ty] == 0) .Vec else null,
        .string_ty => .String,
        .box_ty => if (self.tctx.types.items(.b)[alias_ty] == 0) .Box else .Arc,
        .cell_ty => if (self.tctx.isManuallyDrop(alias_ty)) .ManuallyDrop else if (self.tctx.isMaybeUninit(alias_ty)) .MaybeUninit else if (self.tctx.types.items(.b)[alias_ty] == 0) .Cell else .UnsafeCell,
        else => null,
    };
    const scoped_owner = if (builtin_alias == null) declared_owner else null;
    const imported_owner = self.importedOwner(segs);
    const ns = if (imported_owner) |alias| self.ws.interner.get(alias.name) else if (segs.len >= 2) self.tokSlice(segs.toks[segs.len - 2]) else "";
    const namespace_id = namespaceOwner(ns);
    const module_id = resolveModule(self, segs, scoped_owner, imported_fn, imported_owner, namespace_id);
    const member_name = if (imported_fn) |alias| self.ws.interner.get(alias.name) else last_str;
    const op = registry.operation(last_str);
    const member_op = if (imported_fn != null) registry.operation(member_name) else op;
    const site: CallSite = .{
        .a = a,
        .args = args,
        .call_node = call_node,
        .callee_node = callee_node,
        .hint_ty = hint_ty,
        .path_end = path_end,
        .segs = segs,
        .last_str = last_str,
        .op = op,
        .namespace = namespace_id,
        .owner_name = if (builtin_alias) |b| @tagName(b) else ns,
        .owner = builtin_alias orelse namespace_id,
        .module = module_id,
        .member_name = member_name,
        .member_op = member_op,
        .function = Function.lookup(if (segs.len == 1 and imported_fn == null) .mem else module_id, member_op),
        .declared_owner = declared_owner,
        .alias_ty = alias_ty,
        .builtin_alias = builtin_alias,
        .scoped_owner = scoped_owner,
        .imported_fn = imported_fn,
    };
    if (segs.len >= 2 and (scoped_owner == null or self.res.items.items(.kind)[scoped_owner.?] != .trait_def)) {
        if (try @import("resolve_call.zig").associatedCall(self, &site, path_turbofish)) |value| return value;
    }
    if (declared_owner == null and (segs.len >= 2 or imported_fn != null) and args.len == 1) {
        if ((if (imported_fn != null) module_id else namespace_id) == .Bound) {
            const tag = std.meta.stringToEnum(BoundTag, member_name) orelse return error.UnsupportedConstruct;
            if (tag == .Unbounded) return error.UnsupportedConstruct;
            const hint = try self.variantHint(segs, path_end, hint_ty, .enum_ty, null);
            const elem = self.tctx.boundElem(hint) orelse typeck.TY_ERROR;
            const value = (try lowerArgument(self, args[0], elem) orelse return self.poisonVal());
            return self.emitBound(if (elem == typeck.TY_ERROR) value.ty else elem, tag, value);
        }
    }
    if (scoped_owner == null and args.len == 1) {
        const namespace = if (imported_owner == null) namespace_id else namespaceOwner(self.tokSlice(segs.toks[segs.len - 2]));
        if (namespace == .Arc and site.op == .as_ptr) {
            const arg = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
            const arc = self.tctx.derefType(arg.ty);
            if (self.tctx.types.items(.tag)[arc] != .box_ty or self.tctx.types.items(.b)[arc] != 1)
                return error.UnsupportedConstruct;
            var ptr = try self.emitLoadTyped(arg.val, 0, arc);
            ptr.ty = try self.tctx.internPtr(self.gpa, self.tctx.derefType(arc), false);
            return ptr;
        }
        if (namespace == .Cursor and site.op == .new) {
            // The slice reader advances its own (data, remaining) pair.
            const input = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
            const ty = self.tctx.derefAll(input.ty);
            switch (self.tctx.types.items(.tag)[ty]) {
                .vec_ty, .array => if (self.bufferElem(ty) != typeck.TY_U8) return error.UnsupportedConstruct,
                else => if (input.ty != typeck.TY_SLICE_U8) return error.UnsupportedConstruct,
            }
            return self.coerceToByteSlice(input);
        }
        if (namespace == .panic and site.op == .catch_unwind) {
            const hinted = self.tctx.types.items(.tag)[hint_ty] == .result_ty;
            const ok_hint = if (hinted) self.tctx.types.items(.a)[hint_ty] else typeck.TY_ERROR;
            if (self.opts.mode == .sfi) {
                const value = try self.invokeInlineCallableZero(args[0], ok_hint);
                if (self.isTerminated()) return value;
                return self.emitResultOk(value, if (hinted) hint_ty else try self.tctx.internResult(self.gpa, value.ty, typeck.TY_USIZE));
            }

            // Link the previous catcher and panic code before the aligned jmp_buf.
            const b = &self.b;
            const frame = try self.emitEntryAlloca(272, 16);
            const top = try b.globalAddr(runtime_helpers.CATCH_TOP_OFF);
            try b.store64(frame, try b.load64(top, 0), 0);
            try b.store64(top, frame, 0);
            const sym = try self.out.module.internExternSym(self.gpa, "_setjmp");
            const resumed = try emitCall(b, .{ .indirect = try b.externAddr(sym) }, .u64, &.{try b.add(frame, try b.constU64(16))});
            const normal = try b.createBlock();
            const caught = try b.createBlock();
            const done = try b.createBlock();
            try b.branch(try b.cmp(.cmp_eq, resumed, try b.constU64(0)), normal, caught);
            b.switchToBlock(normal);
            try b.sealBlock(normal);
            const value = try self.invokeInlineCallableZero(args[0], ok_hint);
            const ok_ty = if (self.isTerminated() and ok_hint == typeck.TY_ERROR) typeck.TY_VOID else value.ty;
            const ty = if (hinted) hint_ty else try self.tctx.internResult(self.gpa, ok_ty, typeck.TY_USIZE);
            const layout = self.tctx.layoutOf(ty);
            const result = try self.emitEntryAlloca(@max(layout.size, 16), layout.@"align");
            if (!self.isTerminated()) {
                try b.store64(top, try b.load64(frame, 0), 0);
                try b.store64(result, try b.constU64(0), 0);
                const payload = self.tctx.types.items(.a)[ty];
                if (payload != typeck.TY_VOID) try self.emitStoreTyped(result, 8, payload, value);
                try b.jump(done);
            }
            b.switchToBlock(caught);
            try b.sealBlock(caught);
            try b.store64(try b.globalAddr(runtime_helpers.CATCH_TOP_OFF), try b.load64(frame, 0), 0);
            try b.store64(try b.globalAddr(runtime_helpers.PANICKING_OFF), try b.constU64(0), 0);
            try b.store64(result, try b.constU64(1), 0);
            try b.store64(result, try b.load64(frame, 8), 8);
            try b.jump(done);
            b.switchToBlock(done);
            try b.sealBlock(done);
            return .{ .kind = .agg_ptr, .ty = ty, .val = result };
        }
        if ((segs.len == 1 or namespace == .cmp) and site.op == .Reverse) {
            const key = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal();
            const ty = try reverseType(self, key.ty);
            const layout = self.tctx.layoutOf(ty);
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            const offset = if (self.tctx.isInt(key.ty)) blk: {
                const sort: Val = if (key.kind == .int128)
                    try self.wideBinary(.caret, key, try self.const128(key.ty, std.math.maxInt(u128)))
                else
                    .{ .kind = .scalar, .ty = key.ty, .val = try self.b.bitXor(try self.toScalar(key), try self.b.constU64(std.math.maxInt(u64))) };
                try self.emitStoreTyped(slot, 0, key.ty, sort);
                break :blk (self.tctx.lookupStructFieldByIndex(ty, 1) orelse return error.UnsupportedConstruct).offset;
            } else 0;
            try self.emitStoreTyped(slot, offset, key.ty, key);
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        }
    }
    if (self.stdPathMember(segs)) |member| {
        if (args.len != 1) return error.UnsupportedConstruct;
        return switch (member) {
            .is_separator => self.pathSeparator((try lowerArgument(self, args[0], typeck.TY_CHAR) orelse return self.poisonVal())),
            .absolute => self.absolutePath((try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return self.poisonVal())),
            .MAIN_SEPARATOR, .MAIN_SEPARATOR_STR => error.UnsupportedConstruct,
        };
    }
    if (try @import("variants.zig").lowerVariantsAndBuiltins(self, &site)) |value| return value;
    if (try @import("std_owner.zig").lowerStdOwner(self, &site)) |value| return value;
    if (try @import("memory.zig").lowerMemoryAndIter(self, &site, path_tags, path_turbofish)) |value| return value;
    if (try @import("intrinsics.zig").lowerIntrinsics(self, &site, path_tags, path_turbofish)) |value| return value;
    return @import("resolve_call.zig").resolveCall(self, &site, path_tags, path_turbofish);
}

// A path call after owner and import resolution. A null result from a
// lowering helper leaves the call for the next dispatch stage.
pub const CallSite = struct {
    a: *const parser.Ast,
    args: []const NodeIndex,
    call_node: NodeIndex,
    callee_node: NodeIndex,
    hint_ty: TypeId,
    path_end: u32,
    segs: PathSegs,
    last_str: []const u8,
    declared_owner: ?ItemId,
    alias_ty: TypeId,
    builtin_alias: ?Owner,
    scoped_owner: ?ItemId,
    imported_fn: ?resolve.ResolveResult.BuiltinAlias,

    op: ?registry.Op,
    namespace: ?Owner,
    owner_name: []const u8,
    owner: ?Owner,
    module: ?Owner,
    member_name: []const u8,
    member_op: ?registry.Op,
    function: ?Function,

    pub fn member(site: *const CallSite, expected: Owner) ?[]const u8 {
        return if (site.module == expected) site.member_name else null;
    }
};

fn resolveAliasOwner(self: *FnLowerer, segs: FnLowerer.PathSegs, alias: root.ItemId) !TypeId {
    const ty = try self.resolveTypeSpan(segs.start, segs.toks[segs.len - 1] - 1);
    if (ty != typeck.TY_ERROR) return ty;
    // A builtin namespace can hide a loaded core type. Follow the declaration
    // in its own module so transparent niche constructors retain their bodies.
    const row = self.res.items.get(alias);
    const ast = &self.ws.files.items(.ast)[row.file_id];
    const rhs = ast.nodes.items(.rhs)[row.ast_node];
    if (rhs == root.parser.null_node) return ty;
    const path = ast.nodes.get(rhs);
    if (path.tag != .ty_path or path.rhs < path.lhs + 3) return ty;
    const src = self.ws.files.items(.src)[row.file_id];
    const lex = &self.ws.files.items(.lexed)[row.file_id];
    if (!std.mem.eql(u8, resolve.tokText(src, lex, path.lhs), "core")) return ty;
    const name = self.ws.interner.lookup(resolve.tokText(src, lex, path.rhs - 1)) orelse return ty;
    const item = self.res.pathType(self.ws, row.file_id, row.scope, path.lhs, path.rhs - 1, name, null) orelse return ty;
    return self.tctx.item_to_type.get(item) orelse ty;
}

pub const Owner = enum {
    Arc,
    Atomic,
    AtomicPtr,
    BTreeMap,
    BTreeSet,
    BorrowedFd,
    Bound,
    Box,
    BufRead,
    BufReader,
    BufWriter,
    ByteVec,
    CStr,
    CString,
    Cell,
    Clone,
    Command,
    Cursor,
    Default,
    Duration,
    Error,
    File,
    FromRawFd,
    FromRawHandle,
    HashMap,
    HashSet,
    Instant,
    IpAddr,
    Ipv4Addr,
    Ipv6Addr,
    Layout,
    ManuallyDrop,
    MaybeUninit,
    Metadata,
    MetadataExt,
    Mutex,
    NonNull,
    Once,
    OpenOptions,
    OsString,
    OwnedFd,
    PathBuf,
    Rc,
    Read,
    RefCell,
    RwLock,
    SocketAddr,
    Stdio,
    String,
    SystemTime,
    Take,
    TcpListener,
    TcpStream,
    UdpSocket,
    UnsafeCell,
    Vec,
    VecDeque,
    Weak,
    Wrapping,
    aarch64,
    alloc,
    arch,
    array,
    atomic,
    char,
    cmp,
    core,
    env,
    fs,
    hint,
    io,
    iter,
    mem,
    panic,
    process,
    ptr,
    slice,
    std,
    sync,
    thread,

    // Hash and ordered maps currently share a layout and a TypeId.
    pub fn mapFamily(name: []const u8) ?Owner {
        const family = namespaceOwner(name);
        return if (family == .BTreeMap or family == .HashMap) family else null;
    }
};

const Alias = root.resolve.ResolveResult.BuiltinAlias;

pub fn namespaceOwner(name: []const u8) ?Owner {
    return std.StaticStringMap(Owner).initEnum().get(name);
}

// Only free functions use this root policy. Associated calls may have a
// nominal owner or a substituted builtin type instead.
pub fn resolveModule(self: *root.FnLowerer, path: root.FnLowerer.PathSegs, scoped: ?root.ItemId, imported: ?Alias, alias: ?Alias, namespace: ?Owner) ?Owner {
    const symbols = &self.ws.interner;
    if (imported) |a| return namespaceOwner(symbols.get(a.namespace));
    if (scoped != null or path.len < 2) return null;
    if (path.len > 3 and namespace != .aarch64 and namespace != .atomic) return null;
    if (path.len >= 3 or alias != null) {
        const first = namespaceOwner(if (alias) |a| symbols.get(a.namespace) else self.tokSlice(path.toks[0]));
        if (first != .std and first != .core and first != .arch and first != .sync) return null;
    }
    return namespace;
}

// Resolved free functions have a module and a member. A renamed import
// uses its original symbol here. A bare memory helper has no module.
pub const Function = union(enum) {
    thread: enum { sleep, yield_now, panicking },
    iter: enum { empty, once, repeat, from_fn, repeat_with },
    mem: enum { size_of_val, size_of, needs_drop, align_of },
    slice: enum { from_raw_parts, from_raw_parts_mut, from_ref, from_mut },
    atomic: enum { fence, compiler_fence },
    ptr: enum { swap_nonoverlapping },

    pub fn lookup(namespace: ?Owner, op: ?registry.Op) ?Function {
        const key = namespace orelse return null;
        inline for (@typeInfo(Function).@"union".field_names) |family| {
            if (key == @field(Owner, family)) {
                const member = registry.narrow(@FieldType(Function, family), op) orelse return null;
                return @unionInit(Function, family, member);
            }
        }
        return null;
    }
};
