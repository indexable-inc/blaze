const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const typeck = root.typeck;
const ItemId = root.ItemId;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const LoweredModule = root.LoweredModule;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const ConstFrame = FnLowerer.ConstFrame;
const resolveLowerType = root.resolveLowerType;

pub fn lowerItemAccess(self: *FnLowerer, item_id: ItemId, address: bool, receiver: TypeId) anyerror!Val {
    var cursor = self.active_const;
    while (cursor) |active| : (cursor = active.previous) {
        if (active.item == item_id) return error.ConstCycle;
    }
    const frame = ConstFrame{ .item = item_id, .previous = self.active_const };
    self.active_const = &frame;
    defer self.active_const = frame.previous;

    const fi = self.res.items.items(.file_id)[item_id];
    const node = self.res.items.items(.ast_node)[item_id];
    const ast_c = &self.ws.files.items(.ast)[fi];
    const ty_node = ast_c.nodes.items(.lhs)[node];
    const init_expr = ast_c.nodes.items(.rhs)[node];
    if (init_expr != parser.null_node) {
        const saved_fi = self.file_id;
        const saved_scope = self.scope;
        const saved_macro = self.macro_ast;
        const saved_self = self.self_ty;
        const saved_subst = self.subst;
        // Associated initializers resolve both type-position and expression-position
        // Self in the declaring impl, including nested references to other constants.
        const owner = self.res.items.items(.owner_type)[item_id];
        if (owner == .empty) {
            // Free items cannot capture Self or the caller's generic parameters.
            self.self_ty = typeck.TY_ERROR;
            self.subst = .{};
        } else if (receiver != typeck.TY_ERROR) {
            self.self_ty = receiver;
            self.subst = typeck.associatedConstSubst(self.res, self.tctx, item_id, receiver);
        } else if ((self.tctx.structNameSym(self.self_ty) orelse .empty) != owner) {
            const owner_item = self.res.lookupType(owner) orelse return error.UnsupportedConstruct;
            self.self_ty = self.tctx.item_to_type.get(owner_item) orelse return error.UnsupportedConstruct;
            self.subst = .{ .self_ty = self.self_ty, .self_owner_sym = owner };
        }
        // A caller's local bindings cannot shadow names in a const initializer.
        const saved_locals = self.locals;
        self.locals = .empty;
        const saved_uses = self.use_aliases;
        self.use_aliases = .empty;
        const saved_globs = self.local_glob_enums;
        self.local_glob_enums = .empty;
        self.file_id = fi;
        self.scope = self.res.items.items(.scope)[item_id];
        self.subst.setItemScope(self.res, item_id);
        self.macro_ast = null;
        defer {
            self.locals.deinit(self.gpa);
            self.locals = saved_locals;
            self.use_aliases.deinit(self.gpa);
            self.use_aliases = saved_uses;
            self.local_glob_enums.deinit(self.gpa);
            self.local_glob_enums = saved_globs;
            self.self_ty = saved_self;
            self.subst = saved_subst;
            self.file_id = saved_fi;
            self.scope = saved_scope;
            self.macro_ast = saved_macro;
        }
        if (self.res.declaring_block.get(item_id)) |block| try self.bindEnclosingItems(block);
        const decl_ty: TypeId = if (ty_node != parser.null_node)
            try resolveLowerType(self.gpa, self.ws, self.res, self.tctx, fi, ty_node, &self.localSubst())
        else
            typeck.TY_ERROR;
        const atomic = decl_ty < self.tctx.types.len and self.tctx.types.items(.tag)[decl_ty] == .atomic_ty;
        const lazy = decl_ty < self.tctx.types.len and self.tctx.types.items(.tag)[decl_ty] == .lazy_lock_ty;
        if (ast_c.nodes.items(.tag)[node] == .item_static) {
            if (decl_ty == typeck.TY_ERROR or decl_ty >= self.tctx.types.len) return error.UnsupportedConstruct;
            var local_key = false;
            const specialized = atomic or lazy or self.tctx.types.items(.tag)[decl_ty] == .once_lock_ty;
            const inner = self.tctx.types.items(.a)[decl_ty];
            if (specialized) {
                if (ast_c.nodes.items(.tag)[init_expr] != .expr_call or ast_c.callArgs(init_expr).len != @intFromBool(atomic or lazy)) return error.UnsupportedConstruct;
                const path = ast_c.nodes.items(.lhs)[init_expr];
                if (ast_c.nodes.items(.tag)[path] != .expr_path) return error.UnsupportedConstruct;
                const segs = self.collectPathSegments(ast_c.nodes.items(.lhs)[path], ast_c.nodes.items(.rhs)[path]);
                if (segs.len < 2) return error.UnsupportedConstruct;
                const ctor_owner = if (self.importedOwner(segs)) |alias| self.ws.interner.get(alias.name) else self.tokSlice(segs.toks[segs.len - 2]);
                local_key = lazy and std.mem.eql(u8, ctor_owner, "LocalKey");
                const valid_owner = if (lazy)
                    local_key or std.mem.eql(u8, ctor_owner, "LazyLock")
                else if (atomic)
                    if (try self.scopedOwner(segs) != null)
                        try self.resolveTypeSpan(segs.start, segs.toks[segs.len - 1] - 1) == decl_ty
                    else
                        typeck.atomicScalarType(ctor_owner) == inner or
                            (self.tctx.types.items(.tag)[inner] == .ptr_mut and std.mem.eql(u8, ctor_owner, "AtomicPtr"))
                else
                    typeck.isOnceType(ctor_owner);
                if (!valid_owner or
                    !std.mem.eql(u8, self.tokSlice(segs.toks[segs.len - 1]), "new")) return error.UnsupportedConstruct;
            }
            const initial_node = if (atomic) ast_c.callArgs(init_expr)[0] else init_expr;
            const initialize = !specialized or (atomic and (ast_c.nodes.items(.tag)[initial_node] != .expr_literal or
                !std.mem.eql(u8, self.tokSlice(ast_c.nodes.items(.main_tok)[initial_node]), "0")));
            const layout = self.tctx.layoutOf(decl_ty);
            if (layout.size > LoweredModule.static_capacity) return error.UnsupportedConstruct;
            // The guard follows the entire value, including fat-pointer metadata.
            const payload = std.mem.alignForward(u32, @max(layout.size, 1), 8);
            const slot = self.out.static_offsets.get(item_id) orelse blk: {
                if (self.out.wave_parent) |parent| break :blk parent.static_offsets.get(item_id) orelse return error.RequiresOwner;
                const start = std.mem.alignForward(u32, self.out.static_end, @max(layout.@"align", 8));
                const size: u32 = if (initialize) payload + 8 else payload;
                if (start > LoweredModule.static_capacity or size > LoweredModule.static_capacity - start) return error.UnsupportedConstruct;
                const fresh = LoweredModule.StaticSlot{ .offset = start };
                try self.out.static_offsets.put(self.gpa, item_id, fresh);
                self.out.static_end = start + size;
                break :blk fresh;
            };
            const os = self.ws.files.items(.ast)[self.file_id].cfg_env.target_os;
            const storage = if (local_key and (std.mem.eql(u8, os, "macos") or std.mem.eql(u8, os, "linux"))) try localArena(self) else blk: {
                const base = try self.b.globalAddr(24);
                const zero = try self.b.constU64(0);
                const busy = try self.b.constU64(1);
                const retry = try self.b.createBlock();
                const check = try self.b.createBlock();
                const allocate = try self.b.createBlock();
                const done = try self.b.createBlock();
                try self.b.branch(try self.b.cmp(.cmp_ult, busy, try self.b.atomicLoad(.u64, base)), done, retry);
                self.b.switchToBlock(retry);
                const prior = try self.b.atomicCas(.u64, base, zero, busy);
                try self.b.branch(try self.b.cmp(.cmp_eq, prior, zero), allocate, check);
                self.b.switchToBlock(check);
                try self.b.sealBlock(check);
                try self.b.branch(try self.b.cmp(.cmp_eq, prior, busy), retry, done);
                try self.b.sealBlock(retry);
                self.b.switchToBlock(allocate);
                try self.b.sealBlock(allocate);
                const arena = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(LoweredModule.static_capacity)});
                try self.b.atomicStore(.u64, base, arena);
                try self.b.jump(done);
                self.b.switchToBlock(done);
                try self.b.sealBlock(done);
                break :blk try self.b.atomicLoad(.u64, base);
            };
            const ptr = try self.b.gep(storage, try self.b.constU64(slot.offset), 1);
            if (lazy) {
                // Static closures cannot capture locals. Reuse their identity across
                // access sites, including a recursive reference from the initializer.
                const callable = if (slot.initializer) |ty|
                    Val{ .kind = .agg_ptr, .ty = ty, .val = try self.emitEntryAlloca(8, 8) }
                else
                    try self.lowerExpr(ast_c.callArgs(init_expr)[0]);
                if (slot.initializer == null and ast_c.nodes.items(.tag)[ast_c.callArgs(init_expr)[0]] == .expr_closure) {
                    const cached = self.out.static_offsets.getPtr(item_id) orelse return error.UnsupportedConstruct;
                    cached.initializer = callable.ty;
                }
                var value = try self.initOnce(.{ .kind = .agg_ptr, .ty = decl_ty, .val = ptr }, callable, false);
                value.lazy_payload_ref = true;
                return value;
            }
            if (initialize) {
                const guard = try self.b.gep(ptr, try self.b.constU64(payload), 1);
                const zero = try self.b.constU64(0);
                const one = try self.b.constU64(1);
                const busy = try self.b.constU64(2);
                const retry = try self.b.createBlock();
                const check = try self.b.createBlock();
                const write = try self.b.createBlock();
                const ready = try self.b.createBlock();
                try self.b.branch(try self.b.cmp(.cmp_eq, try self.b.atomicLoad(.u64, guard), one), ready, retry);
                self.b.switchToBlock(retry);
                const prior = try self.b.atomicCas(.u64, guard, zero, busy);
                try self.b.branch(try self.b.cmp(.cmp_eq, prior, zero), write, check);
                self.b.switchToBlock(check);
                try self.b.sealBlock(check);
                try self.b.branch(try self.b.cmp(.cmp_eq, prior, one), ready, retry);
                try self.b.sealBlock(retry);
                self.b.switchToBlock(write);
                try self.b.sealBlock(write);
                // Nested array borrows must survive the initializing frame.
                const previous_arena = self.table_arena;
                self.table_arena = storage;
                defer self.table_arena = previous_arena;
                const initial_ty = if (atomic) inner else decl_ty;
                const initial = try self.lowerExprWithHint(initial_node, initial_ty);
                try self.emitStoreTyped(ptr, 0, initial_ty, initial);
                try self.b.atomicStore(.u64, guard, one);
                try self.b.jump(ready);
                self.b.switchToBlock(ready);
                try self.b.sealBlock(ready);
            }
            if (!address and !specialized) return self.emitLoadTyped(ptr, 0, decl_ty);
            return .{ .kind = .agg_ptr, .ty = decl_ty, .val = ptr };
        }
        return self.coercePair(try self.lowerExprWithHint(init_expr, decl_ty), decl_ty);
    }
    return error.MissingConstInitializer;
}

// One process key, one zeroed static arena per pthread. Encode key + 1
// because pthread_key_create may return zero. All ones means initializing.
fn localArena(self: *FnLowerer) !ValueId {
    const b = &self.b;
    const slot = try b.globalAddr(@import("../../runtime_helpers.zig").LOCAL_KEY_OFF);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const busy = try b.constU64(std.math.maxInt(u64));
    const scratch = try self.emitEntryAlloca(8, 8);
    const retry = try b.createBlock();
    const check = try b.createBlock();
    const init = try b.createBlock();
    const ready = try b.createBlock();
    const alloc = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(retry);
    b.switchToBlock(retry);
    const prior = try b.atomicCas(.u64, slot, zero, busy);
    try b.branch(try b.cmp(.cmp_eq, prior, zero), init, check);
    b.switchToBlock(check);
    try b.sealBlock(check);
    try b.branch(try b.cmp(.cmp_eq, prior, busy), retry, ready);
    try b.sealBlock(retry);
    b.switchToBlock(init);
    try b.sealBlock(init);
    try b.store64(scratch, zero, 0);
    const create = try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_key_create"));
    const free = try b.externAddr(try self.out.module.internExternSym(self.gpa, "free"));
    const rc = try b.callIndirect(create, .u64, &.{ scratch, free });
    try self.emitBoundsCheck(try b.cmp(.cmp_eq, rc, zero));
    try b.atomicStore(.u64, slot, try b.add(try b.load64(scratch, 0), one));
    try b.jump(ready);
    b.switchToBlock(ready);
    try b.sealBlock(ready);
    const key = try b.sub(try b.atomicLoad(.u64, slot), one);
    const get = try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_getspecific"));
    const ptr = try b.callIndirect(get, .ptr, &.{key});
    try b.store64(scratch, ptr, 0);
    try b.branch(try b.cmp(.cmp_eq, ptr, zero), alloc, done);
    b.switchToBlock(alloc);
    try b.sealBlock(alloc);
    const calloc = try b.externAddr(try self.out.module.internExternSym(self.gpa, "calloc"));
    const arena = try b.callIndirect(calloc, .ptr, &.{ one, try b.constU64(LoweredModule.static_capacity) });
    try self.emitBoundsCheck(try b.cmp(.cmp_ne, arena, zero));
    const set = try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_setspecific"));
    const status = try b.callIndirect(set, .u64, &.{ key, arena });
    try self.emitBoundsCheck(try b.cmp(.cmp_eq, status, zero));
    try b.store64(scratch, arena, 0);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return b.load64(scratch, 0);
}
