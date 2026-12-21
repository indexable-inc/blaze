//! Host lowering counterparts to compiler/sysroot modules: borrowed views
//! (borrow), maps and sets (collections), buffered streams (io), sequence
//! traversal (iter), and channels, locks and atomics (sync).
const root = @import("../lower.zig");
const std = root.std;
const Allocator = root.Allocator;
const parser = root.parser;
const ssa = root.ssa;
const resolve = root.resolve;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const SymId = root.SymId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const FnId = root.FnId;
const VarId = root.VarId;
const IrType = root.IrType;
const NONE = root.NONE;
const Helper = root.Helper;
const LoweredModule = root.LoweredModule;
const Val = root.Val;
const isPairType = root.isPairType;
const ensureMonoFn = root.ensureMonoFn;
const isPtrType = root.isPtrType;
const FnLowerer = root.FnLowerer;
const receiverItem = FnLowerer.receiverItem;
const pair128 = FnLowerer.pair128;
const LvalueAddr = FnLowerer.LvalueAddr;
const IterSpec = FnLowerer.IterSpec;
const KeyOrder = FnLowerer.KeyOrder;
const primitiveFromName = root.primitiveFromName;

pub fn ensureBoxAllocFn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.helpers.get(.box_alloc)) |id| return id;
    const func = try runtime_helpers.emitBoxAlloc(gpa);
    const id = try appendRuntimeHelper(gpa, out, func, func.param_count, func.ret_type);
    out.helpers.set(.box_alloc, id);
    return id;
}

pub fn ensureBoxFreeFn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.helpers.get(.box_free)) |id| return id;
    const func = try runtime_helpers.emitBoxFree(gpa);
    const id = try appendRuntimeHelper(gpa, out, func, func.param_count, func.ret_type);
    out.helpers.set(.box_free, id);
    return id;
}

pub fn ensureVecReserveFn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.vec_reserve_fn) |id| return id;
    const alloc_id = try ensureBoxAllocFn(gpa, out);
    const free_id = try ensureBoxFreeFn(gpa, out);
    const func = try runtime_helpers.emitVecReserve(gpa, alloc_id, free_id);
    const id = try appendRuntimeHelper(gpa, out, func, 2, .void);
    out.vec_reserve_fn = id;
    return id;
}

pub fn ensureVecPushFn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.vec_push_fn) |id| return id;
    const res_id = try ensureVecReserveFn(gpa, out);
    const func = try runtime_helpers.emitVecPush(gpa, res_id);
    const id = try appendRuntimeHelper(gpa, out, func, 2, .void);
    out.vec_push_fn = id;
    return id;
}

pub fn ensureVecExtendFn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.vec_extend_fn) |id| return id;
    const res_id = try ensureVecReserveFn(gpa, out);
    const func = try runtime_helpers.emitVecExtend(gpa, res_id);
    const id = try appendRuntimeHelper(gpa, out, func, 3, .void);
    out.vec_extend_fn = id;
    return id;
}

pub fn ensureBytesEqFn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.bytes_eq_fn) |id| return id;
    const func = try runtime_helpers.emitBytesEq(gpa);
    const id = try appendRuntimeHelper(gpa, out, func, 4, .u64);
    out.bytes_eq_fn = id;
    return id;
}

pub fn ensureValidateUtf8Fn(gpa: Allocator, out: *LoweredModule) !FnId {
    if (out.validate_utf8_fn) |id| return id;
    const func = try runtime_helpers.emitValidateUtf8(gpa);
    const id = try appendRuntimeHelper(gpa, out, func, 2, .u64);
    out.validate_utf8_fn = id;
    return id;
}

pub fn appendRuntimeHelper(gpa: Allocator, out: *LoweredModule, func: ssa.Function, param_count: u8, ret_ir: IrType) !FnId {
    const fn_id: FnId = @intCast(out.fn_abis.items.len);
    try out.module.functions.append(gpa, func);
    try out.fn_abis.append(gpa, .{
        .item_id = NONE,
        .fn_id = fn_id,
        .has_sret = false,
        .ret_ty = if (ret_ir == .void) typeck.TY_VOID else typeck.TY_BOOL,
        .ssa_param_count = param_count,
        .ssa_ret_type = ret_ir,
    });
    try out.fn_specs.append(gpa, .{
        .kind = .runtime_helper,
        .item_id = NONE,
        .file_id = 0,
        .self_ty = typeck.TY_ERROR,
    });
    return fn_id;
}

pub fn commandOutput(self: *FnLowerer, cmd: Val) anyerror!Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const spawned = try self.spawnCommand(cmd, .capture);
    const output_ty = try self.tctx.internHost(self.gpa, self.ws, .Output);
    const result_ty = try self.tctx.internResult(self.gpa, output_ty, try self.tctx.internIoError(self.gpa));
    const result = try self.emitEntryAlloca(self.tctx.layoutOf(result_ty).size, 8);
    const failed = try b.createBlock();
    const capture = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.load64(spawned.val, 0), failed, capture);
    b.switchToBlock(failed);
    try b.sealBlock(failed);
    try self.emitCopyBytes(result, spawned.val, 16);
    try b.jump(done);
    b.switchToBlock(capture);
    try b.sealBlock(capture);
    const child = try b.gep(spawned.val, try b.constU64(8), 1);
    const output = try b.gep(result, try b.constU64(8), 1);
    inline for (1..7) |i| try b.store64(output, zero, i * 8);
    // A child waiting for input needs EOF before either pipe can drain.
    const close = try b.createBlock();
    const drain = try b.createBlock();
    try b.branch(try b.load64(child, 8), close, drain);
    b.switchToBlock(close);
    try b.sealBlock(close);
    _ = try b.syscall(runtime_helpers.DARWIN_SYS_CLOSE, &.{try b.load64(child, 16)});
    try b.store64(child, zero, 8);
    try b.jump(drain);
    b.switchToBlock(drain);
    try b.sealBlock(drain);
    const errno = try b.call(try self.helper(.capture), .u64, &.{ child, output });
    const status = try self.waitChild(.{ .kind = .agg_ptr, .ty = try self.tctx.internHost(self.gpa, self.ws, .Child), .val = child });
    const read_failed = try b.cmp(.cmp_ne, errno, zero);
    const failed_tag = try b.select(.u64, read_failed, one, try b.load64(status.val, 0));
    try b.store64(result, failed_tag, 0);
    try b.store64(output, try b.select(.u64, read_failed, errno, try b.load64(status.val, 8)), 0);
    // On Err the two Vecs are no longer reachable through the result.
    const discard = try b.createBlock();
    try b.branch(failed_tag, discard, done);
    b.switchToBlock(discard);
    try b.sealBlock(discard);
    inline for (.{ 8, 32 }) |off| {
        const cap = try b.load64(output, off + 16);
        const release = try b.createBlock();
        const next = try b.createBlock();
        try b.branch(cap, release, next);
        b.switchToBlock(release);
        try b.sealBlock(release);
        _ = try b.call(try self.helper(.box_free), .void, &.{try b.load64(output, off)});
        try b.jump(next);
        b.switchToBlock(next);
        try b.sealBlock(next);
    }
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .agg_ptr, .ty = result_ty, .val = result };
}

pub fn newBuffer(self: *FnLowerer, ty: TypeId) !Val {
    return .{ .kind = .agg_ptr, .ty = ty, .val = try self.zeroedSlot(ty) };
}

pub fn bufferElem(self: *FnLowerer, ty: TypeId) TypeId {
    const base = self.tctx.derefAll(ty);
    return if (self.tctx.types.items(.tag)[base] == .string_ty) typeck.TY_U8 else self.tctx.types.items(.a)[base];
}

pub const CollectionLayout = struct { stride: u32, value_offset: u32 };

pub fn collectionLayout(self: *FnLowerer, ty: TypeId) !CollectionLayout {
    const kt = self.tctx.types.items(.a)[ty];
    if (self.tctx.types.items(.tag)[ty] == .set_ty)
        return .{ .stride = @max(1, self.tctx.layoutOf(kt).size), .value_offset = 0 };
    const pair = try self.tctx.internTuple(self.gpa, &.{ kt, self.tctx.types.items(.b)[ty] });
    const field = self.tupleField(pair, 1) orelse return error.UnsupportedConstruct;
    return .{ .stride = @max(1, self.tctx.layoutOf(pair).size), .value_offset = field.offset };
}

pub const CollectionOp = enum { contains, insert, remove, get, get_mut, index, entry, or_insert, or_default, or_insert_with };

pub fn collectionInsert(self: *FnLowerer, recv: Val, key: Val, value: ?Val) anyerror!Val {
    return self.collectionAccess(recv, key, .insert, value, .{});
}

// Tree and hash collections share dense, unsorted storage. Select the
// minimum by key before moving the last record into the vacated slot.
fn popFirst(self: *FnLowerer, recv: Val) !Val {
    const key = self.tctx.types.items(.a)[recv.ty];
    const elem = if (self.tctx.types.items(.tag)[recv.ty] == .map_ty)
        try self.tctx.internTuple(self.gpa, &.{ key, self.tctx.types.items(.b)[recv.ty] })
    else
        key;
    const stride = (try self.collectionLayout(recv.ty)).stride;
    const result = try self.emitOptionNone(try self.tctx.internOption(self.gpa, elem));
    const b = &self.b;
    const data = try b.load64(recv.val, 0);
    const len = try b.load64(recv.val, 8);
    const one = try b.constU64(1);
    const head = try b.createBlock();
    const scan = try b.createBlock();
    const take = try b.createBlock();
    const done = try b.createBlock();
    const cursor = self.allocVarId();
    const best = self.allocVarId();
    try b.writeVar(cursor, b.current_block, one);
    try b.writeVar(best, b.current_block, data);
    try b.branch(try b.cmp(.cmp_eq, len, try b.constU64(0)), done, head);
    b.switchToBlock(head);
    const i = try b.readVar(cursor, head);
    const min_ptr = try b.readVar(best, head);
    try b.branch(try b.cmp(.cmp_ult, i, len), scan, take);
    b.switchToBlock(scan);
    try b.sealBlock(scan);
    const candidate = try b.gep(data, i, stride);
    const order = try self.compareKeys(try self.emitLoadTyped(candidate, 0, key), try self.emitLoadTyped(min_ptr, 0, key));
    try b.writeVar(best, b.current_block, try b.select(.u64, order.less, candidate, min_ptr));
    try b.writeVar(cursor, b.current_block, try b.add(i, one));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(take);
    try b.sealBlock(take);
    try b.store64(result.val, one, 0);
    try self.emitStoreTyped(result.val, 8, elem, try self.emitLoadTyped(min_ptr, 0, elem));
    const last = try b.sub(len, one);
    try self.emitCopyBytes(min_ptr, try b.gep(data, last, stride), stride);
    try b.store64(recv.val, last, 8);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return result;
}

const entry_slot_name = "$map::EntrySlot";

fn entryType(self: *FnLowerer, map: TypeId) !TypeId {
    const ctx = self.tctx;
    const gpa = self.gpa;
    const marker = try self.ws.interner.intern(gpa, entry_slot_name);
    const owner = try self.ws.interner.intern(gpa, "Entry");
    const reference = try ctx.internRef(gpa, map, true);
    for (ctx.types.items(.tag), ctx.types.items(.a), 0..) |tag, id, tid| {
        if (tag != .enum_ty or ctx.enums.items(.name)[id] != owner or ctx.enums.items(.item_id)[id] != NONE) continue;
        const first = ctx.enums.items(.variant_start)[id];
        const slot = ctx.enum_payload_tys.items[ctx.enum_variants.items(.payload_start)[first]];
        if (ctx.structNameSym(slot) != marker) continue;
        const field = ctx.lookupStructFieldByIndex(slot, 0) orelse return error.UnsupportedConstruct;
        if (field.ty == reference) return @intCast(tid);
    }
    const slot = try ctx.createAnonStruct(gpa, marker, &.{ .empty, .empty }, &.{ reference, ctx.types.items(.a)[map] });
    const payload: u32 = @intCast(ctx.enum_payload_tys.items.len);
    try ctx.enum_payload_tys.append(gpa, slot);
    try ctx.enum_payload_field_names.append(gpa, .empty);
    const start: u32 = @intCast(ctx.enum_variants.len);
    inline for (.{ "Occupied", "Vacant" }, 0..) |name, i| {
        try ctx.enum_variants.append(gpa, .{ .name = try self.ws.interner.intern(gpa, name), .discr = i, .payload_start = payload, .payload_len = 1 });
    }
    const eid: u32 = @intCast(ctx.enums.len);
    try ctx.enums.append(gpa, .{ .item_id = NONE, .name = owner, .variant_start = start, .variant_count = 2, .has_payload = true, .size = 0, .@"align" = 1, .layout_state = .pending });
    // Nominal enum identity is unique. Subsequent lookups use the map reference above.
    const tid: TypeId = @intCast(ctx.types.len);
    const pair = [_]u32{ eid, 0 };
    try ctx.types.append(gpa, .{ .tag = .enum_ty, .a = eid, .b = 0, .hash = std.hash.Wyhash.hash(@backingInt(typeck.TypeTag.enum_ty), std.mem.asBytes(&pair)) });
    _ = ctx.layoutOf(tid);
    return tid;
}

fn entrySlotMethod(self: *FnLowerer, slot: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const map_field = self.tctx.lookupStructFieldByIndex(slot.ty, 0) orelse return error.UnsupportedConstruct;
    const field = self.tctx.lookupStructFieldByIndex(slot.ty, 1) orelse return error.UnsupportedConstruct;
    const map = Val{ .kind = .agg_ptr, .ty = self.tctx.derefType(map_field.ty), .val = try self.b.load64(slot.val, 0) };
    if (args.len == 0 and std.mem.eql(u8, name, "key"))
        return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, field.ty, false), .val = try self.b.gep(slot.val, try self.b.constU64(field.offset), 1) };
    const key = try self.emitLoadTyped(slot.val, field.offset, field.ty);
    const vt = self.tctx.types.items(.b)[map.ty];
    if (args.len == 1 and std.mem.eql(u8, name, "insert")) {
        _ = try self.collectionInsert(map, key, try self.lowerExprWithHint(args[0], vt));
    } else if (args.len != 0) return null else if (std.mem.eql(u8, name, "remove")) {
        const removed = try self.collectionAccess(map, key, .remove, null, .{});
        try self.emitBoundsCheck(try self.b.load64(removed.val, 0));
        return try self.emitLoadTyped(removed.val, 8, vt);
    } else if (!std.mem.eql(u8, name, "get") and !std.mem.eql(u8, name, "get_mut") and !std.mem.eql(u8, name, "into_mut")) return null;
    var reference = try self.collectionAccess(map, key, .index, null, .{});
    reference.ty = try self.tctx.internRef(self.gpa, vt, !std.mem.eql(u8, name, "get"));
    return reference;
}

pub fn collectionMethod(self: *FnLowerer, recv_node: NodeIndex, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const ty = self.tctx.derefAll(recv.ty);
    if (ty >= self.tctx.types.len) return null;
    const tag = self.tctx.types.items(.tag)[ty];
    if (self.tctx.structNameSym(ty)) |sym| {
        if (std.mem.eql(u8, self.ws.interner.get(sym), entry_slot_name)) return entrySlotMethod(self, try self.loadThroughRefs(recv), name, args);
    }
    if (args.len == 1 and std.mem.eql(u8, name, "extend") and
        (tag == .vec_ty or tag == .string_ty or tag == .map_ty or tag == .set_ty))
    {
        const input = try self.lowerExpr(args[0]);
        if (self.recovering and input.ty == typeck.TY_ERROR) return try self.poisonVal();
        const spec = self.forIterator(input) catch |err| {
            if (err == error.UnsupportedConstruct) self.noteError("UnsupportedIterator", name, args[0], "extend requires an iterable argument");
            return err;
        };
        var dest = recv;
        dest.ty = ty;
        dest.kind = .agg_ptr;
        const result = try self.consumeIterator(spec, .{ .extend = dest }, typeck.TY_VOID);
        if (tag == .vec_ty and self.bufferElem(ty) == typeck.TY_ERROR)
            _ = try self.inferVecReceiver(recv_node, recv, self.bufferElem(result.ty));
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    if (tag == .vec_ty) {
        const write = args.len == 1 and std.mem.eql(u8, name, "write");
        const write_all = args.len == 1 and std.mem.eql(u8, name, "write_all");
        const flush = args.len == 0 and std.mem.eql(u8, name, "flush");
        if (!write and !write_all and !flush) return null;
        const elem = self.bufferElem(ty);
        if (elem != typeck.TY_U8 and elem != typeck.TY_ERROR) return null;
        const vec = if (elem == typeck.TY_ERROR) try self.inferVecReceiver(recv_node, recv, typeck.TY_U8) else recv;
        // Vec has no pending output. A successful append consumes the entire slice.
        var ok = Val{ .kind = .void_val, .ty = typeck.TY_VOID };
        if (!flush) {
            const bytes = try self.coerceToByteSlice(try self.lowerExpr(args[0]));
            if (self.tctx.sliceElemType(bytes.ty) != typeck.TY_U8) return error.UnsupportedConstruct;
            try self.extendVec(vec, bytes);
            if (write) ok = .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = bytes.len };
        }
        return try self.emitResultOk(ok, try self.tctx.internResult(self.gpa, ok.ty, typeck.TY_U64));
    }
    const map = tag == .map_ty;
    if (!map and tag != .set_ty) return null;
    if (args.len == 0 and std.mem.eql(u8, name, "pop_first")) return try popFirst(self, try self.loadThroughRefs(recv));
    if (!map and args.len == 1 and (std.mem.eql(u8, name, "intersection") or std.mem.eql(u8, name, "union"))) {
        const other = try self.loadThroughRefs(try self.lowerExpr(args[0]));
        if (other.ty != ty) return error.UnsupportedConstruct;
        var spec = (try self.iteratorSource(recv, true)) orelse return error.UnsupportedConstruct;
        spec.set_op = .{ .other = other, .combine = std.mem.eql(u8, name, "union") };
        return try self.iteratorHandle(spec);
    }
    if (args.len == 0) {
        if (std.mem.eql(u8, name, "len")) return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.load64(recv.val, 8) };
        if (std.mem.eql(u8, name, "is_empty")) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, try self.b.load64(recv.val, 8), try self.b.constU64(0)) };
        if (std.mem.eql(u8, name, "clear")) {
            try self.b.store64(recv.val, try self.b.constU64(0), 8);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        return null;
    }
    if (std.mem.eql(u8, name, "insert") and args.len == @as(usize, if (map) 2 else 1)) {
        const key = try self.lowerExprWithHint(args[0], self.tctx.types.items(.a)[ty]);
        const value = if (map) try self.lowerExprWithHint(args[1], self.tctx.types.items(.b)[ty]) else null;
        return try self.collectionInsert(recv, key, value);
    }
    if (args.len != 1) return null;
    if (map and std.mem.eql(u8, name, "entry"))
        return try self.collectionAccess(try self.loadThroughRefs(recv), try self.lowerExprWithHint(args[0], self.tctx.types.items(.a)[ty]), .entry, null, .{});
    const op: CollectionOp = if (std.mem.eql(u8, name, if (map) "contains_key" else "contains"))
        .contains
    else if (std.mem.eql(u8, name, "remove"))
        .remove
    else if (map and std.mem.eql(u8, name, "get"))
        .get
    else if (map and std.mem.eql(u8, name, "get_mut"))
        .get_mut
    else
        return null;
    return try self.collectionAccess(recv, try self.lowerExpr(args[0]), op, null, .{});
}

pub fn collectionEntry(self: *FnLowerer, receiver: NodeIndex, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const a = self.ast();
    var node = receiver;
    while (a.nodes.items(.tag)[node] == .expr_method_call and std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[node]), "and_modify")) {
        if (a.methodCallArgs(node).len != 1) return null;
        node = a.nodes.items(.lhs)[node];
    }
    if (a.nodes.items(.tag)[node] != .expr_method_call or !std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[node]), "entry")) return null;
    const keys = a.methodCallArgs(node);
    if (keys.len != 1) return null;
    const op: CollectionOp = if (args.len == 0 and std.mem.eql(u8, name, "or_default"))
        .or_default
    else if (args.len == 1 and std.mem.eql(u8, name, "or_insert"))
        .or_insert
    else if (args.len == 1 and std.mem.eql(u8, name, "or_insert_with"))
        .or_insert_with
    else
        return null;
    const recv = try self.lowerExpr(a.nodes.items(.lhs)[node]);
    if (self.recovering and recv.ty == typeck.TY_ERROR) return try self.poisonVal();
    const ty = self.tctx.derefAll(recv.ty);
    if (self.tctx.types.items(.tag)[ty] != .map_ty) return error.UnsupportedConstruct;
    const key = try self.lowerExprWithHint(keys[0], self.tctx.types.items(.a)[ty]);
    const eager = if (op == .or_insert and node == receiver) try self.lowerExprWithHint(args[0], self.tctx.types.items(.b)[ty]) else null;
    return try self.collectionAccess(recv, key, op, eager, .{
        .modifier = if (node != receiver) receiver else parser.null_node,
        .init = if (args.len == 1) args[0] else parser.null_node,
    });
}

pub const EntryCalls = struct {
    modifier: NodeIndex = parser.null_node,
    init: NodeIndex = parser.null_node,
};

pub fn applyEntryModifiers(self: *FnLowerer, node: NodeIndex, reference: Val) anyerror!void {
    const a = self.ast();
    if (std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[node]), "entry")) return;
    try self.applyEntryModifiers(a.nodes.items(.lhs)[node], reference);
    _ = try self.invokeInlineCallable(a.methodCallArgs(node)[0], reference, typeck.TY_VOID);
}

// Scan once. A hit leaves the cursor on the matching record, a miss at len.
pub fn collectionAccess(self: *FnLowerer, recv: Val, key: Val, op: CollectionOp, value: ?Val, calls: EntryCalls) anyerror!Val {
    if (self.recovering and (recv.ty == typeck.TY_ERROR or key.ty == typeck.TY_ERROR or
        (value != null and value.?.ty == typeck.TY_ERROR))) return try self.poisonVal();
    var ty = self.tctx.derefAll(recv.ty);
    const map = self.tctx.types.items(.tag)[ty] == .map_ty;
    if (map and op == .remove and (self.tctx.types.items(.a)[ty] == typeck.TY_ERROR or self.tctx.types.items(.b)[ty] == typeck.TY_ERROR)) {
        // The owning slot may already have a declared or inferred layout.
        for (self.locals.items) |local| {
            if (local.kind == .agg_slot and local.slot_a == recv.val and self.tctx.types.items(.tag)[local.ty] == .map_ty) {
                ty = local.ty;
                break;
            }
        }
        // Insertion fixes both types before storing the first record. Until
        // then removal misses without consuming a pending reserve fixup.
        const payload = self.tctx.types.items(.b)[ty];
        if (self.tctx.types.items(.a)[ty] == typeck.TY_ERROR or payload == typeck.TY_ERROR)
            return self.emitOptionNone(try self.tctx.internOption(self.gpa, payload));
    }
    // An unannotated empty collection has no element layout until its
    // first insertion. Refine only the binding owning this exact slot.
    if (self.tctx.types.items(.a)[ty] == typeck.TY_ERROR or (map and self.tctx.types.items(.b)[ty] == typeck.TY_ERROR)) {
        if ((op != .insert and op != .or_insert) or key.ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
        const inferred = if (map) blk: {
            const v = value orelse return error.UnsupportedConstruct;
            if (v.ty == typeck.TY_ERROR) return error.UnsupportedConstruct;
            break :blk try self.tctx.internMap(
                self.gpa,
                self.collectionArg(self.tctx.types.items(.a)[ty], key.ty),
                self.collectionArg(self.tctx.types.items(.b)[ty], v.ty),
            );
        } else try self.tctx.internSet(self.gpa, key.ty);
        var pending = recv.pending_stride;
        for (self.locals.items) |*local| {
            if (local.kind != .agg_slot or local.slot_a != recv.val or local.ty != ty) continue;
            local.ty = inferred;
            pending = local.pending_stride;
            local.pending_stride = null;
        }
        if (pending) |fixup| switch (fixup) {
            .reserve => |id| self.b.insts.set(id, ssa.Inst.makeConst(.u64, (try self.collectionLayout(inferred)).stride)),
            .clone => return error.UnsupportedConstruct,
        };
        ty = inferred;
    }
    const kt = self.tctx.types.items(.a)[ty];
    const vt = self.tctx.types.items(.b)[ty];
    const layout = try self.collectionLayout(ty);
    const b = &self.b;
    const len = try b.load64(recv.val, 8);
    const one = try b.constU64(1);
    const offset = try b.constU64(layout.value_offset);
    const lookup = try b.createBlock();
    const done = try b.createBlock();
    const result_idx = try self.iteratorCounter();
    const result_slot = try self.iteratorCounter();
    try b.branch(len, lookup, done);
    try enterHashBlock(self, lookup);
    try prepareIndex(self, recv.val, len, kt, layout.stride, false);
    const table = try hashTable(self, recv.val, layout.stride);
    const hash = try keyHash32(self, key, kt);
    const cursor = self.allocVarId();
    try b.writeVar(cursor, b.current_block, try b.bitAnd(hash, table.mask));
    const head = try b.createBlock();
    const check = try b.createBlock();
    const compare = try b.createBlock();
    const matched = try b.createBlock();
    const advance = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const pos = try b.readVar(cursor, head);
    const packed_entry = try b.load64(try b.gep(table.buckets, pos, 8), 0);
    const p1 = try b.lsr(packed_entry, try b.constU64(32));
    try b.branch(p1, check, done);
    try enterHashBlock(self, check);
    const low = try b.bitAnd(packed_entry, try b.constU64(0xffff_ffff));
    try b.branch(try b.cmp(.cmp_eq, low, hash), compare, advance);
    try enterHashBlock(self, compare);
    const candidate = try b.gep(table.data, try b.sub(p1, one), layout.stride);
    const equal = try self.emitGenericEq(try self.emitLoadTyped(candidate, 0, kt), key);
    try b.branch(equal, matched, advance);
    try enterHashBlock(self, matched);
    try b.writeVar(result_idx, matched, p1);
    try b.writeVar(result_slot, matched, pos);
    try b.jump(done);
    try enterHashBlock(self, advance);
    try b.writeVar(cursor, advance, try b.bitAnd(try b.add(pos, one), table.mask));
    try b.jump(head);
    try b.sealBlock(head);
    try enterHashBlock(self, done);
    const hit_p1 = try b.readVar(result_idx, done);
    const hit_slot = try b.readVar(result_slot, done);
    const found = try b.cmp(.cmp_ne, hit_p1, try b.constU64(0));
    const data = try b.load64(recv.val, 0);
    const record = try b.gep(data, try b.sub(hit_p1, one), layout.stride);
    if (op == .entry) {
        const enum_ty = try entryType(self, ty);
        const variant = self.tctx.lookupEnumVariant(enum_ty, try self.ws.interner.intern(self.gpa, "Occupied")) orelse return error.UnsupportedConstruct;
        const payload = variant.payload_tys[0];
        const field = self.tctx.lookupStructFieldByIndex(payload, 1) orelse return error.UnsupportedConstruct;
        const out = try self.emitEnumSlot(enum_ty, 0);
        try b.store64(out, try b.select(.u64, found, try b.constU64(0), one), 0);
        const off = @max(8, self.tctx.layoutOf(payload).@"align");
        try b.store64(out, recv.val, off);
        try self.emitStoreTyped(out, off + field.offset, kt, key);
        return .{ .kind = .agg_ptr, .ty = enum_ty, .val = out };
    }
    if (op == .contains) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = found };
    const slot = try b.gep(record, offset, 1);
    if (op == .index) {
        try self.emitBoundsCheck(found);
        return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, vt, false), .val = slot };
    }
    const entry = op == .or_insert or op == .or_default or op == .or_insert_with;
    const borrow = op == .get or op == .get_mut;
    const result_ty = if (entry or borrow) try self.tctx.internRef(self.gpa, vt, op != .get) else vt;
    // Run occupied-entry callbacks before evaluating an eager or_insert argument.
    var initial = value;
    if (calls.modifier != parser.null_node) {
        const modify = try b.createBlock();
        const next = try b.createBlock();
        try b.branch(found, modify, next);
        b.switchToBlock(modify);
        try b.sealBlock(modify);
        try self.applyEntryModifiers(calls.modifier, .{ .kind = .scalar, .ty = result_ty, .val = slot });
        try b.jump(next);
        b.switchToBlock(next);
        try b.sealBlock(next);
        if (op == .or_insert) initial = try self.lowerExprWithHint(calls.init, vt);
    }
    const result = if (map and !entry) try self.emitOptionNone(try self.tctx.internOption(self.gpa, result_ty)) else null;
    const ptr_var = self.allocVarId();
    if (entry) try b.writeVar(ptr_var, b.current_block, slot);
    const hit = try b.createBlock();
    const miss = try b.createBlock();
    const merge = try b.createBlock();
    try b.branch(found, hit, miss);
    b.switchToBlock(hit);
    try b.sealBlock(hit);
    if (result) |out| {
        try b.store64(out.val, one, 0);
        if (borrow) {
            try b.store64(out.val, slot, 8);
        } else {
            try self.emitStoreTyped(out.val, 8, vt, try self.emitLoadTyped(slot, 0, vt));
        }
    }
    if (op == .insert and map) try self.emitStoreTyped(slot, 0, vt, value orelse return error.UnsupportedConstruct);
    if (op == .remove) {
        const last = try b.sub(len, one);
        const current = try hashTable(self, recv.val, layout.stride);
        _ = try hashCall(self, "__blaze_hash_delete_slot", &.{ current.buckets, current.mask, hit_slot });
        const move = try b.createBlock();
        const removed = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, hit_p1, len), removed, move);
        try enterHashBlock(self, move);
        try self.emitCopyBytes(record, try b.gep(data, last, layout.stride), layout.stride);
        const moved = try keyHash32(self, try self.emitLoadTyped(record, 0, kt), kt);
        _ = try hashCall(self, "__blaze_hash_repoint_slot", &.{ current.buckets, current.mask, moved, len, hit_p1 });
        try b.jump(removed);
        try enterHashBlock(self, removed);
        try b.store64(recv.val, last, 8);
        try b.store64(current.meta, last, 8);
    }
    try b.jump(merge);
    b.switchToBlock(miss);
    try b.sealBlock(miss);
    if (entry or op == .insert) {
        // Stage the record before growth can move the backing allocation.
        const temp = try self.emitEntryAlloca(layout.stride, @max(8, self.tctx.layoutOf(kt).@"align", if (map) self.tctx.layoutOf(vt).@"align" else 1));
        try self.emitStoreTyped(temp, 0, kt, key);
        if (map) {
            const init = switch (op) {
                .or_default => try self.emitDefaultValue(vt),
                .or_insert_with => try self.invokeInlineCallableZero(calls.init, vt),
                .or_insert, .insert => initial orelse return error.UnsupportedConstruct,
                .get, .get_mut, .contains, .index, .remove, .entry => return error.UnsupportedConstruct,
            };
            try self.emitStoreTyped(temp, layout.value_offset, vt, init);
        }
        try prepareIndex(self, recv.val, len, kt, layout.stride, true);
        const current = try hashTable(self, recv.val, layout.stride);
        const dst = try b.gep(current.data, len, layout.stride);
        try self.emitCopyBytes(dst, temp, layout.stride);
        const next = try b.add(len, one);
        try indexRecord(self, current, dst, kt, next);
        try b.store64(recv.val, next, 8);
        try b.store64(current.meta, next, 8);
        if (entry) try b.writeVar(ptr_var, b.current_block, try b.gep(dst, offset, 1));
    }
    try b.jump(merge);
    b.switchToBlock(merge);
    try b.sealBlock(merge);
    if (entry) return .{ .kind = .scalar, .ty = result_ty, .val = try b.readVar(ptr_var, merge) };
    if (result) |out| return out;
    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = if (op == .insert) try b.cmp(.cmp_eq, found, try b.constU64(0)) else found };
}

pub fn ioObject(self: *FnLowerer, cached: *?TypeId, name: []const u8, fields: []const []const u8, values: []const ValueId) !Val {
    if (cached.* == null) {
        var names: [3]SymId = undefined;
        const types: [3]TypeId = @splat(typeck.TY_U64);
        for (fields, 0..) |field, i| names[i] = try self.ws.interner.intern(self.gpa, field);
        const sym = try self.ws.interner.intern(self.gpa, name);
        cached.* = try self.tctx.createAnonStruct(self.gpa, sym, names[0..fields.len], types[0..fields.len]);
    }
    const slot = try self.emitEntryAlloca(@intCast(values.len * 8), 8);
    for (values, 0..) |value, i| try self.b.store64(slot, value, @intCast(i * 8));
    return .{ .kind = .agg_ptr, .ty = cached.*.?, .val = slot };
}

pub fn bytePosition(self: *FnLowerer, bytes: Val, needle: ValueId, reverse: bool) !Val {
    const index = if (reverse)
        try self.b.call(try self.helper(.memrchr), .u64, &.{ bytes.val, needle, bytes.len })
    else
        try self.b.memchr(bytes.val, needle, bytes.len);
    const found = try self.b.cmp(.cmp_ne, index, try self.b.constU64(std.math.maxInt(u64)));
    const slot = try self.emitEntryAlloca(16, 8);
    try self.b.store64(slot, found, 0);
    try self.b.store64(slot, index, 8);
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internOption(self.gpa, typeck.TY_USIZE), .val = slot };
}

pub const ByteScan = enum {
    memchr,
    memchr_iter,
    memchr2,
    memchr3,
    memrchr,
    memrchr2,
    memrchr3,
    likely,
    unlikely,
    fast_utf8_valid_up_to,
    ascii_valid_impl,
    ascii_to_ascii_impl,
    ascii_to_basic_latin_impl,
    basic_latin_to_ascii_impl,

    pub fn arity(op: ByteScan) usize {
        return switch (op) {
            .likely, .unlikely, .fast_utf8_valid_up_to, .ascii_valid_impl => 1,
            .memchr2, .memrchr2 => 3,
            .memchr3, .memrchr3 => 4,
            .memchr, .memchr_iter, .memrchr, .ascii_to_ascii_impl, .ascii_to_basic_latin_impl, .basic_latin_to_ascii_impl => 2,
        };
    }
};

pub fn scanBytes(self: *FnLowerer, op: ByteScan, src: Val, dst: ?Val, needles: []const ValueId) !Val {
    const b = &self.b;
    const ascii = needles.len == 0;
    const reverse = op == .memrchr2 or op == .memrchr3;
    const unit = if (op == .basic_latin_to_ascii_impl) typeck.TY_U16 else typeck.TY_U8;
    const payload = if (ascii) try self.tctx.internTuple(self.gpa, &.{ unit, typeck.TY_USIZE }) else typeck.TY_USIZE;
    const ty = try self.tctx.internOption(self.gpa, payload);
    const slot = try self.emitEntryAlloca(self.tctx.layoutOf(ty).size, 8);
    const one = try b.constU64(1);
    try b.store64(slot, try b.constU64(0), 0);
    const limit = if (dst) |out| try b.select(.u64, try b.cmp(.cmp_ult, out.len, src.len), out.len, src.len) else src.len;
    const cursor = try self.iteratorCounter();
    const head = try b.createBlock();
    const check = try b.createBlock();
    const advance = try b.createBlock();
    const hit = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const step = try b.readVar(cursor, head);
    try b.branch(try b.cmp(.cmp_ult, step, limit), check, done);
    b.switchToBlock(check);
    try b.sealBlock(check);
    const i = if (reverse) try b.sub(try b.sub(limit, one), step) else step;
    const value = try self.emitLoadTyped(try b.gep(src.val, i, self.tctx.layoutOf(unit).size), 0, unit);
    const found = if (ascii) try b.cmp(.cmp_ult, try b.constU64(127), value.val) else blk: {
        var any = try b.cmp(.cmp_eq, value.val, needles[0]);
        for (needles[1..]) |n| any = try b.bitOr(any, try b.cmp(.cmp_eq, value.val, n));
        break :blk any;
    };
    try b.branch(found, hit, advance);
    b.switchToBlock(advance);
    try b.sealBlock(advance);
    if (dst) |out| {
        const target = if (op == .ascii_to_basic_latin_impl) typeck.TY_U16 else typeck.TY_U8;
        try self.emitStoreTyped(try b.gep(out.val, i, self.tctx.layoutOf(target).size), 0, target, value);
    }
    try b.writeVar(cursor, advance, try b.add(step, one));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(hit);
    try b.sealBlock(hit);
    try b.store64(slot, one, 0);
    if (ascii) try self.emitStoreTyped(slot, 8, unit, value);
    try b.store64(slot, i, if (ascii) 16 else 8);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub const OpenField = typeck.TypeContext.OpenField;

pub fn newOpenOptions(self: *FnLowerer) !Val {
    const ty = try self.tctx.internHost(self.gpa, self.ws, .OpenOptions);
    const layout = self.tctx.layoutOf(ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const zero = try self.b.constU64(0);
    for (std.enums.values(OpenField)) |field|
        try self.b.store64(slot, if (field == .mode) try self.b.constU64(0o666) else zero, field.offset());
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn openFile(self: *FnLowerer, arg: NodeIndex, flags: ValueId, mode: ValueId) anyerror!Val {
    const path = try self.coerceToByteSlice(try self.lowerExpr(arg));
    const slot = try self.emitEntryAlloca(16, 8);
    _ = try self.b.call(try self.helper(.file_open), .void, &.{ slot, path.val, path.len, flags, mode });
    const file_ty = try self.tctx.internHost(self.gpa, self.ws, .File);
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, file_ty, try self.tctx.internIoError(self.gpa)), .val = slot };
}

pub fn openOptionsMethod(self: *FnLowerer, options: Val, name: []const u8, arg: NodeIndex) anyerror!?Val {
    const ptr = options.val;
    if (std.meta.stringToEnum(OpenField, name)) |field| {
        const hint: TypeId = switch (field) {
            .read, .write, .append, .truncate, .create, .create_new => typeck.TY_BOOL,
            .mode => typeck.TY_U32,
            .custom_flags => typeck.TY_I32,
        };
        const value = try self.lowerExprWithHint(arg, hint);
        try self.b.store64(ptr, try self.toScalar(value), field.offset());
        return try self.referenceValue(options, true);
    }
    if (!std.mem.eql(u8, name, "open")) return null;

    const zero = try self.b.constU64(0);
    const read = try self.b.load64(ptr, OpenField.read.offset());
    const write = try self.b.load64(ptr, OpenField.write.offset());
    const append = try self.b.load64(ptr, OpenField.append.offset());
    const writable = try self.b.bitOr(write, append);
    const access = try self.b.select(.u64, read, try self.b.constU64(2), try self.b.constU64(1));
    var flags = try self.b.select(.u64, writable, access, zero);
    // Darwin O_APPEND, O_TRUNC, O_CREAT and O_CREAT | O_EXCL.
    inline for (.{ OpenField.append, OpenField.truncate, OpenField.create, OpenField.create_new }, .{ 0x8, 0x400, 0x200, 0xa00 }) |field, mask| {
        const enabled = if (field == .append) append else try self.b.load64(ptr, field.offset());
        flags = try self.b.bitOr(flags, try self.b.select(.u64, enabled, try self.b.constU64(mask), zero));
    }
    flags = try self.b.bitOr(flags, try self.b.load64(ptr, OpenField.custom_flags.offset()));
    return try self.openFile(arg, flags, try self.b.load64(ptr, OpenField.mode.offset()));
}

pub const FileTypeExt = enum(u32) {
    is_fifo = 0o010000,
    is_char_device = 0o020000,
    is_block_device = 0o060000,
    is_socket = 0o140000,
};

pub const FdMethod = enum { as_fd, as_raw_fd, into_raw_fd, try_clone_to_owned };

pub fn isFd(self: *FnLowerer, ty: TypeId) bool {
    return self.tctx.hostType(.OwnedFd) == ty or self.tctx.hostType(.BorrowedFd) == ty or
        self.readableFd(ty) or self.fdWriter(ty);
}

pub fn fdMethodType(self: *FnLowerer, ty: TypeId, method: FdMethod) !?TypeId {
    const owned = self.tctx.hostType(.OwnedFd) == ty;
    const borrowed = self.tctx.hostType(.BorrowedFd) == ty;
    if (!self.isFd(ty)) return null;
    return switch (method) {
        .as_fd => try self.tctx.internHost(self.gpa, self.ws, .BorrowedFd),
        .as_raw_fd => typeck.TY_I32,
        .into_raw_fd => if (owned or self.tctx.hostType(.File) == ty) typeck.TY_I32 else null,
        .try_clone_to_owned => if (borrowed)
            try self.tctx.internResult(self.gpa, try self.tctx.internHost(self.gpa, self.ws, .OwnedFd), try self.tctx.internIoError(self.gpa))
        else
            null,
    };
}

pub fn wrapFd(self: *FnLowerer, ty: TypeId, fd: ValueId) !Val {
    const layout = self.tctx.layoutOf(ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    if (self.tctx.hostType(.File) == ty) {
        try self.b.store64(slot, try self.signExtendFromType(fd, typeck.TY_I32), 0);
    } else {
        try self.b.store32(slot, fd, 0);
    }
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub const PathMutation = enum { create_dir, create_dir_all, remove_file, rename };

pub fn mutatePaths(self: *FnLowerer, op: PathMutation, paths: []const Val) !Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const done = try b.createBlock();
    const rc = self.allocVarId();
    var buffers: [2]ValueId = undefined;
    // Validate both rename operands before invoking the kernel. In particular
    // an embedded NUL must never turn an unlink into deletion of a prefix.
    for (paths, 0..) |path, index| {
        const buf = try self.emitEntryAlloca(1024, 8);
        buffers[index] = buf;
        const init = try b.createBlock();
        const head = try b.createBlock();
        const copy = try b.createBlock();
        const ready = try b.createBlock();
        try b.writeVar(rc, b.current_block, try b.sub(zero, try b.constU64(63))); // ENAMETOOLONG
        try b.branch(try b.cmp(.cmp_ult, path.len, try b.constU64(1024)), init, done);
        b.switchToBlock(init);
        try b.sealBlock(init);
        const cursor = try self.iteratorCounter();
        try b.writeVar(rc, init, try b.sub(zero, try b.constU64(22))); // EINVAL
        const nul = try b.memchr(path.val, zero, path.len);
        try b.branch(try b.cmp(.cmp_ult, nul, path.len), done, head);
        b.switchToBlock(head);
        const i = try b.readVar(cursor, head);
        const dst = try b.gep(buf, i, 1);
        try b.branch(try b.cmp(.cmp_ult, i, path.len), copy, ready);
        b.switchToBlock(copy);
        try b.sealBlock(copy);
        try b.store8(dst, try b.load8(try b.gep(path.val, i, 1), 0), 0);
        try b.writeVar(cursor, copy, try b.add(i, one));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(ready);
        try b.sealBlock(ready);
        try b.store8(dst, zero, 0);
    }
    const path = buffers[0];
    if (op == .create_dir_all) {
        const slash = try b.constU64('/');
        const head = try b.createBlock();
        const mkdir = try b.createBlock();
        const advance = try b.createBlock();
        const cursor = self.allocVarId();
        try b.writeVar(cursor, b.current_block, one);
        try b.writeVar(rc, b.current_block, zero);
        try b.branch(try b.cmp(.cmp_eq, paths[0].len, zero), done, head);
        b.switchToBlock(head);
        const i = try b.readVar(cursor, head);
        const ptr = try b.gep(path, i, 1);
        const ch = try b.load8(ptr, 0);
        const end = try b.cmp(.cmp_eq, ch, zero);
        try b.branch(try b.bitOr(end, try b.cmp(.cmp_eq, ch, slash)), mkdir, advance);
        b.switchToBlock(mkdir);
        try b.sealBlock(mkdir);
        try b.store8(ptr, zero, 0);
        const n = try b.syscall(136, &.{ path, try b.constU64(0o777) });
        try b.store8(ptr, ch, 0);
        const exists = try b.cmp(.cmp_eq, n, try b.sub(zero, try b.constU64(17)));
        const status = try b.select(.u64, exists, zero, n);
        try b.writeVar(rc, mkdir, status);
        try b.branch(try b.bitOr(end, try b.cmp(.cmp_lt, status, zero)), done, advance);
        b.switchToBlock(advance);
        try b.sealBlock(advance);
        try b.writeVar(cursor, advance, try b.add(i, one));
        try b.jump(head);
        try b.sealBlock(head);
    } else {
        const n = switch (op) {
            .create_dir => try b.syscall(136, &.{ path, try b.constU64(0o777) }),
            .remove_file => try b.syscall(10, &.{path}),
            .rename => try b.syscall(128, &.{ path, buffers[1] }),
            .create_dir_all => unreachable,
        };
        try b.writeVar(rc, b.current_block, n);
        try b.jump(done);
    }
    b.switchToBlock(done);
    try b.sealBlock(done);
    const result = try self.tctx.internResult(self.gpa, typeck.TY_VOID, try self.tctx.internIoError(self.gpa));
    return self.fdSyscallResult(result, try b.readVar(rc, done));
}

const SeekOrigin = enum(u64) { Start = 0, Current = 1, End = 2 };
const SeekPosition = struct { offset: ValueId, whence: ValueId };

fn seekPosition(self: *FnLowerer, node: NodeIndex) anyerror!SeekPosition {
    const a = self.ast();
    const b = &self.b;
    if (a.nodes.items(.tag)[node] == .expr_call) {
        const callee = a.nodes.items(.lhs)[node];
        const args = a.callArgs(node);
        if (args.len == 1 and a.nodes.items(.tag)[callee] == .expr_path) {
            const path = self.collectPathSegments(a.nodes.items(.lhs)[callee], a.nodes.items(.rhs)[callee]);
            if (path.len >= 2 and std.mem.eql(u8, self.tokSlice(path.toks[path.len - 2]), "SeekFrom")) {
                const origin = std.meta.stringToEnum(SeekOrigin, self.tokSlice(path.toks[path.len - 1])) orelse return error.UnsupportedConstruct;
                const offset = try self.lowerExprWithHint(args[0], if (origin == .Start) typeck.TY_U64 else typeck.TY_I64);
                return .{ .offset = try self.toScalar(offset), .whence = try b.constU64(@backingInt(origin)) };
            }
        }
    }
    const pos = try self.loadThroughRefs(try self.lowerExpr(node));
    const ctx = self.tctx;
    if (pos.kind != .agg_ptr or ctx.types.items(.tag)[pos.ty] != .enum_ty) return error.UnsupportedConstruct;
    const record = ctx.enums.get(ctx.types.items(.a)[pos.ty]);
    const discr = try b.load64(pos.val, 0);
    // Rust discriminants can differ from Darwin's SEEK_* constants.
    var whence = try b.constU64(0);
    for (record.variant_start..record.variant_start + record.variant_count) |i| {
        const variant = ctx.enum_variants.get(i);
        const origin = std.meta.stringToEnum(SeekOrigin, self.ws.interner.get(variant.name)) orelse return error.UnsupportedConstruct;
        if (variant.payload_len != 1) return error.UnsupportedConstruct;
        if (origin == .Start) continue;
        const matches = try b.cmp(.cmp_eq, discr, try b.constU64(variant.discr));
        whence = try b.select(.u64, matches, try b.constU64(@backingInt(origin)), whence);
    }
    return .{ .offset = try b.load64(pos.val, 8), .whence = whence };
}

// Unresolved endpoint parameters retain their name but lose the type argument.
// Recover it only when the declarations agree on the queue layout.
fn channelParamElement(self: *FnLowerer, endpoint: []const u8, recv_node: NodeIndex) !?TypeId {
    if (self.macro_ast != null or self.item_id == NONE or self.res.items.items(.file_id)[self.item_id] != self.file_id) return null;
    const kind = self.res.items.items(.kind)[self.item_id];
    if (kind != .fn_def and kind != .method_def) return null;
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhs = a.nodes.items(.lhs);
    const rhs = a.nodes.items(.rhs);
    const tokens = self.lexed().tokens.items(.tag);
    const binding = try self.localPathSym(recv_node);
    if (binding == .empty) return null;
    var found: ?TypeId = null;
    for (a.fnInfo(self.res.items.items(.ast_node)[self.item_id]).params) |param| {
        const pat = lhs[param];
        if (pat == parser.null_node or tags[pat] != .pat_ident or !std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[pat]), self.ws.interner.get(binding))) continue;
        var node = rhs[param];
        while (node != parser.null_node and tags[node] == .ty_ref) node = lhs[node];
        if (node == parser.null_node or tags[node] != .ty_path) continue;
        var open = lhs[node];
        const end = rhs[node];
        while (open < end and tokens[open] != .lt) open += 1;
        if (open == lhs[node] or open >= end or !std.mem.eql(u8, self.tokSlice(open - 1), endpoint)) continue;
        var cursor = open + 1;
        const span = typeck.nextGenericArg(tokens, &cursor, end - 1) orelse return null;
        const elem = try self.resolveTypeSpan(span[0], span[1]);
        if (elem == typeck.TY_ERROR or (found != null and found.? != elem)) return null;
        found = elem;
    }
    return found;
}

// Follow a local binding or a destructured field back to its annotation.
fn receiverAnnotation(self: *FnLowerer, recv_node: NodeIndex) !?TypeId {
    if (self.macro_ast != null or recv_node == parser.null_node or self.item_id == NONE or self.res.items.items(.file_id)[self.item_id] != self.file_id) return null;
    const kind = self.res.items.items(.kind)[self.item_id];
    if (kind != .fn_def and kind != .method_def) return null;
    const a = self.ast();
    const body = a.fnInfo(self.res.items.items(.ast_node)[self.item_id]).body;
    if (body == parser.null_node) return null;
    const tags = a.nodes.items(.tag);
    const main = a.nodes.items(.main_tok);
    const lhs = a.nodes.items(.lhs);
    const rhs = a.nodes.items(.rhs);
    const tokens = self.lexed().tokens.items(.tag);
    var source = recv_node;
    var annotation = parser.null_node;
    if (tags[source] == .expr_path) {
        const name = self.tokSlice(main[source]);
        var i = source;
        while (i > 0) {
            i -= 1;
            if (main[i] <= main[body]) continue;
            const pat = switch (tags[i]) {
                .stmt_let => a.letInfo(i).pat,
                .expr_let_cond => lhs[i],
                else => continue,
            };
            if (pat == parser.null_node) continue;
            const binding = if (tags[pat] == .pat_tuple_struct and rhs[pat] == lhs[pat] + 1) a.extra_data.items[lhs[pat]] else pat;
            if (tags[binding] != .pat_ident or !std.mem.eql(u8, name, self.tokSlice(main[binding]))) continue;
            if (tags[i] == .stmt_let) annotation = a.letInfo(i).ty;
            source = rhs[i];
            break;
        }
    }
    if (annotation == parser.null_node) {
        while (source != parser.null_node and tags[source] == .expr_unary) source = lhs[source];
        if (source == parser.null_node or tags[source] != .expr_field) return null;
        const local = self.lookupLocal(try self.localPathSym(lhs[source])) orelse return null;
        const owner = self.tctx.structNameSym(self.tctx.derefAll(local.ty)) orelse return null;
        for (tags, 0..) |tag, i| {
            if (tag != .item_struct or !std.mem.eql(u8, self.tokSlice(main[i] + 1), self.ws.interner.get(owner))) continue;
            for (a.extra_data.items[lhs[i]..rhs[i]]) |field| {
                if (std.mem.eql(u8, self.tokSlice(main[field]), self.tokSlice(main[source]))) annotation = rhs[field];
            }
        }
    }
    var node = annotation;
    while (node != parser.null_node and tags[node] == .ty_ref) node = a.nodes.items(.lhs)[node];
    if (node == parser.null_node or tags[node] != .ty_path) return null;
    var open = a.nodes.items(.lhs)[node] + 1;
    const end = a.nodes.items(.rhs)[node];
    while (open < end) : (open += 1) {
        if (tokens[open] != .lt or !std.mem.eql(u8, self.tokSlice(open - 1), "Receiver")) continue;
        var close = open + 1;
        var depth: usize = 1;
        while (close < end) : (close += 1) {
            switch (tokens[close]) {
                .lt => depth += 1,
                .gt => depth -= 1,
                .shr => depth -|= 2,
                else => {},
            }
            if (depth == 0) break;
        }
        if (close >= end) return null;
        return try self.resolveTypeSpan(open + 1, close);
    }
    return null;
}

// The fourth queue word starts at zero (one sender, live receiver).
// Bit zero marks receiver drop. The upper bits count extra senders,
// wrapping to all ones when the final sender drops.
pub const ChannelState = struct {
    pub const offset = 24;
    pub const receiver_closed = 1;
    pub const sender_step = 2;
    pub const disconnected = std.math.maxInt(u64) - 1;
};

// Darwin pthread mutex and condition occupy the first 64 and 48 bytes.
const ChannelCtrl = struct {
    const cond = 64;
    const data = 112;
    const head = 120;
    const len = 128;
    const cap = 136;

    fn invoke(self: *FnLowerer, name: []const u8, args: []const ValueId) !void {
        const b = &self.b;
        const sym = try self.out.module.internExternSym(self.gpa, name);
        const unfair = std.mem.startsWith(u8, name, "os_unfair_lock_");
        const rc = try b.callIndirect(try b.externAddr(sym), if (unfair) .void else .u32, args);
        if (unfair) return;
        const ok = try b.cmp(.cmp_eq, rc, try b.constU64(0));
        if (std.mem.eql(u8, name, "pthread_cond_timedwait")) {
            const expired = try b.cmp(.cmp_eq, rc, try b.constU64(60)); // Darwin ETIMEDOUT
            try self.emitBoundsCheck(try b.bitOr(ok, expired));
        } else try self.emitBoundsCheck(ok);
    }

    fn lock(self: *FnLowerer, queue: ValueId) !ValueId {
        const b = &self.b;
        const slow = try b.createBlock();
        const init = try b.createBlock();
        const release = try b.createBlock();
        const ready = try b.createBlock();
        try b.branch(try b.load64(queue, 0), ready, slow);
        b.switchToBlock(slow);
        try b.sealBlock(slow);
        const guard = try b.globalAddr(runtime_helpers.MPSC_INIT_LOCK_OFF);
        try invoke(self, "os_unfair_lock_lock", &.{guard});
        try b.branch(try b.load64(queue, 0), release, init);
        b.switchToBlock(init);
        try b.sealBlock(init);
        const ptr = try b.call(try self.helper(.box_alloc), .ptr, &.{try b.constU64(160)});
        const zero = try b.constU64(0);
        try invoke(self, "pthread_mutex_init", &.{ ptr, zero });
        try invoke(self, "pthread_cond_init", &.{ try b.gep(ptr, try b.constU64(cond), 1), zero });
        inline for (.{ data, head, len, cap }) |off| try b.store64(ptr, zero, off);
        // Publish the initialized mutex before another thread can observe its address.
        _ = try b.callIndirect(try b.externAddr(try self.out.module.internExternSym(self.gpa, "OSMemoryBarrier")), .void, &.{});
        try b.store64(queue, ptr, 0);
        try b.jump(release);
        b.switchToBlock(release);
        try b.sealBlock(release);
        try invoke(self, "os_unfair_lock_unlock", &.{guard});
        try b.jump(ready);
        b.switchToBlock(ready);
        try b.sealBlock(ready);
        const ctrl = try b.load64(queue, 0);
        try invoke(self, "pthread_mutex_lock", &.{ctrl});
        return ctrl;
    }

    fn unlock(self: *FnLowerer, ctrl: ValueId) !void {
        try invoke(self, "pthread_mutex_unlock", &.{ctrl});
    }

    fn push(self: *FnLowerer, ctrl: ValueId, value: Val) !void {
        const b = &self.b;
        const count = try b.load64(ctrl, len);
        const one = try b.constU64(1);
        const stride = self.tctx.layoutOf(value.ty).size;
        if (stride != 0) {
            const grow = try b.createBlock();
            const put = try b.createBlock();
            const capacity = try b.load64(ctrl, cap);
            try b.branch(try b.cmp(.cmp_eq, count, capacity), grow, put);
            b.switchToBlock(grow);
            try b.sealBlock(grow);
            const width = try b.constU64(stride);
            try self.emitBoundsCheck(try b.cmp(.cmp_ule, capacity, try b.constU64(@as(u64, std.math.maxInt(i64)) / 2 / stride)));
            const size = try b.select(.u64, capacity, try b.add(capacity, capacity), try b.constU64(16));
            const buf = try b.call(try self.helper(.box_alloc), .ptr, &.{try b.mul(size, width)});
            const old = try b.load64(ctrl, data);
            const start = try b.load64(ctrl, head);
            const first = try b.sub(count, start);
            try self.moveBytes(buf, try b.gep(old, start, stride), try b.mul(first, width), null);
            try self.moveBytes(try b.gep(buf, first, stride), old, try b.mul(start, width), null);
            _ = try b.call(try self.helper(.box_free), .void, &.{old});
            try b.store64(ctrl, buf, data);
            try b.store64(ctrl, try b.constU64(0), head);
            try b.store64(ctrl, size, cap);
            try b.jump(put);
            b.switchToBlock(put);
            try b.sealBlock(put);
            const mask = try b.sub(try b.load64(ctrl, cap), one);
            const tail = try b.bitAnd(try b.add(try b.load64(ctrl, head), count), mask);
            try self.emitStoreTyped(try b.gep(try b.load64(ctrl, data), tail, stride), 0, value.ty, value);
        }
        try b.store64(ctrl, try b.add(count, one), len);
        try invoke(self, "pthread_cond_signal", &.{try b.gep(ctrl, try b.constU64(cond), 1)});
    }

    fn realtime(self: *FnLowerer, ts: ValueId) !ValueId {
        const b = &self.b;
        try invoke(self, "clock_gettime", &.{ try b.constU64(0), ts });
        return b.add(try b.mul(try b.load64(ts, 0), try b.constU64(std.time.ns_per_s)), try b.load64(ts, 8));
    }

    const Mode = enum { poll, blocking, timed, iterator };

    fn receive(self: *FnLowerer, queue: ValueId, slot: ValueId, elem: TypeId, mode: Mode, duration: ?ValueId) !void {
        const b = &self.b;
        const ctrl = try lock(self, queue);
        const zero = try b.constU64(0);
        const one = try b.constU64(1);
        const ts = if (mode == .poll) NONE else try self.emitEntryAlloca(16, 8);
        const deadline = if (duration) |ns| blk: {
            const now = try realtime(self, ts);
            const sum = try b.add(now, ns);
            break :blk try b.select(.u64, try b.cmp(.cmp_ult, sum, now), try b.constU64(std.math.maxInt(u64)), sum);
        } else null;
        const check = try b.createBlock();
        const take = try b.createBlock();
        const empty = try b.createBlock();
        const failed = try b.createBlock();
        const done = try b.createBlock();
        try b.jump(check);
        b.switchToBlock(check);
        const count = try b.load64(ctrl, len);
        try b.branch(count, take, empty);
        b.switchToBlock(empty);
        try b.sealBlock(empty);
        const disconnected = try b.cmp(.cmp_eq, try b.load64(queue, ChannelState.offset), try b.constU64(ChannelState.disconnected));
        if (mode == .poll) {
            try b.jump(failed);
        } else {
            const wait = try b.createBlock();
            try b.branch(disconnected, failed, wait);
            b.switchToBlock(wait);
            try b.sealBlock(wait);
            const now = try realtime(self, ts);
            // Drop updates the sender count without signaling the condition.
            var until = try b.add(now, try b.constU64(2 * std.time.ns_per_ms));
            if (deadline) |limit| {
                const pending = try b.createBlock();
                try b.branch(try b.cmp(.cmp_ult, now, limit), pending, failed);
                b.switchToBlock(pending);
                try b.sealBlock(pending);
                until = try b.select(.u64, try b.cmp(.cmp_ult, limit, until), limit, until);
            }
            const second = try b.constU64(std.time.ns_per_s);
            try b.store64(ts, try b.udiv(until, second), 0);
            try b.store64(ts, try b.urem(until, second), 8);
            try invoke(self, "pthread_cond_timedwait", &.{ try b.gep(ctrl, try b.constU64(cond), 1), ctrl, ts });
            try b.jump(check);
        }
        try b.sealBlock(check);
        b.switchToBlock(failed);
        try b.sealBlock(failed);
        try b.store64(slot, if (mode == .iterator) zero else one, 0);
        if (mode == .poll or mode == .timed) try b.store64(slot, disconnected, 8);
        try b.jump(done);
        b.switchToBlock(take);
        try b.sealBlock(take);
        try b.store64(slot, if (mode == .iterator) one else zero, 0);
        const stride = self.tctx.layoutOf(elem).size;
        if (stride != 0) {
            const start = try b.load64(ctrl, head);
            const src = try b.gep(try b.load64(ctrl, data), start, stride);
            try self.emitStoreTyped(slot, 8, elem, try self.emitLoadTyped(src, 0, elem));
            const mask = try b.sub(try b.load64(ctrl, cap), one);
            try b.store64(ctrl, try b.bitAnd(try b.add(start, one), mask), head);
        }
        try b.store64(ctrl, try b.sub(count, one), len);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        try unlock(self, ctrl);
    }

    fn iterator(self: *FnLowerer, queue: ValueId, elem: TypeId) !Val {
        const name = "__blaze_channel_next";
        const id = try appendRuntimeHelper(self.gpa, self.out, .{ .name = name }, 2, .void);
        var child = try self.helperBody(id, self.self_ty, name, &.{ .ptr, .ptr });
        defer child.deinit();
        const dest = try child.b.param(0);
        const source = try child.b.param(1);
        child.b.switchToBlock(child.body_entry);
        try receive(&child, source, dest, elem, .iterator, null);
        _ = try child.finishHelperBody(id, null);
        const offset = try self.out.module.addVtable(self.gpa, &.{id});
        const trait = try self.tctx.internDynTrait(self.gpa, try self.ws.interner.intern(self.gpa, "Iterator"), elem);
        return .{ .kind = .dyn_obj, .ty = try self.tctx.internBox(self.gpa, trait), .val = queue, .len = try self.b.strPtr(offset, 4) };
    }
};

pub fn mpscMethod(self: *FnLowerer, recv: Val, ty: TypeId, name: []const u8, args: []const NodeIndex, hint_ty: TypeId, recv_node: NodeIndex) anyerror!?Val {
    if (ty >= self.tctx.types.len) return null;
    const sym: SymId = if (self.tctx.types.items(.tag)[ty] == .generic_param)
        @fromBackingInt(@intCast(self.tctx.types.items(.a)[ty]))
    else
        self.tctx.structNameSym(ty) orelse return null;
    var owner = self.ws.interner.get(sym);
    for ([_][]const u8{ "$mpsc::", "mpsc::", "std::sync::mpsc::" }) |prefix| {
        if (std.mem.startsWith(u8, owner, prefix)) {
            owner = owner[prefix.len..];
            break;
        }
    }
    const sender = std.mem.eql(u8, owner, "Sender");
    if (!sender and !std.mem.eql(u8, owner, "Receiver")) return null;
    const timeout = std.mem.eql(u8, name, "recv_timeout");
    const poll = std.mem.eql(u8, name, "try_recv");
    if (sender) {
        if (!(args.len == 0 and std.mem.eql(u8, name, "clone")) and !(args.len == 1 and std.mem.eql(u8, name, "send"))) return null;
    } else if (timeout) {
        if (args.len != 1) return null;
    } else if (args.len != 0 or !(poll or std.mem.eql(u8, name, "recv") or std.mem.eql(u8, name, "iter"))) return null;

    const lowerArgument = @import("call.zig").lowerArgument;
    var sent: ?Val = null;
    const elem = blk: {
        if (self.tctx.nominalSubst(ty)) |subst| {
            if (subst.len == 1 and subst.args[0] != typeck.TY_ERROR) break :blk subst.args[0];
        }
        if (self.tctx.lookupStructFieldByIndex(ty, 0)) |field| {
            const inner = self.tctx.derefAll(field.ty);
            if (self.tctx.types.items(.tag)[inner] == .vec_ty and self.bufferElem(inner) != typeck.TY_ERROR) break :blk self.bufferElem(inner);
        }
        if (try channelParamElement(self, owner, recv_node)) |elem_ty| break :blk elem_ty;
        if (sender and args.len == 1) {
            sent = try lowerArgument(self, args[0], typeck.TY_ERROR) orelse return try self.poisonVal();
            break :blk sent.?.ty;
        }
        if (!sender and hint_ty < self.tctx.types.len) switch (self.tctx.types.items(.tag)[hint_ty]) {
            .result_ty, .option_ty => if (self.tctx.types.items(.a)[hint_ty] != typeck.TY_ERROR) break :blk self.tctx.types.items(.a)[hint_ty],
            else => {},
        };
        break :blk if (sender) typeck.TY_ERROR else try receiverAnnotation(self, recv_node) orelse typeck.TY_ERROR;
    };
    const b = &self.b;
    const end = try self.loadThroughRefs(recv);
    const queue = if (end.kind == .scalar) end.val else try b.load64(end.val, 0);
    if (sender and args.len == 0) {
        const ctrl = try ChannelCtrl.lock(self, queue);
        const state = try b.load64(queue, ChannelState.offset);
        try b.store64(queue, try b.add(state, try b.constU64(ChannelState.sender_step)), ChannelState.offset);
        try ChannelCtrl.unlock(self, ctrl);
        if (end.kind == .scalar) return end;
        const copy = try self.emitEntryAlloca(8, 8);
        try b.store64(copy, queue, 0);
        return .{ .kind = .agg_ptr, .ty = ty, .val = copy };
    }
    if (sender) {
        const value = sent orelse (try lowerArgument(self, args[0], elem) orelse return try self.poisonVal());
        if (value.ty != elem) return error.UnsupportedConstruct;
        const err = try self.tctx.createAnonStruct(self.gpa, try self.ws.interner.intern(self.gpa, "$mpsc::SendError"), &.{.empty}, &.{elem});
        const result_ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, err);
        const result = try self.emitResultOk(.{ .kind = .void_val, .ty = typeck.TY_VOID }, result_ty);
        const ctrl = try ChannelCtrl.lock(self, queue);
        const push = try b.createBlock();
        const closed = try b.createBlock();
        const done = try b.createBlock();
        const state = try b.load64(queue, ChannelState.offset);
        try b.branch(try b.bitAnd(state, try b.constU64(ChannelState.receiver_closed)), closed, push);
        b.switchToBlock(closed);
        try b.sealBlock(closed);
        try b.store64(result.val, try b.constU64(1), 0);
        try self.emitStoreTyped(result.val, 8, elem, value);
        try b.jump(done);
        b.switchToBlock(push);
        try b.sealBlock(push);
        try ChannelCtrl.push(self, ctrl, value);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        try ChannelCtrl.unlock(self, ctrl);
        return result;
    }
    if (std.mem.eql(u8, name, "iter")) return try ChannelCtrl.iterator(self, queue, elem);
    const ns = if (timeout) blk: {
        const duration = try lowerArgument(self, args[0], typeck.TY_DURATION) orelse return try self.poisonVal();
        if (duration.ty != typeck.TY_DURATION) return error.UnsupportedConstruct;
        break :blk duration.val;
    } else null;
    const err_name: []const u8 = if (timeout) "RecvTimeoutError" else if (poll) "TryRecvError" else "RecvError";
    const err_sym = try self.ws.interner.intern(self.gpa, err_name);
    const err_ty = if (poll or timeout)
        try self.tctx.createAnonStruct(self.gpa, err_sym, &.{.empty}, &.{typeck.TY_U64})
    else
        try self.tctx.createAnonStruct(self.gpa, err_sym, &.{}, &.{});
    const result_ty = try self.tctx.internResult(self.gpa, elem, err_ty);
    const layout = self.tctx.layoutOf(result_ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    try ChannelCtrl.receive(self, queue, slot, elem, if (timeout) .timed else if (poll) .poll else .blocking, ns);
    return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
}

pub fn fsMethod(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    if (try mpscMethod(self, recv, self.tctx.derefAll(recv.ty), name, args, typeck.TY_ERROR, parser.null_node)) |v| return v;
    if (try netMethod(self, recv, name, args)) |v| return v;
    if (try systemTimeMethod(self, recv, name, args)) |v| return v;
    const ty = self.tctx.derefAll(recv.ty);
    if (ty >= self.tctx.types.len) return null;
    if (self.tctx.hostType(.OpenOptions) == ty and args.len == 1)
        return self.openOptionsMethod(try self.loadThroughRefs(recv), name, args[0]);
    if (ty == self.tctx.path_component and args.len == 0 and std.mem.eql(u8, name, "as_os_str")) {
        const item = try self.loadThroughRefs(recv);
        return try self.emitLoadTyped(item.val, 8, try self.tctx.internRef(self.gpa, typeck.TY_STR, false));
    }
    const tag = self.tctx.types.items(.tag)[ty];
    if (self.tctx.hostType(.File) == ty and args.len == 1 and std.mem.eql(u8, name, "seek")) {
        const pos = try seekPosition(self, args[0]);
        const fd = try self.b.load64((try self.loadThroughRefs(recv)).val, 0);
        const rc = try self.b.syscall(199, &.{ fd, pos.offset, pos.whence });
        const result = try self.tctx.internResult(self.gpa, typeck.TY_U64, try self.tctx.internIoError(self.gpa));
        return try self.fdSyscallResult(result, rc);
    }
    const dir = std.mem.eql(u8, name, "is_dir");
    const file = std.mem.eql(u8, name, "is_file");
    if (args.len == 0) {
        if (std.meta.stringToEnum(FdMethod, name)) |method| {
            const result = try self.fdMethodType(ty, method) orelse return null;
            const handle = try self.loadThroughRefs(recv);
            const raw = try self.emitLoadTyped(handle.val, 0, typeck.TY_I32);
            switch (method) {
                .as_raw_fd, .into_raw_fd => return raw,
                .as_fd => return try self.wrapFd(result, raw.val),
                .try_clone_to_owned => return try self.fdSyscallResult(result, try runtime_helpers.cloneFd(&self.b, raw.val)),
            }
        }
        if (tag == .read_dir_ty and std.mem.eql(u8, name, "next")) return try self.readDirNext(recv);
        if (self.tctx.hostType(.File) == ty) {
            if (std.mem.eql(u8, name, "metadata"))
                return try self.fsQuery(try self.loadThroughRefs(recv), .file_metadata);
            const FileOp = enum { lock, lock_shared, try_lock, try_lock_shared, unlock, sync_data, sync_all, try_clone };
            const op = std.meta.stringToEnum(FileOp, name) orelse return null;
            const b = &self.b;
            const fd = try b.load64((try self.loadThroughRefs(recv)).val, 0);
            const result = try self.tctx.internResult(self.gpa, if (op == .try_clone) ty else typeck.TY_VOID, try self.tctx.internIoError(self.gpa));
            // Darwin flock flags. A cloned fd occupies the complete File payload.
            const flags: u64 = switch (op) {
                .try_clone => return try self.fdSyscallResult(result, try runtime_helpers.cloneFd(b, fd)),
                .sync_data => return try self.fdSyscallResult(result, try b.syscall(187, &.{fd})),
                .sync_all => return try self.fdSyscallResult(result, try b.syscall(95, &.{fd})),
                .lock_shared => 1,
                .lock => 2,
                .try_lock_shared => 1 | 4,
                .try_lock => 2 | 4,
                .unlock => 8,
            };
            const attempt = try b.createBlock();
            const done = try b.createBlock();
            try b.jump(attempt);
            b.switchToBlock(attempt);
            const rc = try b.syscall(131, &.{ fd, try b.constU64(flags) });
            const eintr = try b.sub(try b.constU64(0), try b.constU64(interrupted_code));
            try b.branch(try b.cmp(.cmp_eq, rc, eintr), attempt, done);
            try b.sealBlock(attempt);
            b.switchToBlock(done);
            try b.sealBlock(done);
            return try self.fdSyscallResult(result, rc);
        }
        if (tag == .metadata_ty) {
            const metadata = try self.loadThroughRefs(recv);
            const symlink = std.mem.eql(u8, name, "is_symlink");
            if (dir or file or symlink) return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.pathMode(try self.b.load64(metadata.val, 0), if (symlink) 0o120000 else if (dir) 0o040000 else 0o100000) };
            if (self.tctx.types.items(.a)[ty] != 0) {
                const kind = std.meta.stringToEnum(FileTypeExt, name) orelse return null;
                return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.pathMode(try self.b.load64(metadata.val, 0), @backingInt(kind)) };
            }
            if (std.meta.stringToEnum(typeck.MetadataField, name)) |field|
                return try self.emitLoadTyped(metadata.val, @backingInt(field), field.ty());
            if (std.mem.eql(u8, name, "file_type")) return try self.emitLoadTyped(metadata.val, 0, try self.tctx.internFileType(self.gpa));
            if (std.mem.eql(u8, name, "len")) return Val{ .kind = .scalar, .ty = typeck.TY_U64, .val = try self.b.load64(metadata.val, 8) };
            if (std.meta.stringToEnum(runtime_helpers.MetadataTime, name)) |field| {
                const time_ty = try self.tctx.internSystemTime(self.gpa);
                const time = try self.emitLoadTyped(metadata.val, @backingInt(field), time_ty);
                return try self.emitResultOk(time, try self.tctx.internResult(self.gpa, time_ty, try self.tctx.internIoError(self.gpa)));
            }
        }
        if (tag == .dir_entry_ty) {
            const entry = try self.loadThroughRefs(recv);
            if (std.mem.eql(u8, name, "ino")) return try self.emitLoadTyped(entry.val, 40, typeck.TY_U64);
            const string = try self.pathBufType();
            var path = try self.coerceToByteSlice(.{ .kind = .agg_ptr, .ty = string, .val = entry.val });
            if (std.mem.eql(u8, name, "metadata")) return try self.fsQuery(path, .fs_symlink_metadata);
            if (std.mem.eql(u8, name, "path")) return try self.copyBuffer(string, path);
            if (std.mem.eql(u8, name, "file_name")) {
                const start = try self.b.load64(entry.val, 24);
                path.val = try self.b.gep(path.val, start, 1);
                path.len = try self.b.sub(path.len, start);
                const os = try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "OsString"));
                return try self.copyBuffer(os, path);
            }
            if (std.mem.eql(u8, name, "file_type")) {
                const meta = try self.tctx.internFileType(self.gpa);
                const slot = try self.emitEntryAlloca(8, 8);
                const dtype = try self.b.load64(entry.val, 32);
                try self.b.store64(slot, try self.b.shl(dtype, try self.b.constU64(12)), 0);
                return try self.emitResultOk(.{ .kind = .agg_ptr, .ty = meta, .val = slot }, try self.tctx.internResult(self.gpa, meta, try self.tctx.internIoError(self.gpa)));
            }
        }
    }
    if (tag != .string_ty and ty != typeck.TY_STR) return null;
    if (try self.pathSequence(recv, name, args)) |result| return result;
    const eq = std.mem.eql;
    const owned = tag == .string_ty and ty == try self.pathBufType();
    if (args.len == 0 and eq(u8, name, "ancestors") and (owned or self.tctx.isPathRef(recv.ty))) {
        const path = try self.borrowedPath(recv);
        // A relative path yields the empty path before exhaustion.
        const has_more = self.allocVarId();
        const length = self.allocVarId();
        try self.b.writeVar(has_more, self.b.current_block, try self.b.constU64(1));
        try self.b.writeVar(length, self.b.current_block, path.len);
        return try self.iteratorHandle(.{ .source = path, .builtin = .path_ancestors, .index = has_more, .end = length });
    }
    if (owned and args.len == 1 and eq(u8, name, "push")) {
        try self.pathPush(.{ .kind = .agg_ptr, .ty = ty, .val = recv.val }, try self.lowerExpr(args[0]));
        return Val{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    const change_ext = eq(u8, name, "with_extension");
    if (args.len == 1 and (eq(u8, name, "with_file_name") or change_ext)) {
        const arg = try self.borrowedPath(try self.lowerExpr(args[0]));
        const dest = try self.copyBuffer(try self.pathBufType(), recv);
        try self.replacePathPart(dest, arg, change_ext);
        return dest;
    }
    if (args.len == 1 and eq(u8, name, "join")) {
        const dest = try self.copyBuffer(try self.pathBufType(), recv);
        try self.pathPush(dest, try self.lowerExpr(args[0]));
        return dest;
    }
    if (args.len != 0) return null;
    const exists = std.mem.eql(u8, name, "exists");
    if (eq(u8, name, "to_path_buf")) return try self.copyBuffer(try self.pathBufType(), recv);
    const move_path = eq(u8, name, "into_os_string");
    if (move_path or eq(u8, name, "to_os_string")) {
        const os = try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "OsString"));
        if (move_path and owned and recv.ty == ty) return Val{ .kind = .agg_ptr, .ty = os, .val = recv.val };
        return try self.copyBuffer(os, recv);
    }
    const relative = eq(u8, name, "is_relative");
    if (relative or eq(u8, name, "has_root") or eq(u8, name, "is_absolute")) {
        const bytes = try self.borrowedPath(recv);
        const first = try self.b.memchr(bytes.val, try self.b.constU64('/'), bytes.len);
        return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(if (relative) .cmp_ne else .cmp_eq, first, try self.b.constU64(0)) };
    }
    if (eq(u8, name, "try_exists")) {
        const result = try self.fsQuery(try self.borrowedPath(recv), .fs_metadata);
        const b = &self.b;
        const zero = try b.constU64(0);
        const ok = try b.cmp(.cmp_eq, try b.load64(result.val, 0), zero);
        const code = try b.load64(result.val, 8);
        const missing = try b.bitOr(try b.cmp(.cmp_eq, code, try b.constU64(2)), try b.cmp(.cmp_eq, code, try b.constU64(20)));
        // Reuse the larger metadata result slot, preserving other errors.
        const failed = try b.cmp(.cmp_eq, try b.bitOr(ok, missing), zero);
        try b.store64(result.val, failed, 0);
        try b.store64(result.val, try b.select(.u64, failed, code, ok), 8);
        const result_ty = try self.tctx.internResult(self.gpa, typeck.TY_BOOL, try self.tctx.internIoError(self.gpa));
        return Val{ .kind = .agg_ptr, .ty = result_ty, .val = result.val };
    }
    if (eq(u8, name, "as_path")) return try self.borrowedPath(recv);
    if (eq(u8, name, "metadata")) return try self.fsQuery(try self.borrowedPath(recv), .fs_metadata);
    if (eq(u8, name, "symlink_metadata")) return try self.fsQuery(try self.borrowedPath(recv), .fs_symlink_metadata);
    if (eq(u8, name, "canonicalize")) return try self.fsQuery(try self.borrowedPath(recv), .fs_canonicalize);
    const extension = std.mem.eql(u8, name, "extension");
    const component = extension or eq(u8, name, "file_stem") or eq(u8, name, "parent") or (owned and eq(u8, name, "pop")) or std.mem.eql(u8, name, "file_name");
    const to_str = std.mem.eql(u8, name, "to_str");
    if (!(dir or file or exists or component or to_str or eq(u8, name, "as_os_str") or
        std.mem.eql(u8, name, "display") or std.mem.eql(u8, name, "to_string_lossy"))) return null;
    var path = try self.coerceToByteSlice(recv);
    path.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
    if (component) {
        if (eq(u8, name, "parent")) path.ty = try self.tctx.internPathRef(self.gpa, false);
        return try self.pathComponent(path, name, recv.val);
    }
    if (std.mem.eql(u8, name, "to_string_lossy")) return try self.lossyUtf8(path);
    if (to_str) {
        const opt = try self.emitOptionSome(path, typeck.TY_ERROR);
        const valid = try self.b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ path.val, path.len });
        try self.b.store64(opt.val, valid, 0);
        return opt;
    }
    if (dir or file or exists) {
        const result = try self.fsQuery(path, .fs_metadata);
        const ok = try self.b.cmp(.cmp_eq, try self.b.load64(result.val, 0), try self.b.constU64(0));
        const yes = if (exists) ok else try self.b.bitAnd(ok, try self.pathMode(try self.b.load64(result.val, 8), if (dir) 0o040000 else 0o100000));
        return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = yes };
    }
    return path;
}

pub fn pathBufType(self: *FnLowerer) !TypeId {
    return self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "PathBuf"));
}

// Unix absolute is lexical. Only the relative branch queries the filesystem.
pub fn absolutePath(self: *FnLowerer, input: Val) anyerror!Val {
    const path = try self.borrowedPath(try self.loadThroughRefs(input));
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const two = try b.constU64(2);
    const slash = try b.constU64('/');
    const buf_ty = try self.pathBufType();
    const ty = try self.tctx.internResult(self.gpa, buf_ty, try self.tctx.internIoError(self.gpa));
    const layout = self.tctx.layoutOf(ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const buf = Val{ .kind = .agg_ptr, .ty = buf_ty, .val = try b.gep(slot, try b.constU64(8), 1) };
    const empty = try b.createBlock();
    const inspect = try b.createBlock();
    const rooted = try b.createBlock();
    const relative = try b.createBlock();
    const scan = try b.createBlock();
    const component = try b.createBlock();
    const append = try b.createBlock();
    const tail = try b.createBlock();
    const trailing = try b.createBlock();
    const done = try b.createBlock();
    const cursor = self.allocVarId();
    try b.branch(try b.cmp(.cmp_eq, path.len, zero), empty, inspect);
    b.switchToBlock(empty);
    try b.sealBlock(empty);
    try b.store64(slot, one, 0);
    try b.store64(slot, try b.constU64(22), 8); // EINVAL
    try b.jump(done);
    b.switchToBlock(inspect);
    try b.sealBlock(inspect);
    try b.branch(try b.cmp(.cmp_eq, try b.load8(path.val, 0), slash), rooted, relative);
    b.switchToBlock(relative);
    try b.sealBlock(relative);
    const cwd = try self.literalBytes(".", typeck.TY_SLICE_U8);
    _ = try b.call(try self.helper(.fs_canonicalize), .void, &.{ slot, cwd.val, cwd.len });
    try b.writeVar(cursor, relative, zero);
    try b.branch(try b.cmp(.cmp_eq, try b.load64(slot, 0), zero), scan, done);
    b.switchToBlock(rooted);
    try b.sealBlock(rooted);
    // POSIX preserves exactly two leading slashes. Clamp short reads to byte zero.
    const has_second = try b.cmp(.cmp_ult, one, path.len);
    const has_third = try b.cmp(.cmp_ult, two, path.len);
    const second = try b.load8(try b.gep(path.val, try b.select(.u64, has_second, one, zero), 1), 0);
    const third = try b.load8(try b.gep(path.val, try b.select(.u64, has_third, two, zero), 1), 0);
    const double = try b.bitAnd(has_second, try b.cmp(.cmp_eq, second, slash));
    const triple = try b.bitAnd(has_third, try b.cmp(.cmp_eq, third, slash));
    const root_len = try b.select(.u64, try b.bitAnd(double, try b.cmp(.cmp_eq, triple, zero)), two, one);
    inline for (.{ 0, 8, 16, 24 }) |off| try b.store64(slot, zero, off);
    try self.extendVec(buf, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = path.val, .len = root_len });
    try b.writeVar(cursor, b.current_block, root_len);
    try b.jump(scan);
    b.switchToBlock(scan);
    const part = try self.nextPathPart(path, cursor, false);
    try b.branch(try b.cmp(.cmp_eq, part.len, zero), tail, component);
    b.switchToBlock(component);
    try b.sealBlock(component);
    // Components retains an initial dot. Drop it here but keep every "..".
    const dot = try b.cmp(.cmp_eq, try b.load8(part.val, 0), try b.constU64('.'));
    try b.branch(try b.bitAnd(dot, try b.cmp(.cmp_eq, part.len, one)), scan, append);
    b.switchToBlock(append);
    try b.sealBlock(append);
    try self.pathPush(buf, part);
    try b.jump(scan);
    try b.sealBlock(scan);
    b.switchToBlock(tail);
    try b.sealBlock(tail);
    const last = try b.gep(path.val, try b.sub(path.len, one), 1);
    try b.branch(try b.cmp(.cmp_eq, try b.load8(last, 0), slash), trailing, done);
    b.switchToBlock(trailing);
    try b.sealBlock(trailing);
    try self.pathPush(buf, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = path.val, .len = zero });
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn pathPush(self: *FnLowerer, dest: Val, other: Val) !void {
    const part = try self.coerceToByteSlice(other);
    const zero = try self.b.constU64(0);
    const one = try self.b.constU64(1);
    const slash = try self.b.constU64('/');
    const first = try self.b.createBlock();
    const replace = try self.b.createBlock();
    const relative = try self.b.createBlock();
    const last = try self.b.createBlock();
    const add_sep = try self.b.createBlock();
    const append = try self.b.createBlock();
    try self.b.branch(try self.b.cmp(.cmp_eq, part.len, zero), relative, first);
    self.b.switchToBlock(first);
    try self.b.sealBlock(first);
    try self.b.branch(try self.b.cmp(.cmp_eq, try self.b.load8(part.val, 0), slash), replace, relative);
    self.b.switchToBlock(replace);
    try self.b.sealBlock(replace);
    try self.b.store64(dest.val, zero, 8);
    try self.b.jump(append);
    self.b.switchToBlock(relative);
    try self.b.sealBlock(relative);
    const len = try self.b.load64(dest.val, 8);
    try self.b.branch(try self.b.cmp(.cmp_eq, len, zero), append, last);
    self.b.switchToBlock(last);
    try self.b.sealBlock(last);
    const end = try self.b.gep(try self.b.load64(dest.val, 0), try self.b.sub(len, one), 1);
    try self.b.branch(try self.b.cmp(.cmp_eq, try self.b.load8(end, 0), slash), append, add_sep);
    self.b.switchToBlock(add_sep);
    try self.b.sealBlock(add_sep);
    try self.pushVec(dest, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = slash });
    try self.b.jump(append);
    self.b.switchToBlock(append);
    try self.b.sealBlock(append);
    try self.extendVec(dest, part);
}

pub fn pathComponent(self: *FnLowerer, path: Val, name: []const u8, owner: ValueId) !Val {
    const zero = try self.b.constU64(0);
    const one = try self.b.constU64(1);
    const cursor = self.allocVarId();
    try self.b.writeVar(cursor, self.b.current_block, path.len);
    const part = try self.nextPathPart(path, cursor, true);
    var start = try self.b.readVar(cursor, self.b.current_block);
    const base_len = part.len;
    var end = try self.b.add(start, base_len);
    const slash = try self.b.memchr(part.val, try self.b.constU64('/'), base_len);
    const present = try self.b.bitAnd(try self.b.cmp(.cmp_ne, base_len, zero), try self.b.cmp(.cmp_ne, slash, zero));
    if (std.mem.eql(u8, name, "pop") or std.mem.eql(u8, name, "parent")) {
        const prev = try self.nextPathPart(path, cursor, true);
        const parent = try self.b.add(try self.b.readVar(cursor, self.b.current_block), prev.len);
        if (std.mem.eql(u8, name, "pop")) {
            try self.b.store64(owner, try self.b.select(.u64, present, parent, path.len), 8);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = present };
        }
        const result = try self.emitOptionSome(.{ .kind = .slice, .ty = path.ty, .val = path.val, .len = parent }, typeck.TY_ERROR);
        try self.b.store64(result.val, present, 0);
        return result;
    }
    // Neither "." nor ".." names a file. Only inspect the first two bytes.
    const two = try self.b.constU64(2);
    const short = try self.b.cmp(.cmp_ult, base_len, try self.b.constU64(3));
    const prefix = try self.b.select(.u64, short, base_len, two);
    const base = try self.b.gep(path.val, start, 1);
    const dots = try self.b.call(try self.helper(.memchr_count), .u64, &.{ base, try self.b.constU64('.'), prefix });
    var has = try self.b.bitAnd(present, try self.b.cmp(.cmp_ne, dots, base_len));
    const extension = std.mem.eql(u8, name, "extension");
    if (extension or std.mem.eql(u8, name, "file_stem")) {
        const reverse = try self.helper(.memrchr);
        const dot = try self.b.call(reverse, .u64, &.{ path.val, try self.b.constU64('.'), end });
        const valid = try self.b.bitAnd(try self.b.cmp(.cmp_ult, start, dot), try self.b.cmp(.cmp_ult, dot, end));
        if (extension) {
            has = try self.b.bitAnd(has, valid);
            start = try self.b.add(dot, one);
        } else end = try self.b.select(.u64, valid, dot, end);
    }
    const ptr = try self.b.gep(path.val, start, 1);
    const len = try self.b.sub(end, start);
    const opt = try self.emitOptionSome(.{ .kind = .slice, .ty = path.ty, .val = ptr, .len = len }, typeck.TY_ERROR);
    try self.b.store64(opt.val, has, 0);
    return opt;
}

pub fn replacePathPart(self: *FnLowerer, dest: Val, arg: Val, extension: bool) !void {
    const path = try self.borrowedPath(dest);
    const part = try self.pathComponent(path, if (extension) "file_stem" else "file_name", dest.val);
    const zero = try self.b.constU64(0);
    const change = try self.b.createBlock();
    const done = try self.b.createBlock();
    try self.b.branch(try self.b.load64(part.val, 0), change, done);
    self.b.switchToBlock(change);
    try self.b.sealBlock(change);
    if (extension) {
        const slash = try self.b.memchr(arg.val, try self.b.constU64('/'), arg.len);
        const invalid = try self.b.createBlock();
        const valid = try self.b.createBlock();
        try self.b.branch(try self.b.cmp(.cmp_ult, slash, arg.len), invalid, valid);
        self.b.switchToBlock(invalid);
        try self.b.sealBlock(invalid);
        try self.emitTrap(101);
        self.b.switchToBlock(valid);
        try self.b.sealBlock(valid);
        const offset = try self.b.sub(try self.b.load64(part.val, 8), path.val);
        try self.b.store64(dest.val, try self.b.add(offset, try self.b.load64(part.val, 16)), 8);
        const append = try self.b.createBlock();
        try self.b.branch(try self.b.cmp(.cmp_eq, arg.len, zero), done, append);
        self.b.switchToBlock(append);
        try self.b.sealBlock(append);
        try self.pushVec(dest, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = try self.b.constU64('.') });
        try self.extendVec(dest, arg);
    } else {
        _ = try self.pathComponent(path, "pop", dest.val);
    }
    try self.b.jump(done);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    if (!extension) try self.pathPush(dest, arg);
}

pub fn envDir(self: *FnLowerer, dir: enum { home, temp }) !Val {
    const b = &self.b;
    const key = try self.literalBytes(if (dir == .home) "HOME" else "TMPDIR", typeck.TY_SLICE_U8);
    const path = try self.newBuffer(try self.pathBufType());
    // A missing key leaves the zero-initialized buffer empty.
    _ = try b.call(try self.helper(.env_var), .u64, &.{ path.val, key.val, key.len });
    const nonempty = try b.cmp(.cmp_ne, try b.load64(path.val, 8), try b.constU64(0));
    if (dir == .home) return self.emitTaggedOption(path, path.ty, nonempty);

    const fallback = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(nonempty, done, fallback);
    b.switchToBlock(fallback);
    try b.sealBlock(fallback);
    try self.extendBuffer(path, try self.literalBytes("/tmp", typeck.TY_SLICE_U8), .clone);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return path;
}

pub fn envVar(self: *FnLowerer, key: Val, os: bool) !Val {
    const b = &self.b;
    const os_ty = try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "OsString"));
    const buf = try self.newBuffer(os_ty);
    const present = try b.call(try self.helper(.env_var), .u64, &.{ buf.val, key.val, key.len });
    if (os) {
        const opt = try self.emitOptionSome(buf, typeck.TY_ERROR);
        try b.store64(opt.val, present, 0);
        return opt;
    }
    const string = try self.tctx.internString(self.gpa);
    const ty = try self.tctx.internResult(self.gpa, string, try self.tctx.internVarError(self.gpa, self.ws));
    // Begin with Err(NotPresent). Transfer ownership exactly once.
    const slot = try self.emitEnumSlot(ty, 1);
    const validate = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(present, validate, done);
    b.switchToBlock(validate);
    try b.sealBlock(validate);
    const valid = try b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ try b.load64(buf.val, 0), try b.load64(buf.val, 8) });
    const ok = try b.createBlock();
    const invalid = try b.createBlock();
    try b.branch(valid, ok, invalid);
    b.switchToBlock(ok);
    try b.sealBlock(ok);
    try b.store64(slot, try b.constU64(0), 0);
    try self.emitStoreTyped(slot, 8, os_ty, buf);
    try b.jump(done);
    b.switchToBlock(invalid);
    try b.sealBlock(invalid);
    try b.store64(slot, try b.constU64(1), 8); // NotUnicode(OsString)
    try self.emitStoreTyped(slot, 16, os_ty, buf);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn fsQuery(self: *FnLowerer, input: Val, operation: Helper) !Val {
    const payload = switch (operation) {
        .fs_read_dir => try self.tctx.internReadDir(self.gpa),
        .fs_canonicalize => try self.pathBufType(),
        .fs_metadata, .fs_symlink_metadata, .file_metadata => try self.tctx.internMetadata(self.gpa),
        else => return error.UnsupportedConstruct,
    };
    const ty = try self.tctx.internResult(self.gpa, payload, try self.tctx.internIoError(self.gpa));
    const layout = self.tctx.layoutOf(ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const helper_id = try self.helper(operation);
    if (operation == .file_metadata) {
        _ = try self.b.call(helper_id, .void, &.{ slot, try self.b.load64(input.val, 0) });
    } else {
        _ = try self.b.call(helper_id, .void, &.{ slot, input.val, input.len });
    }
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn readDirNext(self: *FnLowerer, receiver: Val) anyerror!Val {
    const recv = try self.loadThroughRefs(receiver);
    const entry = try self.tctx.internDirEntry(self.gpa);
    const result = try self.tctx.internResult(self.gpa, entry, try self.tctx.internIoError(self.gpa));
    const opt = try self.emitOptionNone(try self.tctx.internOption(self.gpa, result));
    const idx = try self.b.load64(recv.val, 24);
    const has = try self.b.cmp(.cmp_ult, idx, try self.b.load64(recv.val, 8));
    const some = try self.b.createBlock();
    const done = try self.b.createBlock();
    try self.b.branch(has, some, done);
    self.b.switchToBlock(some);
    try self.b.sealBlock(some);
    const ptr = try self.b.gep(try self.b.load64(recv.val, 0), idx, self.tctx.layoutOf(entry).size);
    const one = try self.b.constU64(1);
    try self.b.store64(opt.val, one, 0);
    // emitOptionNone zeroed the nested Result tag (Ok).
    try self.emitStoreTyped(opt.val, 16, entry, .{ .kind = .agg_ptr, .ty = entry, .val = ptr });
    try self.b.store64(recv.val, try self.b.add(idx, one), 24);
    try self.b.jump(done);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    return opt;
}

pub fn pathMode(self: *FnLowerer, mode: ValueId, expected: u64) !ValueId {
    const kind = try self.b.bitAnd(mode, try self.b.constU64(0o170000));
    return self.b.cmp(.cmp_eq, kind, try self.b.constU64(expected));
}

pub const standard_streams = [_]struct { name: []const u8, handle: resolve.HostType, guard: resolve.HostType, fd: u64 }{
    .{ .name = "stdin", .handle = .Stdin, .guard = .StdinLock, .fd = 0 },
    .{ .name = "stdout", .handle = .Stdout, .guard = .StdoutLock, .fd = 1 },
    .{ .name = "stderr", .handle = .Stderr, .guard = .StderrLock, .fd = 2 },
};

pub fn outputStream(self: *FnLowerer, ty: TypeId) bool {
    inline for (standard_streams) |stream| {
        if (stream.handle != .Stdin and (self.tctx.hostType(stream.handle) == ty or self.tctx.hostType(stream.guard) == ty)) return true;
    }
    return false;
}

pub fn lockStream(self: *FnLowerer, receiver: Val, guard: resolve.HostType) !Val {
    const stream = try self.loadThroughRefs(receiver);
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internHost(self.gpa, self.ws, guard), .val = stream.val };
}

pub fn readableFd(self: *FnLowerer, ty: TypeId) bool {
    inline for ([_]resolve.HostType{ .Stdin, .StdinLock, .File, .ChildStdout, .ChildStderr }) |name| {
        if (self.tctx.hostType(name) == ty) return true;
    }
    return false;
}

pub fn bufWriterInner(self: *FnLowerer, ty: TypeId) ?TypeId {
    if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .struct_ty) return null;
    const sym = self.tctx.structNameSym(ty) orelse return null;
    if (!std.mem.eql(u8, self.ws.interner.get(sym), "$std::io::BufWriter")) return null;
    return (self.tctx.lookupStructFieldByIndex(ty, 3) orelse return null).ty;
}

pub const WriterOp = enum { write, write_all, write_fmt, flush, by_ref, get_ref, get_mut, into_inner };

// A null input drains pending bytes. Oversized writes bypass an empty buffer.
pub fn bufferedWrite(self: *FnLowerer, wrapper: Val, inner: TypeId, input: ?Val) anyerror!Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const result = try self.ioOk(.{ .kind = .void_val, .ty = typeck.TY_VOID });
    const ptr = try b.load64(wrapper.val, 0);
    const len = try b.load64(wrapper.val, 8);
    const capacity = try b.load64(wrapper.val, 16);
    const writer = try self.emitLoadTyped(wrapper.val, 24, inner);
    const drain = try b.createBlock();
    const drained = try b.createBlock();
    const done = try b.createBlock();
    const append = if (input != null) try b.createBlock() else done;
    if (input) |data| {
        const check = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ult, data.len, try b.sub(capacity, len)), append, check);
        b.switchToBlock(check);
        try b.sealBlock(check);
    }
    try b.branch(try b.cmp(.cmp_eq, len, zero), drained, drain);
    b.switchToBlock(drain);
    try b.sealBlock(drain);
    const pending = try self.emitWriterAll(writer, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = ptr, .len = len }, .bytes);
    try self.emitCopyBytes(result.val, pending.val, 16);
    try b.branch(try b.cmp(.cmp_eq, try b.load64(result.val, 0), zero), drained, done);
    b.switchToBlock(drained);
    try b.sealBlock(drained);
    try b.store64(wrapper.val, zero, 8);
    if (input) |data| {
        const direct = try b.createBlock();
        const exact = try b.cmp(.cmp_eq, data.len, try b.sub(capacity, len));
        const fits = try b.cmp(.cmp_ult, data.len, capacity);
        try b.branch(try b.bitAnd(fits, try b.cmp(.cmp_eq, exact, zero)), append, direct);
        b.switchToBlock(direct);
        try b.sealBlock(direct);
        const written = try self.emitWriterAll(writer, data, .bytes);
        try self.emitCopyBytes(result.val, written.val, 16);
        try b.jump(done);
        b.switchToBlock(append);
        try b.sealBlock(append);
        const pos = try b.load64(wrapper.val, 8);
        try self.moveBytes(try b.gep(ptr, pos, 1), data.val, data.len, null);
        try b.store64(wrapper.val, try b.add(pos, data.len), 8);
    }
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return result;
}

pub fn fdWriter(self: *FnLowerer, ty: TypeId) bool {
    return self.outputStream(ty) or self.tctx.hostType(.File) == ty or self.tctx.hostType(.ChildStdin) == ty;
}

fn bufferedKind(self: *FnLowerer, inner: TypeId) !u64 {
    if (inner == typeck.TY_SLICE_U8) return 1;
    if (self.readableFd(inner)) return 2;
    if (self.tctx.types.items(.tag)[inner] == .ref_mut and self.readableFd(self.tctx.derefType(inner))) return 3;
    return error.UnsupportedConstruct;
}

pub fn newBufReader(self: *FnLowerer, args: []const NodeIndex) anyerror!Val {
    const capacity = if (args.len == 2) (try self.lowerExprWithHint(args[0], typeck.TY_USIZE)).val else try self.b.constU64(8192);
    const inner = try self.lowerExpr(args[args.len - 1]);
    _ = try bufferedKind(self, inner.ty);
    const ty = try self.tctx.internBufReader(self.gpa, self.ws, inner.ty);
    const slot = try self.emitEntryAlloca(self.tctx.layoutOf(ty).size, 8);
    const zero = try self.b.constU64(0);
    try self.b.store64(slot, try self.b.call(try self.helper(.box_alloc), .ptr, &.{capacity}), 0);
    try self.b.store64(slot, zero, 8);
    try self.b.store64(slot, zero, 16);
    try self.b.store64(slot, capacity, 24);
    try self.emitStoreTyped(slot, 32, inner.ty, inner);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub const ReadOp = enum { fill_buf, consume, read, read_until, read_line, read_to_end, read_to_string, read_exact };
pub const ReaderAdapterOp = enum { take, by_ref, limit, set_limit };

pub fn readLimited(self: *FnLowerer, adapter: ValueId, inner: TypeId, ptr: ValueId, buffer: Val) anyerror!Val {
    const left = try self.b.load64(adapter, 0);
    const zero = try self.b.constU64(0);
    const slot = try self.emitEntryAlloca(16, 8);
    const read_block = try self.b.createBlock();
    const done = try self.b.createBlock();
    try self.b.store64(slot, zero, 0);
    try self.b.store64(slot, zero, 8);
    try self.b.branch(try self.b.cmp(.cmp_eq, left, zero), done, read_block);
    self.b.switchToBlock(read_block);
    try self.b.sealBlock(read_block);
    var bounded = buffer;
    bounded.len = try self.b.select(.u64, try self.b.cmp(.cmp_ult, left, buffer.len), left, buffer.len);
    const result = try self.readFromPlace(ptr, inner, bounded);
    const expected = try self.tctx.internResult(self.gpa, typeck.TY_USIZE, try self.tctx.internIoError(self.gpa));
    if (result.kind != .agg_ptr or result.ty != expected) return error.UnsupportedConstruct;
    const tag = try self.b.load64(result.val, 0);
    const payload = try self.b.load64(result.val, 8);
    try self.b.store64(slot, tag, 0);
    try self.b.store64(slot, payload, 8);
    const consumed = try self.b.select(.u64, try self.b.cmp(.cmp_eq, tag, zero), payload, zero);
    try self.b.store64(adapter, try self.b.sub(left, consumed), 0);
    try self.b.jump(done);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    return .{ .kind = .agg_ptr, .ty = result.ty, .val = slot };
}

pub fn fillSlice(self: *FnLowerer, dst: Val, elem: TypeId, value: Val) anyerror!void {
    const b = &self.b;
    const zero = try b.constU64(0);
    const nonempty = try b.createBlock();
    const empty = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, dst.len, zero), empty, nonempty);
    b.switchToBlock(empty);
    try b.sealBlock(empty);
    try self.dropValue(value);
    try b.jump(done);
    b.switchToBlock(nonempty);
    try b.sealBlock(nonempty);
    try self.fillRange(dst.val, elem, zero, dst.len, .{ .value = value }, null);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
}

pub fn ioOk(self: *FnLowerer, value: Val) !Val {
    return self.emitResultOk(value, try self.tctx.internResult(self.gpa, value.ty, try self.tctx.internIoError(self.gpa)));
}

pub fn readFromPlace(self: *FnLowerer, ptr: ValueId, inner: TypeId, bounded: Val) anyerror!Val {
    var source = ptr;
    var ty = inner;
    while (ty != typeck.TY_SLICE_U8 and !self.tctx.isFatDyn(ty) and self.tctx.derefType(ty) != ty) {
        source = try self.b.load64(source, 0);
        ty = self.tctx.derefType(ty);
    }
    if (self.tctx.io_repeat == ty) {
        try self.fillSlice(bounded, typeck.TY_U8, try self.emitLoadTyped(source, 0, typeck.TY_U8));
        return self.ioOk(.{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = bounded.len });
    }
    return if (self.readableFd(ty))
        try self.fdReadBuffer(try self.b.load64(source, 0), bounded)
    else if (self.tctx.isFatDyn(ty))
        try self.emitDynCallPrepared(try self.emitLoadTyped(source, 0, ty), "read", &.{}, bounded)
    else blk: {
        var kind: u64 = 0;
        if (ty != typeck.TY_SLICE_U8) {
            const sym = try self.readOwner(ty);
            if (std.mem.eql(u8, self.ws.interner.get(sym), "$std::io::Take")) {
                const field = self.tctx.lookupStructFieldByIndex(ty, 1) orelse return error.UnsupportedConstruct;
                break :blk try self.readLimited(source, field.ty, try self.b.gep(source, try self.b.constU64(field.offset), 1), bounded);
            }
            if (!std.mem.eql(u8, self.ws.interner.get(sym), "$std::io::BufReader")) {
                const spec = try self.readSpec();
                const id = try self.readImpl(ty, sym, &spec);
                const recv = Val{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, ty, true), .val = source };
                break :blk try self.emitPreEvaluatedCall(id, recv, &.{bounded});
            }
            const field = self.tctx.lookupStructFieldByIndex(ty, 4) orelse return error.UnsupportedConstruct;
            kind = try bufferedKind(self, field.ty);
        }
        break :blk try self.bufRead(source, kind, .read, bounded.val, bounded.len);
    };
}

pub fn bufLinesNext(self: *FnLowerer, source: ValueId, kind: u64) !Val {
    const b = &self.b;
    const line = try self.newBuffer(try self.tctx.internString(self.gpa));
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const read = try self.bufRead(source, kind, .read_line, line.val, zero);
    const result = try self.tctx.internResult(self.gpa, line.ty, try self.tctx.internIoError(self.gpa));
    const opt = try self.emitOptionNone(try self.tctx.internOption(self.gpa, result));
    const failed = try b.createBlock();
    const success = try b.createBlock();
    const inspect = try b.createBlock();
    const emit = try b.createBlock();
    const finish = try b.createBlock();
    const payload = try b.load64(read.val, 8);
    try b.branch(try b.load64(read.val, 0), failed, success);

    b.switchToBlock(failed);
    try b.sealBlock(failed);
    try b.store64(opt.val, one, 0);
    try b.store64(opt.val, one, 8);
    try b.store64(opt.val, payload, 16);
    try b.jump(finish);

    b.switchToBlock(success);
    try b.sealBlock(success);
    try b.branch(payload, inspect, finish); // Ok(0) leaves None.

    b.switchToBlock(inspect);
    try b.sealBlock(inspect);
    const data = try b.load64(line.val, 0);
    var len = payload; // read_line appended to an empty String.
    inline for ("\n\r") |suffix| {
        const last = try b.sub(len, one);
        const byte = try b.load8(try b.gep(data, last, 1), 0);
        const strip = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, byte, try b.constU64(suffix)), strip, emit);
        b.switchToBlock(strip);
        try b.sealBlock(strip);
        len = last;
        try b.store64(line.val, len, 8);
        if (suffix == '\n') {
            const check_cr = try b.createBlock();
            try b.branch(len, check_cr, emit);
            b.switchToBlock(check_cr);
            try b.sealBlock(check_cr);
        }
    }
    try b.jump(emit);
    b.switchToBlock(emit);
    try b.sealBlock(emit);
    try b.store64(opt.val, one, 0);
    try self.emitStoreTyped(opt.val, 16, line.ty, line);
    try b.jump(finish);

    b.switchToBlock(finish);
    try b.sealBlock(finish);
    return opt;
}

pub const ReadTarget = union(enum) { append: Val, writer: Val };

// Keep a single advancing reader place across short reads and retries.
pub fn transferBytes(self: *FnLowerer, reader: Val, target: ReadTarget) anyerror!Val {
    const b = &self.b;
    const indirect = reader.kind == .scalar and !self.tctx.isFatDyn(reader.ty) and self.tctx.derefType(reader.ty) != reader.ty;
    const ty = if (indirect) self.tctx.derefType(reader.ty) else reader.ty;
    const source = if (indirect) reader.val else (try self.referenceValue(reader, true)).val;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const spec = try self.readSpec();
    const chunk = Val{ .kind = .slice, .ty = spec.params[1].ty, .val = try self.emitEntryAlloca(8192, 8), .len = try b.constU64(8192) };
    // Read implementations may inspect the initialized input buffer.
    try self.fillSlice(chunk, typeck.TY_U8, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = zero });
    const result = try self.ioOk(.{ .kind = .scalar, .ty = if (target == .writer) typeck.TY_U64 else typeck.TY_USIZE, .val = zero });
    const start = if (target == .append) try b.load64(target.append.val, 8) else zero;
    const head = try b.createBlock();
    const failed = try b.createBlock();
    const inspect = try b.createBlock();
    const consume = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const step = try self.readFromPlace(source, ty, chunk);
    if (step.ty != spec.ret_ty) return error.UnsupportedConstruct;
    const n = try b.load64(step.val, 8);
    try b.branch(try b.load64(step.val, 0), failed, inspect);

    b.switchToBlock(failed);
    try b.sealBlock(failed);
    const report = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, n, try b.constU64(interrupted_code)), head, report);
    b.switchToBlock(report);
    try b.sealBlock(report);
    try b.store64(result.val, one, 0);
    try b.store64(result.val, n, 8);
    try b.jump(done);

    b.switchToBlock(inspect);
    try b.sealBlock(inspect);
    const oversized = try b.cmp(.cmp_ult, chunk.len, n);
    const total = try b.load64(result.val, 8);
    try b.store64(result.val, oversized, 0);
    try b.store64(result.val, try b.select(.u64, oversized, try b.constU64(invalid_data_code), try b.add(total, n)), 8);
    try b.branch(try b.bitOr(oversized, try b.cmp(.cmp_eq, n, zero)), done, consume);

    b.switchToBlock(consume);
    try b.sealBlock(consume);
    const bytes = Val{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = chunk.val, .len = n };
    switch (target) {
        .append => |dest| {
            try self.extendVec(dest, bytes);
            try b.jump(head);
        },
        .writer => |writer| {
            const written = try self.emitWriterAll(writer, bytes, .bytes);
            const write_err = try b.createBlock();
            try b.branch(try b.load64(written.val, 0), write_err, head);
            b.switchToBlock(write_err);
            try b.sealBlock(write_err);
            try b.store64(result.val, one, 0);
            try b.store64(result.val, try b.load64(written.val, 8), 8);
            try b.jump(done);
        },
    }
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
    // A UTF-8 sequence may span reads. Roll back invalid additions even
    // on an I/O error, preserving the original error in that case.
    if (target == .append and self.tctx.types.items(.tag)[target.append.ty] == .string_ty) {
        const dest = target.append.val;
        const ptr = try b.gep(try b.load64(dest, 0), start, 1);
        const len = try b.sub(try b.load64(dest, 8), start);
        const valid = try b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ ptr, len });
        const rollback = try b.createBlock();
        const finish = try b.createBlock();
        try b.branch(valid, finish, rollback);
        b.switchToBlock(rollback);
        try b.sealBlock(rollback);
        try b.store64(dest, start, 8);
        const err = try b.select(.u64, try b.load64(result.val, 0), try b.load64(result.val, 8), try b.constU64(invalid_data_code));
        try b.store64(result.val, one, 0);
        try b.store64(result.val, err, 8);
        try b.jump(finish);
        b.switchToBlock(finish);
        try b.sealBlock(finish);
    }
    return result;
}

pub fn stringDestination(self: *FnLowerer, node: NodeIndex) anyerror!Val {
    const target = try self.tctx.internRef(self.gpa, try self.tctx.internString(self.gpa), true);
    const string = try self.lowerExprWithHint(node, target);
    if (string.ty != target) return error.UnsupportedConstruct;
    return string;
}

pub fn readString(self: *FnLowerer, reader: Val) anyerror!Val {
    const b = &self.b;
    const string = try self.newBuffer(try self.tctx.internString(self.gpa));
    const read = try self.readerMethodPrepared(reader, null, "read_to_string", &.{}, try self.referenceValue(string, true)) orelse return error.UnsupportedConstruct;
    const result = try self.ioOk(string);
    const failed = try b.createBlock();
    const release = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.load64(read.val, 0), failed, done);
    b.switchToBlock(failed);
    try b.sealBlock(failed);
    try b.store64(result.val, try b.constU64(1), 0);
    try b.store64(result.val, try b.load64(read.val, 8), 8);
    const cap = try b.load64(string.val, 16);
    try b.branch(cap, release, done);
    b.switchToBlock(release);
    try b.sealBlock(release);
    _ = try b.call(try self.helper(.box_free), .void, &.{try b.load64(string.val, 0)});
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return result;
}

pub fn readerMethod(self: *FnLowerer, recv: Val, place: ?LvalueAddr, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    return self.readerMethodPrepared(recv, place, name, args, null);
}

pub fn readerMethodPrepared(self: *FnLowerer, recv: Val, place: ?LvalueAddr, name: []const u8, args: []const NodeIndex, string_out: ?Val) anyerror!?Val {
    const ty = self.tctx.derefAll(recv.ty);
    if (self.tctx.io_repeat == ty and args.len == 1 and std.mem.eql(u8, name, "read"))
        return try self.readFromPlace((try self.loadThroughRefs(recv)).val, ty, try self.readDestination(args[0], false));
    const raw = recv.ty == typeck.TY_SLICE_U8 or self.tctx.derefType(recv.ty) == typeck.TY_SLICE_U8;
    const owner = if (self.tctx.structNameSym(ty)) |s| self.ws.interner.get(s) else "";
    const limited = std.mem.eql(u8, owner, "$std::io::Take");
    const string_read = std.mem.eql(u8, name, "read_to_string");
    if ((string_out != null or args.len == 1) and (string_read or std.mem.eql(u8, name, "read_to_end")) and
        !raw and !std.mem.eql(u8, owner, "$std::io::BufReader"))
    {
        if (!string_read and self.readableFd(ty)) return try self.lowerFdRead(recv, args[0], true);
        const dyn_ty = if (self.tctx.isFatDyn(recv.ty)) recv.ty else self.tctx.derefType(recv.ty);
        var method: ?FnId = null;
        if (!limited and !self.readableFd(ty) and self.tctx.io_repeat != ty and !self.tctx.isFatDyn(dyn_ty)) {
            const sym = self.readOwner(ty) catch return null;
            const read = self.ws.interner.lookup("read") orelse return null;
            if (self.lookupReceiverMethod(ty, sym, read) == null) return null;
            if (self.lookupReceiverMethod(ty, sym, try self.ws.interner.intern(self.gpa, name))) |item| {
                if (string_out == null) return null; // Ordinary method resolution handles overrides.
                method = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
            }
        }
        const dest = if (string_out) |out| out else if (string_read)
            try self.stringDestination(args[0])
        else
            try self.readDestination(args[0], true);
        if (method) |id| {
            const receiver = if (recv.ty == ty) try self.referenceValue(recv, true) else recv;
            const result = try self.emitPreEvaluatedCall(id, receiver, &.{dest});
            if (result.ty != (try self.readSpec()).ret_ty) return error.UnsupportedConstruct;
            return result;
        }
        return try self.transferBytes(recv, .{ .append = .{ .kind = .agg_ptr, .ty = self.tctx.derefType(dest.ty), .val = dest.val } });
    }
    if (std.meta.stringToEnum(ReaderAdapterOp, name)) |op| {
        const dyn_read = if (self.tctx.dynTraitSym(recv.ty)) |s| blk: {
            const nm = self.ws.interner.get(s);
            break :blk std.mem.eql(u8, nm, "std::io::Read") or std.mem.eql(u8, nm, "Read");
        } else false;
        if (!raw and !limited and !dyn_read and !self.readableFd(ty) and !std.mem.eql(u8, owner, "$std::io::BufReader")) return null;
        switch (op) {
            .take => {
                if (args.len != 1) return null;
                const adapter = try self.tctx.internTake(self.gpa, self.ws, recv.ty);
                const field = self.tctx.lookupStructFieldByIndex(adapter, 1) orelse return error.UnsupportedConstruct;
                const storage = try self.emitEntryAlloca(self.tctx.layoutOf(adapter).size, 8);
                try self.emitStoreTyped(storage, field.offset, recv.ty, recv);
                try self.b.store64(storage, (try self.lowerExprWithHint(args[0], typeck.TY_U64)).val, 0);
                return .{ .kind = .agg_ptr, .ty = adapter, .val = storage };
            },
            .by_ref => {
                if (args.len != 0) return null;
                if (recv.kind == .scalar or dyn_read) return recv;
                const addr = if (place) |lv| lv.ptr else if (raw) blk: {
                    const tmp = try self.emitEntryAlloca(16, 8);
                    try self.emitStoreTyped(tmp, 0, recv.ty, recv);
                    break :blk tmp;
                } else recv.val;
                return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, recv.ty, true), .val = addr };
            },
            .limit => if (limited and args.len == 0) return try self.emitLoadTyped((try self.loadThroughRefs(recv)).val, 0, typeck.TY_U64),
            .set_limit => if (limited and args.len == 1) {
                try self.b.store64((try self.loadThroughRefs(recv)).val, (try self.lowerExprWithHint(args[0], typeck.TY_U64)).val, 0);
                return .{ .kind = .void_val, .ty = typeck.TY_VOID };
            },
        }
    }
    var source: ValueId = undefined;
    var kind: u64 = 0;
    if (!raw) {
        const sym = self.tctx.structNameSym(ty) orelse return null;
        if (!limited and !std.mem.eql(u8, self.ws.interner.get(sym), "$std::io::BufReader")) return null;
        const field = self.tctx.lookupStructFieldByIndex(ty, if (limited) 1 else 4) orelse return error.UnsupportedConstruct;
        source = (try self.loadThroughRefs(recv)).val;
        if (args.len == 0) {
            if (std.mem.eql(u8, name, "into_inner")) return try self.emitLoadTyped(source, field.offset, field.ty);
            const mutable = std.mem.eql(u8, name, "get_mut");
            if (mutable or std.mem.eql(u8, name, "get_ref"))
                return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, field.ty, mutable), .val = try self.b.gep(source, try self.b.constU64(field.offset), 1) };
        }
        if (limited) {
            if (args.len != 1 or !std.mem.eql(u8, name, "read")) return null;
            return try self.readLimited(source, field.ty, try self.b.gep(source, try self.b.constU64(field.offset), 1), try self.readDestination(args[0], false));
        }
        kind = try bufferedKind(self, field.ty);
    }
    if (args.len == 0 and std.mem.eql(u8, name, "lines")) {
        // A by-value slice needs its own advancing cursor.
        if (raw) {
            source = recv.val;
            if (recv.kind != .scalar) {
                source = try self.emitEntryAlloca(16, 8);
                try self.emitStoreTyped(source, 0, recv.ty, recv);
            }
        }
        return try self.iteratorHandle(.{
            .source = recv,
            .builtin = .{ .buf_lines = .{ .ptr = source, .kind = kind } },
            .index = try self.iteratorCounter(),
            .end = try self.iteratorCounter(),
        });
    }
    const op = std.meta.stringToEnum(ReadOp, name) orelse return null;
    const arity: usize = switch (op) {
        .fill_buf => 0,
        .read_until => 2,
        .read, .read_exact, .consume, .read_line, .read_to_end, .read_to_string => 1,
    };
    if (string_out == null and args.len != arity) return error.UnsupportedConstruct;
    if (raw) {
        if (recv.kind == .scalar) {
            source = recv.val;
        } else if (place) |lv| {
            source = lv.ptr;
        } else {
            source = try self.emitEntryAlloca(16, 8);
            try self.emitStoreTyped(source, 0, recv.ty, recv);
        }
    }
    var dest = try self.b.constU64(0);
    var arg = dest;
    switch (op) {
        .fill_buf => {},
        .consume => arg = (try self.lowerExprWithHint(args[0], typeck.TY_USIZE)).val,
        .read, .read_exact => {
            if (op == .read_exact and !raw) return error.UnsupportedConstruct;
            const buf = try self.readDestination(args[0], false);
            dest = buf.val;
            arg = buf.len;
        },
        .read_until, .read_to_end => {
            if (op == .read_until) arg = (try self.lowerExprWithHint(args[0], typeck.TY_U8)).val;
            dest = (try self.readDestination(args[args.len - 1], true)).val;
        },
        .read_line, .read_to_string => dest = (string_out orelse try self.stringDestination(args[0])).val,
    }
    if (op == .read_exact) {
        // Slice readers exhaust the available prefix in one read, even on EOF.
        const read = try self.bufRead(source, kind, .read, dest, arg);
        const b = &self.b;
        const short = try b.cmp(.cmp_ne, try b.load64(read.val, 8), arg);
        try b.store64(read.val, try b.select(.u64, short, try b.constU64(1), try b.constU64(0)), 0);
        try b.store64(read.val, try b.constU64(invalid_data_code - 1), 8);
        return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, try self.tctx.internIoError(self.gpa)), .val = read.val };
    }
    return try self.bufRead(source, kind, std.meta.stringToEnum(runtime_helpers.ReadOp, @tagName(op)) orelse return error.UnsupportedConstruct, dest, arg);
}

pub fn bufRead(self: *FnLowerer, source: ValueId, kind: u64, op: runtime_helpers.ReadOp, dest: ValueId, arg: ValueId) !Val {
    const slot = try self.emitEntryAlloca(24, 8);
    // The helper expects an inline descriptor. Keep the borrowed inner
    // intact for get_mut, into_inner, and drop, sharing only cursor updates.
    const reader = if (kind == 3) blk: {
        const view = try self.emitEntryAlloca(40, 8);
        try self.emitCopyBytes(view, source, 32);
        try self.b.store64(view, try self.b.load64(try self.b.load64(source, 32), 0), 32);
        break :blk view;
    } else source;
    _ = try self.b.call(try self.helper(.buf_read), .void, &.{ slot, reader, try self.b.constU64(if (kind == 3) 2 else kind), try self.b.constU64(@backingInt(op)), dest, arg });
    if (kind == 3) {
        try self.b.store64(source, try self.b.load64(reader, 8), 8);
        try self.b.store64(source, try self.b.load64(reader, 16), 16);
    }
    if (op == .consume) return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    const ok = if (op == .fill_buf) typeck.TY_SLICE_U8 else typeck.TY_USIZE;
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, ok, try self.tctx.internIoError(self.gpa)), .val = slot };
}

pub fn readDestination(self: *FnLowerer, buffer_node: NodeIndex, to_end: bool) anyerror!Val {
    if (to_end) {
        const vec_ty = try self.tctx.internVec(self.gpa, typeck.TY_U8);
        const target = try self.tctx.internRef(self.gpa, vec_ty, true);
        const dest = try self.lowerExprWithHint(buffer_node, target);
        if (dest.ty != target) {
            const inner = self.tctx.derefType(dest.ty);
            if (self.tctx.types.items(.tag)[dest.ty] != .ref_mut or self.tctx.types.items(.tag)[inner] != .vec_ty or
                self.bufferElem(inner) != typeck.TY_ERROR or self.ast().nodes.items(.tag)[buffer_node] != .expr_unary)
                return error.UnsupportedConstruct;
            _ = try self.inferVecReceiver(self.ast().nodes.items(.lhs)[buffer_node], .{ .kind = .agg_ptr, .ty = inner, .val = dest.val }, typeck.TY_U8);
        }
        return dest;
    }
    return byteBufferArg(self, buffer_node, true);
}

// A zero-repeat local can acquire its byte constraint after allocation.
// Only its first use can refine it: every byte is still zero, the slot
// already covers N bytes and no earlier code can depend on its stride.
fn refineZeroBuffer(self: *FnLowerer, node: NodeIndex, view: Val) !bool {
    if (self.macro_ast != null) return false;
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhs = a.nodes.items(.lhs);
    const rhs = a.nodes.items(.rhs);
    const main = a.nodes.items(.main_tok);
    if (tags[node] != .expr_unary or rhs[node] != 1 or self.lexed().tokens.items(.tag)[main[node]] != .amp) return false;
    const sym = try self.localPathSym(lhs[node]);
    if (sym == .empty) return false;
    const index = self.localIndex(sym) orelse return false;
    const local = &self.locals.items[index];
    if (local.kind != .agg_slot or local.slot_a != view.val or self.tctx.types.items(.tag)[local.ty] != .array or
        self.bufferElem(local.ty) != typeck.TY_U64) return false;
    const body = if (self.closure_body != parser.null_node) self.closure_body else blk: {
        if (self.item_id == NONE or self.res.items.items(.file_id)[self.item_id] != self.file_id) return false;
        const kind = self.res.items.items(.kind)[self.item_id];
        if (kind != .fn_def and kind != .method_def) return false;
        break :blk a.fnInfo(self.res.items.items(.ast_node)[self.item_id]).body;
    };
    if (body == parser.null_node or tags[body] != .expr_block) return false;
    // Statements inside loops also precede their uses in parser allocation
    // order. Stop at the function boundary, and reject out-of-scope shadows.
    var stmt = node;
    while (stmt > 0) {
        stmt -= 1;
        if (tags[stmt] == .stmt_let and main[stmt] < main[body]) break;
        if (tags[stmt] != .stmt_let or main[stmt] >= main[node]) continue;
        const info = a.letInfo(stmt);
        if (info.ty != parser.null_node or info.init_expr == parser.null_node or tags[info.init_expr] != .expr_array_repeat or
            tags[info.pat] != .pat_ident or !std.mem.eql(u8, self.tokSlice(main[info.pat]), self.ws.interner.get(sym))) continue;
        const value = lhs[info.init_expr];
        if (tags[value] != .expr_literal or !std.mem.eql(u8, self.tokSlice(main[value]), "0")) continue;
        // Conservatively reject even a shadow or a macro argument of the same name.
        var depth: usize = 0;
        for (main[info.pat] + 1..main[node]) |tok| {
            const tag = self.lexed().tokens.items(.tag)[tok];
            if (tag == .l_brace) depth += 1;
            if (tag == .r_brace) {
                if (depth == 0) return false;
                depth -= 1;
            }
            if (std.mem.eql(u8, self.tokSlice(@intCast(tok)), self.ws.interner.get(sym))) return false;
        }
        local.ty = try self.tctx.internArray(self.gpa, typeck.TY_U8, self.tctx.types.items(.b)[local.ty]);
        return true;
    }
    return false;
}

fn byteBufferArg(self: *FnLowerer, node: NodeIndex, mutable: bool) anyerror!Val {
    const hint = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, typeck.TY_U8), mutable);
    var buf = try self.lowerExprWithHint(node, hint);
    // Named references bypass the unary borrow's slice coercion.
    if (buf.kind != .slice) {
        const tag = self.tctx.types.items(.tag)[buf.ty];
        if (tag != .ref_mut and (mutable or tag != .ref_imm)) return error.UnsupportedConstruct;
        buf = try self.borrowBuffer(self.tctx.derefType(buf.ty), buf.val, hint, mutable) orelse return error.UnsupportedConstruct;
    }
    if (mutable and buf.ty != hint and try refineZeroBuffer(self, node, buf)) buf.ty = hint;
    if (self.tctx.sliceElemType(buf.ty) != typeck.TY_U8 or (mutable and buf.ty != hint)) return error.UnsupportedConstruct;
    buf.ty = hint;
    return buf;
}

pub fn lowerFdRead(self: *FnLowerer, reader: Val, buffer_node: NodeIndex, to_end: bool) anyerror!Val {
    if (!self.readableFd(self.tctx.derefAll(reader.ty))) return error.UnsupportedConstruct;
    const fd = try self.b.load64((try self.loadThroughRefs(reader)).val, 0);
    const buffer = try self.readDestination(buffer_node, to_end);
    if (to_end) {
        const out_slot = try self.emitEntryAlloca(16, 8);
        _ = try self.b.call(try self.helper(.fd_read_to_end), .void, &.{ out_slot, fd, buffer.val });
        return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_USIZE, try self.tctx.internIoError(self.gpa)), .val = out_slot };
    }
    return self.fdReadBuffer(fd, buffer);
}

pub fn fdReadBuffer(self: *FnLowerer, fd: ValueId, buffer: Val) !Val {
    // Keep short reads, EOF and EINTR distinct.
    const count = try runtime_helpers.ioChunk(&self.b, buffer.len);
    const n = try self.b.syscall(runtime_helpers.DARWIN_SYS_READ, &.{ fd, buffer.val, count });
    return self.fdSyscallResult(try self.tctx.internResult(self.gpa, typeck.TY_USIZE, try self.tctx.internIoError(self.gpa)), n);
}

// Darwin returns a nonnegative fd or count on success and negative errno on failure.
pub fn fdSyscallResult(self: *FnLowerer, result_ty: TypeId, n: ValueId) !Val {
    const zero = try self.b.constU64(0);
    const failed = try self.b.cmp(.cmp_lt, n, zero);
    const slot = try self.emitEntryAlloca(16, 8);
    try self.b.store64(slot, failed, 0);
    try self.b.store64(slot, try self.b.select(.u64, failed, try self.b.sub(zero, n), n), 8);
    return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
}

pub fn lowerFsRead(self: *FnLowerer, path: Val, as_string: bool) !Val {
    const slot = try self.emitEntryAlloca(32, 8);
    _ = try self.b.call(try self.helper(.fs_read), .void, &.{ slot, path.val, path.len });
    if (as_string) {
        // An Err payload is an errno, so only inspect the buffer on success.
        const validate = try self.b.createBlock();
        const done = try self.b.createBlock();
        const ok = try self.b.cmp(.cmp_eq, try self.b.load64(slot, 0), try self.b.constU64(0));
        try self.b.branch(ok, validate, done);
        self.b.switchToBlock(validate);
        try self.b.sealBlock(validate);
        const ptr = try self.b.load64(slot, 8);
        const len = try self.b.load64(slot, 16);
        const valid = try self.b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ ptr, len });
        const invalid = try self.b.cmp(.cmp_eq, valid, try self.b.constU64(0));
        try self.b.store64(slot, invalid, 0);
        // Darwin EILSEQ.
        try self.b.store64(slot, try self.b.select(.u64, invalid, try self.b.constU64(92), ptr), 8);
        try self.b.jump(done);
        self.b.switchToBlock(done);
        try self.b.sealBlock(done);
    }
    const payload = if (as_string) try self.tctx.internString(self.gpa) else try self.tctx.internVec(self.gpa, typeck.TY_U8);
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, payload, try self.tctx.internIoError(self.gpa)), .val = slot };
}

pub fn lowerWrite(self: *FnLowerer, destination: Val, data: Val) !Val {
    const slot = try self.emitEntryAlloca(16, 8);
    if (destination.kind == .slice) {
        _ = try self.b.call(try self.helper(.fs_write), .void, &.{ slot, destination.val, destination.len, data.val, data.len });
    } else {
        const fd = try self.b.load64(destination.val, 0);
        _ = try self.b.call(try self.helper(.fd_write_all), .void, &.{ slot, fd, data.val, data.len });
    }
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, try self.tctx.internIoError(self.gpa)), .val = slot };
}

pub fn radixDigit(self: *FnLowerer, ch: ValueId, radix: ValueId) !ValueId {
    const b = &self.b;
    const decimal = try b.sub(ch, try b.constU64('0'));
    const letter = try b.sub(try b.bitOr(ch, try b.constU64(32)), try b.constU64('a'));
    const ten = try b.constU64(10);
    const alpha = try b.select(.u64, try b.cmp(.cmp_ult, letter, try b.constU64(26)), try b.add(letter, ten), radix);
    const digit = try b.select(.u64, try b.cmp(.cmp_ult, decimal, ten), decimal, alpha);
    return digit;
}

pub fn parsePathTarget(self: *FnLowerer, node: NodeIndex, hint: TypeId) ?TypeId {
    const a = self.ast();
    const start = a.nodes.items(.lhs)[node];
    const end = a.nodes.items(.rhs)[node];
    if (end < start + 3) return null;
    const name = self.tokSlice(end - 1);
    const owner = self.tokSlice(end - 3);
    if (std.mem.eql(u8, name, "from_str")) {
        if (primitiveFromName(owner)) |ty| return ty;
        const tags = self.lexed().tokens.items(.tag);
        if (end >= start + 7 and tags[start] == .lt and tags[start + 2] == .kw_as and
            tags[end - 3] == .gt and std.mem.eql(u8, self.tokSlice(end - 4), "FromStr"))
            return primitiveFromName(self.tokSlice(start + 1));
        if (!std.mem.eql(u8, owner, "FromStr")) return null;
    } else if (!std.mem.eql(u8, name, "parse") or !std.mem.eql(u8, owner, "str")) return null;
    for ([_]TypeId{ hint, self.abi.ret_ty }) |ty| {
        if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .result_ty) {
            const target = self.tctx.types.items(.a)[ty];
            if (target != typeck.TY_ERROR and target != typeck.TY_VOID) return target;
        }
    }
    return null;
}

fn addressNeedsPort(self: *FnLowerer, target: TypeId) ?bool {
    return switch (netOwner(self, target) orelse return null) {
        .Ipv4Addr, .IpAddr => false,
        .SocketAddr, .SocketAddrV4 => true,
        else => null,
    };
}

fn parseAddress(self: *FnLowerer, target: TypeId, input: Val, with_port: bool) !Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const addr = try self.emitEntryAlloca(16, 8);
    try b.store64(addr, zero, 0);
    const valid = try parseSockaddrBytes(self, input, addr, !with_port, zero, false);
    const slot = try self.emitEntryAlloca(16, 8);
    try b.store64(slot, try b.cmp(.cmp_eq, valid, zero), 0);
    try b.store64(slot, zero, 8);
    try b.store32(slot, try b.load32(addr, 4), 8);
    if (with_port) {
        const port = try netSwapPort(self, try b.load32(addr, 2));
        try b.store32(slot, port, 12);
    }
    return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, if (with_port) target else typeck.TY_U32, try self.parseErrorType(target)), .val = slot };
}

pub fn parseValue(self: *FnLowerer, target: TypeId, source: Val) anyerror!Val {
    const input = try self.coerceToByteSlice(try self.loadThroughRefs(source));
    if (addressNeedsPort(self, target)) |with_port| return parseAddress(self, target, input, with_port);
    if (self.tctx.isInt(target)) return self.parseInteger(target, input, try self.b.constU64(10));
    if (self.tctx.isFloat(target)) return self.parseFloat(target, input);
    if (target == typeck.TY_BOOL) {
        const yes = try self.emitGenericEq(input, try self.literalBytes("true", input.ty));
        const no = try self.emitGenericEq(input, try self.literalBytes("false", input.ty));
        const valid = try self.b.bitOr(yes, no);
        const slot = try self.emitEntryAlloca(16, 8);
        const failed = try self.b.cmp(.cmp_eq, valid, try self.b.constU64(0));
        try self.b.store64(slot, failed, 0);
        try self.b.store64(slot, try self.b.bitOr(failed, yes), 8);
        return .{ .kind = .agg_ptr, .ty = try self.tctx.internResult(self.gpa, target, typeck.TY_I64), .val = slot };
    }
    if (target < self.tctx.types.len and self.tctx.types.items(.tag)[target] == .string_ty)
        return self.emitResultOk(try self.copyBuffer(target, input), typeck.TY_ERROR);
    if (self.tctx.structNameSym(target)) |owner| {
        const trait_name = try self.ws.interner.intern(self.gpa, "FromStr");
        const method = try self.ws.interner.intern(self.gpa, "from_str");
        if (self.lookupTraitMethod(target, owner, trait_name, method)) |item| {
            const id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, target, @splat(typeck.TY_ERROR));
            return self.emitPreEvaluatedCall(id, null, &.{input});
        }
    }
    return error.UnsupportedConstruct;
}

pub fn parseErrorType(self: *FnLowerer, target: TypeId) !TypeId {
    if (addressNeedsPort(self, target) != null)
        return self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, "AddrParseError"));
    if (self.tctx.isFloat(target))
        return self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, "ParseFloatError"));
    if (!self.tctx.isInt(target)) return typeck.TY_I64;
    return self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, "ParseIntError"));
}

pub fn parseFloat(self: *FnLowerer, ty: TypeId, input: Val) anyerror!Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const ten = try b.constU64(10);
    const result_ty = try self.tctx.internResult(self.gpa, ty, try self.parseErrorType(ty));
    const slot = try self.emitEntryAlloca(16, 8);
    const start = try b.createBlock();
    const head = try b.createBlock();
    const finish = try b.createBlock();
    const done = try b.createBlock();
    // Empty input and a bare sign both fail, with distinct error codes.
    const nonempty = try b.cmp(.cmp_ult, zero, input.len);
    try b.store64(slot, one, 0);
    try b.store64(slot, nonempty, 8);
    try b.branch(nonempty, start, done);
    b.switchToBlock(start);
    try b.sealBlock(start);
    const prefix = try b.load8(input.val, 0);
    const minus = try b.cmp(.cmp_eq, prefix, try b.constU64('-'));
    const first = try b.bitOr(minus, try b.cmp(.cmp_eq, prefix, try b.constU64('+')));
    const State = struct {
        pos: ValueId,
        digits: ValueId,
        point: ValueId,
        scale: ValueId,
        exponent: ValueId,
        in_exp: ValueId,
        after_e: ValueId,
        neg_exp: ValueId,
        seen_digit: ValueId,
        valid: ValueId,
        word: ValueId,
    };
    const fields = @typeInfo(State).@"struct".field_names;
    var vars: [fields.len]VarId = undefined;
    inline for (fields, 0..) |field_name, n| {
        vars[n] = self.allocVarId();
        const initial = if (comptime std.mem.eql(u8, field_name, "pos")) first else if (comptime std.mem.eql(u8, field_name, "valid")) one else zero;
        try b.writeVar(vars[n], start, initial);
    }
    try b.branch(try b.cmp(.cmp_ult, first, input.len), head, done);

    b.switchToBlock(head);
    var s: State = undefined;
    inline for (fields, 0..) |field_name, n| @field(s, field_name) = try b.readVar(vars[n], head);
    const ch = try b.load8(try b.gep(input.val, s.pos, 1), 0);
    const lower = try b.bitOr(ch, try b.constU64(32));
    const digit = try b.sub(ch, try b.constU64('0'));
    const decimal = try b.cmp(.cmp_ult, digit, ten);
    const dot = try b.bitAnd(try b.cmp(.cmp_eq, ch, try b.constU64('.')), try b.cmp(.cmp_eq, try b.bitOr(s.point, s.in_exp), zero));
    const mantissa = try b.bitXor(s.in_exp, one);
    const e = try b.bitAnd(try b.cmp(.cmp_eq, lower, try b.constU64('e')), try b.bitAnd(mantissa, s.seen_digit));
    const negative = try b.cmp(.cmp_eq, ch, try b.constU64('-'));
    const sign = try b.bitAnd(s.after_e, try b.bitOr(negative, try b.cmp(.cmp_eq, ch, try b.constU64('+'))));
    const legal = try b.bitOr(try b.bitOr(decimal, dot), try b.bitOr(e, sign));
    // Keep up to 19 significant digits. Further integral digits move
    // the decimal point, and further fractional digits leave it fixed.
    const full = try b.cmp(.cmp_ule, try b.constU64(1_000_000_000_000_000_000), s.digits);
    const take = try b.bitAnd(decimal, mantissa);
    const append = try b.bitAnd(take, try b.bitXor(full, one));
    const exp_digit = try b.bitAnd(try b.bitAnd(decimal, s.in_exp), try b.cmp(.cmp_ult, s.exponent, try b.constU64(1 << 56)));
    const next = State{
        .pos = try b.add(s.pos, one),
        .digits = try b.select(.u64, append, try b.add(try b.mul(s.digits, ten), digit), s.digits),
        .point = try b.bitOr(s.point, dot),
        .scale = try b.add(s.scale, try b.select(.u64, take, try b.sub(full, s.point), zero)),
        .exponent = try b.select(.u64, exp_digit, try b.add(try b.mul(s.exponent, ten), digit), s.exponent),
        .in_exp = try b.bitOr(s.in_exp, e),
        .after_e = e,
        .neg_exp = try b.bitOr(s.neg_exp, try b.bitAnd(sign, negative)),
        .seen_digit = try b.select(.u64, e, zero, try b.bitOr(decimal, s.seen_digit)),
        .valid = try b.bitAnd(s.valid, legal),
        .word = try b.bitOr(try b.shl(s.word, try b.constU64(8)), lower),
    };
    inline for (fields, 0..) |field_name, n| try b.writeVar(vars[n], head, @field(next, field_name));
    try b.branch(try b.cmp(.cmp_ult, next.pos, input.len), head, finish);
    try b.sealBlock(head);

    b.switchToBlock(finish);
    try b.sealBlock(finish);
    const power = try b.add(next.scale, try b.select(.u64, next.neg_exp, try b.sub(zero, next.exponent), next.exponent));
    const divide = try b.cmp(.cmp_lt, power, zero);
    const magnitude = try b.select(.u64, divide, try b.sub(zero, power), power);
    const limit = try b.constU64(511);
    const bounded = try b.select(.u64, try b.cmp(.cmp_ult, magnitude, limit), magnitude, limit);
    // Build the factor first so ordinary powers through 10^22 use
    // a single rounded operation. Split off 10^256 to avoid overflow.
    var scale = try b.constU64(@bitCast(@as(f64, 1)));
    inline for ([_]f64{ 1e1, 1e2, 1e4, 1e8, 1e16, 1e32, 1e64, 1e128 }, 0..) |factor, bit| {
        const scaled = try b.fmul(scale, try b.constU64(@bitCast(factor)));
        const mask = try b.constU64(1 << bit);
        scale = try b.select(.u64, try b.cmp(.cmp_eq, try b.bitAnd(bounded, mask), mask), scaled, scale);
    }
    const significand = try b.u64ToF64(next.digits);
    const small = try b.select(.u64, divide, try b.fdiv(significand, scale), try b.fmul(significand, scale));
    const high = try b.constU64(@bitCast(@as(f64, 1e256)));
    const large = try b.select(.u64, divide, try b.fdiv(small, high), try b.fmul(small, high));
    var value = try b.select(.u64, try b.cmp(.cmp_ult, bounded, try b.constU64(256)), small, large);
    var valid = try b.bitAnd(next.valid, next.seen_digit);
    const len = try b.sub(input.len, first);
    inline for (.{ "inf", "infinity", "nan" }) |word| {
        const code = comptime blk: {
            var packed_word: u64 = 0;
            for (word) |byte| packed_word = (packed_word << 8) | byte;
            break :blk packed_word;
        };
        const match = try b.bitAnd(try b.cmp(.cmp_eq, len, try b.constU64(word.len)), try b.cmp(.cmp_eq, next.word, try b.constU64(code)));
        const special = if (comptime std.mem.eql(u8, word, "nan")) std.math.nan(f64) else std.math.inf(f64);
        value = try b.select(.u64, match, try b.constU64(@bitCast(special)), value);
        valid = try b.bitOr(valid, match);
    }
    const signed = try b.bitOr(value, try b.shl(minus, try b.constU64(63)));
    const bits = if (ty == typeck.TY_F32) try self.packF32(signed) else signed;
    try b.store64(slot, try b.bitXor(valid, one), 0);
    try b.store64(slot, try b.select(.u64, valid, bits, one), 8);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
}

pub fn parseInteger(self: *FnLowerer, ty: TypeId, input: Val, radix: ValueId) anyerror!Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const signed = self.tctx.isSigned(ty);
    const wide = self.tctx.isInt128(ty);
    const result_ty = try self.tctx.internResult(self.gpa, ty, try self.parseErrorType(ty));
    const layout = self.tctx.layoutOf(result_ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const failure = self.allocVarId();
    try b.writeVar(failure, b.current_block, zero);
    const pos = self.allocVarId();
    const acc = self.allocVarId();
    const high = if (wide) self.allocVarId() else undefined;
    const start = try b.createBlock();
    const head = try b.createBlock();
    const advance = try b.createBlock();
    const fail = try b.createBlock();
    const ok = try b.createBlock();
    const done = try b.createBlock();
    const valid_base = try b.cmp(.cmp_ule, try b.sub(radix, try b.constU64(2)), try b.constU64(34));
    try b.branch(try b.bitAnd(valid_base, try b.cmp(.cmp_ult, zero, input.len)), start, fail);

    b.switchToBlock(start);
    try b.sealBlock(start);
    const prefix = try b.load8(input.val, 0);
    const plus = try b.cmp(.cmp_eq, prefix, try b.constU64('+'));
    const minus = if (signed) try b.cmp(.cmp_eq, prefix, try b.constU64('-')) else zero;
    const first = try b.bitOr(plus, minus);
    try b.writeVar(failure, start, one);
    try b.writeVar(pos, start, first);
    try b.writeVar(acc, start, zero);
    var lo: ValueId = undefined;
    var hi: ValueId = undefined;
    var tail: ValueId = undefined;
    if (wide) {
        try b.writeVar(high, start, zero);
        // Divide the exact magnitude limit once, including |i128::MIN|.
        const max_lo = try b.add(try b.constU64(std.math.maxInt(u64)), minus);
        const max_hi = try b.add(try b.constU64(if (signed) std.math.maxInt(i64) else std.math.maxInt(u64)), minus);
        const div = try self.emitEntryAlloca(32, 8);
        _ = try b.call(try self.helper(.udiv128), .void, &.{ div, max_lo, max_hi, radix, zero });
        lo = try b.load64(div, 0);
        hi = try b.load64(div, 8);
        tail = try b.load64(div, 16);
    }
    try b.branch(try b.cmp(.cmp_ult, first, input.len), head, fail);

    b.switchToBlock(head);
    const i = try b.readVar(pos, head);
    const prev = try b.readVar(acc, head);
    const ch = try b.load8(try b.gep(input.val, i, 1), 0);
    const digit = try self.radixDigit(ch, radix);
    const upper = if (wide) try b.readVar(high, head) else zero;
    // Accumulate magnitudes so the most negative signed value is legal.
    const fits = if (wide) blk: {
        const low_ok = try b.select(.u64, try b.cmp(.cmp_eq, prev, lo), try b.cmp(.cmp_ule, digit, tail), try b.cmp(.cmp_ult, prev, lo));
        break :blk try b.select(.u64, try b.cmp(.cmp_eq, upper, hi), low_ok, try b.cmp(.cmp_ult, upper, hi));
    } else blk: {
        const bits = self.tctx.layoutOf(ty).size * 8 - @as(u32, @intFromBool(signed));
        const max = try b.add(try b.constU64(@as(u64, std.math.maxInt(u64)) >> @intCast(64 - bits)), minus);
        break :blk try b.cmp(.cmp_ule, prev, try b.udiv(try b.sub(max, digit), radix));
    };
    const valid_digit = try b.cmp(.cmp_ult, digit, radix);
    try b.writeVar(failure, head, try b.select(.u64, valid_digit, try b.add(try b.constU64(2), minus), one));
    try b.branch(try b.bitAnd(valid_digit, fits), advance, fail);

    b.switchToBlock(advance);
    try b.sealBlock(advance);
    const product = try b.mul(prev, radix);
    const value = try b.add(product, digit);
    const next_high = if (wide) try b.add(try b.add(try b.mul(upper, radix), try b.umulh(prev, radix)), try b.addsC(product, digit)) else zero;
    if (wide) try b.writeVar(high, advance, next_high);
    const next = try b.add(i, one);
    try b.writeVar(acc, advance, value);
    try b.writeVar(pos, advance, next);
    try b.branch(try b.cmp(.cmp_ult, next, input.len), head, ok);
    try b.sealBlock(head);

    b.switchToBlock(ok);
    try b.sealBlock(ok);
    try b.store64(slot, zero, 0);
    try b.store64(slot, if (signed) try b.select(.u64, minus, try b.sub(zero, value), value) else value, 8);
    if (wide) {
        const neg_high = try b.sub(try b.sub(zero, next_high), try b.subsB(zero, value));
        try b.store64(slot, try b.select(.u64, minus, neg_high, next_high), 16);
    }
    try b.jump(done);
    b.switchToBlock(fail);
    try b.sealBlock(fail);
    try b.store64(slot, one, 0);
    try b.store64(slot, try b.readVar(failure, fail), 8);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .agg_ptr, .ty = result_ty, .val = slot };
}

pub fn resolveTypeSpan(self: *FnLowerer, start: u32, end: u32) Allocator.Error!TypeId {
    if (end == start + 5 and (std.mem.eql(u8, self.tokSlice(start), "std") or std.mem.eql(u8, self.tokSlice(start), "core")) and
        std.mem.eql(u8, self.tokSlice(start + 1), "::") and std.mem.eql(u8, self.tokSlice(start + 2), "net") and
        std.mem.eql(u8, self.tokSlice(start + 3), "::"))
    {
        const leaf = self.tokSlice(end - 1);
        inline for (.{ "SocketAddr", "SocketAddrV4", "Ipv4Addr", "IpAddr" }) |addr| {
            if (std.mem.eql(u8, leaf, addr)) {
                const socket = comptime std.mem.startsWith(u8, addr, "Socket");
                return netStruct(self, "$net::" ++ addr, if (socket) &.{ "ip", "port" } else &.{"ip"}, if (socket) &.{ typeck.TY_U32, typeck.TY_U16 } else &.{typeck.TY_U32}) catch |err| switch (err) {
                    error.UnsupportedConstruct => return typeck.TY_ERROR,
                    else => |e| return e,
                };
            }
        }
    }
    // A bare lock constructor has no generic arguments of its own. Recover
    // the annotated owner from the enclosing let (emitted after its initializer).
    if (self.lock_binding != parser.null_node and end == start + 1) {
        const name = self.tokSlice(start);
        const rw = std.mem.eql(u8, name, "RwLock");
        const a = self.ast();
        const stmt = self.lock_binding + 1;
        if ((rw or std.mem.eql(u8, name, "Mutex")) and stmt < a.nodes.len and a.nodes.items(.tag)[stmt] == .stmt_let) {
            const info = a.letInfo(stmt);
            if (info.init_expr == self.lock_binding and info.ty != parser.null_node) {
                const ty = try root.resolveLowerTypeInAst(a, self.gpa, self.ws, self.res, self.tctx, self.file_id, info.ty, &self.localSubst());
                if (self.tctx.types.items(.tag)[ty] == .mutex_ty and self.tctx.types.items(.b)[ty] == @as(u32, @intFromBool(rw))) return ty;
            }
        }
    }
    return typeck.resolveTypePathTokens(
        self.gpa,
        self.ws,
        self.res,
        self.tctx,
        self.file_id,
        start,
        end,
        &self.localSubst(),
    );
}

pub fn isBorrowedPathConstructor(owner: []const u8, name: []const u8) bool {
    if (std.mem.eql(u8, owner, "OsStr")) return std.mem.eql(u8, name, "from_bytes") or std.mem.eql(u8, name, "new");
    return std.mem.eql(u8, owner, "Path") and std.mem.eql(u8, name, "new");
}

pub fn borrowedConstructor(self: *FnLowerer, owner: []const u8, input: Val) !Val {
    var view = try self.borrowedPath(input);
    if (std.mem.eql(u8, owner, "OsStr")) view.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
    return view;
}

pub fn borrowedPath(self: *FnLowerer, input: Val) !Val {
    var view = try self.coerceToByteSlice(input);
    view.ty = try self.tctx.internPathRef(self.gpa, false);
    return view;
}

// Empty means exhausted. Keep the root and leading dot but skip interior dots.
pub fn nextPathPart(self: *FnLowerer, path: Val, cursor: VarId, reverse: bool) !Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const slash = try b.constU64('/');
    const scan = try b.createBlock();
    const inspect = try b.createBlock();
    const done = try b.createBlock();
    const pos = self.allocVarId();
    const size = self.allocVarId();
    try b.jump(scan);
    b.switchToBlock(scan);
    const i = try b.readVar(cursor, scan);
    try b.writeVar(pos, scan, i);
    try b.writeVar(size, scan, zero);
    try b.branch(try b.cmp(.cmp_eq, i, if (reverse) zero else path.len), done, inspect);
    b.switchToBlock(inspect);
    try b.sealBlock(inspect);
    const edge = if (reverse) try b.sub(i, one) else i;
    const ptr = try b.gep(path.val, edge, 1);
    const byte = try b.load8(ptr, 0);
    const separator = try b.cmp(.cmp_eq, byte, slash);
    var start = i;
    var end = i;
    if (reverse) {
        const prev = try b.call(try self.helper(.memrchr), .u64, &.{ path.val, slash, edge });
        start = try b.select(.u64, separator, edge, try b.add(prev, one));
    } else {
        const remaining = try b.sub(path.len, i);
        const offset = try b.memchr(ptr, slash, remaining);
        const len = try b.select(.u64, try b.cmp(.cmp_ult, offset, remaining), offset, remaining);
        end = try b.add(i, try b.select(.u64, separator, one, len));
    }
    const length = try b.sub(end, start);
    const dot = try b.bitAnd(try b.cmp(.cmp_eq, byte, try b.constU64('.')), try b.cmp(.cmp_eq, length, one));
    const skip = try b.bitAnd(try b.cmp(.cmp_ne, start, zero), try b.bitOr(separator, dot));
    try b.writeVar(pos, b.current_block, start);
    try b.writeVar(size, b.current_block, length);
    try b.writeVar(cursor, b.current_block, if (reverse) start else end);
    try b.branch(skip, scan, done);
    try b.sealBlock(scan);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .slice, .ty = path.ty, .val = try b.gep(path.val, try b.readVar(pos, done), 1), .len = try b.readVar(size, done) };
}

pub fn pathPartRank(self: *FnLowerer, part: Val) !ValueId {
    const b = &self.b;
    // Both callers branch on exhaustion first. Only the root component
    // starts with '/', and a second byte is needed only for "..".
    const one = try b.constU64(1);
    const two = try b.constU64(2);
    const dot = try b.constU64('.');
    const first = try b.load8(part.val, 0);
    const pair = try b.cmp(.cmp_eq, part.len, two);
    const last = try b.load8(try b.gep(part.val, pair, 1), 0);
    const parent = try b.bitAnd(pair, try b.cmp(.cmp_eq, last, dot));
    const normal = try b.constU64(3);
    const dotted = try b.select(.u64, try b.cmp(.cmp_eq, part.len, one), one, try b.select(.u64, parent, two, normal));
    const relative = try b.select(.u64, try b.cmp(.cmp_eq, first, dot), dotted, normal);
    return b.select(.u64, try b.cmp(.cmp_eq, first, try b.constU64('/')), try b.constU64(0), relative);
}

// Unix Path::cmp compares Component variants first, then OsStr bytes.
pub fn comparePaths(self: *FnLowerer, x: Val, y: Val, depth: u8) anyerror!KeyOrder {
    const b = &self.b;
    const left = try self.iteratorCounter();
    const right = try self.iteratorCounter();
    const scan = try b.createBlock();
    const less = self.allocVarId();
    const equal = self.allocVarId();
    const zero = try b.constU64(0);
    try b.jump(scan);
    b.switchToBlock(scan);
    var a = try self.nextPathPart(x, left, false);
    var d = try self.nextPathPart(y, right, false);
    // Both component scans emit loops. Keep their results before their
    // consumers in linear SSA order, including the exhaustion edge.
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.writeVar(less, b.current_block, try b.cmp(.cmp_ult, a.len, d.len));
    try b.writeVar(equal, b.current_block, try b.cmp(.cmp_eq, a.len, d.len));
    try b.branch(try b.bitOr(try b.cmp(.cmp_eq, a.len, zero), try b.cmp(.cmp_eq, d.len, zero)), done, body);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const first = try self.pathPartRank(a);
    const second = try self.pathPartRank(d);
    const same = try b.cmp(.cmp_eq, first, second);
    a.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
    d.ty = a.ty;
    const bytes = try self.compareKeyFields(a, d, depth + 1);
    try b.writeVar(less, b.current_block, try b.select(.u64, same, bytes.less, try b.cmp(.cmp_ult, first, second)));
    try b.writeVar(equal, b.current_block, zero);
    try b.branch(try b.bitAnd(same, bytes.equal), scan, done);
    try b.sealBlock(scan);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .less = try b.readVar(less, done), .equal = try b.readVar(equal, done) };
}

pub fn pathSequence(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const collect = args.len == 0 and std.mem.eql(u8, name, "components");
    const strip = std.mem.eql(u8, name, "strip_prefix");
    const reverse = std.mem.eql(u8, name, "ends_with");
    if (!collect) {
        if (args.len != 1 or !(strip or reverse or std.mem.eql(u8, name, "starts_with"))) return null;
        const ty = self.tctx.derefAll(recv.ty);
        if (!self.tctx.isPathRef(recv.ty) and ty != try self.pathBufType()) return null;
    }
    const path = try self.borrowedPath(recv);
    const b = &self.b;
    const zero = try b.constU64(0);
    const cursor = self.allocVarId();
    try b.writeVar(cursor, b.current_block, if (reverse) path.len else zero);
    const scan = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    if (collect) {
        const component = try self.tctx.internPathComponent(self.gpa, self.ws);
        const parts = try self.newVec(component);
        try b.jump(scan);
        b.switchToBlock(scan);
        const part = try self.nextPathPart(path, cursor, false);
        try b.branch(try b.cmp(.cmp_eq, part.len, zero), done, body);
        b.switchToBlock(body);
        try b.sealBlock(body);
        const discr = try self.pathPartRank(part);
        const slot = try self.emitEnumSlot(component, 0);
        try b.store64(slot, discr, 0);
        // Retain the source view for as_os_str even on unit variants.
        try b.store64(slot, part.val, 8);
        try b.store64(slot, part.len, 16);
        try self.pushVec(parts, .{ .kind = .agg_ptr, .ty = component, .val = slot });
        try b.jump(scan);
        try b.sealBlock(scan);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return try self.vecIntoIter(parts, component);
    }
    const pattern = try self.borrowedPath(try self.lowerExpr(args[0]));
    const other = self.allocVarId();
    try b.writeVar(other, b.current_block, if (reverse) pattern.len else zero);
    try b.jump(scan);
    b.switchToBlock(scan);
    const expected = try self.nextPathPart(pattern, other, reverse);
    const matched = try b.cmp(.cmp_eq, expected.len, zero);
    try b.branch(matched, done, body);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const actual = try self.nextPathPart(path, cursor, reverse);
    try b.branch(try self.sequenceEq(actual, expected), scan, done);
    try b.sealBlock(scan);
    b.switchToBlock(done);
    try b.sealBlock(done);
    if (!strip) return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = matched };
    const first = try self.nextPathPart(path, cursor, false);
    const back = self.allocVarId();
    try b.writeVar(back, b.current_block, path.len);
    const last = try self.nextPathPart(path, back, true);
    const span = try b.sub(try b.add(last.val, last.len), first.val);
    const len = try b.select(.u64, try b.cmp(.cmp_eq, first.len, zero), zero, span);
    const result = try self.emitResultOk(.{ .kind = .slice, .ty = path.ty, .val = first.val, .len = len }, typeck.TY_ERROR);
    try b.store64(result.val, try b.cmp(.cmp_eq, matched, zero), 0);
    return result;
}

pub fn newLock(self: *FnLowerer, value: Val, ty: TypeId) !Val {
    const layout = self.tctx.layoutOf(ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    try self.b.store64(slot, try self.b.constU64(0), 0);
    try self.emitStoreTyped(slot, 8, value.ty, value);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn boxValue(self: *FnLowerer, owner: []const u8, value: Val, hint_ty: TypeId, inner_hint: TypeId) anyerror!Val {
    var iv = value;
    if (self.isBoxedError(hint_ty)) return self.boxErrorMessage(hint_ty, iv);
    if (self.tctx.dynIteratorItem(self.ws, inner_hint)) |item| {
        if (iv.ty == hint_ty and iv.kind == .dyn_obj) return iv;
        if (self.iterators.get(iv.val)) |spec|
            return try self.reifyLazyIterator(spec, item) orelse return error.UnsupportedConstruct;
    }
    // A local adapter handle cannot escape its SSA frame in a box.
    if (self.tctx.types.items(.tag)[inner_hint] == .vec_ty and self.tctx.types.items(.b)[inner_hint] == 1) {
        iv = try self.iteratorArgument(iv, self.bufferElem(inner_hint));
        if (iv.ty != inner_hint) return error.UnsupportedConstruct;
    }
    // Keep concrete closure identity until a trait-object coercion.
    // A dyn layout cannot hold an arbitrary inline environment.
    if (self.tctx.types.items(.tag)[inner_hint] == .dyn_callable and
        self.tctx.types.items(.tag)[iv.ty] != .closure_ty) return error.UnsupportedConstruct;
    const unsize = self.tctx.types.items(.tag)[inner_hint] == .dyn_trait;
    const inner_ty = if (unsize or self.tctx.types.items(.tag)[iv.ty] == .closure_ty or inner_hint == typeck.TY_ERROR or FnLowerer.typeHasParam(self.tctx, inner_hint)) iv.ty else inner_hint;
    const layout = self.tctx.layoutOf(inner_ty);
    const shared = !std.mem.eql(u8, owner, "Box");
    const header: u64 = if (shared) 16 else 0;
    // Tagged pointers use all low bits guaranteed by the payload layout.
    const mask: u64 = if (layout.@"align" > 16) layout.@"align" - 1 else 0;
    const base = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(mask + header + @max(layout.size, 8))});
    const raw = if (mask == 0) base else blk: {
        const end = try self.b.add(base, try self.b.constU64(mask + header));
        const payload = try self.b.bitAnd(end, try self.b.constU64(~mask));
        break :blk try self.b.sub(payload, try self.b.constU64(header));
    };
    const heap_ptr = if (shared) blk: {
        const one = try self.b.constU64(1);
        try self.b.store64(raw, one, 0);
        try self.b.store64(raw, one, 8);
        break :blk try self.b.gep(raw, try self.b.constU64(header), 1);
    } else raw;
    try self.emitStoreTyped(heap_ptr, 0, inner_ty, iv);
    const boxed_ty = if (shared) try self.tctx.internArc(self.gpa, inner_ty) else try self.tctx.internBox(self.gpa, inner_ty);
    const boxed = Val{ .kind = .scalar, .ty = boxed_ty, .val = heap_ptr };
    if (unsize or self.tctx.types.items(.tag)[inner_hint] == .dyn_callable) return self.coercePair(boxed, hint_ty);
    return boxed;
}

pub fn boxSlice(self: *FnLowerer, input: Val, owner: []const u8, hint: TypeId) anyerror!Val {
    const source = try self.loadThroughRefs(input);
    const tag = self.tctx.types.items(.tag)[source.ty];
    const string = tag == .string_ty or self.tctx.derefAll(source.ty) == typeck.TY_STR;
    const elem = if (string) typeck.TY_U8 else switch (tag) {
        .array, .vec_ty => self.bufferElem(source.ty),
        else => self.tctx.sliceElemType(source.ty) orelse return error.UnsupportedConstruct,
    };
    if (elem == typeck.TY_ERROR) return error.UnsupportedConstruct;
    const inner = if (string) typeck.TY_STR else try self.tctx.internSlice(self.gpa, elem);
    if (hint != typeck.TY_ERROR and hint != inner) return error.UnsupportedConstruct;

    var slice = try self.coerceToByteSlice(source);
    const layout = self.tctx.layoutOf(elem);
    const b = &self.b;
    const dangling = try b.constU64(layout.@"align");
    if (input.ty == source.ty and (tag == .vec_ty or tag == .string_ty)) {
        // Move the allocation, preserving a non-null pointer even for empty buffers.
        const empty = try b.cmp(.cmp_eq, slice.val, try b.constU64(0));
        slice.val = try b.select(.ptr, empty, dangling, slice.val);
    } else {
        // Borrowed data may point into the caller's frame. Allocate exactly
        // the owned extent and clone elements using the same rules as Vec.
        const stride = @max(1, layout.size);
        try self.emitBoundsCheck(try b.cmp(.cmp_ule, slice.len, try b.constU64(@as(u64, std.math.maxInt(i64)) / stride)));
        const bytes = try b.mul(slice.len, try b.constU64(stride));
        const copy = try b.createBlock();
        const done = try b.createBlock();
        const data = self.allocVarId();
        try b.writeVar(data, b.current_block, dangling);
        try b.branch(bytes, copy, done);
        b.switchToBlock(copy);
        try b.sealBlock(copy);
        const ptr = try b.call(try self.helper(.box_alloc), .ptr, &.{bytes});
        if (self.tctx.types.items(.tag)[elem] == .prim)
            try self.moveBytes(ptr, slice.val, bytes, null)
        else
            try self.transferElements(ptr, slice, elem, .clone);
        try b.writeVar(data, b.current_block, ptr);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        slice.val = try b.readVar(data, done);
    }
    slice.ty = if (std.mem.eql(u8, owner, "Box")) try self.tctx.internBox(self.gpa, inner) else try self.tctx.internArc(self.gpa, inner);
    return slice;
}

pub fn isCopyPayload(self: *FnLowerer, ty: TypeId) !bool {
    if (self.tctx.isManuallyDrop(ty)) return self.isCopyPayload(self.tctx.types.items(.a)[ty]);
    if (self.tctx.wrappingInner(ty)) |inner| return self.isCopyPayload(inner);
    const a = self.tctx.types.items(.a)[ty];
    const b = self.tctx.types.items(.b)[ty];
    switch (self.tctx.types.items(.tag)[ty]) {
        .prim, .ref_imm, .ptr_const, .ptr_mut, .fn_ptr => return true,
        .array, .option_ty => return self.isCopyPayload(a),
        .result_ty => return try self.isCopyPayload(a) and try self.isCopyPayload(b),
        .tuple => {
            for (self.tctx.extra_types.items[a .. a + b]) |elem| {
                if (!try self.isCopyPayload(elem)) return false;
            }
            return true;
        },
        .struct_ty, .enum_ty => {
            const decl = receiverItem(self.tctx, ty);
            if (decl == NONE) return false;
            const derives = self.res.item_derives.get(decl) orelse parser.DeriveFlags{};
            return derives.copy or self.res.hasItemTraitImpl(decl, try self.ws.interner.intern(self.gpa, "Copy"));
        },
        else => return false,
    }
}

pub fn cellValue(self: *FnLowerer, value: Val, ty: TypeId) !Val {
    const inner = self.tctx.types.items(.a)[ty];
    const layout = self.tctx.layoutOf(inner);
    const slot = try self.emitEntryAlloca(@max(layout.size, 1), layout.@"align");
    try self.emitStoreTyped(slot, 0, inner, value);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn neonMax(self: *FnLowerer, x: ValueId, y: ValueId) !ValueId {
    return self.b.select(.u64, try self.b.cmp(.cmp_ult, x, y), y, x);
}

pub fn neonVector(self: *FnLowerer, suffix: []const u8, wide: bool) !TypeId {
    for (resolve.neon_lanes) |lane| {
        if (!std.mem.eql(u8, lane, suffix)) continue;
        const bits = try std.fmt.parseInt(u32, lane[1..], 10);
        const width: u32 = if (wide) 128 else 64;
        var buf: [16]u8 = undefined;
        const name = try std.fmt.bufPrint(&buf, "{s}int{s}x{d}_t", .{ if (lane[0] == 'u') "u" else "", lane[1..], width / bits });
        return try self.tctx.neonType(self.gpa, self.ws, name) orelse error.UnsupportedConstruct;
    }
    return error.UnsupportedConstruct;
}

pub fn lowerNeonFamily(self: *FnLowerer, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const split = std.mem.indexOfScalar(u8, name, '_') orelse return null;
    const stem = name[0..split];
    const suffix = name[split + 1 ..];
    const wide = std.mem.endsWith(u8, stem, "q");
    if (std.mem.eql(u8, stem, "vreinterpret") or std.mem.eql(u8, stem, "vreinterpretq")) {
        if (args.len != 1) return error.UnsupportedConstruct;
        const sep = std.mem.indexOfScalar(u8, suffix, '_') orelse return error.UnsupportedConstruct;
        const dst = try self.neonVector(suffix[0..sep], wide);
        const source_ty = try self.neonVector(suffix[sep + 1 ..], wide);
        const input = try self.lowerExprWithHint(args[0], source_ty);
        if (input.kind != .agg_ptr or self.tctx.layoutOf(input.ty).size != self.tctx.layoutOf(dst).size) return error.UnsupportedConstruct;
        return .{ .kind = .agg_ptr, .ty = dst, .val = input.val };
    }
    const combine = std.mem.eql(u8, stem, "vcombine");
    if (!combine and !std.mem.eql(u8, stem, "vdup") and !std.mem.eql(u8, stem, "vdupq")) return null;
    if (args.len != @as(usize, if (combine) 2 else 1)) return error.UnsupportedConstruct;
    if (!combine and !std.mem.startsWith(u8, suffix, "n_")) return error.UnsupportedConstruct;
    const ty = try self.neonVector(if (combine) suffix else suffix[2..], wide or combine);
    const layout = self.tctx.layoutOf(ty);
    const out = try self.emitEntryAlloca(layout.size, layout.@"align");
    if (combine) {
        const half = try self.neonVector(suffix, false);
        for (args, 0..) |arg, i| {
            const v = try self.lowerExprWithHint(arg, half);
            try self.emitStoreTyped(out, @intCast(i * 8), half, v);
        }
    } else {
        const elem = self.tctx.types.items(.a)[ty];
        const v = try self.lowerExprWithHint(args[0], elem);
        const step = self.tctx.layoutOf(elem).size;
        var off: u32 = 0;
        while (off < layout.size) : (off += step) try self.emitStoreTyped(out, off, elem, v);
    }
    return .{ .kind = .agg_ptr, .ty = ty, .val = out };
}

pub fn lowerNeon(self: *FnLowerer, op: resolve.NeonIntrinsic, args: []const NodeIndex) anyerror!Val {
    const arity: usize = switch (op) {
        .vcreate_u64, .vget_low_u8, .vrev64q_u8, .vcgtzq_s8, .vld1q_u8, .vmaxvq_u8 => 1,
        .vextq_u8, .vsetq_lane_u64, .vmla_n_s32, .vmlaq_n_s32, .vmlaq_n_s16 => 3,
        .vaddq_u16, .vshr_n_u32, .vshll_n_u16, .vqdmulh_n_s32, .vqdmulhq_n_s32, .vqdmulhq_n_s16 => 2,
        .vst1q_u8, .vceqq_u8, .vandq_u8, .vorrq_u8, .veorq_u8, .vpmaxq_u8, .vshrn_n_u16, .vshrq_n_u8, .vqtbl1q_u8, .vget_lane_u64, .vgetq_lane_u64 => 2,
    };
    if (args.len != arity) return error.UnsupportedConstruct;
    const hint: TypeId = switch (op) {
        .vcreate_u64, .vsetq_lane_u64 => typeck.TY_U64,
        .vld1q_u8, .vst1q_u8 => try self.tctx.internPtr(self.gpa, typeck.TY_U8, op == .vst1q_u8),
        else => typeck.TY_ERROR,
    };
    const x = try self.toScalar(try self.lowerExprWithHint(args[0], hint));
    const y_hint = switch (op) {
        .vqdmulh_n_s32, .vqdmulhq_n_s32 => typeck.TY_I32,
        .vqdmulhq_n_s16 => typeck.TY_I16,
        else => typeck.TY_ERROR,
    };
    const y = if (arity >= 2) try self.toScalar(try self.lowerExprWithHint(args[1], y_hint)) else undefined;
    const b = &self.b;
    const name: []const u8 = switch (op) {
        .vst1q_u8 => {
            try self.emitCopyBytes(x, y, 16);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        },
        .vget_lane_u64, .vgetq_lane_u64 => {
            const ptr = if (op == .vget_lane_u64) x else try b.gep(x, try b.bitAnd(y, try b.constU64(1)), 8);
            return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try b.load64(ptr, 0) };
        },
        .vmaxvq_u8 => {
            var maximum = try b.load8(x, 0);
            for (1..16) |k| maximum = try self.neonMax(maximum, try b.load8(x, @intCast(k)));
            return .{ .kind = .scalar, .ty = typeck.TY_U8, .val = maximum };
        },
        .vcreate_u64 => "uint64x1_t",
        .vsetq_lane_u64 => "uint64x2_t",
        .vaddq_u16 => "uint16x8_t",
        .vshr_n_u32 => "uint32x2_t",
        .vshll_n_u16 => "uint32x4_t",
        .vmla_n_s32, .vqdmulh_n_s32 => "int32x2_t",
        .vmlaq_n_s32, .vqdmulhq_n_s32 => "int32x4_t",
        .vmlaq_n_s16, .vqdmulhq_n_s16 => "int16x8_t",
        .vget_low_u8, .vshrn_n_u16 => "uint8x8_t",
        else => "uint8x16_t",
    };
    const ty = try self.tctx.neonType(self.gpa, self.ws, name) orelse return error.UnsupportedConstruct;
    const layout = self.tctx.layoutOf(ty);
    const out = try self.emitEntryAlloca(layout.size, layout.@"align");
    switch (op) {
        .vcreate_u64 => try b.store64(out, x, 0),
        .vget_low_u8 => try self.emitCopyBytes(out, x, 8),
        .vsetq_lane_u64 => {
            const lane = try self.toScalar(try self.lowerExpr(args[2]));
            try self.emitCopyBytes(out, y, 16);
            try b.store64(try b.gep(out, try b.bitAnd(lane, try b.constU64(1)), 8), x, 0);
        },
        .vrev64q_u8 => for (0..16) |i| {
            const off: u32 = @intCast(i);
            try b.store8(out, try b.load8(x, off ^ 7), off);
        },
        .vcgtzq_s8, .vaddq_u16, .vshr_n_u32, .vshll_n_u16, .vmla_n_s32, .vmlaq_n_s32, .vmlaq_n_s16, .vqdmulh_n_s32, .vqdmulhq_n_s32, .vqdmulhq_n_s16 => {
            const elem = self.tctx.types.items(.a)[ty];
            const source_ty = switch (op) {
                .vcgtzq_s8 => typeck.TY_I8,
                .vshll_n_u16 => typeck.TY_U16,
                else => elem,
            };
            const step = self.tctx.layoutOf(elem).size;
            const factor = switch (op) {
                .vmla_n_s32, .vmlaq_n_s32, .vmlaq_n_s16 => try self.toScalar(try self.lowerExprWithHint(args[2], elem)),
                .vqdmulh_n_s32, .vqdmulhq_n_s32, .vqdmulhq_n_s16 => try self.signExtendFromType(y, elem),
                else => undefined,
            };
            var off: u32 = 0;
            while (off < layout.size) : (off += step) {
                const lhs = (try self.emitLoadTyped(x, if (op == .vshll_n_u16) off / 2 else off, source_ty)).val;
                const result = switch (op) {
                    .vcgtzq_s8 => try b.select(.u64, try b.cmp(.cmp_lt, try b.constU64(0), lhs), try b.constU64(255), try b.constU64(0)),
                    .vaddq_u16 => try b.add(lhs, (try self.emitLoadTyped(y, off, elem)).val),
                    .vshr_n_u32 => try b.lsr(lhs, y),
                    .vshll_n_u16 => try b.shl(lhs, y),
                    .vmla_n_s32, .vmlaq_n_s32, .vmlaq_n_s16 => try b.add(lhs, try b.mul((try self.emitLoadTyped(y, off, elem)).val, factor)),
                    .vqdmulh_n_s32, .vqdmulhq_n_s32, .vqdmulhq_n_s16 => blk: {
                        // Shift one bit less to avoid overflowing a doubled MIN * MIN.
                        const high = try b.asr(try b.mul(lhs, factor), try b.constU64(step * 8 - 1));
                        const limit = try b.constU64(if (step == 2) 0x7fff else 0x7fff_ffff);
                        break :blk try b.select(.u64, try b.cmp(.cmp_lt, limit, high), limit, high);
                    },
                    else => unreachable,
                };
                try self.emitStoreTyped(out, off, elem, .{ .kind = .scalar, .ty = elem, .val = result });
            }
        },
        .vld1q_u8 => try self.emitCopyBytes(out, x, 16),
        .vandq_u8, .vorrq_u8, .veorq_u8 => for ([_]u32{ 0, 8 }) |off| {
            const lhs = try b.load64(x, off);
            const rhs = try b.load64(y, off);
            const word = switch (op) {
                .vandq_u8 => try b.bitAnd(lhs, rhs),
                .vorrq_u8 => try b.bitOr(lhs, rhs),
                .veorq_u8 => try b.bitXor(lhs, rhs),
                else => unreachable,
            };
            try b.store64(out, word, off);
        },
        .vextq_u8 => {
            const n = try self.toScalar(try self.lowerExpr(args[2]));
            const pair = try self.emitEntryAlloca(32, 8);
            try self.emitCopyBytes(pair, x, 16);
            try self.emitCopyBytes(try b.gep(pair, try b.constU64(16), 1), y, 16);
            const start = try b.gep(pair, try b.bitAnd(n, try b.constU64(15)), 1);
            try self.emitCopyBytes(out, start, 16);
        },
        .vshrn_n_u16, .vshrq_n_u8, .vpmaxq_u8, .vceqq_u8, .vqtbl1q_u8 => for (0..layout.size) |lane| {
            const k: u32 = @intCast(lane);
            const byte = switch (op) {
                .vshrn_n_u16 => try b.lsr((try self.emitLoadTyped(x, 2 * k, typeck.TY_U16)).val, y),
                .vshrq_n_u8 => try b.lsr(try b.load8(x, k), y),
                .vpmaxq_u8 => blk: {
                    const source_ptr = if (k < 8) x else y;
                    const off = 2 * (k % 8);
                    break :blk try self.neonMax(try b.load8(source_ptr, off), try b.load8(source_ptr, off + 1));
                },
                .vceqq_u8 => blk: {
                    const eq = try b.cmp(.cmp_eq, try b.load8(x, k), try b.load8(y, k));
                    break :blk try b.select(.u64, eq, try b.constU64(255), try b.constU64(0));
                },
                .vqtbl1q_u8 => blk: {
                    const idx = try b.load8(y, k);
                    // Bound the address before loading, even for discarded lanes.
                    const ptr = try b.gep(x, try b.bitAnd(idx, try b.constU64(15)), 1);
                    const valid = try b.cmp(.cmp_ult, idx, try b.constU64(16));
                    break :blk try b.select(.u64, valid, try b.load8(ptr, 0), try b.constU64(0));
                },
                else => unreachable,
            };
            try b.store8(out, byte, k);
        },
        else => unreachable,
    }
    return .{ .kind = .agg_ptr, .ty = ty, .val = out };
}

pub fn charFromCodePoint(self: *FnLowerer, cp: Val, unchecked_char: bool, try_char: bool) !Val {
    if (!self.tctx.isInt(cp.ty)) return error.UnsupportedConstruct;
    const raw = try self.toScalar(cp);
    const cp_val = if (try_char) raw else try self.b.bitAnd(raw, try self.b.constU64(0xffffffff));
    if (unchecked_char) return .{ .kind = .scalar, .ty = typeck.TY_CHAR, .val = cp_val };
    const below = try self.b.cmp(.cmp_ult, cp_val, try self.b.constU64(0xd800));
    const above = try self.scalarRange(cp_val, 0xe000, 0x10ffff);
    const valid = try self.b.bitOr(below, above);
    if (try_char) {
        const res_ty = try self.tctx.internResult(self.gpa, typeck.TY_CHAR, typeck.TY_VOID);
        const slot = try self.emitEntryAlloca(16, 8);
        try self.b.store64(slot, try self.b.cmp(.cmp_eq, valid, try self.b.constU64(0)), 0);
        try self.b.store64(slot, cp_val, 8);
        return .{ .kind = .agg_ptr, .ty = res_ty, .val = slot };
    }
    return self.scalarOption(typeck.TY_CHAR, cp_val, valid);
}

// JoinHandle passes the first word back to its erased call target. Keep the
// block alive through pthread_join, including the worker's return storage.
pub const ThreadBlock = struct {
    pub const finished = 8;
    const thread = 16;
    const environment = 24;
    const code = 32;
    // Worker completion does not discharge the scope's obligation to join.
    pub const joined_off = 40;
    const result = 48;

    fn worker(self: *FnLowerer, abi: root.FnAbi) !FnId {
        var b = try ssa.SsaBuilder.init(self.gpa, "__blaze_thread_worker", &.{.ptr}, .ptr);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const tb = try b.param(0);
        const env = try b.load64(tb, environment);
        const target = try b.load64(tb, code);
        if (abi.has_sret) {
            const dst = try b.gep(tb, try b.constU64(result), 1);
            _ = try b.callIndirect(target, .void, &.{ dst, env });
        } else {
            const value = try b.callIndirect(target, abi.ssa_ret_type, &.{env});
            if (abi.ssa_ret_type != .void) try b.store64(tb, value, result);
        }
        try b.atomicStore(.u64, try b.gep(tb, try b.constU64(finished), 1), try b.constU64(1));
        try b.ret(try b.constTyped(.ptr, 0));
        return appendRuntimeHelper(self.gpa, self.out, try b.finish(), 1, .ptr);
    }

    fn join(self: *FnLowerer, abi: root.FnAbi, size: u64) !FnId {
        const params: []const IrType = if (abi.has_sret) &.{ .ptr, .ptr } else &.{.ptr};
        var b = try ssa.SsaBuilder.init(self.gpa, "__blaze_thread_join", params, abi.ssa_ret_type);
        defer b.deinit();
        const entry = try b.createBlock();
        const failed = try b.createBlock();
        const joined = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const dst = if (abi.has_sret) try b.param(0) else null;
        const tb = try b.param(@intFromBool(abi.has_sret));
        const target = try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_join"));
        const zero = try b.constU64(0);
        // An explicit join can run on another scoped worker during teardown.
        // Claim the join once and publish its completion to other waiters.
        const status = try b.gep(tb, try b.constU64(joined_off), 1);
        const claim = try b.atomicCas(.u64, status, zero, try b.constU64(2));
        const owner = try b.createBlock();
        const wait = try b.createBlock();
        const publish = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, claim, zero), owner, wait);
        b.switchToBlock(wait);
        const yield_fn = try b.externAddr(try self.out.module.internExternSym(self.gpa, "sched_yield"));
        _ = try b.callIndirect(yield_fn, .u64, &.{});
        try b.branch(try b.cmp(.cmp_eq, try b.atomicLoad(.u64, status), try b.constU64(1)), joined, wait);
        try b.sealBlock(wait);
        b.switchToBlock(owner);
        try b.sealBlock(owner);
        const rc = try b.callIndirect(target, .u64, &.{ try b.load64(tb, thread), zero });
        try b.branch(try b.cmp(.cmp_eq, rc, zero), publish, failed);
        b.switchToBlock(publish);
        try b.sealBlock(publish);
        try b.atomicStore(.u64, status, try b.constU64(1));
        try b.jump(joined);
        b.switchToBlock(failed);
        try b.sealBlock(failed);
        try root.emitExit(&b, self.opts, abi.ssa_ret_type, try b.constU64(101));
        b.switchToBlock(joined);
        try b.sealBlock(joined);
        if (abi.has_sret and size != 0) {
            const src = try b.gep(tb, try b.constU64(result), 1);
            const copy = try b.externAddr(try self.out.module.internExternSym(self.gpa, "memcpy"));
            _ = try b.callIndirect(copy, .ptr, &.{ dst.?, src, try b.constU64(size) });
        }
        try b.ret(if (abi.ssa_ret_type == .void) null else try b.load64(tb, result));
        return appendRuntimeHelper(self.gpa, self.out, try b.finish(), @intCast(params.len), abi.ssa_ret_type);
    }
};

pub fn spawnThread(self: *FnLowerer, node: NodeIndex) anyerror!Val {
    const task = try self.lowerExpr(node);
    if (self.tctx.types.items(.tag)[task.ty] != .closure_ty) return error.UnsupportedConstruct;
    const closure_id = self.tctx.types.items(.a)[task.ty];
    const ret_ty = try self.inferClosureRetType(closure_id, &.{}, typeck.TY_ERROR);
    const handle = try self.tctx.internJoinHandle(self.gpa, self.ws, ret_ty);
    const b = &self.b;
    const zero = try b.constU64(0);
    const get = try b.globalAddr(runtime_helpers.ALLOC_TLS_GET_FN_OFF);
    const init = try b.createBlock();
    const ready = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, try b.load64(get, 0), zero), init, ready);
    b.switchToBlock(init);
    try b.sealBlock(init);
    const key_create = try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_key_create"));
    const key_rc = try b.callIndirect(key_create, .u64, &.{ try b.globalAddr(runtime_helpers.ALLOC_TLS_KEY_OFF), zero });
    try self.emitBoundsCheck(try b.cmp(.cmp_eq, key_rc, zero));
    const set = try b.globalAddr(runtime_helpers.ALLOC_TLS_SET_FN_OFF);
    try b.store64(set, try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_setspecific")), 0);
    try b.store64(get, try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_getspecific")), 0);
    try b.jump(ready);
    b.switchToBlock(ready);
    try b.sealBlock(ready);

    const boxed = try self.boxValue("Box", task, handle, self.tctx.derefType(handle));
    const env_ty = try self.tctx.internRef(self.gpa, typeck.TY_U8, true);
    var spec: root.MonoFnSpec = .{
        .kind = .fn_item,
        .item_id = NONE,
        .file_id = self.file_id,
        .self_ty = typeck.TY_ERROR,
        .ret_ty = ret_ty,
        .param_len = 1,
    };
    spec.params[0] = .{ .name = .empty, .ty = env_ty, .is_self = true, .self_is_ref = true };
    const abi = try root.computeFnAbiFromSpec(self.tctx, NONE, NONE, &spec);
    const size: u64 = if (ret_ty == typeck.TY_VOID) 0 else self.tctx.layoutOf(ret_ty).size;
    const bytes = ThreadBlock.result + std.mem.alignForward(u64, size, 8);
    const tb = try b.call(try self.helper(.box_alloc), .ptr, &.{try b.constU64(bytes)});
    try b.store64(tb, tb, 0);
    try b.store64(tb, zero, ThreadBlock.finished);
    try b.store64(tb, zero, ThreadBlock.joined_off);
    try b.store64(tb, boxed.val, ThreadBlock.environment);
    try b.store64(tb, boxed.len, ThreadBlock.code);
    const worker = try ThreadBlock.worker(self, abi);
    const join = try ThreadBlock.join(self, abi, size);
    const create = try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_create"));
    const tid = try b.gep(tb, try b.constU64(ThreadBlock.thread), 1);
    const rc = try b.callIndirect(create, .u64, &.{ tid, zero, try b.fnPtr(worker), tb });
    try self.emitBoundsCheck(try b.cmp(.cmp_eq, rc, zero));
    return .{ .kind = .dyn_obj, .ty = handle, .val = tb, .len = try b.fnPtr(join) };
}

pub fn isAnyhowError(self: *FnLowerer, ty: TypeId) bool {
    if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .string_ty) return false;
    const owner = self.ws.interner.lookup("anyhow::Error") orelse return false;
    return self.tctx.types.items(.a)[ty] == owner.index();
}

// The error keeps an immutable display slice and a pointer to its
// tagged payload. References returned by downcast borrow that payload.
pub fn eraseError(self: *FnLowerer, input: Val, ty: TypeId) anyerror!Val {
    if (input.ty == ty) return input;
    return self.errorWithCause(input, ty, .{ .cause = null });
}

// Payload header: concrete type, then a nullable pointer to the next
// owned error header. Keep the cause in the same allocation as context.
pub fn errorWithCause(self: *FnLowerer, input: Val, ty: TypeId, context: union(enum) { cause: ?Val, io_kind: ValueId }) anyerror!Val {
    const cause = switch (context) {
        .cause => |value| value,
        .io_kind => null,
    };
    const message = try self.newBuffer(ty);
    try self.formatValue(message, input, "");
    const layout = self.tctx.layoutOf(input.ty);
    const cause_offset = std.mem.alignForward(u64, @as(u64, layout.size) + 16, 8);
    // Coallocate the escaping io::Error header and its concrete payload.
    const prefix: u64 = if (context == .io_kind) 32 else 0;
    const b = &self.b;
    const msg_ptr = try b.load64(message.val, 0);
    const msg_len = try b.load64(message.val, 8);
    const msg_cap = try b.load64(message.val, 16);
    // Keep the interior string off the allocator's 16-byte pointer alignment.
    const end = prefix + cause_offset + (if (cause != null) @as(u64, 24) else 0);
    const msg_offset = try b.constU64(end | 8);
    const bytes = try b.add(msg_offset, msg_len);
    const base = try self.b.call(try self.helper(.box_alloc), .ptr, &.{bytes});
    const payload = if (prefix == 0) base else try self.b.gep(base, try self.b.constU64(prefix), 1);
    try self.b.store64(payload, try self.b.constU64(input.ty), 0);
    const next = if (cause) |source| blk: {
        const ptr = try self.b.gep(payload, try self.b.constU64(cause_offset), 1);
        try self.emitStoreTyped(ptr, 0, ty, source);
        break :blk ptr;
    } else try self.b.constU64(0);
    try self.b.store64(payload, next, 8);
    try self.emitStoreTyped(payload, 16, input.ty, input);
    const text = try b.gep(base, msg_offset, 1);
    try self.moveBytes(text, msg_ptr, msg_len, null);
    const release = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ne, msg_cap, try b.constU64(0)), release, done);
    b.switchToBlock(release);
    try b.sealBlock(release);
    _ = try b.call(try self.helper(.box_free), .void, &.{msg_ptr});
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    try b.store64(message.val, text, 0);
    try b.store64(message.val, msg_len, 8);
    try b.store64(message.val, payload, 16);
    if (context == .io_kind) {
        try self.emitStoreTyped(base, 0, ty, message);
        try self.b.store64(base, context.io_kind, 24);
        return .{ .kind = .agg_ptr, .ty = ty, .val = base };
    }
    return message;
}

pub fn nextCause(self: *FnLowerer, spec: IterSpec) !Val {
    const ptr = try self.b.readVar(spec.index, self.b.current_block);
    const reference = try self.tctx.internRef(self.gpa, spec.source.ty, false);
    const result = try self.emitOptionSome(.{ .kind = .scalar, .ty = reference, .val = ptr }, typeck.TY_ERROR);
    const present = try self.b.cmp(.cmp_ne, ptr, try self.b.constU64(0));
    try self.b.store64(result.val, present, 0);
    const advance = try self.b.createBlock();
    const done = try self.b.createBlock();
    try self.b.branch(present, advance, done);
    self.b.switchToBlock(advance);
    try self.b.sealBlock(advance);
    const payload = try self.b.load64(ptr, 16);
    try self.b.writeVar(spec.index, advance, try self.b.load64(payload, 8));
    try self.b.jump(done);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    return result;
}

pub fn nowNanos(self: *FnLowerer) !ValueId {
    const b = &self.b;
    const tv = try self.emitEntryAlloca(16, 8);
    const sym = try self.out.module.internExternSym(self.gpa, "clock_gettime");
    const rc = try b.callIndirect(try b.externAddr(sym), .u64, &.{ try b.constU64(6), tv });
    try self.emitBoundsCheck(try b.cmp(.cmp_eq, rc, try b.constU64(0)));
    const secs = try b.mul(try b.load64(tv, 0), try b.constU64(std.time.ns_per_s));
    return b.add(secs, try b.load64(tv, 8));
}

fn wallClock(self: *FnLowerer) !ValueId {
    const b = &self.b;
    const tv = try self.emitEntryAlloca(16, 8);
    const zero = try b.constU64(0);
    const rc = try b.syscall(116, &.{ tv, zero, zero });
    try self.emitBoundsCheck(try b.cmp(.cmp_eq, rc, zero));
    const nanos = try b.mul(try b.load32(tv, 8), try b.constU64(std.time.ns_per_us));
    try b.store64(tv, nanos, 8);
    return tv;
}

fn netStruct(self: *FnLowerer, name: []const u8, fields: []const []const u8, types: []const TypeId) !TypeId {
    const sym = try self.ws.interner.intern(self.gpa, name);
    const ctx = self.tctx;
    for (ctx.structs.items(.name), 0..) |candidate, sid| {
        if (candidate != sym) continue;
        for (ctx.types.items(.tag), ctx.types.items(.a), 0..) |tag, owner, tid| {
            if (tag == .struct_ty and owner == sid) return @intCast(tid);
        }
        return error.UnsupportedConstruct;
    }
    var names: [2]SymId = undefined;
    for (fields, 0..) |field, i| names[i] = try self.ws.interner.intern(self.gpa, field);
    return ctx.createAnonStruct(self.gpa, sym, names[0..fields.len], types);
}

fn udpSocketType(self: *FnLowerer) !TypeId {
    return self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, "UdpSocket"));
}

fn socketAddrType(self: *FnLowerer) !TypeId {
    return self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, "SocketAddr"));
}

fn netSwapPort(self: *FnLowerer, port: ValueId) !ValueId {
    const b = &self.b;
    const radix = try b.constU64(256);
    return b.bitOr(try b.mul(try b.urem(port, radix), radix), try b.urem(try b.udiv(port, radix), radix));
}

fn emitFillSockaddrIn(self: *FnLowerer, addr_val: Val, sa_buf: ValueId) anyerror!ValueId {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const ty = self.tctx.derefAll(addr_val.ty);
    try b.store64(sa_buf, try b.constU64(0x0210), 0);
    try b.store64(sa_buf, zero, 8);
    try b.store64(sa_buf, zero, 16);
    try b.store64(sa_buf, zero, 24);
    if (netOwner(self, ty) == .SocketAddr or netOwner(self, ty) == .SocketAddrV4) {
        const addr = try netAddress(self, addr_val);
        const port = try netSwapPort(self, try b.load32(addr, 4));
        try b.store32(sa_buf, try b.bitOr(try b.constU64(0x0210), try b.shl(port, try b.constU64(16))), 0);
        try b.store32(sa_buf, try b.load32(addr, 0), 4);
        const value = try self.loadThroughRefs(addr_val);
        if (value.kind == .scalar) {
            const wide = try b.createBlock();
            const done = try b.createBlock();
            try b.branch(try b.lsr(value.val, try b.constU64(63)), wide, done);
            b.switchToBlock(wide);
            try b.sealBlock(wide);
            try b.store32(sa_buf, try b.bitOr(try b.constU64(0x1e1c), try b.shl(port, try b.constU64(16))), 0);
            try b.store32(sa_buf, zero, 4);
            inline for (.{ 8, 16 }) |off| try b.store64(sa_buf, try b.load64(addr, off), off);
            try b.jump(done);
            b.switchToBlock(done);
            try b.sealBlock(done);
        }
        return one;
    }

    const tuple = self.tctx.types.items(.tag)[ty] == .tuple;
    var input = addr_val;
    var tuple_port = zero;
    if (tuple) {
        if (self.tctx.types.items(.b)[ty] != 2) return error.UnsupportedConstruct;
        const host = self.tupleField(ty, 0) orelse return error.UnsupportedConstruct;
        const port = self.tupleField(ty, 1) orelse return error.UnsupportedConstruct;
        input = try self.emitLoadTyped(addr_val.val, host.offset, host.ty);
        tuple_port = (try self.emitLoadTyped(addr_val.val, port.offset, port.ty)).val;
    }
    const host_ty = self.tctx.derefAll(input.ty);
    if (tuple and isIpv4Word(self, host_ty)) {
        const port = try netSwapPort(self, tuple_port);
        try b.store32(sa_buf, try b.bitOr(try b.constU64(0x0210), try b.shl(port, try b.constU64(16))), 0);
        try b.store32(sa_buf, try netWord(self, input, host_ty), 4);
        return one;
    }
    const bytes = try self.coerceToByteSlice(input);

    return parseSockaddrBytes(self, bytes, sa_buf, tuple, tuple_port, true);
}

fn parseSockaddrBytes(self: *FnLowerer, bytes: Val, sa_buf: ValueId, tuple: bool, tuple_port: ValueId, comptime dual_stack: bool) !ValueId {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    // State holds the cursor, field number, current decimal value and digit count.
    const state = try self.emitEntryAlloca(32, 8);
    for (0..4) |i| try b.store64(state, zero, @intCast(i * 8));
    const head = try b.createBlock();
    const read = try b.createBlock();
    const digit = try b.createBlock();
    const separator = try b.createBlock();
    const commit = try b.createBlock();
    const finish = try b.createBlock();
    const invalid = try b.createBlock();
    const done = try b.createBlock();
    const three = try b.constU64(3);
    const four = try b.constU64(4);
    const port_max = try b.constU64(65535);
    // Bracketed IPv6 shares the decimal port parser with IPv4. Copy only
    // the host into a bounded C string for the platform numeric parser.
    if (dual_stack and !tuple) {
        const inspect = try b.createBlock();
        const scan = try b.createBlock();
        const step = try b.createBlock();
        const copy = try b.createBlock();
        const close = try b.createBlock();
        const host = try self.emitEntryAlloca(46, 1);
        try b.branch(try b.cmp(.cmp_ule, try b.constU64(6), bytes.len), inspect, head);
        b.switchToBlock(inspect);
        try b.sealBlock(inspect);
        try b.branch(try b.cmp(.cmp_eq, try b.load8(bytes.val, 0), try b.constU64('[')), scan, head);
        b.switchToBlock(scan);
        const n = try b.load64(state, 0);
        const suffix = try b.add(n, three);
        try b.branch(try b.bitAnd(try b.cmp(.cmp_ult, suffix, bytes.len), try b.cmp(.cmp_ule, n, try b.constU64(45))), step, invalid);
        b.switchToBlock(step);
        try b.sealBlock(step);
        const current = try b.gep(bytes.val, n, 1);
        const byte = try b.load8(current, 1);
        const dst = try b.gep(host, n, 1);
        try b.branch(try b.cmp(.cmp_eq, byte, try b.constU64(']')), close, copy);
        b.switchToBlock(copy);
        try b.sealBlock(copy);
        try b.store8(dst, byte, 0);
        try b.store64(state, try b.add(n, one), 0);
        try b.branch(byte, scan, invalid);
        try b.sealBlock(scan);
        b.switchToBlock(close);
        try b.sealBlock(close);
        try b.store8(dst, zero, 0);
        const sym = try self.out.module.internExternSym(self.gpa, "inet_pton");
        const rc = try b.callIndirect(try b.externAddr(sym), .u64, &.{ try b.constU64(30), host, try b.gep(sa_buf, one, 8) });
        const colon = try b.cmp(.cmp_eq, try b.load8(current, 2), try b.constU64(':'));
        try b.store32(sa_buf, try b.constU64(0x1e1c), 0);
        try b.store64(state, suffix, 0);
        try b.store64(state, four, 8);
        try b.branch(try b.bitAnd(colon, try b.cmp(.cmp_eq, rc, one)), head, invalid);
    } else {
        try b.jump(head);
    }
    b.switchToBlock(head);
    const pos = try b.load64(state, 0);
    const field = try b.load64(state, 8);
    const acc = try b.load64(state, 16);
    const count = try b.load64(state, 24);
    const nonempty = try b.cmp(.cmp_ne, count, zero);
    const next = try b.add(pos, one);
    try b.branch(try b.cmp(.cmp_ult, pos, bytes.len), read, finish);
    b.switchToBlock(read);
    try b.sealBlock(read);
    const ch = try b.load8(try b.gep(bytes.val, pos, 1), 0);
    const d = try b.sub(ch, try b.constU64('0'));
    const ten = try b.constU64(10);
    try b.branch(try b.cmp(.cmp_ult, d, ten), digit, separator);
    b.switchToBlock(digit);
    try b.sealBlock(digit);
    const value = try b.add(try b.mul(acc, ten), d);
    const is_port = try b.cmp(.cmp_eq, field, four);
    const limit = try b.select(.u64, is_port, port_max, try b.constU64(255));
    const leading_zero = try b.bitAnd(nonempty, try b.cmp(.cmp_eq, acc, zero));
    const valid_prefix = try b.bitOr(is_port, try b.cmp(.cmp_eq, leading_zero, zero));
    try b.store64(state, next, 0);
    try b.store64(state, value, 16);
    try b.store64(state, try b.add(count, one), 24);
    try b.branch(try b.bitAnd(valid_prefix, try b.cmp(.cmp_ule, value, limit)), head, invalid);
    b.switchToBlock(separator);
    try b.sealBlock(separator);
    const expected = try b.select(.u64, try b.cmp(.cmp_eq, field, three), try b.constU64(':'), try b.constU64('.'));
    const allowed = try b.bitAnd(nonempty, try b.cmp(.cmp_ult, field, if (tuple) three else four));
    try b.branch(try b.bitAnd(allowed, try b.cmp(.cmp_eq, ch, expected)), commit, invalid);
    b.switchToBlock(commit);
    try b.sealBlock(commit);
    try b.store8(try b.gep(sa_buf, field, 1), acc, 4);
    try b.store64(state, next, 0);
    try b.store64(state, try b.add(field, one), 8);
    try b.store64(state, zero, 16);
    try b.store64(state, zero, 24);
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(finish);
    try b.sealBlock(finish);
    if (tuple) try b.store8(sa_buf, acc, 7);
    const port = if (tuple) tuple_port else acc;
    const swapped = try netSwapPort(self, port);
    try b.store32(sa_buf, try b.bitOr(if (dual_stack) try b.load32(sa_buf, 0) else try b.constU64(0x0210), try b.shl(swapped, try b.constU64(16))), 0);
    const complete = try b.bitAnd(nonempty, try b.cmp(.cmp_eq, field, if (tuple) three else four));
    try b.store64(state, try b.bitAnd(complete, try b.cmp(.cmp_ule, port, port_max)), 0);
    try b.jump(done);
    b.switchToBlock(invalid);
    try b.sealBlock(invalid);
    try b.store64(state, zero, 0);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return b.load64(state, 0);
}

pub fn durationConstructor(self: *FnLowerer, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const b = &self.b;
    const new = std.mem.eql(u8, name, "new");
    if (args.len != (if (new) @as(usize, 2) else 1)) return null;
    const scale: u64 = if (new or std.mem.eql(u8, name, "from_secs"))
        std.time.ns_per_s
    else if (std.mem.eql(u8, name, "from_millis"))
        std.time.ns_per_ms
    else if (std.mem.eql(u8, name, "from_micros"))
        std.time.ns_per_us
    else if (std.mem.eql(u8, name, "from_nanos"))
        1
    else
        return null;
    const count = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_U64));
    const extra = if (new) try self.toScalar(try self.lowerExprWithHint(args[1], typeck.TY_U32)) else try b.constU64(0);
    if (scale > 1) {
        const limit = try b.constU64(std.math.maxInt(u64) / scale);
        try self.emitBoundsCheck(try b.cmp(.cmp_ule, count, limit));
    }
    const base = try b.mul(count, try b.constU64(scale));
    const nanos = try b.add(base, extra);
    if (new) try self.emitBoundsCheck(try b.cmp(.cmp_ule, base, nanos));
    return Val{ .kind = .scalar, .ty = typeck.TY_DURATION, .val = nanos };
}

// State 0 is empty, 1 published, 2 initializing. A reentrant get sees None.
pub fn onceLockMethod(self: *FnLowerer, cell: Val, name: []const u8, args: []const NodeIndex) anyerror!Val {
    if (args.len == 0) {
        const inner = self.tctx.types.items(.a)[cell.ty];
        const state = try self.b.load64(cell.val, 0);
        const ready = try self.b.constU64(1);
        const mutable = std.mem.eql(u8, name, "get_mut");
        if (mutable or std.mem.eql(u8, name, "get")) {
            _ = try self.b.callIndirect(try self.b.externAddr(try self.out.module.internExternSym(self.gpa, "OSMemoryBarrier")), .void, &.{});
            const ref = try self.tctx.internRef(self.gpa, inner, mutable);
            const ptr = try self.b.gep(cell.val, try self.b.constU64(8), 1);
            const result = try self.emitOptionSome(.{ .kind = .scalar, .ty = ref, .val = ptr }, typeck.TY_ERROR);
            try self.b.store64(result.val, try self.b.cmp(.cmp_eq, state, ready), 0);
            return result;
        }
        if (std.mem.eql(u8, name, "take") or std.mem.eql(u8, name, "into_inner")) {
            try self.emitBoundsCheck(try self.b.cmp(.cmp_ule, state, ready));
            const result = try self.emitOptionNone(try self.tctx.internOption(self.gpa, inner));
            // Empty and published cells share Option's tag and payload offsets.
            try self.emitCopyBytes(result.val, cell.val, self.tctx.layoutOf(cell.ty).size);
            try self.b.store64(cell.val, try self.b.constU64(0), 0);
            return result;
        }
        return error.UnsupportedConstruct;
    }
    const set = std.mem.eql(u8, name, "set");
    if (args.len != 1 or (!set and !std.mem.eql(u8, name, "get_or_init"))) return error.UnsupportedConstruct;
    const hint = if (set) self.tctx.types.items(.a)[cell.ty] else typeck.TY_ERROR;
    return self.initOnce(cell, try self.lowerExprWithHint(args[0], hint), set);
}

pub fn initOnce(self: *FnLowerer, cell: Val, arg: Val, set: bool) anyerror!Val {
    const inner = self.tctx.types.items(.a)[cell.ty];
    const ref = try self.tctx.internRef(self.gpa, inner, false);
    const ptr = try self.b.gep(cell.val, try self.b.constU64(8), 1);
    const value = Val{ .kind = .scalar, .ty = ref, .val = ptr };
    const ready = try self.b.constU64(1);

    const result = if (set) try self.emitResultErr(arg, try self.tctx.internResult(self.gpa, typeck.TY_VOID, inner)) else value;
    const b = &self.b;
    const zero = try b.constU64(0);
    const busy = try b.constU64(2);
    const barrier = try b.externAddr(try self.out.module.internExternSym(self.gpa, "OSMemoryBarrier"));
    const slow = try b.createBlock();
    const retry = try b.createBlock();
    const published = try b.createBlock();
    const check = try b.createBlock();
    const wait = try b.createBlock();
    const init = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, try b.load64(cell.val, 0), ready), done, slow);
    b.switchToBlock(slow);
    try b.sealBlock(slow);
    const lock = try b.externAddr(try self.out.module.internExternSym(self.gpa, "os_unfair_lock_lock"));
    const unlock = try b.externAddr(try self.out.module.internExternSym(self.gpa, "os_unfair_lock_unlock"));
    const mutex = try b.globalAddr(runtime_helpers.ONCE_LOCK_OFF);
    const owner = try b.globalAddr(runtime_helpers.ONCE_OWNER_OFF);
    const owner_cell = try b.globalAddr(runtime_helpers.ONCE_OWNER_OFF + 8);
    const tid = try b.callIndirect(try b.externAddr(try self.out.module.internExternSym(self.gpa, "pthread_self")), .ptr, &.{});
    try b.jump(retry);
    b.switchToBlock(retry);
    _ = try b.callIndirect(lock, .void, &.{mutex});
    const state = try b.load64(cell.val, 0);
    try b.branch(try b.cmp(.cmp_eq, state, ready), published, check);
    b.switchToBlock(published);
    try b.sealBlock(published);
    _ = try b.callIndirect(unlock, .void, &.{mutex});
    try b.jump(done);
    b.switchToBlock(check);
    try b.sealBlock(check);
    try b.branch(try b.cmp(.cmp_eq, state, busy), wait, init);
    b.switchToBlock(wait);
    try b.sealBlock(wait);
    const other = try b.bitOr(
        try b.cmp(.cmp_ne, try b.load64(owner, 0), tid),
        try b.cmp(.cmp_ne, try b.load64(owner_cell, 0), cell.val),
    );
    _ = try b.callIndirect(unlock, .void, &.{mutex});
    try self.emitBoundsCheck(other);
    _ = try b.callIndirect(try b.externAddr(try self.out.module.internExternSym(self.gpa, "sched_yield")), .u64, &.{});
    try b.jump(retry);
    try b.sealBlock(retry);
    b.switchToBlock(init);
    try b.sealBlock(init);
    try b.store64(cell.val, busy, 0);
    try b.store64(owner, tid, 0);
    try b.store64(owner_cell, cell.val, 0);
    _ = try b.callIndirect(unlock, .void, &.{mutex});
    const payload = if (set) arg else switch (self.tctx.types.items(.tag)[arg.ty]) {
        .closure_ty => try self.emitClosureCall(arg.ty, arg, &.{}, inner),
        .fn_ptr => try self.emitFnPointerCall(arg, &.{}),
        else => return error.UnsupportedConstruct,
    };
    if (!set and payload.ty != inner) return error.UnsupportedConstruct;
    try self.emitStoreTyped(ptr, 0, inner, payload);
    _ = try b.callIndirect(lock, .void, &.{mutex});
    try b.store64(owner, zero, 0);
    try b.store64(owner_cell, zero, 0);
    _ = try b.callIndirect(barrier, .void, &.{});
    try self.b.store64(cell.val, ready, 0);
    _ = try b.callIndirect(unlock, .void, &.{mutex});
    if (set) try self.b.store64(result.val, try self.b.constU64(0), 0);
    try self.b.jump(done);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    _ = try b.callIndirect(barrier, .void, &.{});
    return result;
}

// Evaluate operands before
// the read/modify/write sequence, with no calls or suspension inside it.
pub const AtomicOrdering = enum(u8) { Relaxed, Release, Acquire, AcqRel, SeqCst };

pub fn checkAtomicOrder(self: *FnLowerer, node: NodeIndex, op: enum { load, store, update, fence }) !void {
    const order = try self.lowerExpr(node);
    if (order.ty != typeck.TY_ATOMIC_ORDERING) return error.UnsupportedConstruct;
    const b = &self.b;
    const forbidden: AtomicOrdering = switch (op) {
        .load => .Release,
        .store => .Acquire,
        .fence => .Relaxed,
        .update => return,
    };
    const value = try self.toScalar(order);
    // Diagnose literal misuse, but a local that happens to fold to a
    // constant must still panic only if execution reaches this call.
    if (self.ast().nodes.items(.tag)[node] == .expr_path and
        self.ast().nodes.items(.rhs)[node] >= self.ast().nodes.items(.lhs)[node] + 3 and
        value < b.insts.len and b.insts.get(value).op == .const_u64)
    {
        const code = b.insts.get(value).constVal();
        if (code == @backingInt(forbidden) or (op != .fence and code == @backingInt(AtomicOrdering.AcqRel)))
            return error.UnsupportedConstruct;
        return;
    }
    const valid = try b.cmp(.cmp_ne, value, try b.constU64(@backingInt(forbidden)));
    try self.emitBoundsCheck(if (op == .fence) valid else try b.bitAnd(valid, try b.cmp(.cmp_ne, value, try b.constU64(@backingInt(AtomicOrdering.AcqRel)))));
}

pub fn atomicMethod(self: *FnLowerer, cell: Val, name: []const u8, args: []const NodeIndex) anyerror!Val {
    const inner = self.tctx.types.items(.a)[cell.ty];
    if (args.len == 0 and std.mem.eql(u8, name, "get_mut"))
        return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, inner, true), .val = cell.val };
    if (args.len == 0 and std.mem.eql(u8, name, "into_inner"))
        return self.emitLoadTyped(cell.val, 0, inner);
    const load = args.len == 1 and std.mem.eql(u8, name, "load");
    const store = args.len == 2 and std.mem.eql(u8, name, "store");
    const swap = args.len == 2 and std.mem.eql(u8, name, "swap");
    const Fetch = enum { add, sub, @"and", @"or", xor };
    const fetch = if (args.len == 2 and std.mem.startsWith(u8, name, "fetch_") and self.tctx.types.items(.tag)[inner] != .ptr_mut)
        std.meta.stringToEnum(Fetch, name["fetch_".len..])
    else
        null;
    const exchange = args.len == 4 and (std.mem.eql(u8, name, "compare_exchange") or
        std.mem.eql(u8, name, "compare_exchange_weak"));
    if (!load and !store and !swap and fetch == null and !exchange) return error.UnsupportedConstruct;
    if (inner == typeck.TY_BOOL and (fetch == .add or fetch == .sub)) return error.UnsupportedConstruct;
    const b = &self.b;
    // The SSA backend has no halfword atomic instructions.
    const width: IrType = switch (self.tctx.layoutOf(inner).size) {
        1 => .u8,
        2 => return atomicHalfword(self, cell, inner, name, args),
        4 => .u32,
        8 => .u64,
        else => return error.UnsupportedConstruct,
    };
    if (load) {
        try self.checkAtomicOrder(args[0], .load);
        const raw = try b.atomicLoad(width, cell.val);
        return .{ .kind = .scalar, .ty = inner, .val = try self.signExtendFromType(raw, inner) };
    }
    const operand = try self.toScalar(try self.lowerExprWithHint(args[0], inner));
    if (exchange) {
        // A strong CAS is also a valid implementation of compare_exchange_weak.
        const replacement = try self.toScalar(try self.lowerExprWithHint(args[1], inner));
        try self.checkAtomicOrder(args[2], .update);
        try self.checkAtomicOrder(args[3], .load);
        const raw = try b.atomicCas(width, cell.val, operand, replacement);
        const observed = Val{ .kind = .scalar, .ty = inner, .val = try self.signExtendFromType(raw, inner) };
        const failed = try b.cmp(.cmp_ne, observed.val, operand);
        const result = try self.emitResultOk(observed, try self.tctx.internResult(self.gpa, inner, inner));
        try b.store64(result.val, failed, 0);
        return result;
    }
    try self.checkAtomicOrder(args[1], if (store) .store else .update);
    if (store) {
        try b.atomicStore(width, cell.val, operand);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    const raw = if (fetch) |op| switch (op) {
        .add => try b.atomicRmwAdd(width, cell.val, operand),
        .sub => try b.atomicRmwSub(width, cell.val, operand),
        .@"and" => try b.atomicRmwAnd(width, cell.val, operand),
        .@"or" => try b.atomicRmwOr(width, cell.val, operand),
        .xor => try b.atomicRmwXor(width, cell.val, operand),
    } else try b.atomicRmwXchg(width, cell.val, operand);
    return .{ .kind = .scalar, .ty = inner, .val = try self.signExtendFromType(raw, inner) };
}

fn atomicHalfword(self: *FnLowerer, cell: Val, inner: TypeId, name: []const u8, args: []const NodeIndex) anyerror!Val {
    const load = args.len == 1;
    const store = std.mem.eql(u8, name, "store");
    const exchange = args.len == 4;
    const Fetch = enum { add, sub, @"and", @"or", xor };
    const fetch = if (std.mem.startsWith(u8, name, "fetch_")) std.meta.stringToEnum(Fetch, name["fetch_".len..]) else null;
    if (load) {
        try self.checkAtomicOrder(args[0], .load);
        return self.emitLoadTyped(cell.val, 0, inner);
    }
    var next = try self.lowerExprWithHint(args[0], inner);
    if (exchange) {
        // Weak exchanges are allowed to succeed whenever strong ones do.
        const expected = try self.toScalar(next);
        const replacement = try self.lowerExprWithHint(args[1], inner);
        try self.checkAtomicOrder(args[2], .update);
        try self.checkAtomicOrder(args[3], .load);
        const observed = try self.emitLoadTyped(cell.val, 0, inner);
        const b = &self.b;
        const failed = try b.cmp(.cmp_ne, observed.val, expected);
        const update = try b.createBlock();
        const done = try b.createBlock();
        try b.branch(failed, done, update);
        b.switchToBlock(update);
        try b.sealBlock(update);
        try self.emitStoreTyped(cell.val, 0, inner, replacement);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        const result = try self.emitResultOk(observed, try self.tctx.internResult(self.gpa, inner, inner));
        try b.store64(result.val, failed, 0);
        return result;
    }
    try self.checkAtomicOrder(args[1], if (store) .store else .update);
    if (store) {
        try self.emitStoreTyped(cell.val, 0, inner, next);
        return .{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    const old = try self.emitLoadTyped(cell.val, 0, inner);
    if (fetch) |op| {
        const operand = try self.toScalar(next);
        // A typed store truncates wrapping arithmetic to the atomic width.
        next = .{ .kind = .scalar, .ty = inner, .val = switch (op) {
            .add => try self.b.add(old.val, operand),
            .sub => try self.b.sub(old.val, operand),
            .@"and" => try self.b.bitAnd(old.val, operand),
            .@"or" => try self.b.bitOr(old.val, operand),
            .xor => try self.b.bitXor(old.val, operand),
        } };
    }
    try self.emitStoreTyped(cell.val, 0, inner, next);
    return old;
}

fn netCall(self: *FnLowerer, valid: ValueId, failure: ValueId, number: u32, args: []const ValueId) !ValueId {
    const b = &self.b;
    const slot = try self.emitEntryAlloca(8, 8);
    try b.store64(slot, failure, 0);
    const run = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(valid, run, done);
    b.switchToBlock(run);
    try b.sealBlock(run);
    try b.store64(slot, try b.syscall(number, args), 0);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return b.load64(slot, 0);
}

fn netResult(self: *FnLowerer, payload: TypeId) !TypeId {
    return self.tctx.internResult(self.gpa, payload, try self.tctx.internIoError(self.gpa));
}

pub fn udpBind(self: *FnLowerer, args: []const NodeIndex) anyerror!Val {
    if (args.len != 1) return error.UnsupportedConstruct;
    const b = &self.b;
    const sa = try self.emitEntryAlloca(32, 8);
    const valid = try emitFillSockaddrIn(self, try self.lowerExpr(args[0]), sa);
    const zero = try b.constU64(0);
    const two = try b.constU64(2);
    const fd = try netCall(self, valid, try b.sub(zero, try b.constU64(22)), 97, &.{ try b.load8(sa, 1), two, zero });
    const opened = try b.cmp(.cmp_le, zero, fd);
    const rc = try netCall(self, opened, fd, 104, &.{ fd, sa, try b.load8(sa, 0) });
    const failed = try b.cmp(.cmp_lt, rc, zero);
    _ = try netCall(self, try b.bitAnd(opened, failed), zero, 6, &.{fd});
    return self.fdSyscallResult(try netResult(self, try udpSocketType(self)), try b.select(.u64, failed, rc, fd));
}

const NetOwner = enum { SocketAddr, SocketAddrV4, UdpSocket, TcpStream, TcpListener, Ipv4Addr, IpAddr, Ipv6Addr };

pub fn netOwner(self: *FnLowerer, ty: TypeId) ?NetOwner {
    if (ty >= self.tctx.types.len) return null;
    if (self.tctx.types.items(.tag)[ty] == .generic_param) {
        const sym: SymId = @fromBackingInt(@intCast(self.tctx.types.items(.a)[ty]));
        return std.meta.stringToEnum(NetOwner, self.ws.interner.get(sym));
    }
    const name = self.ws.interner.get(self.tctx.structNameSym(ty) orelse return null);
    const prefix = "$net::";
    if (!std.mem.startsWith(u8, name, prefix)) return null;
    return std.meta.stringToEnum(NetOwner, name[prefix.len..]);
}

// Keep the generic SocketAddr ABI one word wide. IPv4 stores network
// octets and port directly. Bit 63 tags a pointer to an immutable IPv6
// record with the same port offset followed by its sixteen network bytes.
fn packSocketV6(self: *FnLowerer, ip: ValueId, port: ValueId) !ValueId {
    const b = &self.b;
    const ptr = try b.call(try self.helper(.box_alloc), .ptr, &.{try b.constU64(24)});
    try b.store64(ptr, try b.shl(port, try b.constU64(32)), 0);
    try b.store64(ptr, try b.load64(ip, 0), 8);
    try b.store64(ptr, try b.load64(ip, 8), 16);
    return b.bitOr(ptr, try b.constU64(1 << 63));
}

pub fn socketFromPair(self: *FnLowerer, host: NodeIndex, service: NodeIndex) anyerror!Val {
    const octets = try self.tctx.internArray(self.gpa, typeck.TY_U8, 4);
    const ip = try self.lowerExprWithHint(host, octets);
    const port = try self.toScalar(try self.lowerExprWithHint(service, typeck.TY_U16));
    const ty = try socketAddrType(self);
    const b = &self.b;
    if (netOwner(self, ip.ty) == .Ipv6Addr or ip.ty == try self.tctx.internArray(self.gpa, typeck.TY_U8, 16)) {
        if (ip.kind != .agg_ptr) return error.UnsupportedConstruct;
        return .{ .kind = .scalar, .ty = ty, .val = try packSocketV6(self, ip.val, port) };
    }
    if (ip.ty != octets and !isIpv4Word(self, ip.ty)) return error.UnsupportedConstruct;
    const high = try b.shl(try b.bitAnd(port, try b.constU64(65535)), try b.constU64(32));
    return .{ .kind = .scalar, .ty = ty, .val = try b.bitOr(try netWord(self, ip, ip.ty), high) };
}

pub fn socketEqual(self: *FnLowerer, left: Val, right: Val) !ValueId {
    const b = &self.b;
    const lhs = try self.loadThroughRefs(left);
    const rhs = try self.loadThroughRefs(right);
    if (lhs.kind != .scalar or rhs.kind != .scalar) return error.UnsupportedConstruct;
    const same = self.allocVarId();
    try b.writeVar(same, b.current_block, try b.cmp(.cmp_eq, lhs.val, rhs.val));
    const wide = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.lsr(try b.bitAnd(lhs.val, rhs.val), try b.constU64(63)), wide, done);
    b.switchToBlock(wide);
    try b.sealBlock(wide);
    const mask = try b.constU64(0x7fff_ffff_ffff_ffff);
    const a = try b.bitAnd(lhs.val, mask);
    const c = try b.bitAnd(rhs.val, mask);
    var equal = try b.cmp(.cmp_eq, try b.load64(a, 0), try b.load64(c, 0));
    inline for (.{ 8, 16 }) |off| equal = try b.bitAnd(equal, try b.cmp(.cmp_eq, try b.load64(a, off), try b.load64(c, off)));
    try b.writeVar(same, wide, equal);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return b.readVar(same, done);
}

fn netAddress(self: *FnLowerer, recv: Val) !ValueId {
    const addr = try self.loadThroughRefs(recv);
    if (addr.kind == .agg_ptr) return addr.val;
    const slot = try self.emitEntryAlloca(8, 8);
    const b = &self.b;
    try b.store64(slot, addr.val, 0);
    const wide = try b.lsr(addr.val, try b.constU64(63));
    return b.select(.u64, wide, try b.bitAnd(addr.val, try b.constU64(0x7fff_ffff_ffff_ffff)), slot);
}

pub fn netWord(self: *FnLowerer, recv: Val, base: TypeId) !ValueId {
    var v = recv;
    while (v.kind == .scalar and v.ty != base) {
        const inner = self.tctx.derefType(v.ty);
        if (inner == base) return if (netOwner(self, base) == .IpAddr) self.b.load64(v.val, 0) else self.b.load32(v.val, 0);
        v = try self.emitLoadTyped(v.val, 0, inner);
    }
    if (v.kind == .agg_ptr) return self.b.load32(v.val, 0);
    return v.val;
}

fn shutdownMode(self: *FnLowerer, arg: NodeIndex) anyerror!ValueId {
    const a = self.ast();
    if (a.nodes.items(.tag)[arg] == .expr_path) {
        const path = self.collectPathSegments(a.nodes.items(.lhs)[arg], a.nodes.items(.rhs)[arg]);
        if (path.len >= 2 and std.mem.eql(u8, self.tokSlice(path.toks[path.len - 2]), "Shutdown")) {
            inline for (.{ "Read", "Write", "Both" }, 0..) |variant, mode| {
                if (std.mem.eql(u8, self.tokSlice(path.toks[path.len - 1]), variant)) return self.b.constU64(mode);
            }
        }
    }
    return self.toScalar(try self.lowerExpr(arg));
}

fn isIpv4Word(self: *FnLowerer, ty: TypeId) bool {
    const owner = netOwner(self, ty);
    return ty == typeck.TY_U32 or owner == .Ipv4Addr or owner == .IpAddr;
}

fn ipv4Predicate(b: *ssa.SsaBuilder, ip: ValueId, name: []const u8) !?Val {
    const zero = try b.constU64(0);
    if (std.mem.eql(u8, name, "is_unspecified"))
        return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.cmp_eq, try b.bitAnd(ip, try b.constU64(0xFFFF_FFFF)), zero) };
    if (std.mem.eql(u8, name, "is_loopback"))
        return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.cmp_eq, try b.bitAnd(ip, try b.constU64(0xFF)), try b.constU64(127)) };
    if (std.mem.eql(u8, name, "is_multicast"))
        return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.cmp_eq, try b.bitAnd(ip, try b.constU64(0xF0)), try b.constU64(0xE0)) };
    return null;
}

// The socket representation is IPv4-only. Fold its family test before
// lowering the branches so the unreachable IPv6 aggregate never joins a u32.
fn socketIpArgument(self: *FnLowerer, node: NodeIndex) anyerror!Val {
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhs = a.nodes.items(.lhs);
    const rhs = a.nodes.items(.rhs);
    var value = node;
    if (tags[node] == .expr_if) {
        const parts = a.extra_data.items[lhs[node]..rhs[node]];
        const cond = parts[0];
        if (tags[cond] == .expr_method_call and a.methodCallArgs(cond).len == 0 and
            std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[cond]), "is_ipv4"))
        {
            if (self.lookupLocal(try self.localPathSym(lhs[cond]))) |local| {
                const owner = netOwner(self, self.tctx.derefAll(local.ty));
                if (owner == .SocketAddr or owner == .SocketAddrV4) value = parts[1];
            }
        }
    }
    if (tags[value] == .expr_block and rhs[value] == lhs[value] + 1) {
        const stmt = a.extra_data.items[lhs[value]];
        if (tags[stmt] == .stmt_expr) value = lhs[stmt];
    }
    if (tags[value] == .expr_method_call and a.methodCallArgs(value).len == 0 and
        std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[value]), "into") and tags[lhs[value]] == .expr_path)
    {
        const path = self.collectPathSegments(lhs[lhs[value]], rhs[lhs[value]]);
        if (path.len >= 2 and std.mem.eql(u8, self.tokSlice(path.toks[path.len - 2]), "Ipv4Addr") and
            std.mem.eql(u8, self.tokSlice(path.toks[path.len - 1]), "LOCALHOST"))
            return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try self.b.constU64(0x0100007f) };
    }
    return self.lowerExprWithHint(value, typeck.TY_U32);
}

fn netMethod(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const ty = self.tctx.derefAll(recv.ty);
    const b = &self.b;
    if (isIpv4Word(self, ty) and args.len == 0) {
        const raw = try netWord(self, recv, ty);
        if (std.mem.eql(u8, name, "to_ipv6_mapped")) {
            const slot = try self.emitEntryAlloca(16, 8);
            try b.store64(slot, try b.constU64(0), 0);
            try b.store32(slot, try b.constU64(0xffff0000), 8);
            try b.store32(slot, raw, 12);
            return Val{ .kind = .agg_ptr, .ty = try self.tctx.internIpv6Addr(self.gpa, self.ws), .val = slot };
        }
        if (std.mem.eql(u8, name, "octets")) {
            const slot = try self.emitEntryAlloca(4, 4);
            try b.store32(slot, raw, 0);
            return Val{ .kind = .agg_ptr, .ty = try self.tctx.internArray(self.gpa, typeck.TY_U8, 4), .val = slot };
        }
        if (try ipv4Predicate(b, raw, name)) |pred| {
            if (netOwner(self, ty) != .IpAddr) return pred;
            const v6 = try b.cmp(.cmp_ult, try b.constU64((1 << 63) - 1), raw);
            const addr = try b.bitAnd(raw, try b.constU64((1 << 63) - 1));
            const empty = try self.emitEntryAlloca(16, 8);
            const zero = try b.constU64(0);
            try b.store64(empty, zero, 0);
            try b.store64(empty, zero, 8);
            const ptr = try b.select(.ptr, v6, addr, empty);
            const first = try b.load64(ptr, 0);
            const matches = if (std.mem.eql(u8, name, "is_multicast"))
                try b.cmp(.cmp_eq, try b.bitAnd(first, try b.constU64(255)), try b.constU64(255))
            else blk: {
                const end = try b.constU64(if (std.mem.eql(u8, name, "is_loopback")) 1 << 56 else 0);
                break :blk try b.bitAnd(try b.cmp(.cmp_eq, first, zero), try b.cmp(.cmp_eq, try b.load64(ptr, 8), end));
            };
            return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.select(.u64, v6, matches, pred.val) };
        }
        return null;
    }
    const owner = netOwner(self, ty) orelse return null;
    if (owner == .Ipv6Addr and args.len == 0) {
        const addr = try self.loadThroughRefs(recv);
        if (addr.kind != .agg_ptr or self.tctx.layoutOf(ty).size != 16) return error.UnsupportedConstruct;
        const first = try b.load64(addr.val, 0);
        const last = try b.load64(addr.val, 8);
        if (std.mem.eql(u8, name, "octets")) {
            const slot = try self.emitEntryAlloca(16, 8);
            try b.store64(slot, first, 0);
            try b.store64(slot, last, 8);
            return Val{ .kind = .agg_ptr, .ty = try self.tctx.internArray(self.gpa, typeck.TY_U8, 16), .val = slot };
        }
        const loopback = std.mem.eql(u8, name, "is_loopback");
        if (!loopback and !std.mem.eql(u8, name, "is_unspecified")) return null;
        // ::1 has a single one in the final network-order byte.
        const expected = try b.constU64(if (loopback) 0x0100_0000_0000_0000 else 0);
        const high_ok = try b.cmp(.cmp_eq, first, try b.constU64(0));
        return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.bitAnd(high_ok, try b.cmp(.cmp_eq, last, expected)) };
    }
    const socket_addr = owner == .SocketAddr or owner == .SocketAddrV4;
    if (socket_addr and args.len == 1) {
        const port = std.mem.eql(u8, name, "set_port");
        if (!port and !std.mem.eql(u8, name, "set_ip")) return null;
        if (recv.ty != ty) {
            if (self.tctx.types.items(.tag)[recv.ty] != .ref_mut or self.tctx.derefType(recv.ty) != ty) return error.UnsupportedConstruct;
        } else if (recv.kind != .agg_ptr) return error.UnsupportedConstruct;
        if (port) {
            const value = try self.lowerExprWithHint(args[0], typeck.TY_U16);
            try self.emitStoreTyped(recv.val, 4, typeck.TY_U16, value);
        } else {
            const ip = try socketIpArgument(self, args[0]);
            const base = self.tctx.derefAll(ip.ty);
            if (!isIpv4Word(self, base)) return error.UnsupportedConstruct;
            try b.store32(recv.val, try netWord(self, ip, base), 0);
        }
        return Val{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    if (args.len == 0 and socket_addr) {
        const addr = try netAddress(self, recv);
        if (std.mem.eql(u8, name, "port")) return Val{ .kind = .scalar, .ty = typeck.TY_U16, .val = try b.bitAnd(try b.load32(addr, 4), try b.constU64(65535)) };
        if (std.mem.eql(u8, name, "ip")) return try self.emitLoadTyped(addr, 0, typeck.TY_U32);
        const ipv4 = std.mem.eql(u8, name, "is_ipv4");
        if (ipv4 or std.mem.eql(u8, name, "is_ipv6")) {
            const value = try self.loadThroughRefs(recv);
            const wide = if (value.kind == .scalar) try b.lsr(value.val, try b.constU64(63)) else try b.constU64(0);
            return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.cmp_eq, wide, try b.constU64(@intFromBool(!ipv4))) };
        }
        return null;
    }
    if (owner != .UdpSocket and owner != .TcpStream and owner != .TcpListener) return null;
    const fd = try netWord(self, recv, ty);
    const zero = try b.constU64(0);
    const size = try b.constU64(28);
    if (args.len == 0 and std.mem.eql(u8, name, "try_clone")) {
        const socket = if (owner == .UdpSocket) try udpSocketType(self) else try netStruct(self, if (owner == .TcpListener) "$net::TcpListener" else "$net::TcpStream", &.{"fd"}, &.{typeck.TY_I32});
        return try self.fdSyscallResult(try netResult(self, socket), try runtime_helpers.cloneFd(b, fd));
    }
    if (args.len == 1 and owner == .UdpSocket and std.mem.eql(u8, name, "connect")) {
        const sa = try self.emitEntryAlloca(32, 8);
        const valid = try emitFillSockaddrIn(self, try self.lowerExpr(args[0]), sa);
        const rc = try netCall(self, valid, try b.sub(zero, try b.constU64(22)), 98, &.{ fd, sa, try b.load8(sa, 0) });
        return try self.fdSyscallResult(try netResult(self, typeck.TY_VOID), rc);
    }
    if (args.len == 1 and owner == .TcpStream and std.mem.eql(u8, name, "shutdown")) {
        const rc = try b.syscall(134, &.{ fd, try shutdownMode(self, args[0]) });
        return try self.fdSyscallResult(try netResult(self, typeck.TY_VOID), rc);
    }
    if (args.len == 1 and owner == .TcpStream and std.mem.eql(u8, name, "set_nodelay")) {
        const on = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_BOOL));
        const opt = try self.emitEntryAlloca(4, 4);
        try b.store32(opt, try b.select(.u64, on, try b.constU64(1), zero), 0);
        const rc = try b.syscall(105, &.{ fd, try b.constU64(6), try b.constU64(1), opt, try b.constU64(4) });
        return try self.fdSyscallResult(try netResult(self, typeck.TY_VOID), rc);
    }
    const accept = owner == .TcpListener and args.len == 0 and std.mem.eql(u8, name, "accept");
    const local_addr = args.len == 0 and std.mem.eql(u8, name, "local_addr");
    if (owner == .TcpListener and !accept and !local_addr and !std.mem.eql(u8, name, "set_nonblocking")) return null;
    if (args.len == 1 and (std.mem.eql(u8, name, "recv") or std.mem.eql(u8, name, "peek"))) {
        const dst = try self.readDestination(args[0], false);
        const flags = if (std.mem.eql(u8, name, "peek")) try b.constU64(2) else zero;
        const n = try b.syscall(29, &.{ fd, dst.val, dst.len, flags, zero, zero });
        return try self.fdSyscallResult(try netResult(self, typeck.TY_USIZE), n);
    }
    const connected = args.len == 1 and std.mem.eql(u8, name, "send");
    if (connected or (args.len == 2 and std.mem.eql(u8, name, "send_to"))) {
        const buf = try byteBufferArg(self, args[0], false);
        if (connected) {
            const n = try b.syscall(133, &.{ fd, buf.val, buf.len, zero, zero, zero });
            return try self.fdSyscallResult(try netResult(self, typeck.TY_USIZE), n);
        }
        const sa = try self.emitEntryAlloca(32, 8);
        const valid = try emitFillSockaddrIn(self, try self.lowerExpr(args[1]), sa);
        const n = try netCall(self, valid, try b.sub(zero, try b.constU64(22)), 133, &.{ fd, buf.val, buf.len, zero, sa, try b.load8(sa, 0) });
        return try self.fdSyscallResult(try netResult(self, typeck.TY_USIZE), n);
    }
    const peek = std.mem.eql(u8, name, "peek_from");
    const receive = owner == .UdpSocket and args.len == 1 and (peek or std.mem.eql(u8, name, "recv_from"));
    if (receive or accept or local_addr) {
        const sa = try self.emitEntryAlloca(32, 8);
        const len = try self.emitEntryAlloca(4, 4);
        try b.store32(len, size, 0);
        const n = if (receive) blk: {
            const dst = try self.readDestination(args[0], false);
            break :blk try b.syscall(29, &.{ fd, dst.val, dst.len, if (peek) try b.constU64(2) else zero, sa, len });
        } else try b.syscall(if (accept) 30 else 32, &.{ fd, sa, len });
        const addr = try socketAddrType(self);
        const first = if (accept) try netStruct(self, "$net::TcpStream", &.{"fd"}, &.{typeck.TY_I32}) else typeck.TY_USIZE;
        const payload = if (local_addr) addr else try self.tctx.internTuple(self.gpa, &.{ first, addr });
        const addr_offset: u32 = if (local_addr) 8 else 8 + (self.tupleField(payload, 1) orelse return error.UnsupportedConstruct).offset;
        const slot = try self.emitEntryAlloca(if (local_addr) 16 else 24, 8);
        const failed = try b.cmp(.cmp_lt, n, zero);
        try b.store64(slot, failed, 0);
        try b.store64(slot, try b.sub(zero, n), 8);
        const success = try b.createBlock();
        const done = try b.createBlock();
        try b.branch(failed, done, success);
        b.switchToBlock(success);
        try b.sealBlock(success);
        if (receive) try b.store64(slot, n, 8);
        if (accept) try b.store32(slot, n, 8);
        try b.store32(slot, try b.load32(sa, 4), addr_offset);
        const port = try b.udiv(try b.load32(sa, 0), try b.constU64(65536));
        const host_port = try netSwapPort(self, port);
        try b.store32(slot, host_port, addr_offset + 4);
        const wide = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, try b.load8(sa, 1), try b.constU64(30)), wide, done);
        b.switchToBlock(wide);
        try b.sealBlock(wide);
        const ip = try b.gep(sa, try b.constU64(8), 1);
        try b.store64(slot, try packSocketV6(self, ip, host_port), addr_offset);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return Val{ .kind = .agg_ptr, .ty = try netResult(self, payload), .val = slot };
    }
    if (args.len != 1) return null;
    if (std.mem.eql(u8, name, "set_nonblocking")) {
        const on = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_BOOL));
        const flags = try b.syscall(92, &.{ fd, try b.constU64(3), zero });
        const mask = try b.constU64(4);
        const updated = try b.select(.u64, on, try b.bitOr(flags, mask), try b.bitAnd(flags, try b.constU64(~@as(u64, 4))));
        const rc = try netCall(self, try b.cmp(.cmp_le, zero, flags), flags, 92, &.{ fd, mask, updated });
        return try self.fdSyscallResult(try netResult(self, typeck.TY_VOID), rc);
    }
    const read = std.mem.eql(u8, name, "set_read_timeout");
    if (!read and !std.mem.eql(u8, name, "set_write_timeout")) return null;
    const opt = try self.lowerExprWithHint(args[0], try self.tctx.internOption(self.gpa, typeck.TY_DURATION));
    const some = try b.load64(opt.val, 0);
    const ns = try b.select(.u64, some, try b.load64(opt.val, 8), zero);
    const second = try b.constU64(std.time.ns_per_s);
    const tv = try self.emitEntryAlloca(16, 8);
    try b.store64(tv, try b.udiv(ns, second), 0);
    const us = try b.udiv(try b.urem(ns, second), try b.constU64(1000));
    const tiny = try b.bitAnd(some, try b.cmp(.cmp_ult, ns, try b.constU64(1000)));
    try b.store64(tv, try b.select(.u64, tiny, try b.constU64(1), us), 8);
    const invalid = try b.bitAnd(some, try b.cmp(.cmp_eq, ns, zero));
    const rc = try netCall(self, try b.cmp(.cmp_eq, invalid, zero), try b.sub(zero, try b.constU64(22)), 105, &.{ fd, try b.constU64(0xffff), try b.constU64(if (read) 0x1006 else 0x1005), tv, try b.constU64(16) });
    return try self.fdSyscallResult(try netResult(self, typeck.TY_VOID), rc);
}

pub fn timeMethod(self: *FnLowerer, recv: Val, ty: TypeId, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const b = &self.b;
    var v = recv;
    while (v.ty != ty) v = try self.emitLoadTyped(v.val, 0, self.tctx.types.items(.a)[v.ty]);
    const minimum = std.mem.eql(u8, name, "min");
    if (args.len == 1 and (minimum or std.mem.eql(u8, name, "max"))) {
        const rhs = try self.toScalar(try self.lowerExprWithHint(args[0], ty));
        const first = try b.cmp(.cmp_ule, v.val, rhs);
        return Val{ .kind = .scalar, .ty = ty, .val = try b.select(.u64, first, if (minimum) v.val else rhs, if (minimum) rhs else v.val) };
    }
    const checked_arithmetic = std.mem.eql(u8, name, "checked_add") or std.mem.eql(u8, name, "checked_sub");
    if (ty == typeck.TY_INSTANT and !(args.len == 1 and checked_arithmetic)) {
        const elapsed = std.mem.eql(u8, name, "elapsed");
        const checked = std.mem.eql(u8, name, "checked_duration_since");
        if (elapsed) {
            if (args.len != 0) return null;
        } else if (args.len != 1 or !(checked or std.mem.eql(u8, name, "duration_since") or std.mem.eql(u8, name, "saturating_duration_since"))) return null;
        const end = if (elapsed) try self.nowNanos() else v.val;
        const start = if (elapsed) v.val else try self.toScalar(try self.lowerExprWithHint(args[0], ty));
        const valid = try b.cmp(.cmp_ule, start, end);
        const diff = try b.select(.u64, valid, try b.sub(end, start), try b.constU64(0));
        const duration = Val{ .kind = .scalar, .ty = typeck.TY_DURATION, .val = diff };
        if (!checked) return duration;
        const opt = try self.emitOptionSome(duration, typeck.TY_ERROR);
        try b.store64(opt.val, valid, 0);
        return opt;
    }
    const ns = v.val;
    if (args.len == 1) {
        const Arithmetic = enum { checked_add, checked_sub, saturating_add, saturating_sub };
        const op = std.meta.stringToEnum(Arithmetic, name) orelse return null;
        const rhs = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_DURATION));
        const add = op == .checked_add or op == .saturating_add;
        const raw = if (add) try b.add(ns, rhs) else try b.sub(ns, rhs);
        const valid = if (add) try b.cmp(.cmp_ule, ns, raw) else try b.cmp(.cmp_ule, rhs, ns);
        if (op == .saturating_add or op == .saturating_sub) {
            const bound = try b.constU64(if (add) std.math.maxInt(u64) else 0);
            return Val{ .kind = .scalar, .ty = ty, .val = try b.select(.u64, valid, raw, bound) };
        }
        const opt = try self.emitOptionSome(.{ .kind = .scalar, .ty = ty, .val = raw }, typeck.TY_ERROR);
        try b.store64(opt.val, valid, 0);
        return opt;
    }
    if (args.len != 0) return null;
    if (std.mem.eql(u8, name, "is_zero"))
        return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.cmp_eq, ns, try b.constU64(0)) };
    const second = try b.constU64(std.time.ns_per_s);
    if (std.mem.eql(u8, name, "as_secs"))
        return Val{ .kind = .scalar, .ty = typeck.TY_U64, .val = try b.udiv(ns, second) };
    const single = std.mem.eql(u8, name, "as_secs_f32");
    if (single or std.mem.eql(u8, name, "as_secs_f64")) {
        const secs = try b.fdiv(try b.u64ToF64(ns), try b.u64ToF64(second));
        return Val{ .kind = .scalar, .ty = if (single) typeck.TY_F32 else typeck.TY_F64, .val = if (single) try self.expandF32(try self.packF32(secs)) else secs };
    }
    inline for (.{ "millis", "micros", "nanos" }, .{ std.time.ns_per_ms, std.time.ns_per_us, 1 }) |unit, scale| {
        if (std.mem.eql(u8, name, "as_" ++ unit))
            return pair128(typeck.TY_U128, try b.udiv(ns, try b.constU64(scale)), try b.constU64(0));
        if (std.mem.eql(u8, name, "subsec_" ++ unit))
            return Val{ .kind = .scalar, .ty = typeck.TY_U32, .val = try b.udiv(try b.urem(ns, second), try b.constU64(scale)) };
    }
    return null;
}

pub fn systemTimeCall(self: *FnLowerer, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    if (args.len == 0 and std.mem.eql(u8, name, "now"))
        return Val{ .kind = .agg_ptr, .ty = try self.tctx.internSystemTime(self.gpa), .val = try wallClock(self) };
    if (args.len == 2 and std.mem.eql(u8, name, "duration_since"))
        return try systemTimeMethod(self, try systemTimeArg(self, args[0]), name, args[1..]);
    return null;
}

fn systemTimeArg(self: *FnLowerer, node: NodeIndex) anyerror!Val {
    const ty = try self.tctx.internSystemTime(self.gpa);
    const a = self.ast();
    if (a.nodes.items(.tag)[node] == .expr_path) {
        const path = self.collectPathSegments(a.nodes.items(.lhs)[node], a.nodes.items(.rhs)[node]);
        if (path.len != 0 and std.mem.eql(u8, self.tokSlice(path.toks[path.len - 1]), "UNIX_EPOCH")) {
            const slot = try self.emitEntryAlloca(16, 8);
            const zero = try self.b.constU64(0);
            try self.b.store64(slot, zero, 0);
            try self.b.store64(slot, zero, 8);
            return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
        }
    }
    const arg = try self.loadThroughRefs(try self.lowerExprWithHint(node, ty));
    if (arg.ty != ty) return error.UnsupportedConstruct;
    return arg;
}

fn systemTimeMethod(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const elapsed = args.len == 0 and std.mem.eql(u8, name, "elapsed");
    if (!elapsed and !(args.len == 1 and std.mem.eql(u8, name, "duration_since"))) return null;
    if (self.tctx.derefAll(recv.ty) != try self.tctx.internSystemTime(self.gpa)) return null;
    const b = &self.b;
    const base = (try self.loadThroughRefs(recv)).val;
    const end = if (elapsed) try wallClock(self) else base;
    const start = if (elapsed) base else (try systemTimeArg(self, args[0])).val;
    const s = try b.load64(start, 0);
    const n = try b.load64(start, 8);
    const t = try b.load64(end, 0);
    const m = try b.load64(end, 8);
    const backwards = try b.bitOr(try b.cmp(.cmp_lt, t, s), try b.bitAnd(try b.cmp(.cmp_eq, t, s), try b.cmp(.cmp_ult, m, n)));
    const seconds = try b.select(.u64, backwards, try b.sub(s, t), try b.sub(t, s));
    const frac = try b.select(.u64, backwards, try b.sub(n, m), try b.sub(m, n));
    const zero = try b.constU64(0);
    const borrow = try b.cmp(.cmp_lt, frac, zero);
    const whole = try b.sub(seconds, borrow);
    const scale = try b.constU64(std.time.ns_per_s);
    const remainder = try b.add(frac, try b.select(.u64, borrow, scale, zero));
    // Duration stores total nanoseconds in a single u64.
    const limit = try b.sub(try b.constU64(std.math.maxInt(u64)), remainder);
    try self.emitBoundsCheck(try b.cmp(.cmp_ule, whole, try b.udiv(limit, scale)));
    const ns = try b.add(try b.mul(whole, scale), remainder);
    const ty = try self.tctx.internResult(self.gpa, typeck.TY_DURATION, typeck.TY_DURATION);
    const result = try self.emitResultOk(.{ .kind = .scalar, .ty = typeck.TY_DURATION, .val = ns }, ty);
    try b.store64(result.val, backwards, 0);
    return result;
}

pub const interrupted_code = 4; // EINTR
pub const write_zero_code = std.math.maxInt(u64); // outside positive OS errno values
pub const other_code = write_zero_code - 1;
pub const invalid_data_code = write_zero_code - 2;

// Signed i32 errno values have a top nibble of 0 or F. Keep their ABI
// intact. Custom errors own a boxed error header followed by the kind.
pub const io_tag_mask: u64 = 0xf000000000000000;
pub const io_custom_tag: u64 = 0x4000000000000000;
pub const io_kind_tag: u64 = 0x2000000000000000;

pub fn ioErrorMethod(self: *FnLowerer, source: Val, name: []const u8, node: NodeIndex) anyerror!Val {
    const b = &self.b;
    const tag = try b.bitAnd(source.val, try b.constU64(io_tag_mask));
    const custom = try b.cmp(.cmp_eq, tag, try b.constU64(io_custom_tag));
    const simple = try b.cmp(.cmp_eq, tag, try b.constU64(io_kind_tag));
    const ptr = try b.bitAnd(source.val, try b.constU64(~io_tag_mask));
    if (std.mem.eql(u8, name, "raw_os_error")) {
        const opt = try self.emitOptionSome(.{ .kind = .scalar, .ty = typeck.TY_I32, .val = source.val }, typeck.TY_ERROR);
        try b.store64(opt.val, try b.cmp(.cmp_eq, try b.bitOr(custom, simple), try b.constU64(0)), 0);
        return opt;
    }
    if (std.mem.eql(u8, name, "kind")) {
        const fallback = try self.emitEntryAlloca(8, 8);
        try b.store64(fallback, try b.select(.u64, simple, try self.signExtendFromType(source.val, typeck.TY_I32), source.val), 0);
        const field = try b.gep(ptr, try b.constU64(24), 1);
        return .{ .kind = .scalar, .ty = typeck.TY_I64, .val = try b.load64(try b.select(.ptr, custom, field, fallback), 0) };
    }
    if (std.mem.eql(u8, name, "downcast")) {
        const span = self.ast().method_turbofish.get(node) orelse return error.UnsupportedConstruct;
        const target = try self.resolveTypeSpan(span[0], span[1]);
        if (target == typeck.TY_ERROR) return error.UnsupportedConstruct;
        const result = try self.emitResultErr(source, try self.tctx.internResult(self.gpa, target, source.ty));
        const check = try b.createBlock();
        const success = try b.createBlock();
        const done = try b.createBlock();
        try b.branch(custom, check, done);
        b.switchToBlock(check);
        try b.sealBlock(check);
        const payload = try b.load64(ptr, 16);
        try b.branch(try b.cmp(.cmp_eq, try b.load64(payload, 0), try b.constU64(target)), success, done);
        b.switchToBlock(success);
        try b.sealBlock(success);
        try b.store64(result.val, try b.constU64(0), 0);
        try self.emitStoreTyped(result.val, 8, target, try self.emitLoadTyped(payload, 16, target));
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return result;
    }
    const trait_sym = try self.ws.interner.intern(self.gpa, "Error");
    const inner = try self.tctx.internDynTrait(self.gpa, trait_sym, null);
    const borrow = std.mem.eql(u8, name, "get_ref");
    const ty = if (borrow) try self.tctx.internRef(self.gpa, inner, false) else try self.tctx.internBox(self.gpa, inner);
    const opt = try self.emitOptionNone(try self.tctx.internOption(self.gpa, ty));
    // Only custom errors have a header from which to load dyn Error metadata.
    const some = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(custom, some, done);
    b.switchToBlock(some);
    try b.sealBlock(some);
    try self.emitStoreTyped(opt.val, 8, ty, .{ .kind = .dyn_obj, .ty = ty, .val = ptr, .len = try b.load64(ptr, 16) });
    try b.store64(opt.val, custom, 0);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return opt;
}

// std is outside the parsed trait graph. Share Write's default between
// method calls and formatted output, honoring concrete overrides first.
pub fn emitWriterAll(self: *FnLowerer, target: Val, data: Val, source: enum { bytes, formatted }) anyerror!Val {
    const writer = target;
    if (self.bufWriterInner(self.tctx.derefAll(target.ty))) |inner| return self.bufferedWrite(try self.loadThroughRefs(target), inner, data);
    const ty = self.tctx.derefAll(writer.ty);
    if (self.tctx.io_sink == ty) return self.ioOk(.{ .kind = .void_val, .ty = typeck.TY_VOID });
    if (self.fdWriter(ty)) return self.lowerWrite(try self.loadThroughRefs(writer), data);
    if (self.tctx.types.items(.tag)[ty] == .vec_ty and self.bufferElem(ty) == typeck.TY_U8) {
        try self.extendVec(try self.loadThroughRefs(writer), data);
        return self.emitResultOk(.{ .kind = .void_val, .ty = typeck.TY_VOID }, try self.tctx.internResult(self.gpa, typeck.TY_VOID, try self.tctx.internIoError(self.gpa)));
    }
    const owner = self.tctx.structNameSym(ty) orelse return error.UnknownFunction;
    const recv = if (writer.ty == ty) try self.referenceValue(writer, true) else writer;
    if (self.tctx.sliceElemType(data.ty) != typeck.TY_U8) return error.UnsupportedConstruct;
    const all = try self.ws.interner.intern(self.gpa, "write_all");
    if (self.lookupReceiverMethod(ty, owner, all)) |item| {
        const override = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
        return self.emitPreEvaluatedCall(override, recv, &.{data});
    }
    // Only formatted output guarantees UTF-8. A raw write_all call must
    // never dispatch to fmt::Write, even for a byte string literal.
    if (source == .formatted) {
        const write_str = try self.ws.interner.intern(self.gpa, "write_str");
        if (self.lookupReceiverMethod(ty, owner, write_str)) |item| {
            const method = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
            const spec = self.out.fn_specs.items[method];
            const str_ref = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
            if (spec.param_len != 2 or !spec.params[0].is_self or spec.params[1].ty != str_ref)
                return error.UnsupportedConstruct;
            var view = data;
            view.ty = str_ref;
            return self.emitPreEvaluatedCall(method, recv, &.{view});
        }
    }
    const write = try self.ws.interner.intern(self.gpa, "write");
    const item = self.lookupReceiverMethod(ty, owner, write) orelse return error.UnknownFunction;
    const method = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
    const io_err = try self.tctx.internIoError(self.gpa);
    const expected = try self.tctx.internResult(self.gpa, typeck.TY_USIZE, io_err);
    const spec = self.out.fn_specs.items[method];
    if (spec.param_len != 2 or !spec.params[0].is_self or self.tctx.sliceElemType(spec.params[1].ty) != typeck.TY_U8 or
        self.out.fn_abis.items[method].ret_ty != expected) return error.UnsupportedConstruct;

    const result_ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, io_err);
    const result = try self.emitResultOk(.{ .kind = .void_val, .ty = typeck.TY_VOID }, result_ty);
    const b = &self.b;
    const zero = try b.constU64(0);
    const cursor = self.allocVarId();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const fail = try b.createBlock();
    const done = try b.createBlock();
    try b.writeVar(cursor, b.current_block, zero);
    try b.jump(head);
    b.switchToBlock(head);
    const offset = try b.readVar(cursor, head);
    try b.branch(try b.cmp(.cmp_ult, offset, data.len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const remaining = try b.sub(data.len, offset);
    const tail = Val{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = try b.gep(data.val, offset, 1), .len = remaining };
    const step = try self.emitPreEvaluatedCall(method, recv, &.{tail});
    const ok = try b.cmp(.cmp_eq, try b.load64(step.val, 0), zero);
    const payload = try b.load64(step.val, 8);
    const progress = try b.bitAnd(try b.cmp(.cmp_ne, payload, zero), try b.cmp(.cmp_ule, payload, remaining));
    const interrupted = try b.cmp(.cmp_eq, payload, try b.constU64(interrupted_code));
    try b.writeVar(cursor, b.current_block, try b.add(offset, try b.select(.u64, ok, payload, zero)));
    try b.branch(try b.select(.u64, ok, progress, interrupted), head, fail);
    try b.sealBlock(head);
    b.switchToBlock(fail);
    try b.sealBlock(fail);
    try b.store64(result.val, try b.constU64(1), 0);
    try b.store64(result.val, try b.select(.u64, ok, try b.constU64(write_zero_code), payload), 8);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return result;
}

pub fn dropCommand(self: *FnLowerer, ptr: ValueId) !void {
    const b = &self.b;
    inline for (.{ 24, 32, 40 }) |off| try runtime_helpers.closeOwned(b, ptr, off);
    const argv = try b.load64(ptr, 0);
    const len = try b.load64(ptr, 8);
    try disposeEnvironment(self, try b.add(try b.load64(argv, 0), try b.load64(argv, 8)));
    const stride = try b.constU64(24);
    const index = self.allocVarId();
    try b.writeVar(index, b.current_block, try b.constU64(0));
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(index, head);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const arg = try b.gep(argv, try b.mul(i, stride), 1);
    _ = try b.call(try self.helper(.box_free), .void, &.{try b.load64(arg, 0)});
    try b.writeVar(index, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
    _ = try b.call(try self.helper(.box_free), .void, &.{argv});
}

pub fn commandFd(self: *FnLowerer, stream: Val) !ValueId {
    for ([_]resolve.HostType{ .Stdio, .File, .ChildStdin, .ChildStdout, .ChildStderr }) |name| {
        if (self.tctx.hostType(name)) |ty| {
            if (stream.ty == ty) return self.b.load64(stream.val, 0);
        }
    }
    return error.UnsupportedConstruct;
}

// The program allocation owns the optional directory after its terminating
// NUL. Its trailer stores the directory byte count including its terminator,
// or zero when unset, then the environment pointer and directory bytes.
// This keeps argv, Debug and Command moves unchanged.
pub fn commandProgram(self: *FnLowerer, cmd: Val, program: Val) !void {
    try self.commandArg(cmd, program);
    const b = &self.b;
    const arg = Val{ .kind = .agg_ptr, .val = try b.load64(cmd.val, 0), .ty = try self.tctx.internString(self.gpa) };
    _ = try self.reserveVec(arg, typeck.TY_U8, try b.constU64(17));
    const end = try b.add(try b.load64(arg.val, 0), try b.load64(arg.val, 8));
    try b.store8(end, try b.constU64(0), 0);
    try b.store64(end, try b.constU64(0), 1);
    try b.store64(end, try b.constU64(0), 9);
}

pub fn commandArg(self: *FnLowerer, cmd: Val, arg: Val) !void {
    const string = try self.tctx.internString(self.gpa);
    const owned = try self.copyBuffer(string, try self.loadThroughRefs(arg));
    // Keep the terminator outside the Rust byte length for exec and Debug.
    const len = try self.b.load64(owned.val, 8);
    try self.pushVec(owned, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = try self.b.constU64(0) });
    try self.b.store64(owned.val, len, 8);
    try self.pushVec(.{ .kind = .agg_ptr, .ty = try self.tctx.internVec(self.gpa, string), .val = cmd.val }, owned);
}

pub fn spawnCommand(self: *FnLowerer, cmd: Val, comptime defaults: enum { inherit, capture }) !Val {
    const b = &self.b;
    const child_ty = try self.tctx.internHost(self.gpa, self.ws, .Child);
    const ty = try self.tctx.internResult(self.gpa, child_ty, try self.tctx.internIoError(self.gpa));
    const slot = try self.emitEntryAlloca(self.tctx.layoutOf(ty).size, 8);
    const child = try b.gep(slot, try b.constU64(8), 1);
    const copy = try self.emitEntryAlloca(72, 8);
    try self.emitCopyBytes(copy, cmd.val, 24);
    const program = try b.load64(cmd.val, 0);
    const end = try b.add(try b.load64(program, 0), try b.load64(program, 8));
    const count = try b.load64(end, 1);
    try b.store64(copy, try b.load64(end, 9), 64);
    const zero = try b.constU64(0);
    const unset = try b.cmp(.cmp_eq, count, zero);
    try b.store64(copy, try b.select(.u64, unset, zero, try b.add(end, try b.constU64(17))), 48);
    try b.store64(copy, try b.select(.u64, unset, zero, try b.sub(count, try b.constU64(1))), 56);
    inline for (.{ 24, 32, 40 }) |off| {
        const config = try b.load64(cmd.val, off);
        const unspecified = try b.cmp(.cmp_eq, config, try b.constU64(std.math.maxInt(u64) - 3));
        // Only replace unspecified streams for this invocation. Output
        // defaults to null stdin and piped stdout/stderr.
        const stream = switch (defaults) {
            .inherit => std.math.maxInt(u64),
            .capture => std.math.maxInt(u64) - @as(u64, if (off == 24) 2 else 1),
        };
        try b.store64(copy, try b.select(.u64, unspecified, try b.constU64(stream), config), off);
    }
    try b.store64(child, try b.constU64(0), 0);
    const errno = try b.call(try self.helper(.spawn_process), .u64, &.{ copy, child });
    const failed = try b.cmp(.cmp_ne, errno, try b.constU64(0));
    try b.store64(slot, failed, 0);
    try b.store64(child, try b.select(.u64, failed, errno, try b.load64(child, 0)), 0);
    return .{ .kind = .agg_ptr, .val = slot, .ty = ty };
}

pub fn waitChild(self: *FnLowerer, child: Val) !Val {
    const b = &self.b;
    const status_ty = try self.tctx.internHost(self.gpa, self.ws, .ExitStatus);
    const ty = try self.tctx.internResult(self.gpa, status_ty, try self.tctx.internIoError(self.gpa));
    const slot = try self.emitEntryAlloca(16, 8);
    const status = try b.call(try self.helper(.wait_process), .u64, &.{child.val});
    const zero = try b.constU64(0);
    const failed = try b.cmp(.cmp_lt, status, zero);
    try b.store64(slot, failed, 0);
    try b.store64(slot, try b.select(.u64, failed, try b.sub(zero, status), status), 8);
    return .{ .kind = .agg_ptr, .val = slot, .ty = ty };
}

pub fn commandStatus(self: *FnLowerer, cmd: Val) !Val {
    const spawned = try self.spawnCommand(cmd, .inherit);
    const b = &self.b;
    const wait_block = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.load64(spawned.val, 0), done, wait_block);
    b.switchToBlock(wait_block);
    try b.sealBlock(wait_block);
    const child = try self.emitLoadTyped(spawned.val, 8, self.tctx.types.items(.a)[spawned.ty]);
    const status = try self.waitChild(child);
    inline for (.{ 24, 40 }) |offset| {
        const close = try b.createBlock();
        const next = try b.createBlock();
        try b.branch(try b.load64(child.val, offset), close, next);
        b.switchToBlock(close);
        try b.sealBlock(close);
        _ = try b.syscall(runtime_helpers.DARWIN_SYS_CLOSE, &.{try b.load64(child.val, offset + 8)});
        try b.jump(next);
        b.switchToBlock(next);
        try b.sealBlock(next);
    }
    try self.emitCopyBytes(spawned.val, status.val, 16);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .agg_ptr, .val = spawned.val, .ty = status.ty };
}

fn tryWaitChild(self: *FnLowerer, child: ValueId) !Val {
    const b = &self.b;
    const status_ty = try self.tctx.internHost(self.gpa, self.ws, .ExitStatus);
    const opt = try self.tctx.internOption(self.gpa, status_ty);
    const ty = try self.tctx.internResult(self.gpa, opt, try self.tctx.internIoError(self.gpa));
    const slot = try self.emitEntryAlloca(self.tctx.layoutOf(ty).size, 8);
    const status = try self.emitEntryAlloca(4, 4);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const poll = try b.createBlock();
    const check = try b.createBlock();
    const cache = try b.createBlock();
    const ready = try b.createBlock();
    const done = try b.createBlock();
    try b.store64(slot, zero, 0);
    try b.branch(try b.load64(child, 56), ready, poll);

    // WNOHANG leaves stdin open and only initializes status on a positive return.
    b.switchToBlock(poll);
    const rc = try b.syscall(7, &.{ try b.load64(child, 0), status, one, zero });
    try b.branch(try b.cmp(.cmp_eq, rc, try b.sub(zero, try b.constU64(4))), poll, check);
    try b.sealBlock(poll);
    b.switchToBlock(check);
    try b.sealBlock(check);
    // For rc <= 0 the payload is either errno or the zero tag of None.
    try b.store64(slot, try b.cmp(.cmp_lt, rc, zero), 0);
    try b.store64(slot, try b.sub(zero, rc), 8);
    try b.store64(slot, zero, 16);
    try b.branch(try b.cmp(.cmp_lt, zero, rc), cache, done);
    b.switchToBlock(cache);
    try b.sealBlock(cache);
    try b.store64(child, try b.load32(status, 0), 64);
    try b.store64(child, one, 56);
    try b.jump(ready);
    b.switchToBlock(ready);
    try b.sealBlock(ready);
    try b.store64(slot, one, 8);
    try b.store64(slot, try b.load64(child, 64), 16);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .agg_ptr, .val = slot, .ty = ty };
}

// The program trailer owns EnvOps { cleared, Vec<EnvOp> }. Each operation
// owns its byte slices independently of the arguments' lifetimes.
fn disposeEnvironment(self: *FnLowerer, end: ValueId) !void {
    const b = &self.b;
    const ops = try b.load64(end, 9);
    const zero = try b.constU64(0);
    const release = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ne, ops, zero), release, done);
    b.switchToBlock(release);
    try b.sealBlock(release);
    const data = try b.load64(ops, 8);
    const len = try b.load64(ops, 16);
    const index = self.allocVarId();
    try b.writeVar(index, release, zero);
    const head = try b.createBlock();
    const body = try b.createBlock();
    const finish = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(index, head);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, finish);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const op = try b.gep(data, try b.mul(i, try b.constU64(40)), 1);
    const free = try self.helper(.box_free);
    inline for (.{ 8, 24 }) |off| _ = try b.call(free, .void, &.{try b.load64(op, off)});
    try b.writeVar(index, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(finish);
    try b.sealBlock(finish);
    _ = try b.call(free, .void, &.{data});
    _ = try b.call(free, .void, &.{ops});
    try b.store64(end, zero, 9);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
}

fn commandEnvironment(self: *FnLowerer, cmd: Val, clear: bool) !ValueId {
    const b = &self.b;
    const program = try b.load64(cmd.val, 0);
    const end = try b.add(try b.load64(program, 0), try b.load64(program, 8));
    if (clear) try disposeEnvironment(self, end);
    const init = try b.createBlock();
    const done = try b.createBlock();
    const zero = try b.constU64(0);
    try b.branch(try b.cmp(.cmp_eq, try b.load64(end, 9), zero), init, done);
    b.switchToBlock(init);
    try b.sealBlock(init);
    const ops = try b.call(try self.helper(.box_alloc), .ptr, &.{try b.constU64(32)});
    try b.store64(ops, try b.constU64(@intFromBool(clear)), 0);
    inline for (.{ 8, 16, 24 }) |off| try b.store64(ops, zero, off);
    try b.store64(end, ops, 9);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return b.load64(end, 9);
}

fn appendEnvironment(self: *FnLowerer, ops: ValueId, key: Val, value: ?Val) !void {
    const b = &self.b;
    const one = try b.constU64(1);
    const stride = try b.constU64(40);
    _ = try b.call(try self.helper(.vec_reserve_elem), .void, &.{ try b.gep(ops, try b.constU64(8), 1), stride, one });
    const len = try b.load64(ops, 16);
    const op = try b.gep(try b.load64(ops, 8), try b.mul(len, stride), 1);
    try b.store64(op, try b.constU64(@intFromBool(value == null)), 0);
    inline for (.{ @as(?Val, key), value }, .{ 8, 24 }) |input, off| {
        if (input) |arg| {
            const bytes = try self.coerceToByteSlice(try self.loadThroughRefs(arg));
            const copy = try b.call(try self.helper(.box_alloc), .ptr, &.{bytes.len});
            try self.moveBytes(copy, bytes.val, bytes.len, null);
            try b.store64(op, copy, off);
            try b.store64(op, bytes.len, off + 8);
        } else {
            try b.store64(op, try b.constU64(0), off);
            try b.store64(op, try b.constU64(0), off + 8);
        }
    }
    try b.store64(ops, try b.add(len, one), 16);
}

fn commandEnvs(self: *FnLowerer, ops: ValueId, input: Val) anyerror!void {
    const b = &self.b;
    const pairs = try self.consumeIterator(try self.forIterator(input), .collect, typeck.TY_ERROR);
    const elem = self.bufferElem(pairs.ty);
    const data = try b.load64(pairs.val, 0);
    const len = try b.load64(pairs.val, 8);
    const index = self.allocVarId();
    try b.writeVar(index, b.current_block, try b.constU64(0));
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(index, head);
    try b.branch(try b.cmp(.cmp_ult, i, len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const addr = try b.gep(data, try b.mul(i, try b.constU64(self.tctx.layoutOf(elem).size)), 1);
    const pair = try self.loadThroughRefs(try self.emitLoadTyped(addr, 0, elem));
    const k = self.tupleField(pair.ty, 0) orelse return error.UnsupportedConstruct;
    const v = self.tupleField(pair.ty, 1) orelse return error.UnsupportedConstruct;
    try appendEnvironment(self, ops, try self.emitLoadTyped(pair.val, k.offset, k.ty), try self.emitLoadTyped(pair.val, v.offset, v.ty));
    try b.writeVar(index, b.current_block, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
    _ = try b.call(try self.helper(.box_free), .void, &.{data});
}

pub fn processMethod(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const eql = std.mem.eql;
    const b = &self.b;
    if (self.tctx.hostType(.Child) == self.tctx.derefAll(recv.ty)) {
        if (args.len != 0) return null;
        const child = try self.loadThroughRefs(recv);
        if (eql(u8, name, "wait")) return try self.waitChild(child);
        if (eql(u8, name, "try_wait")) return try tryWaitChild(self, child.val);
        if (eql(u8, name, "id")) return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try b.load32(child.val, 0) };
        if (eql(u8, name, "kill")) {
            // A reaped pid may have been reused by another process.
            const signal = try b.createBlock();
            const done = try b.createBlock();
            const rc = self.allocVarId();
            try b.writeVar(rc, b.current_block, try b.constU64(0));
            try b.branch(try b.load64(child.val, 56), done, signal);
            b.switchToBlock(signal);
            try b.sealBlock(signal);
            try b.writeVar(rc, signal, try b.syscall(37, &.{ try b.load64(child.val, 0), try b.constU64(9) }));
            try b.jump(done);
            b.switchToBlock(done);
            try b.sealBlock(done);
            const ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, try self.tctx.internIoError(self.gpa));
            return try self.fdSyscallResult(ty, try b.readVar(rc, done));
        }
        return null;
    }
    if (recv.ty == (self.tctx.hostType(.ExitStatus) orelse typeck.TY_ERROR)) {
        if (args.len != 0) return null;
        const raw = try b.load64(recv.val, 0);
        const zero = try b.constU64(0);
        if (eql(u8, name, "success")) return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.cmp_eq, raw, zero) };
        if (eql(u8, name, "code")) {
            const code = try b.bitAnd(try b.lsr(raw, try b.constU64(8)), try b.constU64(255));
            const opt = try self.emitOptionSome(.{ .kind = .scalar, .ty = typeck.TY_I32, .val = code }, typeck.TY_ERROR);
            try b.store64(opt.val, try b.cmp(.cmp_eq, try b.bitAnd(raw, try b.constU64(127)), zero), 0);
            return opt;
        }
        return null;
    }
    if (args.len == 0) {
        if (eql(u8, name, "get_args")) {
            // Command stores the program at argv[0] followed by owned Strings.
            const string = try self.tctx.internString(self.gpa);
            const view = Val{
                .kind = .slice,
                .ty = try self.tctx.internRef(self.gpa, try self.tctx.internSlice(self.gpa, string), false),
                .val = try b.add(try b.load64(recv.val, 0), try b.constU64(24)),
                .len = try b.sub(try b.load64(recv.val, 8), try b.constU64(1)),
            };
            return try self.iteratorHandle((try self.iteratorSource(view, true)) orelse return error.UnsupportedConstruct);
        }
        if (eql(u8, name, "spawn")) return try self.spawnCommand(recv, .inherit);
        if (eql(u8, name, "status")) return try self.commandStatus(recv);
        if (eql(u8, name, "output")) return try self.commandOutput(recv);
    }
    if (args.len == 0 and eql(u8, name, "env_clear")) {
        _ = try commandEnvironment(self, recv, true);
    } else if (args.len == 2 and eql(u8, name, "env")) {
        const key = try self.lowerExpr(args[0]);
        const value = try self.lowerExpr(args[1]);
        try appendEnvironment(self, try commandEnvironment(self, recv, false), key, value);
    } else if (args.len != 1) {
        return null;
    } else if (eql(u8, name, "env_remove")) {
        const key = try self.lowerExpr(args[0]);
        try appendEnvironment(self, try commandEnvironment(self, recv, false), key, null);
    } else if (eql(u8, name, "envs")) {
        const input = try self.lowerExpr(args[0]);
        try commandEnvs(self, try commandEnvironment(self, recv, false), input);
    } else if (eql(u8, name, "current_dir")) {
        const path = try self.coerceToByteSlice(try self.loadThroughRefs(try self.lowerExpr(args[0])));
        const arg = Val{ .kind = .agg_ptr, .val = try b.load64(recv.val, 0), .ty = try self.tctx.internString(self.gpa) };
        const len = try b.load64(arg.val, 8);
        try b.store64(arg.val, try b.add(len, try b.constU64(17)), 8);
        try self.extendVec(arg, path);
        try self.pushVec(arg, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = try b.constU64(0) });
        try b.store64(arg.val, len, 8);
        try b.store64(try b.add(try b.load64(arg.val, 0), len), try b.add(path.len, try b.constU64(1)), 1);
    } else if (eql(u8, name, "arg")) {
        try self.commandArg(recv, try self.lowerExpr(args[0]));
    } else if (eql(u8, name, "args")) {
        const input = try self.lowerExpr(args[0]);
        const spec = self.iterators.get(input.val) orelse (try self.iteratorSource(input, false)) orelse return error.UnsupportedConstruct;
        _ = try self.consumeIterator(spec, .{ .command_args = recv }, typeck.TY_ERROR);
    } else {
        const off: u32 = if (eql(u8, name, "stdin")) 24 else if (eql(u8, name, "stdout")) 32 else if (eql(u8, name, "stderr")) 40 else return null;
        const replacement = try self.commandFd(try self.lowerExpr(args[0]));
        try runtime_helpers.closeOwned(b, recv.val, off);
        try b.store64(recv.val, replacement, off);
    }
    return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, recv.ty, true), .val = recv.val };
}

pub const PointerOp = enum {
    read,
    read_volatile,
    read_unaligned,
    drop_in_place,
    write,
    write_volatile,
    write_unaligned,
    swap,
    replace,
    slice_from_raw_parts,
    slice_from_raw_parts_mut,
    eq,
    addr_eq,
    copy,
    copy_nonoverlapping,
    copy_to,
    copy_to_nonoverlapping,
    copy_from,
    copy_from_nonoverlapping,
    write_bytes,
};

pub const PointerMath = enum {
    add,
    sub,
    offset,
    wrapping_add,
    wrapping_sub,
    wrapping_offset,
    byte_add,
    byte_sub,
    byte_offset,
    wrapping_byte_add,
    wrapping_byte_sub,
    wrapping_byte_offset,
    offset_from,
    offset_from_unsigned,
    byte_offset_from,
    byte_offset_from_unsigned,

    pub fn result(op: PointerMath, ptr: TypeId) TypeId {
        return switch (op) {
            .offset_from, .byte_offset_from => typeck.TY_ISIZE,
            .offset_from_unsigned, .byte_offset_from_unsigned => typeck.TY_USIZE,
            else => ptr,
        };
    }
};

pub fn pointerMath(self: *FnLowerer, ptr: Val, op: PointerMath, arg: NodeIndex) anyerror!Val {
    const elem = self.tctx.derefType(ptr.ty);
    const bytes = switch (op) {
        .byte_add, .byte_sub, .byte_offset, .wrapping_byte_add, .wrapping_byte_sub, .wrapping_byte_offset, .byte_offset_from, .byte_offset_from_unsigned => true,
        else => false,
    };
    if (!bytes and ptr.kind != .scalar) return error.UnsupportedConstruct;
    const stride = if (bytes) 1 else self.tctx.layoutOf(elem).size;
    const ty = op.result(ptr.ty);
    if (ty != ptr.ty) {
        if (stride == 0) return error.UnsupportedConstruct;
        const origin = try self.lowerExprWithHint(arg, try self.tctx.internPtr(self.gpa, elem, false));
        switch (self.tctx.types.items(.tag)[origin.ty]) {
            .ptr_const, .ptr_mut, .ref_imm, .ref_mut => {},
            else => return error.UnsupportedConstruct,
        }
        if (!bytes and self.tctx.derefType(origin.ty) != elem) return error.UnsupportedConstruct;
        const diff = try self.b.sub(ptr.val, origin.val);
        const distance = if (stride == 1) diff else if (ty == typeck.TY_ISIZE)
            try self.b.sdiv(diff, try self.b.constU64(stride))
        else
            try self.b.udiv(diff, try self.b.constU64(stride));
        return .{ .kind = .scalar, .ty = ty, .val = distance };
    }
    const count_ty: TypeId = switch (op) {
        .offset, .wrapping_offset, .byte_offset, .wrapping_byte_offset => typeck.TY_ISIZE,
        else => typeck.TY_USIZE,
    };
    const count = try self.toScalar(try self.lowerExprWithHint(arg, count_ty));
    if (stride == 0) return ptr;
    const index = switch (op) {
        .sub, .wrapping_sub, .byte_sub, .wrapping_byte_sub => try self.b.sub(try self.b.constU64(0), count),
        else => count,
    };
    // Byte arithmetic on wide pointers preserves metadata.
    var moved = ptr;
    moved.val = try self.b.gep(ptr.val, index, stride);
    return moved;
}

pub fn pointerOp(name: []const u8, count: usize, method: bool) ?PointerOp {
    const op = std.meta.stringToEnum(PointerOp, name) orelse return null;
    const valid = switch (op) {
        .read, .read_volatile, .read_unaligned, .drop_in_place => count == 0,
        .write, .write_volatile, .write_unaligned, .swap, .replace => count == 1,
        .slice_from_raw_parts, .slice_from_raw_parts_mut, .eq, .addr_eq => !method and count == 1,
        .copy, .copy_nonoverlapping => !method and count == 2,
        .copy_to, .copy_to_nonoverlapping, .copy_from, .copy_from_nonoverlapping => method and count == 2,
        .write_bytes => count == 2,
    };
    return if (valid) op else null;
}

fn volatileCopy(self: *FnLowerer, dst: ValueId, src: ValueId, size: u32) !void {
    const b = &self.b;
    var offset: u32 = 0;
    while (offset < size) {
        const remaining = size - offset;
        const width: u32 = if (remaining >= 8) 8 else if (remaining >= 4) 4 else 1;
        const target = try b.fnPtr(try self.helper(if (width == 8) .volatile64 else if (width == 4) .volatile32 else .volatile8));
        const index = try b.constU64(offset);
        _ = try b.callIndirect(target, .void, &.{ try b.gep(dst, index, 1), try b.gep(src, index, 1) });
        offset += width;
    }
}

pub fn pointerOperation(self: *FnLowerer, ptr: Val, op: PointerOp, args: []const NodeIndex) anyerror!Val {
    const mutable = switch (self.tctx.types.items(.tag)[ptr.ty]) {
        .ptr_mut, .ref_mut => true,
        .ptr_const, .ref_imm => false,
        else => return error.UnsupportedConstruct,
    };
    const b = &self.b;
    const elem = self.tctx.derefType(ptr.ty);
    const unit: Val = .{ .kind = .void_val, .ty = typeck.TY_VOID };
    if (op == .eq or op == .addr_eq) {
        const other = try self.lowerExprWithHint(args[0], ptr.ty);
        const wide = isPairType(self.tctx, ptr.ty);
        if (wide != isPairType(self.tctx, other.ty)) return error.UnsupportedConstruct;
        var equal = try b.cmp(.cmp_eq, ptr.val, other.val);
        if (wide and op == .eq)
            equal = try b.bitAnd(equal, try b.cmp(.cmp_eq, ptr.len, other.len));
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = equal };
    }
    if (op == .drop_in_place) {
        if (!mutable) return error.UnsupportedConstruct;
        if (self.tctx.sliceElemType(ptr.ty)) |item| {
            try self.dropSequence(ptr.val, ptr.len, null, item);
        } else {
            if (isPairType(self.tctx, ptr.ty)) return error.UnsupportedConstruct;
            try self.visitField(null, ptr.val, 0, elem);
        }
    } else if (isPairType(self.tctx, ptr.ty)) {
        return error.UnsupportedConstruct;
    } else if (op == .read_volatile) {
        const layout = self.tctx.layoutOf(elem);
        const slot = try self.emitEntryAlloca(@max(layout.size, 1), layout.@"align");
        try volatileCopy(self, slot, ptr.val, layout.size);
        return self.emitLoadTyped(slot, 0, elem);
    } else if (args.len == 0) {
        return self.emitSnapshot(ptr.val, elem);
    } else if (op == .slice_from_raw_parts or op == .slice_from_raw_parts_mut) {
        const mut = op == .slice_from_raw_parts_mut;
        if (mut and !mutable) return error.UnsupportedConstruct;
        const len = try self.lowerExprWithHint(args[0], typeck.TY_USIZE);
        const ty = try self.tctx.internPtr(self.gpa, try self.tctx.internSlice(self.gpa, elem), mut);
        return .{ .kind = .slice, .ty = ty, .val = ptr.val, .len = try self.toScalar(len) };
    } else if (args.len == 2) {
        const fill = op == .write_bytes;
        const from = op == .copy_from or op == .copy_from_nonoverlapping;
        if ((fill or from) and !mutable) return error.UnsupportedConstruct;
        const hint = if (fill) typeck.TY_U8 else try self.tctx.internPtr(self.gpa, elem, !from);
        const other = try self.lowerExprWithHint(args[0], hint);
        const count = try self.toScalar(try self.lowerExprWithHint(args[1], typeck.TY_USIZE));
        // Even a zero-sized transfer evaluates both arguments.
        if (elem == typeck.TY_ERROR) return error.UnsupportedConstruct;
        const stride = self.tctx.layoutOf(elem).size;
        if (stride == 0) return unit;
        const bytes = try b.mul(count, try b.constU64(stride));
        if (fill) {
            try self.fillSlice(.{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = ptr.val, .len = bytes }, typeck.TY_U8, other);
        } else {
            const src_ptr = if (from) other else ptr;
            const dst = if (from) ptr else other;
            const tag = self.tctx.types.items(.tag)[dst.ty];
            if ((tag != .ptr_mut and tag != .ref_mut) or !isPtrType(self.tctx, other.ty) or
                self.tctx.derefType(other.ty) != elem) return error.UnsupportedConstruct;
            if (runtime_helpers.NestedJit.supported and self.opts.test_panic_addr != 0) {
                const target = try b.constTyped(.ptr, @intFromPtr(&runtime_helpers.NestedJit.copy));
                _ = try b.callIndirect(target, .void, &.{ dst.val, src_ptr.val, bytes });
                return unit;
            }
            const overlap = op == .copy or op == .copy_to or op == .copy_from;
            try self.moveBytes(dst.val, src_ptr.val, bytes, if (overlap) try b.cmp(.cmp_ult, src_ptr.val, dst.val) else null);
        }
    } else {
        if (!mutable) return error.UnsupportedConstruct;
        if (op == .swap) {
            const other = try self.lowerExprWithHint(args[0], ptr.ty);
            const tag = self.tctx.types.items(.tag)[other.ty];
            if ((tag != .ptr_mut and tag != .ref_mut) or self.tctx.derefType(other.ty) != elem)
                return error.UnsupportedConstruct;
            if (self.tctx.layoutOf(elem).size == 0) return unit;
            // Both snapshots precede either store because ptr::swap allows overlap.
            const left = try self.emitSnapshot(ptr.val, elem);
            const right = try self.emitSnapshot(other.val, elem);
            try self.emitStoreTyped(ptr.val, 0, elem, right);
            try self.emitStoreTyped(other.val, 0, elem, left);
            return unit;
        }
        const value = try self.lowerExprWithHint(args[0], elem);
        if (op == .write_volatile) {
            const layout = self.tctx.layoutOf(elem);
            if (layout.size == 0) return unit;
            const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
            try self.emitStoreTyped(slot, 0, elem, value);
            try volatileCopy(self, ptr.val, slot, layout.size);
            return unit;
        }
        if (op == .replace and value.ty != elem) return error.UnsupportedConstruct;
        const result = if (op == .replace) try self.emitSnapshot(ptr.val, elem) else unit;
        if (self.tctx.layoutOf(elem).size != 0) try self.emitStoreTyped(ptr.val, 0, elem, value);
        return result;
    }
    return unit;
}

pub fn needsDrop(self: *FnLowerer, ty: TypeId) !bool {
    var seen: std.AutoHashMapUnmanaged(TypeId, void) = .empty;
    defer seen.deinit(self.gpa);
    return reachesDestructor(self, ty, &seen);
}

// This is a reachability query. Each type's outgoing edges need visiting once,
// even if a recursive field points back to an ancestor still being examined.
fn reachesDestructor(self: *FnLowerer, ty: TypeId, seen: *std.AutoHashMapUnmanaged(TypeId, void)) !bool {
    if (self.bufWriterInner(ty) != null) return true;
    const ctx = self.tctx;
    const row = ctx.types.get(ty);
    switch (row.tag) {
        .prim, .ref_imm, .ref_mut, .ptr_const, .ptr_mut, .fn_ptr, .atomic_ty, .metadata_ty => return false,
        .vec_ty, .string_ty, .box_ty, .weak_ty, .map_ty, .set_ty, .cow_ty, .read_dir_ty, .dir_entry_ty, .dyn_trait, .dyn_callable => return true,
        // An unresolved parameter can own resources.
        .generic_param, .type_var => return true,
        .cell_ty => if (ctx.isManuallyDrop(ty) or ctx.isMaybeUninit(ty)) return false,
        .array => if (row.b == 0) return false,
        .slice, .range_ty, .option_ty, .mutex_ty, .once_lock_ty, .lazy_lock_ty, .closure_ty, .result_ty, .tuple, .struct_ty, .enum_ty => {},
    }
    if ((try seen.getOrPut(self.gpa, ty)).found_existing) return false;
    if (row.tag == .struct_ty or row.tag == .enum_ty) {
        for ([_]resolve.HostType{ .OwnedFd, .File, .Stdio, .ChildStdin, .ChildStdout, .ChildStderr, .Command, .Child, .Output }) |kind| {
            if (ctx.hostType(kind) == ty) return true;
        }
        const item = receiverItem(ctx, ty);
        if (item != NONE) {
            if (self.ws.interner.lookup("Drop")) |sym| {
                if (self.res.hasItemTraitImpl(item, sym)) return true;
            }
        }
        if (row.tag == .struct_ty) {
            const record = ctx.structs.get(row.a);
            const name = self.ws.interner.get(record.name);
            if (std.mem.eql(u8, name, "$net::TcpStream") or std.mem.eql(u8, name, "$net::TcpListener")) return true;
            for (ctx.fields.items(.ty)[record.field_start..][0..record.field_len]) |field| {
                if (try reachesDestructor(self, field, seen)) return true;
            }
        } else {
            const record = ctx.enums.get(row.a);
            for (record.variant_start..record.variant_start + record.variant_count) |i| {
                const variant = ctx.enum_variants.get(i);
                for (ctx.enum_payload_tys.items[variant.payload_start..][0..variant.payload_len]) |field| {
                    if (try reachesDestructor(self, field, seen)) return true;
                }
            }
        }
        return false;
    }
    if (row.tag == .tuple) {
        for (ctx.extra_types.items[row.a..][0..row.b]) |elem| {
            if (try reachesDestructor(self, elem, seen)) return true;
        }
        return false;
    }
    if (row.tag == .closure_ty) return reachesDestructor(self, row.b, seen);
    if (row.tag == .result_ty and try reachesDestructor(self, row.b, seen)) return true;
    return reachesDestructor(self, row.a, seen);
}
test {
    _ = @import("swarm1_tests.zig");
    _ = @import("sk1_tests.zig");
}

fn keyHash32(self: *FnLowerer, val: Val, ty: TypeId) anyerror!ValueId {
    const b = &self.b;
    const hash = try emitKeyHash(self, val, ty, 0);
    const folded = try b.bitXor(hash, try b.lsr(hash, try b.constU64(32)));
    return b.bitAnd(folded, try b.constU64(0xffff_ffff));
}

fn combineKeyHash(self: *FnLowerer, seed: ValueId, part: ValueId) !ValueId {
    const b = &self.b;
    return b.bitXor(try b.mul(seed, try b.constU64(0x517cc1b727220a95)), part);
}

fn emitKeyHash(self: *FnLowerer, val: Val, stored_ty: TypeId, depth: usize) anyerror!ValueId {
    const b = &self.b;
    const ctx = self.tctx;
    // Bound code generation for recursive keys such as a tree with Vec<Self>.
    if (depth == 32) return b.constU64(0);
    var v = val;
    while (v.kind == .scalar and v.ty < ctx.types.len) {
        switch (ctx.types.items(.tag)[v.ty]) {
            .ref_imm, .ref_mut, .box_ty => {
                if (ctx.isFatSlice(v.ty) or ctx.isFatDyn(v.ty)) return b.constU64(0);
                v = try self.emitLoadTyped(v.val, 0, ctx.derefType(v.ty));
            },
            else => break,
        }
    }
    if (v.ty >= ctx.types.len) return b.constU64(0);
    const tag = ctx.types.items(.tag)[v.ty];
    if (v.kind == .slice or tag == .vec_ty or tag == .array or tag == .string_ty or tag == .cow_ty) {
        const slice = try self.coerceToByteSlice(v);
        const elem = ctx.sliceElemType(slice.ty) orelse typeck.TY_U8;
        if (elem == typeck.TY_U8) return hashCall(self, "__blaze_hash_bytes", &.{ slice.val, slice.len });
        const index = try self.iteratorCounter();
        const acc = try self.iteratorCounter();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(index, head);
        const h = try b.readVar(acc, head);
        try b.branch(try b.cmp(.cmp_ult, i, slice.len), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        const ptr = try b.gep(slice.val, i, @max(1, ctx.layoutOf(elem).size));
        const part = try emitKeyHash(self, try self.emitLoadTyped(ptr, 0, elem), elem, depth + 1);
        try b.writeVar(acc, b.current_block, try combineKeyHash(self, h, part));
        try b.writeVar(index, b.current_block, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return h;
    }
    if (v.kind == .int128) return combineKeyHash(self, try runtime_helpers.emitSplitMix64(b, v.val), try runtime_helpers.emitSplitMix64(b, v.len));
    if (tag == .struct_ty or tag == .enum_ty) {
        // A user-defined PartialEq can ignore fields or equate distinct variants.
        if (ctx.structNameSym(v.ty)) |owner| {
            if (self.ws.interner.lookup("PartialEq")) |trait_sym| {
                if (self.ws.interner.lookup("eq")) |method| {
                    if (self.lookupTraitMethod(v.ty, owner, trait_sym, method) != null) return b.constU64(0);
                }
            }
        }
    }
    switch (tag) {
        .tuple, .struct_ty => {
            _ = ctx.layoutOf(v.ty);
            const sid = ctx.types.items(.a)[v.ty];
            const count = if (tag == .tuple) ctx.types.items(.b)[v.ty] else ctx.structs.items(.field_len)[sid];
            var h = try b.constU64(0);
            for (0..count) |i| {
                const field: typeck.FieldLoc = if (tag == .tuple)
                    self.tupleField(v.ty, @intCast(i)) orelse return error.UnsupportedConstruct
                else blk: {
                    const fi = ctx.structs.items(.field_start)[sid] + i;
                    break :blk .{ .index = @intCast(i), .ty = ctx.fields.items(.ty)[fi], .offset = ctx.fields.items(.offset)[fi] };
                };
                const part = try self.emitLoadTyped(v.val, field.offset, field.ty);
                h = try combineKeyHash(self, h, try emitKeyHash(self, part, field.ty, depth + 1));
            }
            return h;
        },
        .option_ty, .result_ty, .enum_ty => {
            const disc = if (tag == .enum_ty and !ctx.enumHasPayload(v.ty)) v.val else try b.load64(v.val, 0);
            return runtime_helpers.emitSplitMix64(b, disc);
        },
        .ptr_const, .ptr_mut => return runtime_helpers.emitSplitMix64(b, v.val),
        else => {},
    }
    const width = switch (ctx.derefAll(stored_ty)) {
        typeck.TY_BOOL => typeck.TY_BOOL,
        typeck.TY_U8, typeck.TY_I8 => typeck.TY_U8,
        typeck.TY_U16, typeck.TY_I16 => typeck.TY_U16,
        typeck.TY_U32, typeck.TY_I32, typeck.TY_CHAR => typeck.TY_U32,
        typeck.TY_U64, typeck.TY_I64, typeck.TY_USIZE, typeck.TY_ISIZE => typeck.TY_U64,
        else => return b.constU64(0),
    };
    return runtime_helpers.emitSplitMix64(b, try self.maskToWidth(v.val, width));
}

fn hashCall(self: *FnLowerer, comptime name: []const u8, args: []const ValueId) anyerror!ValueId {
    for (self.out.module.functions.items, 0..) |*func, i| {
        if (std.mem.eql(u8, func.name, name)) return self.b.call(@intCast(i), func.ret_type, args);
    }
    const emit = comptime if (std.mem.eql(u8, name, "__blaze_hash_bytes"))
        runtime_helpers.emitHashBytes
    else if (std.mem.eql(u8, name, "__blaze_hash_insert_slot"))
        runtime_helpers.emitHashInsertSlot
    else if (std.mem.eql(u8, name, "__blaze_hash_delete_slot"))
        runtime_helpers.emitHashDeleteSlot
    else if (std.mem.eql(u8, name, "__blaze_hash_repoint_slot"))
        runtime_helpers.emitHashRepointSlot
    else
        @compileError("unknown hash helper " ++ name);
    const func = try emit(self.gpa);
    const id = try appendRuntimeHelper(self.gpa, self.out, func, func.param_count, func.ret_type);
    if (func.ret_type == .u64) self.out.fn_abis.items[id].ret_ty = typeck.TY_U64;
    return self.b.call(id, func.ret_type, args);
}

fn enterHashBlock(self: *FnLowerer, block: ssa.BlockId) !void {
    self.b.switchToBlock(block);
    try self.b.sealBlock(block);
}

const HASH_CAP_TAG: u64 = 1 << 63;
const HASH_INDEX_MAGIC: u64 = 0x424C_5A48_4153_4831;
const HashTable = struct { data: ValueId, meta: ValueId, buckets: ValueId, mask: ValueId };

fn metaOffset(self: *FnLowerer, cap: ValueId, stride: u32) !ValueId {
    const b = &self.b;
    const bytes = try b.mul(cap, try b.constU64(stride));
    return b.bitAnd(try b.add(bytes, try b.constU64(7)), try b.constU64(~@as(u64, 7)));
}

fn hashTable(self: *FnLowerer, recv: ValueId, stride: u32) !HashTable {
    const b = &self.b;
    const data = try b.load64(recv, 0);
    const cap = try b.bitAnd(try b.load64(recv, 16), try b.constU64(~HASH_CAP_TAG));
    const meta = try b.gep(data, try metaOffset(self, cap, stride), 1);
    return .{ .data = data, .meta = meta, .buckets = try b.gep(meta, try b.constU64(32), 1), .mask = try b.sub(try b.add(cap, cap), try b.constU64(1)) };
}

fn indexRecord(self: *FnLowerer, table: HashTable, record: ValueId, kt: TypeId, p1: ValueId) anyerror!void {
    const hash = try keyHash32(self, try self.emitLoadTyped(record, 0, kt), kt);
    _ = try hashCall(self, "__blaze_hash_insert_slot", &.{ table.buckets, table.mask, hash, p1 });
}

// Only the capacity tag grants access to the trailer. A clone or reserve
// owns a plain dense buffer. Dense-only mutations invalidate indexed_len.
fn prepareIndex(self: *FnLowerer, recv: ValueId, len: ValueId, kt: TypeId, stride: u32, comptime inserting: bool) anyerror!void {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const tag = try b.constU64(HASH_CAP_TAG);
    const raw = try b.load64(recv, 16);
    const cap = try b.bitAnd(raw, try b.constU64(~HASH_CAP_TAG));
    const old = try b.load64(recv, 0);
    const allocate = try b.createBlock();
    const check = try b.createBlock();
    const rebuild = try b.createBlock();
    const done = try b.createBlock();
    const tagged = try b.cmp(.cmp_ne, try b.bitAnd(raw, tag), zero);
    const fits = if (inserting) try b.bitAnd(tagged, try b.cmp(.cmp_ult, len, cap)) else tagged;
    try b.branch(fits, check, allocate);
    const target_data = self.allocVarId();
    const target_cap = self.allocVarId();
    const target_meta = self.allocVarId();
    const target_buckets = self.allocVarId();
    const target_mask = self.allocVarId();
    try enterHashBlock(self, check);
    const current = try hashTable(self, recv, stride);
    try b.writeVar(target_data, b.current_block, current.data);
    try b.writeVar(target_cap, b.current_block, raw);
    try b.writeVar(target_meta, b.current_block, current.meta);
    try b.writeVar(target_buckets, b.current_block, current.buckets);
    try b.writeVar(target_mask, b.current_block, current.mask);
    try b.branch(try b.cmp(.cmp_eq, try b.load64(current.meta, 8), len), done, rebuild);

    try enterHashBlock(self, allocate);
    const needed = try b.add(len, one);
    const limit = try b.select(.u64, try b.cmp(.cmp_ult, cap, needed), needed, cap);
    try self.emitBoundsCheck(try b.cmp(.cmp_ule, limit, try b.constU64(1 << 31)));
    const capacity = self.allocVarId();
    try b.writeVar(capacity, b.current_block, try b.constU64(8));
    const round = try b.createBlock();
    const grow = try b.createBlock();
    const reserve = try b.createBlock();
    try b.jump(round);
    b.switchToBlock(round);
    const next = try b.readVar(capacity, round);
    const count = try b.add(next, next);
    try b.branch(try b.cmp(.cmp_ult, next, limit), grow, reserve);
    try enterHashBlock(self, grow);
    try b.writeVar(capacity, grow, count);
    try b.jump(round);
    try b.sealBlock(round);
    try enterHashBlock(self, reserve);
    const off = try metaOffset(self, next, stride);
    const bytes = try b.add(off, try b.add(try b.constU64(32), try b.mul(count, try b.constU64(8))));
    const fresh = try b.call(try self.helper(.box_alloc), .ptr, &.{bytes});
    const meta = try b.gep(fresh, off, 1);
    try b.store64(meta, try b.constU64(HASH_INDEX_MAGIC), 0);
    try b.store64(meta, count, 16);
    try b.store64(meta, zero, 24);
    try b.writeVar(target_data, b.current_block, fresh);
    try b.writeVar(target_cap, b.current_block, try b.bitOr(next, tag));
    try b.writeVar(target_meta, b.current_block, meta);
    try b.writeVar(target_buckets, b.current_block, try b.gep(meta, try b.constU64(32), 1));
    try b.writeVar(target_mask, b.current_block, try b.sub(count, one));
    try b.jump(rebuild);
    try enterHashBlock(self, rebuild);
    const table = HashTable{
        .data = try b.readVar(target_data, rebuild),
        .meta = try b.readVar(target_meta, rebuild),
        .buckets = try b.readVar(target_buckets, rebuild),
        .mask = try b.readVar(target_mask, rebuild),
    };
    const next_cap = try b.readVar(target_cap, rebuild);
    const slots = try b.load64(table.meta, 16);
    const relocating = try b.cmp(.cmp_ne, old, table.data);
    inline for (.{ true, false }) |clear| {
        const cursor = try self.iteratorCounter();
        const head = try b.createBlock();
        const body = try b.createBlock();
        const end = try b.createBlock();
        try b.jump(head);
        b.switchToBlock(head);
        const i = try b.readVar(cursor, head);
        try b.branch(try b.cmp(.cmp_ult, i, if (clear) slots else len), body, end);
        try enterHashBlock(self, body);
        const p1 = try b.add(i, one);
        if (clear) {
            try b.store64(try b.gep(table.buckets, i, 8), zero, 0);
        } else {
            const dst = try b.gep(table.data, i, stride);
            const copy = try b.createBlock();
            const index = try b.createBlock();
            try b.branch(relocating, copy, index);
            try enterHashBlock(self, copy);
            try self.emitCopyBytes(dst, try b.gep(old, i, stride), stride);
            try b.jump(index);
            try enterHashBlock(self, index);
            try indexRecord(self, table, dst, kt, p1);
        }
        try b.writeVar(cursor, b.current_block, p1);
        try b.jump(head);
        try b.sealBlock(head);
        try enterHashBlock(self, end);
    }
    try b.store64(table.meta, len, 8);
    const publish = try b.createBlock();
    const release = try b.createBlock();
    try b.branch(relocating, publish, done);
    try enterHashBlock(self, publish);
    try b.store64(recv, table.data, 0);
    try b.store64(recv, next_cap, 16);
    try b.branch(try b.cmp(.cmp_ne, old, zero), release, done);
    try enterHashBlock(self, release);
    _ = try b.call(try self.helper(.box_free), .void, &.{old});
    try b.jump(done);
    try enterHashBlock(self, done);
}
