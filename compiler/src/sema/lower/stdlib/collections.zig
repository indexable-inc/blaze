const enter = @import("../../runtime_helpers/common.zig").enter;
const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const ssa = root.ssa;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const NONE = root.NONE;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const keyHash32 = @import("collection_hash.zig").keyHash32;
const hashCall = @import("collection_hash.zig").hashCall;
const hashTable = @import("collection_hash.zig").hashTable;
const indexRecord = @import("collection_hash.zig").indexRecord;
const prepareIndex = @import("collection_hash.zig").prepareIndex;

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

// Scan dense, unsorted storage once. Only pop moves the selected record.
fn endpoint(self: *FnLowerer, recv: Val, op: enum { pop, first, last }) !Val {
    const key = self.tctx.types.items(.a)[recv.ty];
    const value = self.tctx.types.items(.b)[recv.ty];
    const elem = if (op != .pop)
        try self.tctx.internTuple(self.gpa, &.{ try self.tctx.internRef(self.gpa, key, false), try self.tctx.internRef(self.gpa, value, false) })
    else if (self.tctx.types.items(.tag)[recv.ty] == .map_ty)
        try self.tctx.internTuple(self.gpa, &.{ key, value })
    else
        key;
    const layout = try self.collectionLayout(recv.ty);
    const stride = layout.stride;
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
    const selected = try b.readVar(best, head);
    try b.branch(try b.cmp(.cmp_ult, i, len), scan, take);
    try enter(b, scan);
    const candidate = try b.gep(data, i, stride);
    const candidate_key = try self.emitLoadTyped(candidate, 0, key);
    const selected_key = try self.emitLoadTyped(selected, 0, key);
    const order = if (op == .last) try self.compareKeys(selected_key, candidate_key) else try self.compareKeys(candidate_key, selected_key);
    try b.writeVar(best, b.current_block, try b.select(.u64, order.less, candidate, selected));
    try b.writeVar(cursor, b.current_block, try b.add(i, one));
    try b.jump(head);
    try b.sealBlock(head);
    try enter(b, take);
    try b.store64(result.val, one, 0);
    if (op == .pop) {
        try self.emitStoreTyped(result.val, 8, elem, try self.emitLoadTyped(selected, 0, elem));
        const last = try b.sub(len, one);
        try self.emitCopyBytes(selected, try b.gep(data, last, stride), stride);
        try b.store64(recv.val, last, 8);
    } else {
        try b.store64(result.val, selected, 8);
        try b.store64(result.val, try b.gep(selected, try b.constU64(layout.value_offset), 1), 16);
    }
    try b.jump(done);
    try enter(b, done);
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
        try self.consumeLocal(args[0], .move);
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
    if (tag != .vec_ty and tag != .string_ty and tag != .map_ty and tag != .set_ty) return null;
    if (args.len == 0 and (std.mem.eql(u8, name, "len") or std.mem.eql(u8, name, "is_empty"))) {
        const len = try self.b.load64((try self.loadThroughRefs(recv)).val, 8);
        if (std.mem.eql(u8, name, "len")) return .{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = len };
        return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_eq, len, try self.b.constU64(0)) };
    }
    if (args.len == 1 and std.mem.eql(u8, name, "extend")) {
        const input = try self.lowerExpr(args[0]);
        if (self.recovering and input.ty == typeck.TY_ERROR) return try self.poisonVal();
        try self.consumeLocal(args[0], .move);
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
    if (tag == .string_ty) return null;
    if (args.len == 0 and std.mem.eql(u8, name, "pop_first")) return try endpoint(self, try self.loadThroughRefs(recv), .pop);
    if (map and args.len == 0) {
        const first = std.mem.eql(u8, name, "first_key_value");
        if (first or std.mem.eql(u8, name, "last_key_value")) return try endpoint(self, try self.loadThroughRefs(recv), if (first) .first else .last);
    }
    if (!map and args.len == 1 and (std.mem.eql(u8, name, "intersection") or std.mem.eql(u8, name, "union"))) {
        const other = try self.loadThroughRefs(try self.lowerExpr(args[0]));
        if (other.ty != ty) return error.UnsupportedConstruct;
        var spec = (try self.iteratorSource(recv, true)) orelse return error.UnsupportedConstruct;
        spec.set_op = .{ .other = other, .combine = std.mem.eql(u8, name, "union") };
        return try self.iteratorHandle(spec);
    }
    if (args.len == 0) {
        if (std.mem.eql(u8, name, "clear")) {
            try self.b.store64(recv.val, try self.b.constU64(0), 8);
            return .{ .kind = .void_val, .ty = typeck.TY_VOID };
        }
        return null;
    }
    if (std.mem.eql(u8, name, "insert") and args.len == @as(usize, if (map) 2 else 1)) {
        const key = try self.lowerExprWithHint(args[0], self.tctx.types.items(.a)[ty]);
        const value = if (map) try self.lowerExprWithHint(args[1], self.tctx.types.items(.b)[ty]) else null;
        for (args) |arg| try self.consumeLocal(arg, .move);
        return try self.collectionInsert(recv, key, value);
    }
    if (args.len != 1) return null;
    if (map and std.mem.eql(u8, name, "entry")) {
        const key = try self.lowerExprWithHint(args[0], self.tctx.types.items(.a)[ty]);
        try self.consumeLocal(args[0], .move);
        return try self.collectionAccess(try self.loadThroughRefs(recv), key, .entry, null, .{});
    }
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
    const base = a.nodes.items(.lhs)[node];
    // Decide before emitting the receiver so ordinary dispatch evaluates it once.
    const base_ty = if (self.lookupLocal(try self.localPathSym(base))) |local| local.ty else blk: {
        const inference = @import("../call/inference.zig");
        const ctx: inference.InferenceContext = .{ .macro_ast = self.macro_ast, .self_ty = self.self_ty, .subst = self.subst, .use_aliases = self.use_aliases };
        var bindings: std.ArrayListUnmanaged(inference.InferredBinding) = .empty;
        defer bindings.deinit(self.gpa);
        break :blk try self.inferAstExprType(self.file_id, base, &ctx, &bindings);
    };
    if (self.tctx.types.items(.tag)[self.tctx.derefAll(base_ty)] != .map_ty) return null;
    const recv = try self.lowerExpr(base);
    if (self.recovering and recv.ty == typeck.TY_ERROR) return try self.poisonVal();
    const ty = self.tctx.derefAll(recv.ty);
    if (self.tctx.types.items(.tag)[ty] != .map_ty) return null;
    const key = try self.lowerExprWithHint(keys[0], self.tctx.types.items(.a)[ty]);
    try self.consumeLocal(keys[0], .move);
    const eager = if (op == .or_insert and node == receiver) try self.lowerExprWithHint(args[0], self.tctx.types.items(.b)[ty]) else null;
    if (eager != null) try self.consumeLocal(args[0], .move);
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
    try enter(b, lookup);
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
    try enter(b, check);
    const low = try b.bitAnd(packed_entry, try b.constU64(0xffff_ffff));
    try b.branch(try b.cmp(.cmp_eq, low, hash), compare, advance);
    try enter(b, compare);
    const candidate = try b.gep(table.data, try b.sub(p1, one), layout.stride);
    const equal = try self.emitGenericEq(try self.emitLoadTyped(candidate, 0, kt), key);
    try b.branch(equal, matched, advance);
    try enter(b, matched);
    try b.writeVar(result_idx, matched, p1);
    try b.writeVar(result_slot, matched, pos);
    try b.jump(done);
    try enter(b, advance);
    try b.writeVar(cursor, advance, try b.bitAnd(try b.add(pos, one), table.mask));
    try b.jump(head);
    try b.sealBlock(head);
    try enter(b, done);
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
        try enter(b, modify);
        try self.applyEntryModifiers(calls.modifier, .{ .kind = .scalar, .ty = result_ty, .val = slot });
        try b.jump(next);
        try enter(b, next);
        if (op == .or_insert) {
            initial = try self.lowerExprWithHint(calls.init, vt);
            try self.consumeLocal(calls.init, .move);
        }
    }
    const result = if (map and !entry) try self.emitOptionNone(try self.tctx.internOption(self.gpa, result_ty)) else null;
    const ptr_var = self.allocVarId();
    if (entry) try b.writeVar(ptr_var, b.current_block, slot);
    const hit = try b.createBlock();
    const miss = try b.createBlock();
    const merge = try b.createBlock();
    try b.branch(found, hit, miss);
    try enter(b, hit);
    if (result) |out| {
        try b.store64(out.val, one, 0);
        if (borrow) {
            try b.store64(out.val, slot, 8);
        } else {
            try self.emitStoreTyped(out.val, 8, vt, try self.emitLoadTyped(slot, 0, vt));
        }
    }
    if (op == .insert and map) try self.emitStoreTyped(slot, 0, vt, value orelse return error.UnsupportedConstruct);
    if (op == .or_insert) {
        const unused = initial orelse return error.UnsupportedConstruct;
        if (self.mayNeedDrop(unused.ty)) try self.dropValue(unused);
    }
    if (op == .remove) {
        const last = try b.sub(len, one);
        const current = try hashTable(self, recv.val, layout.stride);
        _ = try hashCall(self, "__blaze_hash_delete_slot", &.{ current.buckets, current.mask, hit_slot });
        const move = try b.createBlock();
        const removed = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, hit_p1, len), removed, move);
        try enter(b, move);
        try self.emitCopyBytes(record, try b.gep(data, last, layout.stride), layout.stride);
        const moved = try keyHash32(self, try self.emitLoadTyped(record, 0, kt), kt);
        _ = try hashCall(self, "__blaze_hash_repoint_slot", &.{ current.buckets, current.mask, moved, len, hit_p1 });
        try b.jump(removed);
        try enter(b, removed);
        try b.store64(recv.val, last, 8);
        try b.store64(current.meta, last, 8);
    }
    try b.jump(merge);
    try enter(b, miss);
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
    try enter(b, merge);
    if (entry) return .{ .kind = .scalar, .ty = result_ty, .val = try b.readVar(ptr_var, merge) };
    if (result) |out| return out;
    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = if (op == .insert) try b.cmp(.cmp_eq, found, try b.constU64(0)) else found };
}

pub fn hashOwnerCall(self: *FnLowerer, owner: []const u8, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const hash = @import("../methods/hash_format.zig");
    if (args.len == 0 and (std.mem.eql(u8, name, "new") or std.mem.eql(u8, name, "default"))) {
        // Unlike RandomState, DefaultHasher uses the same seed on every construction.
        if (std.mem.eql(u8, owner, "DefaultHasher")) return try hash.hashState(self, false, try self.b.constU64(0));
        if (std.mem.eql(u8, owner, "RandomState")) return try hash.hashState(self, true, null);
    }
    if (args.len != 1) return null;
    const finish = std.mem.eql(u8, name, "finish") and (std.mem.eql(u8, owner, "Hasher") or std.mem.eql(u8, owner, "DefaultHasher"));
    const build = std.mem.eql(u8, name, "build_hasher") and (std.mem.eql(u8, owner, "BuildHasher") or std.mem.eql(u8, owner, "RandomState"));
    if (!finish and !build) return null;
    return hash.hashMethod(self, try self.lowerExpr(args[0]), name, args[1..]);
}
