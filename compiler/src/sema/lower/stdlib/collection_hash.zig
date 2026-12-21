const enter = @import("../../runtime_helpers/common.zig").enter;
const root = @import("../../lower.zig");
const std = root.std;
const sysroot_loader = @import("../../sysroot_loader.zig");
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const appendRuntimeHelper = @import("runtime_fns.zig").appendRuntimeHelper;

pub fn keyHash32(self: *FnLowerer, val: Val, ty: TypeId) anyerror!ValueId {
    const b = &self.b;
    const mixer = sysroot_loader.findSysrootFn(self.ws, self.res, "collections/hash_map.bl", "mix");
    const hash = try emitKeyHash(self, mixer, val, ty, 0);
    const folded = try b.bitXor(hash, try b.lsr(hash, try b.constU64(32)));
    return b.bitAnd(folded, try b.constU64(0xffff_ffff));
}

fn mixKey(self: *FnLowerer, mixer: ?root.resolve.ItemId, input: ValueId) anyerror!ValueId {
    const b = &self.b;
    if (mixer) |item| {
        const callee = try root.ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, typeck.TY_ERROR, @splat(typeck.TY_ERROR));
        // mix advances the SplitMix state before finalizing. Hash the original state.
        const seed = try b.sub(input, try b.constU64(0x9e3779b97f4a7c15));
        return b.call(callee, .u64, &.{seed});
    }
    return runtime_helpers.emitSplitMix64(b, input);
}

fn combineKeyHash(self: *FnLowerer, seed: ValueId, part: ValueId) !ValueId {
    const b = &self.b;
    return b.bitXor(try b.mul(seed, try b.constU64(0x517cc1b727220a95)), part);
}

fn emitKeyHash(self: *FnLowerer, mixer: ?root.resolve.ItemId, val: Val, stored_ty: TypeId, depth: usize) anyerror!ValueId {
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
        try enter(b, body);
        const ptr = try b.gep(slice.val, i, @max(1, ctx.layoutOf(elem).size));
        const part = try emitKeyHash(self, mixer, try self.emitLoadTyped(ptr, 0, elem), elem, depth + 1);
        try b.writeVar(acc, b.current_block, try combineKeyHash(self, h, part));
        try b.writeVar(index, b.current_block, try b.add(i, try b.constU64(1)));
        try b.jump(head);
        try b.sealBlock(head);
        try enter(b, done);
        return h;
    }
    if (v.kind == .int128) return combineKeyHash(self, try mixKey(self, mixer, v.val), try mixKey(self, mixer, v.len));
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
                h = try combineKeyHash(self, h, try emitKeyHash(self, mixer, part, field.ty, depth + 1));
            }
            return h;
        },
        .option_ty, .result_ty, .enum_ty => {
            const disc = if (tag == .enum_ty and !ctx.enumHasPayload(v.ty)) v.val else try b.load64(v.val, 0);
            return mixKey(self, mixer, disc);
        },
        .ptr_const, .ptr_mut => return mixKey(self, mixer, v.val),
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
    return mixKey(self, mixer, try self.maskToWidth(v.val, width));
}

pub fn hashCall(self: *FnLowerer, comptime name: []const u8, args: []const ValueId) anyerror!ValueId {
    // A failed body can leave a placeholder with no live function name.
    // Index helpers by a symbol that cannot collide with a Rust identifier.
    const key = try self.ws.interner.intern(self.gpa, "$" ++ name);
    if (self.out.wave_parent) |parent| {
        if (parent.fn_by_name.get(key)) |id| return self.b.call(id | root.LoweredModule.published, parent.fn_abis.items[id].ssa_ret_type, args);
    }
    if (self.out.fn_by_name.get(key)) |id| return self.b.call(id, self.out.fn_abis.items[id].ssa_ret_type, args);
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
    try self.out.fn_by_name.put(self.gpa, key, id);
    if (func.ret_type == .u64) self.out.fn_abis.items[id].ret_ty = typeck.TY_U64;
    return self.b.call(id, func.ret_type, args);
}

const HASH_CAP_TAG: u64 = 1 << 63;
const HASH_INDEX_MAGIC: u64 = 0x424C_5A48_4153_4831;
const HashTable = struct { data: ValueId, meta: ValueId, buckets: ValueId, mask: ValueId };

fn metaOffset(self: *FnLowerer, cap: ValueId, stride: u32) !ValueId {
    const b = &self.b;
    const bytes = try b.mul(cap, try b.constU64(stride));
    return b.bitAnd(try b.add(bytes, try b.constU64(7)), try b.constU64(~@as(u64, 7)));
}

pub fn hashTable(self: *FnLowerer, recv: ValueId, stride: u32) !HashTable {
    const b = &self.b;
    const data = try b.load64(recv, 0);
    const cap = try b.bitAnd(try b.load64(recv, 16), try b.constU64(~HASH_CAP_TAG));
    const meta = try b.gep(data, try metaOffset(self, cap, stride), 1);
    return .{ .data = data, .meta = meta, .buckets = try b.gep(meta, try b.constU64(32), 1), .mask = try b.sub(try b.add(cap, cap), try b.constU64(1)) };
}

pub fn indexRecord(self: *FnLowerer, table: HashTable, record: ValueId, kt: TypeId, p1: ValueId) anyerror!void {
    const hash = try keyHash32(self, try self.emitLoadTyped(record, 0, kt), kt);
    _ = try hashCall(self, "__blaze_hash_insert_slot", &.{ table.buckets, table.mask, hash, p1 });
}

// Only the capacity tag grants access to the trailer. A clone or reserve
// owns a plain dense buffer. Dense-only mutations invalidate indexed_len.
pub fn prepareIndex(self: *FnLowerer, recv: ValueId, len: ValueId, kt: TypeId, stride: u32, comptime inserting: bool) anyerror!void {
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
    try enter(b, check);
    const current = try hashTable(self, recv, stride);
    try b.writeVar(target_data, b.current_block, current.data);
    try b.writeVar(target_cap, b.current_block, raw);
    try b.writeVar(target_meta, b.current_block, current.meta);
    try b.writeVar(target_buckets, b.current_block, current.buckets);
    try b.writeVar(target_mask, b.current_block, current.mask);
    try b.branch(try b.cmp(.cmp_eq, try b.load64(current.meta, 8), len), done, rebuild);

    try enter(b, allocate);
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
    try enter(b, grow);
    try b.writeVar(capacity, grow, count);
    try b.jump(round);
    try b.sealBlock(round);
    try enter(b, reserve);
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
    try enter(b, rebuild);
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
        try enter(b, body);
        const p1 = try b.add(i, one);
        if (clear) {
            try b.store64(try b.gep(table.buckets, i, 8), zero, 0);
        } else {
            const dst = try b.gep(table.data, i, stride);
            const copy = try b.createBlock();
            const index = try b.createBlock();
            try b.branch(relocating, copy, index);
            try enter(b, copy);
            try self.emitCopyBytes(dst, try b.gep(old, i, stride), stride);
            try b.jump(index);
            try enter(b, index);
            try indexRecord(self, table, dst, kt, p1);
        }
        try b.writeVar(cursor, b.current_block, p1);
        try b.jump(head);
        try b.sealBlock(head);
        try enter(b, end);
    }
    try b.store64(table.meta, len, 8);
    const publish = try b.createBlock();
    const release = try b.createBlock();
    try b.branch(relocating, publish, done);
    try enter(b, publish);
    try b.store64(recv, table.data, 0);
    try b.store64(recv, next_cap, 16);
    try b.branch(try b.cmp(.cmp_ne, old, zero), release, done);
    try enter(b, release);
    _ = try b.call(try self.helper(.box_free), .void, &.{old});
    try b.jump(done);
    try enter(b, done);
}
