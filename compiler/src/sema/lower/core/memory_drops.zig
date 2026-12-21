const emitCall = @import("../call/abi.zig").emitCall;
const lower = @import("../../lower.zig");
const lower_traits = @import("../traits.zig");
const lower_stdlib = @import("../stdlib.zig");
const lower_expr = @import("../expr.zig");
const ensureMonoFn = lower.ensureMonoFn;
const ensureVecReserveFn = lower.ensureVecReserveFn;
const ensureVecPushFn = lower.ensureVecPushFn;
const ensureVecExtendFn = lower.ensureVecExtendFn;
const ensureBytesEqFn = lower.ensureBytesEqFn;
const ensureValidateUtf8Fn = lower.ensureValidateUtf8Fn;
const appendRuntimeHelper = lower.appendRuntimeHelper;
const std = lower.std;
const parser = lower.parser;
const typeck = lower.typeck;
const runtime_helpers = lower.runtime_helpers;
const SymId = lower.SymId;
const ItemId = lower.ItemId;
const NodeIndex = lower.NodeIndex;
const TypeId = lower.TypeId;
const ValueId = lower.ValueId;
const FnId = lower.FnId;
const NONE = lower.NONE;
const Helper = lower.Helper;
const VtableKey = lower.VtableKey;
const LoweredModule = lower.LoweredModule;
const Val = lower.Val;
const isPairKind = lower.isPairKind;
const isPairType = lower.isPairType;
const pairKind = lower.pairKind;
const isPtrType = lower.isPtrType;
const emitExit = lower.emitExit;
const FnLowerer = lower.FnLowerer;
const DynOverrides = FnLowerer.DynOverrides;

pub fn emitCopyBytes(self: *FnLowerer, dst_ptr: ValueId, src_ptr: ValueId, size_bytes: u32) !void {
    var off: u32 = 0;
    if (size_bytes > 128 and self.b.current_block != self.alloca_blk) {
        off = size_bytes & ~@as(u32, 7);
        const b = &self.b;
        const loop = try b.createBlock();
        const done = try b.createBlock();
        const cursor = self.allocVarId();
        const end = try b.constU64(off);
        const step = try b.constU64(8);
        try b.writeVar(cursor, b.current_block, try b.constU64(0));
        try b.jump(loop);
        b.switchToBlock(loop);
        const index = try b.readVar(cursor, loop);
        const word = try b.load64(try b.gep(src_ptr, index, 1), 0);
        try b.store64(try b.gep(dst_ptr, index, 1), word, 0);
        const next = try b.add(index, step);
        try b.writeVar(cursor, loop, next);
        try b.branch(try b.cmp(.cmp_ult, next, end), loop, done);
        try b.sealBlock(loop);
        b.switchToBlock(done);
        try b.sealBlock(done);
    }
    while (size_bytes - off >= 8) : (off += 8) {
        const w = try self.b.load64(src_ptr, off);
        try self.b.store64(dst_ptr, w, off);
    }
    while (size_bytes - off >= 4) : (off += 4) {
        const w = try self.b.load32(src_ptr, off);
        try self.b.store32(dst_ptr, w, off);
    }
    while (off < size_bytes) : (off += 1) {
        const w = try self.b.load8(src_ptr, off);
        try self.b.store8(dst_ptr, w, off);
    }
}

inline fn scalarSize(ty: TypeId) u32 {
    return switch (ty) {
        typeck.TY_BOOL, typeck.TY_U8, typeck.TY_I8 => 1,
        typeck.TY_U16, typeck.TY_I16 => 2,
        typeck.TY_U32, typeck.TY_I32, typeck.TY_CHAR, typeck.TY_F32 => 4,
        typeck.TY_U64, typeck.TY_I64, typeck.TY_USIZE, typeck.TY_ISIZE, typeck.TY_F64 => 8,
        else => 0,
    };
}

pub inline fn isSimpleScalarPrim(ty: TypeId) bool {
    return scalarSize(ty) != 0;
}

pub fn emitLoadTyped(self: *FnLowerer, ptr: ValueId, offset: u32, ty: TypeId) !Val {
    if (isSimpleScalarPrim(ty)) {
        const v = try loadScalar(self, ptr, offset, ty, scalarSize(ty));
        return .{ .kind = .scalar, .ty = ty, .val = try self.signExtendFromType(v, ty) };
    }
    if (isPairType(self.tctx, ty)) {
        const p = try self.b.load64(ptr, offset);
        const l = try self.b.load64(ptr, offset + 8);
        return .{ .kind = pairKind(self.tctx, ty), .ty = ty, .val = p, .len = l };
    }
    if (self.tctx.isAggregate(ty)) {
        const sub_ptr = if (offset == 0) ptr else blk: {
            const off_v = try self.b.constU64(offset);
            break :blk try self.b.gep(ptr, off_v, 1);
        };
        return .{ .kind = .agg_ptr, .ty = ty, .val = sub_ptr };
    }
    const v = try loadScalar(self, ptr, offset, ty, self.tctx.layoutOf(ty).size);
    const scalar_ty = if (ty < self.tctx.types.len and self.tctx.types.items(.tag)[ty] == .enum_ty)
        self.tctx.enums.items(.unit_ty)[self.tctx.types.items(.a)[ty]]
    else
        ty;
    const extended = if (self.tctx.isSigned(scalar_ty)) try self.signExtendFromType(v, scalar_ty) else v;
    return .{ .kind = .scalar, .ty = ty, .val = extended };
}

inline fn loadScalar(self: *FnLowerer, ptr: ValueId, offset: u32, ty: TypeId, size: u32) !ValueId {
    return switch (size) {
        0 => try self.b.constU64(0),
        1 => try self.b.load8(ptr, offset),
        2 => blk: {
            const b0 = try self.b.load8(ptr, offset);
            const b1 = try self.b.load8(ptr, offset + 1);
            const s8 = try self.b.constU64(8);
            break :blk try self.b.bitOr(b0, try self.b.shl(b1, s8));
        },
        4 => if (ty == typeck.TY_F32) try self.expandF32(try self.b.load32(ptr, offset)) else try self.b.load32(ptr, offset),
        else => try self.b.load64(ptr, offset),
    };
}

// A typed aggregate load still points into the source. Preserve its bytes
// before a subsequent store can overwrite them.
pub fn emitSnapshot(self: *FnLowerer, ptr: ValueId, ty: TypeId) !Val {
    var value = try self.emitLoadTyped(ptr, 0, ty);
    if (value.kind == .agg_ptr) {
        const layout = self.tctx.layoutOf(ty);
        value.val = try self.emitEntryAlloca(@max(layout.size, 1), layout.@"align");
        try self.emitCopyBytes(value.val, ptr, layout.size);
    }
    return value;
}

pub fn emitStoreTyped(self: *FnLowerer, ptr: ValueId, offset: u32, ty: TypeId, input: Val) !void {
    if (input.kind == .scalar and input.ty == ty and isSimpleScalarPrim(ty)) return storeScalar(self, ptr, offset, ty, input.val, scalarSize(ty));
    const val = try self.coercePair(input, ty);
    if (isPairKind(val.kind)) {
        try self.b.store64(ptr, val.val, offset);
        try self.b.store64(ptr, val.len, offset + 8);
        return;
    }
    if (val.kind == .agg_ptr) {
        // Never copy the leading bytes of an aggregate into a pointer slot.
        if (isPtrType(self.tctx, ty) or isPairType(self.tctx, ty)) return error.UnsupportedConstruct;
        const layout = self.tctx.layoutOf(ty);
        const dst = if (offset == 0) ptr else blk: {
            const off_v = try self.b.constU64(offset);
            break :blk try self.b.gep(ptr, off_v, 1);
        };
        if (offset == 0 and ty == val.ty) {
            if (self.iterators.get(val.val)) |spec| try self.iterators.put(self.gpa, dst, spec);
        }
        if (dst == val.val) return;
        for (self.held_locks.items) |held| {
            if (held.slot == dst) {
                if (held.file_offset) |off| try runtime_helpers.closeOwned(&self.b, dst, off);
            }
        }
        try self.emitCopyBytes(dst, val.val, layout.size);
        // Invalidate the moved descriptor only on the executed edge.
        for (self.held_locks.items) |held| {
            if (held.slot == val.val) {
                if (held.file_offset) |off| try self.b.store64(val.val, try self.b.constU64(std.math.maxInt(u64)), off);
            }
        }
        return;
    }
    return storeScalar(self, ptr, offset, ty, try self.toScalar(val), self.tctx.layoutOf(ty).size);
}

inline fn storeScalar(self: *FnLowerer, ptr: ValueId, offset: u32, ty: TypeId, v: ValueId, size: u32) !void {
    switch (size) {
        0 => {},
        1 => try self.b.store8(ptr, v, offset),
        2 => {
            try self.b.store8(ptr, v, offset);
            const s8 = try self.b.constU64(8);
            try self.b.store8(ptr, try self.b.lsr(v, s8), offset + 1);
        },
        4 => try self.b.store32(ptr, if (ty == typeck.TY_F32) try self.packF32(v) else v, offset),
        else => try self.b.store64(ptr, v, offset),
    }
}

pub fn toScalar(self: *FnLowerer, v: Val) !ValueId {
    return switch (v.kind) {
        .scalar, .agg_ptr, .slice, .int128, .dyn_obj => v.val,
        .void_val => self.b.constU64(0),
    };
}

pub fn helper(self: *FnLowerer, which: Helper) anyerror!FnId {
    if (self.out.helpers.get(which)) |id| return id;
    const func = try switch (which) {
        .vec_reserve_elem => runtime_helpers.emitVecReserveElem(self.gpa, try self.helper(.box_alloc), try self.helper(.box_free)),
        .capture => runtime_helpers.emitCapture(self.gpa, try ensureVecReserveFn(self.gpa, self.out)),
        .fs_read => runtime_helpers.emitFsRead(self.gpa, try ensureVecReserveFn(self.gpa, self.out)),
        .fs_write => runtime_helpers.emitFsWrite(self.gpa),
        .file_open => runtime_helpers.emitFileOpen(self.gpa),
        .fd_is_terminal => runtime_helpers.emitFdIsTerminal(self.gpa),
        .path_separator => runtime_helpers.emitPathSeparator(self.gpa),
        .volatile8 => runtime_helpers.emitVolatileCopy(self.gpa, 1),
        .volatile32 => runtime_helpers.emitVolatileCopy(self.gpa, 4),
        .volatile64 => runtime_helpers.emitVolatileCopy(self.gpa, 8),
        .thread_sleep => runtime_helpers.emitThreadSleep(self.gpa),
        .thread_yield => runtime_helpers.emitThreadYield(self.gpa),
        .buf_read => runtime_helpers.emitBufRead(self.gpa, try ensureVecExtendFn(self.gpa, self.out), try ensureValidateUtf8Fn(self.gpa, self.out)),
        .fd_read_to_end => runtime_helpers.emitFdReadToEnd(self.gpa, try ensureVecReserveFn(self.gpa, self.out)),
        .fd_write_all => runtime_helpers.emitFdWriteAll(self.gpa),
        .fs_metadata => runtime_helpers.emitFsMetadata(self.gpa, .path),
        .fs_symlink_metadata => runtime_helpers.emitFsMetadata(self.gpa, .link),
        .file_metadata => runtime_helpers.emitFsMetadata(self.gpa, .fd),
        .fs_canonicalize => runtime_helpers.emitFsCanonicalize(self.gpa, try ensureVecExtendFn(self.gpa, self.out)),
        .fs_read_dir => runtime_helpers.emitFsReadDir(self.gpa, try self.helper(.vec_reserve_elem), try ensureVecReserveFn(self.gpa, self.out)),
        .fmt_u64 => runtime_helpers.emitFmtU64(self.gpa, try ensureVecPushFn(self.gpa, self.out)),
        .fmt_i64 => runtime_helpers.emitFmtI64(self.gpa, try self.helper(.fmt_u64), try ensureVecPushFn(self.gpa, self.out)),
        .utf8_error => runtime_helpers.emitUtf8Error(self.gpa),
        .env_var => runtime_helpers.emitEnvVar(self.gpa, try ensureVecExtendFn(self.gpa, self.out)),
        .str_boundary => runtime_helpers.emitStrBoundary(self.gpa),
        .replace_str => runtime_helpers.emitReplace(self.gpa, try ensureVecExtendFn(self.gpa, self.out), try ensureBytesEqFn(self.gpa, self.out)),
        .chars => runtime_helpers.emitStrChars(self.gpa, try self.helper(.vec_reserve_elem)),
        .lowercase => runtime_helpers.emitStrLowercase(self.gpa, try ensureVecReserveFn(self.gpa, self.out)),
        .repeat => runtime_helpers.emitStrRepeat(self.gpa, try ensureVecReserveFn(self.gpa, self.out)),
        .bstr_escape => runtime_helpers.emitBstrEscape(self.gpa, try ensureVecPushFn(self.gpa, self.out)),
        .bstr_unescape => runtime_helpers.emitBstrUnescape(self.gpa, try ensureVecPushFn(self.gpa, self.out)),
        .memrchr => runtime_helpers.emitMemrchr(self.gpa),
        .memchr_count => runtime_helpers.emitMemchrCount(self.gpa),
        .udiv128 => runtime_helpers.emitUdiv128(self.gpa),
        .box_alloc => runtime_helpers.emitBoxAlloc(self.gpa),
        .box_free => runtime_helpers.emitBoxFree(self.gpa),
        .f64_exp => runtime_helpers.emitF64Exp(self.gpa),
        .spawn_process => runtime_helpers.emitSpawn(self.gpa),
        .wait_process => runtime_helpers.emitWait(self.gpa),
        .args_next => runtime_helpers.emitArgsNext(self.gpa, try ensureVecReserveFn(self.gpa, self.out)),
    };
    const id = try appendRuntimeHelper(self.gpa, self.out, func, func.param_count, func.ret_type);
    self.out.helpers.set(which, id);
    return id;
}

pub fn emitTrap(self: *FnLowerer, exit_code: u64) !void {
    if (self.isTerminated()) return;
    const b = &self.b;
    const code = try b.constU64(exit_code);
    if (self.opts.mode == .native) {
        const top = try b.globalAddr(runtime_helpers.CATCH_TOP_OFF);
        const frame = try b.load64(top, 0);
        const caught = try b.createBlock();
        const abort = try b.createBlock();
        try b.branch(try b.cmp(.cmp_ne, frame, try b.constU64(0)), caught, abort);
        b.switchToBlock(caught);
        try b.sealBlock(caught);
        try b.store64(frame, code, 8);
        try b.store64(top, try b.load64(frame, 0), 0);
        try b.store64(try b.globalAddr(runtime_helpers.PANICKING_OFF), try b.constU64(1), 0);
        const sym = try self.out.module.internExternSym(self.gpa, "_longjmp");
        _ = try emitCall(b, .{ .indirect = try b.externAddr(sym) }, .void, &.{ try b.add(frame, try b.constU64(16)), try b.constU64(1) });
        try b.jump(abort);
        b.switchToBlock(abort);
        try b.sealBlock(abort);
    }
    try emitExit(b, self.opts, self.abi.ssa_ret_type, code);
}

pub fn emitBoundsCheck(self: *FnLowerer, cond_ok: ValueId) !void {
    // Fold compile-time-known constant-true bounds checks (e.g. `arr[0]` on `[u64; 5]`)
    // to zero branches/blocks, keeping hot crypto/numeric functions straight-line for inlining & SROA.
    if (cond_ok < self.b.insts.len) {
        const inst = self.b.insts.get(cond_ok);
        if (inst.op == .const_u64 and inst.constVal() != 0) return;
        if (inst.op == .cmp_ult or inst.op == .cmp_ule or inst.op == .cmp_eq or inst.op == .cmp_ne) {
            if (inst.lhs < self.b.insts.len and inst.rhs < self.b.insts.len) {
                const l = self.b.insts.get(inst.lhs);
                const r = self.b.insts.get(inst.rhs);
                if (l.op == .const_u64 and r.op == .const_u64) {
                    const lv = l.constVal();
                    const rv = r.constVal();
                    const ok = switch (inst.op) {
                        .cmp_ult => lv < rv,
                        .cmp_ule => lv <= rv,
                        .cmp_eq => lv == rv,
                        .cmp_ne => lv != rv,
                        else => false,
                    };
                    if (ok) return;
                }
            }
        }
    }
    const ok_blk = try self.b.createBlock();
    const oob_blk = try self.b.createBlock();
    try self.b.branch(cond_ok, ok_blk, oob_blk);

    self.b.switchToBlock(oob_blk);
    try self.b.sealBlock(oob_blk);
    try self.emitTrap(101);

    self.b.switchToBlock(ok_blk);
    try self.b.sealBlock(ok_blk);
}

// Cleanup flags live in memory so a conditional move affects only the
// executed edge. Forget also relinquishes descriptor and lock ownership.
pub fn consumeLocal(self: *FnLowerer, node: NodeIndex, action: Consumption) !void {
    if (self.held_locks.items.len == 0 or node == parser.null_node or self.isTerminated()) return;
    const a = self.ast();
    var place = node;
    var fields: [64]u32 = undefined;
    var depth: usize = 0;
    while (a.nodes.items(.tag)[place] == .expr_field or a.nodes.items(.tag)[place] == .expr_paren) : (place = a.nodes.items(.lhs)[place]) {
        if (a.nodes.items(.tag)[place] == .expr_paren) continue;
        if (depth == fields.len) return error.UnsupportedConstruct;
        fields[depth] = a.nodes.items(.main_tok)[place];
        depth += 1;
    }
    // Buffer constructors transfer the input allocation to either variant.
    if (a.nodes.items(.tag)[place] == .expr_call) {
        const callee = a.nodes.items(.lhs)[place];
        const args = a.callArgs(place);
        if (args.len != 1 or a.nodes.items(.tag)[callee] != .expr_path) return;
        const path = self.collectPathSegments(a.nodes.items(.lhs)[callee], a.nodes.items(.rhs)[callee]);
        if (path.len < 2) return;
        const owner = self.tokSlice(path.toks[path.len - 2]);
        const name = self.tokSlice(path.toks[path.len - 1]);
        if ((std.mem.eql(u8, owner, "OsString") and std.mem.eql(u8, name, "from_vec")) or
            (std.mem.eql(u8, owner, "String") and (std.mem.eql(u8, name, "from_utf8") or std.mem.eql(u8, name, "from_utf8_unchecked"))))
            return consumeLocal(self, args[0], action);
        return;
    }
    const sym = try self.localPathSym(place);
    if (sym == .empty) return;
    const index = self.localIndex(sym) orelse return;
    if (depth == 0) return consume(self, index, action, null);
    var ty = self.locals.items[index].ty;
    var offset: u32 = 0;
    while (depth != 0) {
        depth -= 1;
        const name = self.tokSlice(fields[depth]);
        const field = if (typeck.parseRustInt(name)) |n|
            self.tupleField(ty, @intCast(n)) orelse self.tctx.lookupStructFieldByIndex(ty, @intCast(n)) orelse return
        else
            self.tctx.lookupStructField(ty, try self.ws.interner.intern(self.gpa, name)) orelse return;
        offset += field.offset;
        ty = field.ty;
    }
    try consume(self, index, action, .{ .start = offset, .end = offset + self.tctx.layoutOf(ty).size });
}

const Consumption = enum { move, forget };

pub fn consumeBinding(self: *FnLowerer, index: usize) !void {
    if (!self.isTerminated()) try consume(self, index, .move, null);
}

fn consume(self: *FnLowerer, index: usize, action: Consumption, range: ?struct { start: u32, end: u32 }) !void {
    for (self.held_locks.items) |held| {
        if (range) |r| {
            if (held.drop_ty == typeck.TY_VOID or held.drop_offset < r.start or held.drop_offset + self.tctx.layoutOf(held.drop_ty).size > r.end) continue;
        }
        if (held.binding != index or (action == .move and held.drop_ty == typeck.TY_VOID)) continue;
        if (held.file_offset) |off| {
            try self.b.store64(held.slot, try self.b.constU64(std.math.maxInt(u64)), off);
        } else {
            try self.b.store64(held.delta, try self.b.constU64(0), 0);
        }
    }
}

pub fn trackBindings(self: *FnLowerer, first: usize, initialized: bool, source: enum { local, parameter }) !void {
    const file = if (source == .local) self.tctx.hostType(.File) else null;
    const drop_trait = self.ws.interner.lookup("Drop");
    const drop_method = if (drop_trait != null) self.ws.interner.lookup("drop") else null;
    for (self.locals.items[first..], first..) |loc, index| {
        if ((loc.kind == .agg_slot or loc.kind == .scalar_slot or loc.kind == .slice_slot or loc.kind == .dyn_slot) and lower_traits.needsScopeDrop(self, loc.ty)) {
            try trackOwned(self, index, loc.ty, 0, initialized);
            continue;
        }
        if (file) |file_ty| {
            if (loc.kind == .agg_slot) try trackFileFields(self, index, file_ty, loc.ty, 0, initialized);
        }
        if (drop_trait) |trait_sym| {
            if (drop_method) |method_sym| {
                if (loc.ty < self.tctx.types.len and
                    self.tctx.types.items(.tag)[loc.ty] == .struct_ty and
                    self.tctx.layoutOf(loc.ty).size == 0)
                {
                    if (self.tctx.structNameSym(loc.ty)) |owner| {
                        if (self.lookupTraitMethod(loc.ty, owner, trait_sym, method_sym)) |item| {
                            const alive = try self.emitEntryAlloca(8, 8);
                            try self.b.store64(alive, try self.b.constU64(if (initialized) 1 else 0), 0);
                            const slot = if (loc.kind == .agg_slot) loc.slot_a else try self.emitEntryAlloca(8, 8);
                            try self.held_locks.append(self.gpa, .{
                                .slot = slot,
                                .delta = alive,
                                .depth = self.loops.items.len,
                                .binding = index,
                                .drop_item = item,
                                .drop_ty = loc.ty,
                            });
                        }
                    }
                }
            }
        }
    }
}

// Register in reverse declaration order because scope exit unwinds the stack.
fn trackOwned(self: *FnLowerer, index: usize, ty: TypeId, offset: u32, initialized: bool) anyerror!void {
    const tc = self.tctx;
    const tag = tc.types.items(.tag)[ty];
    if (tag == .tuple or (tag == .struct_ty and self.bufWriterInner(ty) == null and !@import("../traits/ownership.zig").hasDestructor(self, ty))) {
        var count = if (tag == .tuple) tc.types.items(.b)[ty] else tc.structs.items(.field_len)[tc.types.items(.a)[ty]];
        while (count != 0) {
            count -= 1;
            const field = self.tupleField(ty, count) orelse tc.lookupStructFieldByIndex(ty, count) orelse return error.UnsupportedConstruct;
            if (lower_traits.needsScopeDrop(self, field.ty)) try trackOwned(self, index, field.ty, offset + field.offset, initialized);
        }
        return;
    }
    try trackDrop(self, self.locals.items[index].slot_a, index, ty, offset, initialized);
}

pub fn trackDrop(self: *FnLowerer, base: ValueId, index: ?usize, ty: TypeId, offset: u32, initialized: bool) !void {
    const alive = try self.emitEntryAlloca(8, 8);
    try self.b.store64(alive, try self.b.constU64(@intFromBool(initialized)), 0);
    const slot = if (offset == 0) base else try self.b.gep(base, try self.b.constU64(offset), 1);
    try self.held_locks.append(self.gpa, .{ .slot = slot, .delta = alive, .depth = self.loops.items.len, .binding = index, .drop_ty = ty, .drop_offset = offset });
}

fn trackFileFields(self: *FnLowerer, index: usize, file: TypeId, ty: TypeId, offset: u32, initialized: bool) !void {
    if (ty == file) {
        const slot = self.locals.items[index].slot_a;
        if (!initialized) try self.b.store64(slot, try self.b.constU64(std.math.maxInt(u64)), offset);
        try self.held_locks.append(self.gpa, .{
            .slot = slot,
            .file_offset = offset,
            .binding = index,
            .depth = self.loops.items.len,
        });
        return;
    }
    const types = &self.tctx.types;
    const count = switch (types.items(.tag)[ty]) {
        .tuple => types.items(.b)[ty],
        .struct_ty => self.tctx.structs.items(.field_len)[types.items(.a)[ty]],
        else => return,
    };
    for (0..count) |i| {
        const field = self.tupleField(ty, @intCast(i)) orelse self.tctx.lookupStructFieldByIndex(ty, @intCast(i)) orelse return;
        if (self.tctx.layoutOf(field.ty).size >= self.tctx.layoutOf(file).size)
            try trackFileFields(self, index, file, field.ty, offset + field.offset, initialized);
    }
}

pub fn moveFileTail(self: *FnLowerer, val: Val, start: usize) !Val {
    if (val.kind != .agg_ptr) return val;
    for (self.held_locks.items[start..]) |held| {
        if (held.file_offset == null or held.slot != val.val) continue;
        const layout = self.tctx.layoutOf(val.ty);
        var moved = val;
        moved.val = try self.emitEntryAlloca(layout.size, layout.@"align");
        try self.emitStoreTyped(moved.val, 0, val.ty, val);
        return moved;
    }
    return val;
}

pub fn releaseGuard(self: *FnLowerer, index: usize) !void {
    const held = self.held_locks.items[index];
    if (held.file_offset) |off| return runtime_helpers.closeOwned(&self.b, held.slot, off);
    if (held.drop_ty != typeck.TY_VOID) {
        const flag = try self.b.load64(held.delta, 0);
        const live = try self.b.cmp(.cmp_ne, flag, try self.b.constU64(0));
        const run_blk = try self.b.createBlock();
        const done_blk = try self.b.createBlock();
        try self.b.branch(live, run_blk, done_blk);
        self.b.switchToBlock(run_blk);
        try self.b.sealBlock(run_blk);
        try self.b.store64(held.delta, try self.b.constU64(0), 0);
        const owned = Val{ .kind = .agg_ptr, .ty = held.drop_ty, .val = held.slot };
        if (held.drop_item) |item| {
            _ = try self.emitGenericItemCall(item, held.drop_ty, owned, &.{}, null, typeck.TY_VOID);
        } else try lower_traits.dropScopedFields(self, owned);
        if (!self.isTerminated()) try self.b.jump(done_blk);
        self.b.switchToBlock(done_blk);
        try self.b.sealBlock(done_blk);
        return;
    }
    // Each reader owns one count. Failed and already dropped guards own zero.
    const delta = try self.b.load64(held.delta, 0);
    if (held.atomic) {
        _ = try self.b.atomicRmwSub(.u64, held.slot, delta);
    } else {
        const state = try self.b.load64(held.slot, 0);
        try self.b.store64(held.slot, try self.b.sub(state, delta), 0);
    }
    try self.b.store64(held.delta, try self.b.constU64(0), 0);
}

pub fn releaseLocks(self: *FnLowerer, start: usize, depth: usize) !void {
    var i = self.held_locks.items.len;
    while (i > start) {
        i -= 1;
        const held = self.held_locks.items[i];
        if (held.depth < depth) break;
        try self.releaseGuard(i);
    }
}

pub fn emitReturnVal(self: *FnLowerer, val: Val) !void {
    if (self.isTerminated()) return;
    if (self.abi.has_sret) try self.emitStoreTyped(self.sret_ptr, 0, self.abi.ret_ty, val);
    try self.releaseLocks(0, 0);
    if (self.abi.has_sret) {
        try self.b.ret(null);
    } else if (self.abi.ssa_ret_type == .void) {
        try self.b.ret(null);
    } else {
        const rv = try self.toScalar(val);
        try self.b.ret(rv);
    }
}

fn isDynRead(self: *FnLowerer, sym: SymId) bool {
    const name = self.ws.interner.get(sym);
    return std.mem.eql(u8, name, "std::io::Read") or (std.mem.eql(u8, name, "Read") and self.res.traitMethods(sym).len == 0);
}

pub fn coerceToDynTrait(self: *FnLowerer, v: Val, target_ty: TypeId) anyerror!Val {
    if (self.opts.collect_errors > 1 or v.kind == .dyn_obj)
        return lower_traits.coerceToDynTrait(self, v, target_ty);
    const trait_sym = self.tctx.dynTraitSym(target_ty) orelse return error.UnsupportedConstruct;
    const concrete = self.tctx.derefType(v.ty);
    if (self.tctx.isFatDyn(v.ty) or self.tctx.isFatDyn(concrete) or isDynRead(self, trait_sym) or self.tctx.dynIteratorItem(self.ws, target_ty) != null)
        return lower_traits.coerceToDynTrait(self, v, target_ty);
    if (self.tctx.types.items(.tag)[target_ty] == .box_ty and
        (v.kind != .scalar or self.tctx.types.items(.tag)[v.ty] != .box_ty or self.tctx.types.items(.b)[v.ty] != self.tctx.types.items(.b)[target_ty]))
        return error.UnsupportedConstruct;
    if (v.kind != .agg_ptr and (v.kind != .scalar or concrete == v.ty)) return error.UnsupportedConstruct;
    const methods = try self.virtualMethods(target_ty);
    if (methods.len == 0) return lower_traits.coerceToDynTrait(self, v, target_ty);
    const key = VtableKey{ .concrete_ty = concrete, .trait_ty = self.tctx.derefAll(target_ty) };
    const offset = self.out.vtable_cache.get(key) orelse try reserveLazyVtable(self, key, methods);
    return .{ .kind = .dyn_obj, .ty = target_ty, .val = v.val, .len = try self.b.strPtr(offset, @intCast(methods.len * 4)) };
}

// Validate every implementation now, even when no call needs its body yet.
fn reserveLazyVtable(self: *FnLowerer, key: VtableKey, methods: []const ItemId) !u32 {
    const concrete = key.concrete_ty;
    const trait_item = self.tctx.types.items(.b)[key.trait_ty] - 1;
    var overrides: DynOverrides = .empty;
    defer overrides.deinit(self.gpa);
    var checked: std.AutoHashMapUnmanaged(ItemId, void) = .empty;
    defer checked.deinit(self.gpa);
    try checked.put(self.gpa, trait_item, {});
    try self.collectDynOverrides(concrete, trait_item, &overrides);
    const items_start = self.out.lazy_vtable_items.items.len;
    try self.out.lazy_vtable_items.ensureUnusedCapacity(self.gpa, methods.len);
    for (methods) |declaration| {
        const method = self.res.items.items(.name)[declaration];
        const slot_trait = self.res.virtual_method_trait.get(declaration) orelse trait_item;
        if (!(try checked.getOrPut(self.gpa, slot_trait)).found_existing)
            try self.collectDynOverrides(concrete, slot_trait, &overrides);
        const item = overrides.get(.{ .trait = slot_trait, .name = method }) orelse default: {
            const tree = &self.ws.files.items(.ast)[self.res.items.items(.file_id)[declaration]];
            if (tree.fnInfo(self.res.items.items(.ast_node)[declaration]).body == parser.null_node)
                return error.UnsupportedConstruct;
            break :default declaration;
        };
        self.out.lazy_vtable_items.appendAssumeCapacity(item);
    }

    const rodata = &self.out.module.rodata;
    const old_len = rodata.items.len;
    const start = std.mem.alignForward(usize, old_len, 4);
    if (start > NONE or methods.len > (NONE - start) / 4) return error.RodataTooLarge;
    try rodata.resize(self.gpa, start + methods.len * 4);
    @memset(rodata.items[old_len..], 0);
    const vt = LoweredModule.LazyVtable{
        .trait_item = trait_item,
        .concrete_ty = concrete,
        .rodata_start = @intCast(start),
        .items_start = @intCast(items_start),
        .items_len = @intCast(methods.len),
    };
    try self.out.lazy_vtables.append(self.gpa, vt);
    try self.out.vtable_cache.put(self.gpa, key, vt.rodata_start);
    // Calls can precede the first coercion for this concrete type.
    for (0..vt.items_len) |i| {
        const slot: u32 = @intCast(i);
        if (self.out.live_vtable_slots.contains(.{ .trait_item = trait_item, .slot = slot }))
            try lowerVtableSlot(self, vt, slot);
    }
    return vt.rodata_start;
}

fn lowerVtableSlot(self: *FnLowerer, vt: LoweredModule.LazyVtable, slot: u32) !void {
    const item = self.out.lazy_vtable_items.items[vt.items_start + slot];
    const callee = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, vt.concrete_ty, @splat(typeck.TY_ERROR));
    try self.out.module.vtable_entries.append(self.gpa, .{ .rodata_offset = vt.rodata_start + slot * 4, .callee = callee });
}

fn markVtableSlotLive(self: *FnLowerer, trait_item: ItemId, slot: u32) !void {
    if ((try self.out.live_vtable_slots.getOrPut(self.gpa, .{ .trait_item = trait_item, .slot = slot })).found_existing) return;
    for (self.out.lazy_vtables.items) |vt| {
        if (vt.trait_item == trait_item and slot < vt.items_len)
            try lowerVtableSlot(self, vt, slot);
    }
}

pub fn emitDynCallPrepared(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex, prepared: ?Val) anyerror!Val {
    const sym = self.tctx.dynTraitSym(recv.ty) orelse return error.UnsupportedConstruct;
    if (self.opts.collect_errors <= 1 and !isDynRead(self, sym)) {
        const method = self.ws.interner.lookup(name) orelse return error.UnknownFunction;
        for (try self.virtualMethods(recv.ty), 0..) |declaration, slot| {
            if (self.res.items.items(.name)[declaration] != method) continue;
            const trait_item = self.tctx.types.items(.b)[self.tctx.derefAll(recv.ty)] - 1;
            try markVtableSlotLive(self, trait_item, @intCast(slot));
            break;
        }
    }
    return lower_traits.emitDynCallPrepared(self, recv, name, args, prepared);
}
pub fn spawnThread(self: *FnLowerer, node: NodeIndex) anyerror!Val {
    const handle = try lower_stdlib.spawnThread(self, node);
    const scope = self.thread_scope orelse return handle;
    const site = std.mem.indexOfScalar(TypeId, scope.signatures.items, handle.ty) orelse blk: {
        try scope.signatures.append(self.gpa, handle.ty);
        break :blk scope.signatures.items.len - 1;
    };
    const entry = try self.b.call(try self.helper(.box_alloc), .ptr, &.{try self.b.constU64(32)});
    try self.b.store64(entry, try self.b.constU64(0), 0);
    try self.b.store64(entry, handle.val, 8);
    try self.b.store64(entry, handle.len, 16);
    try self.b.store64(entry, try self.b.constU64(site), 24);
    try self.b.store64(try self.b.load64(scope.queue, 8), entry, 0);
    try self.b.store64(scope.queue, entry, 8);
    return handle;
}
pub fn tryPromoteArray(self: *FnLowerer, node: NodeIndex, elem: TypeId) anyerror!?Val {
    if (try lower_expr.tryPromoteArray(self, node, elem)) |value| return value;
    // A nested borrow stored by a getter must outlive the getter's stack.
    const arena = self.table_arena orelse return null;
    const a = self.ast();
    const first = a.nodes.items(.lhs)[node];
    const end = a.nodes.items(.rhs)[node];
    const array = try self.tctx.internArray(self.gpa, elem, end - first);
    const layout = self.tctx.layoutOf(array);
    const offset = std.mem.alignForward(u32, self.out.static_end, @max(8, layout.@"align"));
    if (offset > LoweredModule.static_capacity or layout.size > LoweredModule.static_capacity - offset)
        return error.UnsupportedConstruct;
    self.out.static_end = offset + layout.size;
    const ptr = try self.b.gep(arena, try self.b.constU64(offset), 1);
    const value = try self.lowerArrayLit(first, end, array);
    try self.emitStoreTyped(ptr, 0, array, value);
    return .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, array, false), .val = ptr };
}
