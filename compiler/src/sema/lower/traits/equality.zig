const root = @import("../../lower.zig");
const ssa = root.ssa;
const typeck = root.typeck;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const FnId = root.FnId;
const IrType = root.IrType;
const StructuralOp = root.StructuralOp;
const Val = root.Val;
const appendRuntimeHelper = root.appendRuntimeHelper;
const FnLowerer = root.FnLowerer;
const resolveFnSpec = @import("mono.zig").resolveFnSpec;
const ensureMonoFn = @import("mono.zig").ensureMonoFn;

/// Structural derived `PartialEq` comparison over scalars, slices, Vec, structs, Option, Result, and payload enums.
pub fn emitGenericEq(self: *FnLowerer, lv_in: Val, rv_in: Val) anyerror!ValueId {
    var lv = lv_in;
    var rv = rv_in;
    // Dereference thin references `&T == &T` (e.g. `Option<&u8>` comparing `Some(&0xc3)`!)
    while (lv.kind == .scalar and lv.ty < self.tctx.types.len and
        (self.tctx.types.items(.tag)[lv.ty] == .ref_imm or self.tctx.types.items(.tag)[lv.ty] == .ref_mut or self.tctx.types.items(.tag)[lv.ty] == .box_ty) and
        !self.tctx.isFatSlice(lv.ty) and !self.tctx.isFatDyn(lv.ty))
    {
        const inner = self.tctx.derefType(lv.ty);
        if (self.tctx.isAggregate(inner)) {
            lv = .{ .kind = .agg_ptr, .ty = inner, .val = lv.val };
            break;
        }
        lv = try self.emitLoadTyped(lv.val, 0, inner);
    }
    while (rv.kind == .scalar and rv.ty < self.tctx.types.len and
        (self.tctx.types.items(.tag)[rv.ty] == .ref_imm or self.tctx.types.items(.tag)[rv.ty] == .ref_mut or self.tctx.types.items(.tag)[rv.ty] == .box_ty) and
        !self.tctx.isFatSlice(rv.ty) and !self.tctx.isFatDyn(rv.ty))
    {
        const inner = self.tctx.derefType(rv.ty);
        if (self.tctx.isAggregate(inner)) {
            rv = .{ .kind = .agg_ptr, .ty = inner, .val = rv.val };
            break;
        }
        rv = try self.emitLoadTyped(rv.val, 0, inner);
    }
    if (lv.kind == .agg_ptr and rv.kind == .agg_ptr and lv.ty == rv.ty)
        return self.b.call(try self.structuralHelper(.eq, lv.ty), .u64, &.{ lv.val, rv.val });
    return self.emitEqBody(lv, rv);
}

pub fn emitEqBody(self: *FnLowerer, lv: Val, rv: Val) anyerror!ValueId {
    // A thin raw pointer compares by address. Looking through it here would
    // recurse forever on a linked node and read potentially invalid memory.
    if (lv.kind == .scalar and rv.kind == .scalar and root.isRawPointer(self.tctx, lv.ty))
        return self.b.cmp(.cmp_eq, lv.val, rv.val);
    const net = @import("../stdlib.zig");
    if (lv.kind == .scalar and rv.kind == .scalar and net.netOwner(self, lv.ty) == .SocketAddr and net.netOwner(self, rv.ty) == .SocketAddr)
        return net.socketEqual(self, lv, rv);
    if (lv.kind == .scalar and rv.kind == .scalar and net.netOwner(self, lv.ty) == .IpAddr and net.netOwner(self, rv.ty) == .IpAddr) {
        const builder = &self.b;
        const mask = try builder.constU64((1 << 63) - 1);
        const both = try builder.cmp(.cmp_ult, mask, try builder.bitAnd(lv.val, rv.val));
        const compare = try builder.createBlock();
        const done = try builder.createBlock();
        const result = self.allocVarId();
        try builder.writeVar(result, builder.current_block, try builder.cmp(.cmp_eq, lv.val, rv.val));
        try builder.branch(both, compare, done);
        builder.switchToBlock(compare);
        try builder.sealBlock(compare);
        const len = try builder.constU64(16);
        const eq = try builder.call(try net.ensureBytesEqFn(self.gpa, self.out), .u64, &.{ try builder.bitAnd(lv.val, mask), len, try builder.bitAnd(rv.val, mask), len });
        try builder.writeVar(result, compare, eq);
        try builder.jump(done);
        builder.switchToBlock(done);
        try builder.sealBlock(done);
        return builder.readVar(result, done);
    }
    if (lv.kind == .int128 or rv.kind == .int128) return (try self.wideBinary(.eq_eq, lv, rv)).val;
    const ty = self.tctx.derefAll(lv.ty);
    if (ty >= self.tctx.types.len) return self.b.cmp(.cmp_eq, try self.toScalar(lv), try self.toScalar(rv));
    const tag = self.tctx.types.items(.tag)[ty];
    if (lv.ty == rv.ty and (tag == .struct_ty or tag == .enum_ty)) dispatch: {
        const owner = self.tctx.structNameSym(ty) orelse break :dispatch;
        const trait_sym = self.ws.interner.lookup("PartialEq") orelse break :dispatch;
        const method = self.ws.interner.lookup("eq") orelse break :dispatch;
        const item = self.lookupTraitMethod(ty, owner, trait_sym, method) orelse break :dispatch;
        const spec = try resolveFnSpec(self.gpa, self.ws, self.res, self.tctx, item, ty, @splat(typeck.TY_ERROR), @splat(0), true);
        if (spec.param_len != 2 or !spec.params[0].self_is_ref or spec.ret_ty != typeck.TY_BOOL or
            self.tctx.derefType(spec.params[1].ty) != ty) break :dispatch;
        const id = try ensureMonoFn(self.gpa, self.ws, self.res, self.tctx, self.out, item, ty, @splat(typeck.TY_ERROR));
        const rhs = try self.referenceValue(rv, false);
        return (try self.emitPreEvaluatedCall(id, lv, &.{rhs})).val;
    }
    if (lv.kind == .slice or rv.kind == .slice or tag == .vec_ty or tag == .string_ty or tag == .array or tag == .cow_ty) {
        return self.sequenceEq(try self.coerceToByteSlice(lv), try self.coerceToByteSlice(rv));
    }
    if (self.tctx.isFloat(ty)) return self.b.cmp(.fcmp_eq, lv.val, rv.val);
    switch (tag) {
        .map_ty, .set_ty => {
            const layout = try self.collectionLayout(ty);
            const key_ty = self.tctx.types.items(.a)[ty];
            const b = &self.b;
            const data_a = try b.load64(lv.val, 0);
            const len_a = try b.load64(lv.val, 8);
            const data_b = try b.load64(rv.val, 0);
            const len_b = try b.load64(rv.val, 8);
            const zero = try b.constU64(0);
            const one = try b.constU64(1);
            const outer = try b.createBlock();
            const start = try b.createBlock();
            const inner = try b.createBlock();
            const check = try b.createBlock();
            const advance = try b.createBlock();
            const matched = try b.createBlock();
            const fail = try b.createBlock();
            const done = try b.createBlock();
            const left = self.allocVarId();
            const right = self.allocVarId();
            const equal = self.allocVarId();
            try b.writeVar(left, b.current_block, zero);
            try b.branch(try b.cmp(.cmp_eq, len_a, len_b), outer, fail);

            b.switchToBlock(outer);
            const i = try b.readVar(left, outer);
            try b.writeVar(equal, outer, one);
            try b.branch(try b.cmp(.cmp_ult, i, len_a), start, done);

            // Dense records are unsorted. Restart the search for each key.
            b.switchToBlock(start);
            try b.sealBlock(start);
            const a = try b.gep(data_a, i, layout.stride);
            const key_a = try self.emitLoadTyped(a, 0, key_ty);
            try b.writeVar(right, start, zero);
            try b.jump(inner);

            b.switchToBlock(inner);
            const j = try b.readVar(right, inner);
            try b.branch(try b.cmp(.cmp_ult, j, len_b), check, fail);

            b.switchToBlock(check);
            try b.sealBlock(check);
            const entry_b = try b.gep(data_b, j, layout.stride);
            const key_b = try self.emitLoadTyped(entry_b, 0, key_ty);
            try b.branch(try self.emitGenericEq(key_a, key_b), matched, advance);

            b.switchToBlock(advance);
            try b.sealBlock(advance);
            try b.writeVar(right, advance, try b.add(j, one));
            try b.jump(inner);
            try b.sealBlock(inner);

            b.switchToBlock(matched);
            try b.sealBlock(matched);
            try b.writeVar(left, matched, try b.add(i, one));
            if (tag == .map_ty) {
                // Keys are unique, so a mismatched value ends the search.
                const value_ty = self.tctx.types.items(.b)[ty];
                const va = try self.emitLoadTyped(a, layout.value_offset, value_ty);
                const vb = try self.emitLoadTyped(entry_b, layout.value_offset, value_ty);
                try b.branch(try self.emitGenericEq(va, vb), outer, fail);
            } else try b.jump(outer);
            try b.sealBlock(outer);

            b.switchToBlock(fail);
            try b.sealBlock(fail);
            try b.writeVar(equal, fail, zero);
            try b.jump(done);
            b.switchToBlock(done);
            try b.sealBlock(done);
            return b.readVar(equal, done);
        },
        .result_ty => {
            const ok_ty = self.tctx.types.items(.a)[ty];
            const err_ty = self.tctx.types.items(.b)[ty];
            const lp = try self.toScalar(lv);
            const rp = try self.toScalar(rv);
            const lt = try self.b.load64(lp, 0);
            const rt = try self.b.load64(rp, 0);
            const same_tag = try self.b.cmp(.cmp_eq, lt, rt);
            const z = try self.b.constU64(0);
            const is_ok = try self.b.cmp(.cmp_eq, lt, z);

            const check_blk = try self.b.createBlock();
            const ok_blk = try self.b.createBlock();
            const err_blk = try self.b.createBlock();
            const done_blk = try self.b.createBlock();
            const res_var = self.allocVarId();
            try self.b.writeVar(res_var, self.b.current_block, same_tag);
            try self.b.branch(same_tag, check_blk, done_blk);

            self.b.switchToBlock(check_blk);
            try self.b.sealBlock(check_blk);
            try self.b.branch(is_ok, ok_blk, err_blk);

            self.b.switchToBlock(ok_blk);
            try self.b.sealBlock(ok_blk);
            const ok_eq = if (ok_ty == typeck.TY_VOID)
                try self.b.constU64(1)
            else
                try self.emitGenericEq(try self.emitLoadTyped(lp, 8, ok_ty), try self.emitLoadTyped(rp, 8, ok_ty));
            try self.b.writeVar(res_var, self.b.current_block, ok_eq);
            try self.b.jump(done_blk);

            self.b.switchToBlock(err_blk);
            try self.b.sealBlock(err_blk);
            const err_eq = if (err_ty == typeck.TY_VOID)
                try self.b.constU64(1)
            else
                try self.emitGenericEq(try self.emitLoadTyped(lp, 8, err_ty), try self.emitLoadTyped(rp, 8, err_ty));
            try self.b.writeVar(res_var, self.b.current_block, err_eq);
            try self.b.jump(done_blk);

            self.b.switchToBlock(done_blk);
            try self.b.sealBlock(done_blk);
            return self.b.readVar(res_var, done_blk);
        },
        .tuple, .range_ty => {
            const len = if (tag == .tuple) self.tctx.types.items(.b)[ty] else 2;
            var equal = try self.b.constU64(1);
            for (0..len) |i| {
                if (tag == .range_ty) {
                    const shape = self.tctx.rangeKind(ty);
                    if (if (i == 0) !shape.hasStart() else !shape.hasEnd()) continue;
                }
                const field: typeck.FieldLoc = if (tag == .tuple)
                    self.tupleField(ty, @intCast(i)) orelse return error.UnsupportedConstruct
                else
                    .{ .index = @intCast(i), .ty = self.tctx.types.items(.a)[ty], .offset = @intCast(i * self.tctx.rangeStride(ty)) };
                const left = try self.emitLoadTyped(lv.val, field.offset, field.ty);
                const right = try self.emitLoadTyped(rv.val, field.offset, field.ty);
                equal = try self.b.bitAnd(equal, try self.emitGenericEq(left, right));
            }
            return equal;
        },
        .option_ty => {
            const inner_ty = self.tctx.types.items(.a)[ty];
            const lp = try self.toScalar(lv);
            const rp = try self.toScalar(rv);
            const lt = try self.b.load64(lp, 0);
            const rt = try self.b.load64(rp, 0);
            const same_tag = try self.b.cmp(.cmp_eq, lt, rt);
            const z = try self.b.constU64(0);
            const is_some = try self.b.cmp(.cmp_ne, lt, z);
            const both_some = try self.b.bitAnd(same_tag, is_some);

            const check_blk = try self.b.createBlock();
            const done_blk = try self.b.createBlock();
            const res_var = self.allocVarId();
            try self.b.writeVar(res_var, self.b.current_block, same_tag);
            try self.b.branch(both_some, check_blk, done_blk);

            self.b.switchToBlock(check_blk);
            try self.b.sealBlock(check_blk);
            const l_in = try self.emitLoadTyped(lp, 8, inner_ty);
            const r_in = try self.emitLoadTyped(rp, 8, inner_ty);
            const in_eq = try self.emitGenericEq(l_in, r_in);
            try self.b.writeVar(res_var, self.b.current_block, in_eq);
            try self.b.jump(done_blk);

            self.b.switchToBlock(done_blk);
            try self.b.sealBlock(done_blk);
            return self.b.readVar(res_var, done_blk);
        },
        .struct_ty => {
            _ = self.tctx.layoutOf(ty);
            const sid = self.tctx.types.items(.a)[ty];
            const f_start = self.tctx.structs.items(.field_start)[sid];
            const f_len = self.tctx.structs.items(.field_len)[sid];
            if (f_len == 0) return self.b.constU64(1);
            const lp = try self.toScalar(lv);
            const rp = try self.toScalar(rv);
            var acc = try self.b.constU64(1);
            for (0..f_len) |idx| {
                const fi = f_start + idx;
                const foff = self.tctx.fields.items(.offset)[fi];
                const fty = self.tctx.fields.items(.ty)[fi];
                const lf = try self.emitLoadTyped(lp, foff, fty);
                const rf = try self.emitLoadTyped(rp, foff, fty);
                const feq = try self.emitGenericEq(lf, rf);
                acc = try self.b.bitAnd(acc, feq);
            }
            return acc;
        },
        .enum_ty => {
            if (!self.tctx.enumHasPayload(ty)) {
                return self.b.cmp(.cmp_eq, try self.toScalar(lv), try self.toScalar(rv));
            }
            const eid = self.tctx.types.items(.a)[ty];
            const v_start = self.tctx.enums.items(.variant_start)[eid];
            const v_count = self.tctx.enums.items(.variant_count)[eid];
            const lp = try self.toScalar(lv);
            const rp = try self.toScalar(rv);
            const lt = try self.b.load64(lp, 0);
            const rt = try self.b.load64(rp, 0);
            const same_tag = try self.b.cmp(.cmp_eq, lt, rt);

            const res_var = self.allocVarId();
            const done_blk = try self.b.createBlock();
            const payload_blk = try self.b.createBlock();
            // Tag equality is final for mismatches and unit variants. Only read active fields.
            try self.b.writeVar(res_var, self.b.current_block, same_tag);
            try self.b.branch(same_tag, payload_blk, done_blk);

            self.b.switchToBlock(payload_blk);
            try self.b.sealBlock(payload_blk);

            for (v_start..v_start + v_count) |vi| {
                const pl = self.tctx.enum_variants.items(.payload_len)[vi];
                if (pl == 0) continue;
                const discr = self.tctx.enum_variants.items(.discr)[vi];
                const ps = self.tctx.enum_variants.items(.payload_start)[vi];
                const is_v = try self.b.cmp(.cmp_eq, lt, try self.b.constU64(discr));
                const match_blk = try self.b.createBlock();
                const next_blk = try self.b.createBlock();
                try self.b.branch(is_v, match_blk, next_blk);

                self.b.switchToBlock(match_blk);
                try self.b.sealBlock(match_blk);
                var acc = try self.b.constU64(1);
                var off: u32 = 8;
                for (self.tctx.enum_payload_tys.items[ps .. ps + pl]) |pt| {
                    const fl = self.tctx.layoutOf(pt);
                    const al = @max(fl.@"align", 1);
                    off = (off +| (al - 1)) & ~(al - 1);
                    const lf = try self.emitLoadTyped(lp, off, pt);
                    const rf = try self.emitLoadTyped(rp, off, pt);
                    acc = try self.b.bitAnd(acc, try self.emitGenericEq(lf, rf));
                    off +|= fl.size;
                }
                try self.b.writeVar(res_var, self.b.current_block, acc);
                try self.b.jump(done_blk);

                self.b.switchToBlock(next_blk);
                try self.b.sealBlock(next_blk);
            }
            try self.b.jump(done_blk);

            self.b.switchToBlock(done_blk);
            try self.b.sealBlock(done_blk);
            return self.b.readVar(res_var, done_blk);
        },
        else => return self.b.cmp(.cmp_eq, try self.toScalar(lv), try self.toScalar(rv)),
    }
}

// Publish before lowering fields so recursive Vec and Box edges emit calls.
pub fn structuralHelper(self: *FnLowerer, op: StructuralOp, ty: TypeId) anyerror!FnId {
    if (self.out.wave_parent) |parent| if (parent.structural_fns.get(.{ .op = op, .ty = ty })) |id| return id | root.LoweredModule.published;
    if (self.out.structural_fns.get(.{ .op = op, .ty = ty })) |id| return id;
    const name: []const u8 = switch (op) {
        .drop => "__blaze_drop",
        .clone => "__blaze_clone",
        .eq => "__blaze_eq",
        .debug => "__blaze_debug",
    };
    const params: []const IrType = if (op == .drop) &.{.ptr} else &.{ .ptr, .ptr };
    const id = try appendRuntimeHelper(self.gpa, self.out, .{ .name = name }, @intCast(params.len), if (op == .eq) .u64 else .void);
    try self.out.structural_fns.put(self.gpa, .{ .op = op, .ty = ty }, id);
    var child = try self.helperBody(id, ty, name, params);
    defer child.deinit();
    const b = &child.b;
    const first = try b.param(0);
    const source = if (op == .drop) first else try b.param(1);
    b.switchToBlock(child.body_entry);
    const value = Val{ .kind = .agg_ptr, .ty = ty, .val = source };
    switch (op) {
        .drop => try child.visitFields(null, source, ty),
        .clone => try child.visitFields(first, source, ty),
        .eq => {
            const equal = try child.emitEqBody(.{ .kind = .agg_ptr, .ty = ty, .val = first }, value);
            return child.finishHelperBody(id, equal);
        },
        .debug => {
            const dest = Val{ .kind = .agg_ptr, .ty = try self.tctx.internString(self.gpa), .val = first };
            try child.emitDebugBody(dest, value, ty);
        },
    }
    return child.finishHelperBody(id, null);
}

pub fn helperBody(self: *FnLowerer, id: FnId, ty: TypeId, name: []const u8, params: []const IrType) !FnLowerer {
    var child = FnLowerer{
        .gpa = self.gpa,
        .ws = self.ws,
        .res = self.res,
        .tctx = self.tctx,
        .out = self.out,
        .opts = self.opts,
        .file_id = self.file_id,
        .scope = self.scope,
        .item_id = self.item_id,
        .self_ty = ty,
        .subst = .{},
        .abi = self.out.fn_abis.items[id],
        .b = try ssa.SsaBuilder.init(self.gpa, name, params, self.out.fn_abis.items[id].ssa_ret_type),
        .alloca_blk = 0,
        .body_entry = 1,
    };
    errdefer child.deinit();
    const b = &child.b;
    child.alloca_blk = try b.createBlock();
    child.body_entry = try b.createBlock();
    b.switchToBlock(child.alloca_blk);
    try b.sealBlock(child.alloca_blk);
    return child;
}

pub fn finishHelperBody(self: *FnLowerer, id: FnId, result: ?ValueId) !FnId {
    const b = &self.b;
    try b.ret(result);
    b.switchToBlock(self.alloca_blk);
    try b.jump(self.body_entry);
    try b.sealBlock(self.body_entry);
    self.out.module.functions.items[id] = try b.finish();
    return id;
}
