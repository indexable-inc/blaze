const root = @import("../../lower.zig");
const std = root.std;
const parser = root.parser;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const LocalBinding = root.LocalBinding;
const FnLowerer = root.FnLowerer;
const scopedVariant = @import("paths.zig").scopedVariant;
const sliceRestIndex = @import("patterns.zig").sliceRestIndex;
const groupedPattern = @import("patterns.zig").groupedPattern;
const tuplePatternField = @import("patterns.zig").tuplePatternField;
const addressPattern = @import("patterns.zig").addressPattern;
const PatternPayload = @import("patterns.zig").PatternPayload;

/// Binds all variables in `pat_node` against `val` (including `ref byte`, `&b`, `Some(x)`, `Ok(x)`, `Err(e)`, struct & enum payloads).
pub fn bindPattern(self: *FnLowerer, pat_node: NodeIndex, val: Val, declared_ty: TypeId) anyerror!void {
    if (pat_node == parser.null_node) return;
    const a = self.ast();
    const ptag = a.nodes.items(.tag)[pat_node];
    const lhs = a.nodes.items(.lhs)[pat_node];
    const rhs = a.nodes.items(.rhs)[pat_node];
    const main_tok = a.nodes.items(.main_tok)[pat_node];
    if (self.recovering and val.ty == typeck.TY_ERROR) {
        switch (ptag) {
            .pat_ident => {
                const name = try self.ws.interner.intern(self.gpa, self.tokSlice(main_tok));
                try self.bindVal(name, val, typeck.TY_ERROR);
                if (lhs != parser.null_node) try self.bindPattern(lhs, val, typeck.TY_ERROR);
            },
            .pat_path => if (self.patHasBindings(pat_node)) {
                try self.bindVal(try self.ws.interner.intern(self.gpa, self.tokSlice(rhs - 1)), val, typeck.TY_ERROR);
            },
            .pat_ref, .pat_field, .pat_or => try self.bindPattern(lhs, val, typeck.TY_ERROR),
            .pat_tuple, .pat_struct, .pat_tuple_struct, .pat_slice => for (a.extra_data.items[lhs..rhs]) |sub| try self.bindPattern(sub, val, typeck.TY_ERROR),
            else => {},
        }
        return;
    }

    const sty = self.tctx.resolveType(self.tctx.derefAll(self.tctx.resolveType(val.ty)));
    const sty_tag = if (sty < self.tctx.types.len) self.tctx.types.items(.tag)[sty] else typeck.TypeTag.prim;

    switch (ptag) {
        .pat_wild, .pat_lit, .pat_range, .pat_rest => {},
        .pat_or => {
            // If an or-pattern carries bindings (e.g. `A(x) | B(x)`), check if the first alternative matches
            // and bind from whichever alternative matched; for binding-free or-patterns (`4 | 11 | 13`), no-op.
            if (self.patHasBindings(lhs)) {
                const left_cond = try self.emitPatCondition(lhs, val);
                if (left_cond) |lc| {
                    const l_blk = try self.b.createBlock();
                    const r_blk = try self.b.createBlock();
                    const m_blk = try self.b.createBlock();
                    try self.b.branch(lc, l_blk, r_blk);
                    const saved = self.locals.items.len;
                    self.b.switchToBlock(l_blk);
                    try self.b.sealBlock(l_blk);
                    try self.bindPattern(lhs, val, declared_ty);
                    const l_added = self.locals.items[saved..];
                    // Both paths must initialize the same bindings. In particular,
                    // Box values live in entry slots, even when never borrowed.
                    const shared_vars = try self.gpa.dupe(LocalBinding, l_added);
                    defer self.gpa.free(shared_vars);
                    try self.b.jump(m_blk);
                    self.locals.shrinkRetainingCapacity(saved);
                    self.b.switchToBlock(r_blk);
                    try self.b.sealBlock(r_blk);
                    try self.bindPattern(rhs, val, declared_ty);
                    for (shared_vars) |loc| {
                        const index = self.localIndex(loc.name) orelse return error.UnsupportedConstruct;
                        if (index < saved) return error.UnsupportedConstruct;
                        const right = self.locals.items[index];
                        if (right.ty != loc.ty) return error.UnsupportedConstruct;
                        const rv = try self.readLocal(right);
                        switch (loc.kind) {
                            .scalar_var => try self.b.writeVar(loc.slot_a, self.b.current_block, rv.val),
                            .slice_var, .dyn_var, .int128_var => {
                                try self.b.writeVar(loc.slot_a, self.b.current_block, rv.val);
                                try self.b.writeVar(loc.slot_b, self.b.current_block, rv.len);
                            },
                            .scalar_slot => try self.b.store64(loc.slot_a, rv.val, 0),
                            .slice_slot, .dyn_slot, .int128_slot, .agg_slot => try self.emitStoreTyped(loc.slot_a, 0, loc.ty, rv),
                        }
                    }
                    try self.b.jump(m_blk);
                    self.locals.shrinkRetainingCapacity(saved);
                    self.b.switchToBlock(m_blk);
                    try self.b.sealBlock(m_blk);
                    try self.locals.appendSlice(self.gpa, shared_vars);
                } else {
                    try self.bindPattern(lhs, val, declared_ty);
                }
            }
        },
        .pat_slice => {
            const base_ty = self.tctx.derefAll(val.ty);
            const is_fixed_array = base_ty < self.tctx.types.len and self.tctx.types.items(.tag)[base_ty] == .array;
            const fixed_len: u32 = if (is_fixed_array) self.tctx.types.items(.b)[base_ty] else 0;
            const sl = try self.coerceToByteSlice(val);
            const elem = self.tctx.sliceElemType(sl.ty) orelse return error.UnsupportedConstruct;
            const elem_stride = @max(self.tctx.layoutOf(elem).size, 1);
            const pats = a.extra_data.items[lhs..rhs];
            const rest = sliceRestIndex(self, pats);
            const count = pats.len - @as(usize, @intFromBool(rest != null));
            const statically_ok = is_fixed_array and (if (rest == null) count == fixed_len else count <= fixed_len);
            if (!statically_ok) {
                try self.emitBoundsCheck(try self.b.cmp(if (rest == null) .cmp_eq else .cmp_ule, try self.b.constU64(count), sl.len));
            }
            for (pats, 0..) |pat, i| {
                if (rest == i) continue;
                // Load bare scalars and slice descriptors by value. Constructors
                // retain the slice borrow for their nested field bindings.
                const is_bare_binding = (a.nodes.items(.tag)[pat] == .pat_ident and a.nodes.items(.lhs)[pat] == parser.null_node) or
                    a.nodes.items(.tag)[pat] == .pat_path;
                const by_value = is_bare_binding and
                    (self.tctx.isFatSlice(elem) or !self.tctx.isAggregate(elem));
                const parent = if (by_value) base_ty else val.ty;
                if (i < (rest orelse pats.len)) {
                    try self.bindProjectedPattern(pat, parent, sl.val, @intCast(i * elem_stride), elem);
                } else if (statically_ok) {
                    const idx = fixed_len - (pats.len - i);
                    try self.bindProjectedPattern(pat, parent, sl.val, @intCast(idx * elem_stride), elem);
                } else {
                    const index = try self.b.sub(sl.len, try self.b.constU64(pats.len - i));
                    const ptr = try self.b.gep(sl.val, index, elem_stride);
                    try self.bindProjectedPattern(pat, parent, ptr, 0, elem);
                }
            }
        },
        .pat_tuple => {
            if (groupedPattern(self, pat_node)) |inner| return self.bindPattern(inner, val, declared_ty);
            // Unit has no fields to project, including inside a variant.
            if (sty == typeck.TY_VOID and lhs == rhs) return;
            if (sty_tag != .tuple) return error.UnsupportedConstruct;
            const tuple = try self.loadThroughRefs(val);
            for (a.extra_data.items[lhs..rhs], 0..) |pat, i| {
                if (a.nodes.items(.tag)[pat] == .pat_rest) break;
                const field = self.tupleField(sty, @intCast(i)) orelse return error.UnsupportedConstruct;
                try self.bindProjectedPattern(pat, val.ty, tuple.val, field.offset, field.ty);
            }
        },
        .pat_ref => {
            // `|&b|` or `Some(&s)`: dereference pointer value and bind inner pattern!
            const inner_ty = self.tctx.derefType(val.ty);
            const derefed = try self.emitLoadTyped(try self.toScalar(val), 0, inner_ty);
            try self.bindPattern(lhs, derefed, inner_ty);
        },
        .pat_ident => {
            const name = try self.ws.interner.intern(self.gpa, self.tokSlice(main_tok));
            if (sty_tag == .enum_ty and lhs == parser.null_node) {
                if (scopedVariant(self, name)) |found| {
                    if (found.enum_ty == sty) return;
                }
            }
            // Nested item initializers are outside the enclosing body's mutation
            // scan. A mutable binding must still read its loop-carried SSA value.
            const mutable = rhs != parser.null_node and rhs & 1 != 0;
            const marked = mutable and !(try self.mutated_locals.getOrPut(self.gpa, name)).found_existing;
            defer if (marked) {
                _ = self.mutated_locals.remove(name);
            };
            try self.bindVal(name, val, declared_ty);
            if (lhs != parser.null_node) try self.bindPattern(lhs, val, declared_ty);
        },
        .pat_path => {
            if (rhs > lhs) {
                const txt = self.tokSlice(rhs - 1);
                if (std.mem.eql(u8, txt, "None") or std.mem.eql(u8, txt, "_")) return;
                const sym = try self.ws.interner.intern(self.gpa, txt);
                // Don't bind unit enum variants or constants as variables!
                if (sty_tag == .enum_ty and self.tctx.lookupEnumVariant(sty, sym) != null) return;
                if (self.lookupScopedConst(sym) != null) return;
                try self.bindVal(sym, val, declared_ty);
            }
        },
        .pat_tuple_struct => {
            const vname = self.tokSlice(self.patternLeafToken(pat_node));
            const inner_pats = a.extra_data.items[lhs..rhs];
            if (@import("../stdlib.zig").netOwner(self, sty) == .IpAddr and inner_pats.len == 1) {
                const raw = try self.toScalar(try self.loadThroughRefs(val));
                const payload: PatternPayload = if (std.mem.eql(u8, vname, "V6")) .v6 else if (std.mem.eql(u8, vname, "V4")) .v4 else return error.UnsupportedConstruct;
                const ip = try payload.load(self, raw);
                return self.bindPattern(inner_pats[0], ip, ip.ty);
            }
            if (addressPattern(self, pat_node, sty)) |_| {
                if (inner_pats.len != 1) return error.UnsupportedConstruct;
                return self.bindPattern(inner_pats[0], val, val.ty);
            }
            if (inner_pats.len == 0) return;

            if (sty_tag == .cow_ty) {
                const payload_ty = if (std.mem.eql(u8, vname, "Owned")) try self.cowOwnedType(sty) else (try self.coerceToByteSlice(val)).ty;
                return self.bindPayloadPattern(inner_pats[0], val.val, 8, payload_ty);
            }
            if (sty_tag == .option_ty and std.mem.eql(u8, vname, "Some")) {
                const inner_ty = self.tctx.resolveType(self.tctx.types.items(.a)[sty]);
                try self.bindProjectedPattern(inner_pats[0], val.ty, try self.toScalar(val), 8, inner_ty);
                return;
            }
            if (sty_tag == .result_ty) {
                if (std.mem.eql(u8, vname, "Ok")) {
                    const ok_ty = self.tctx.types.items(.a)[sty];
                    if (ok_ty == typeck.TY_VOID) {
                        try self.bindPattern(inner_pats[0], .{ .kind = .void_val, .ty = typeck.TY_VOID }, typeck.TY_VOID);
                    } else {
                        try self.bindProjectedPattern(inner_pats[0], val.ty, try self.toScalar(val), 8, ok_ty);
                    }
                    return;
                }
                if (std.mem.eql(u8, vname, "Err")) {
                    const err_ty = self.tctx.types.items(.b)[sty];
                    if (err_ty == typeck.TY_VOID) {
                        try self.bindPattern(inner_pats[0], .{ .kind = .void_val, .ty = typeck.TY_VOID }, typeck.TY_VOID);
                    } else {
                        try self.bindProjectedPattern(inner_pats[0], val.ty, try self.toScalar(val), 8, err_ty);
                    }
                    return;
                }
            }
            if (sty_tag == .enum_ty) {
                const vsym = try self.ws.interner.intern(self.gpa, vname);
                if (self.tctx.lookupEnumVariant(sty, vsym)) |vloc| {
                    var off: u32 = 8;
                    for (inner_pats, 0..) |ip, idx| {
                        if (a.nodes.items(.tag)[ip] == .pat_rest) break;
                        const pt = if (idx < vloc.payload_tys.len) vloc.payload_tys[idx] else typeck.TY_U64;
                        const fl = self.tctx.layoutOf(pt);
                        const al = @max(fl.@"align", 1);
                        off = (off +| (al - 1)) & ~(al - 1);
                        try self.bindProjectedPattern(ip, val.ty, try self.toScalar(val), off, pt);
                        off +|= fl.size;
                    }
                }
            }
            if (sty_tag == .struct_ty) {
                const base = try self.loadThroughRefs(val);
                for (inner_pats, 0..) |ip, idx| {
                    if (a.nodes.items(.tag)[ip] == .pat_rest) break;
                    const floc = try tuplePatternField(self, sty, idx);
                    try self.bindProjectedPattern(ip, val.ty, base.val, floc.offset, floc.ty);
                }
            }
        },
        .pat_struct => {
            const vname = self.tokSlice(self.patternLeafToken(pat_node));
            const inner_pats = a.extra_data.items[lhs..rhs];
            if (sty_tag == .enum_ty) {
                const vsym = try self.ws.interner.intern(self.gpa, vname);
                if (self.tctx.lookupEnumVariant(sty, vsym)) |vloc| {
                    for (inner_pats) |fp| {
                        const ftag = a.nodes.items(.tag)[fp];
                        if (ftag == .pat_rest) continue;
                        const fname = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[fp]));
                        const sub_pat = if (ftag == .pat_field) a.nodes.items(.lhs)[fp] else fp;
                        var off: u32 = 8;
                        for (vloc.payload_tys, 0..) |pt, pidx| {
                            const pl = self.tctx.layoutOf(pt);
                            const al = @max(pl.@"align", 1);
                            off = (off +| (al - 1)) & ~(al - 1);
                            if (pidx < vloc.field_names.len and vloc.field_names[pidx] == fname) {
                                try self.bindProjectedPattern(sub_pat, val.ty, try self.toScalar(val), off, pt);
                                break;
                            }
                            off +|= pl.size;
                        }
                    }
                }
            } else if (sty_tag == .struct_ty) {
                for (inner_pats) |fp| {
                    const ftag = a.nodes.items(.tag)[fp];
                    if (ftag == .pat_rest) continue;
                    const fname = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[fp]));
                    const sub_pat = if (ftag == .pat_field) a.nodes.items(.lhs)[fp] else fp;
                    if (self.tctx.lookupStructField(sty, fname)) |floc| {
                        try self.bindProjectedPattern(sub_pat, val.ty, try self.toScalar(val), floc.offset, floc.ty);
                    }
                }
            }
        },
        else => {},
    }
}

pub fn patHasBindings(self: *const FnLowerer, pat_node: NodeIndex) bool {
    if (pat_node == parser.null_node) return false;
    const a = self.ast();
    const tag = a.nodes.items(.tag)[pat_node];
    const lhs = a.nodes.items(.lhs)[pat_node];
    const rhs = a.nodes.items(.rhs)[pat_node];
    return switch (tag) {
        .pat_wild, .pat_lit, .pat_range, .pat_rest => false,
        .pat_ident => true,
        .pat_ref => self.patHasBindings(lhs),
        .pat_field => self.patHasBindings(lhs),
        .pat_or => self.patHasBindings(lhs) or self.patHasBindings(rhs),
        .pat_tuple, .pat_tuple_struct, .pat_struct, .pat_slice => blk: {
            for (a.extra_data.items[lhs..rhs]) |sub| {
                if (self.patHasBindings(sub)) break :blk true;
            }
            break :blk false;
        },
        .pat_path => blk: {
            if (rhs <= lhs) break :blk false;
            const txt = self.tokSlice(rhs - 1);
            if (txt.len == 0 or (txt[0] >= 'A' and txt[0] <= 'Z') or std.mem.eql(u8, txt, "_")) break :blk false;
            break :blk true;
        },
        else => false,
    };
}

pub fn bindProjectedPattern(self: *FnLowerer, pat: NodeIndex, parent: TypeId, base: ValueId, offset: u32, ty: TypeId) anyerror!void {
    const tag = self.tctx.types.items(.tag)[self.tctx.resolveType(parent)];
    if (tag != .ref_imm and tag != .ref_mut) return self.bindPayloadPattern(pat, base, offset, ty);

    // Carry the borrow through nested constructors such as Some(Filter(f)).
    const ptr = if (offset == 0) base else try self.b.gep(base, try self.b.constU64(offset), 1);
    const ref_ty = try self.tctx.internRef(self.gpa, ty, tag == .ref_mut);
    try self.bindPattern(pat, .{ .kind = .scalar, .ty = ref_ty, .val = ptr }, ref_ty);
}

/// Binds a payload field at `(base_ptr + offset)`, supporting `ref byte` (`(rhs & 2) != 0`)
/// by taking the in-place address `base_ptr + offset` without copying!
pub fn bindPayloadPattern(self: *FnLowerer, pat_node: NodeIndex, base_ptr: ValueId, offset: u32, payload_ty: TypeId) anyerror!void {
    const a = self.ast();
    if (a.nodes.items(.tag)[pat_node] == .pat_ident) {
        const flags = a.nodes.items(.rhs)[pat_node];
        if (flags != parser.null_node and (flags & 2) != 0) {
            // `ref x` / `ref mut x`: bind pointer to `(base_ptr + offset)` directly!
            const is_mut = (flags & 1) != 0;
            const ref_ptr = if (offset == 0) base_ptr else try self.b.gep(base_ptr, try self.b.constU64(offset), 1);
            const ref_ty = try self.tctx.internRef(self.gpa, payload_ty, is_mut);
            const name = try self.ws.interner.intern(self.gpa, self.tokSlice(a.nodes.items(.main_tok)[pat_node]));
            try self.bindVal(name, .{ .kind = .scalar, .ty = ref_ty, .val = ref_ptr }, ref_ty);
            return;
        }
    }
    const loaded = try self.emitLoadTyped(base_ptr, offset, payload_ty);
    try self.bindPattern(pat_node, loaded, payload_ty);
}
