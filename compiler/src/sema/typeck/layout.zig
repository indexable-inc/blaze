const types_mod = @import("types.zig");
const SymId = types_mod.SymId;
const TypeId = types_mod.TypeId;
const dir_entry_size = types_mod.dir_entry_size;
const MetadataField = types_mod.MetadataField;
const TY_VOID = types_mod.TY_VOID;
const TY_NEVER = types_mod.TY_NEVER;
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
const TY_SLICE_U8 = types_mod.TY_SLICE_U8;
const TY_U128 = types_mod.TY_U128;
const TY_I128 = types_mod.TY_I128;
const TY_CHAR = types_mod.TY_CHAR;
const TY_INSTANT = types_mod.TY_INSTANT;
const TY_DURATION = types_mod.TY_DURATION;
const TY_ORDERING = types_mod.TY_ORDERING;
const TY_FP_CATEGORY = types_mod.TY_FP_CATEGORY;
const TY_ATOMIC_ORDERING = types_mod.TY_ATOMIC_ORDERING;
const Layout = types_mod.Layout;
const StructId = types_mod.StructId;
const EnumId = types_mod.EnumId;
const FieldLoc = types_mod.FieldLoc;
const inference_mod = @import("inference.zig");
const sliceTailIndex = inference_mod.sliceTailIndex;
const context_mod = @import("context.zig");
const TypeContext = context_mod.TypeContext;

inline fn alignUp(val: u32, alignment: u32) u32 {
    if (alignment <= 1) return val;
    const mask = alignment - 1;
    return (val +| mask) & ~mask;
}

pub fn layoutOf(self: *TypeContext, ty: TypeId) Layout {
    self.provisional_layout = false;
    return layoutOfDepth(self, ty, 0);
}

fn layoutOfDepth(self: *TypeContext, ty_in: TypeId, depth: u32) Layout {
    if (depth > 32) return .{ .size = 8, .@"align" = 8 };
    const ty = self.resolveType(ty_in);
    if (ty >= self.types.len) return .{ .size = 8, .@"align" = 8 };

    const tag = self.types.items(.tag)[ty];
    const a = self.types.items(.a)[ty];
    const b = self.types.items(.b)[ty];

    switch (tag) {
        .via => return layoutOfDepth(self, a, depth + 1),
        .prim => return switch (ty) {
            TY_VOID, TY_NEVER => .{ .size = 0, .@"align" = 1 },
            TY_BOOL, TY_U8, TY_I8, TY_ORDERING, TY_FP_CATEGORY, TY_ATOMIC_ORDERING => .{ .size = 1, .@"align" = 1 },
            TY_U16, TY_I16 => .{ .size = 2, .@"align" = 2 },
            TY_CHAR, TY_U32, TY_I32, TY_F32 => .{ .size = 4, .@"align" = 4 },
            TY_U64, TY_I64, TY_USIZE, TY_ISIZE, TY_F64, TY_INSTANT, TY_DURATION => .{ .size = 8, .@"align" = 8 },
            TY_U128, TY_I128 => .{ .size = 16, .@"align" = 16 },
            TY_SLICE_U8 => .{ .size = 16, .@"align" = 8 },
            else => .{ .size = 8, .@"align" = 8 },
        },
        .ref_imm, .ref_mut, .ptr_const, .ptr_mut, .box_ty => {
            // Until fields are published, the pointee may still have a slice tail.
            if (a < self.types.len and self.types.items(.tag)[a] == .struct_ty) {
                const sid = self.types.items(.a)[a];
                if (self.structs.items(.layout_state)[sid] == .unpublished) self.provisional_layout = true;
            }
            if (self.isFatSlice(ty) or self.isFatDyn(ty) or self.isDstRef(ty)) return .{ .size = 16, .@"align" = 8 };
            return .{ .size = 8, .@"align" = 8 };
        },
        .fn_ptr, .type_var, .generic_param, .weak_ty => return .{ .size = 8, .@"align" = 8 },
        .cell_ty, .atomic_ty => return layoutOfDepth(self, a, depth + 1),
        .metadata_ty => return .{ .size = if (a == 0) @backingInt(MetadataField.blocks) + 8 else 8, .@"align" = 8 },
        .range_ty => {
            // Preserve the two word slots used by integer iterators.
            const elem = layoutOfDepth(self, a, depth + 1);
            const alignment = @max(elem.@"align", 8);
            return .{ .size = 2 *| alignUp(@max(elem.size, 8), alignment), .@"align" = alignment };
        },
        .dyn_trait, .dyn_callable => return .{ .size = 16, .@"align" = 8 },
        .vec_ty => return .{ .size = if (b == 0) 24 else 32, .@"align" = 8 },
        .string_ty, .map_ty, .set_ty => return .{ .size = 24, .@"align" = 8 },
        .cow_ty, .read_dir_ty => return .{ .size = 32, .@"align" = 8 },
        .dir_entry_ty => return .{ .size = dir_entry_size, .@"align" = 8 },
        .closure_ty => {
            const env_ty = b;
            const env_l = layoutOfDepth(self, env_ty, depth + 1);
            return .{ .size = @max(env_l.size, 8), .@"align" = @max(env_l.@"align", 8) };
        },
        .enum_ty => {
            const eid: EnumId = a;
            const state = self.enums.items(.layout_state)[eid];
            if (state == .done) {
                return .{
                    .size = self.enums.items(.size)[eid],
                    .@"align" = self.enums.items(.@"align")[eid],
                };
            }
            if (state == .computing) return .{ .size = 8, .@"align" = 8 };
            const v_start = self.enums.items(.variant_start)[eid];
            const v_count = self.enums.items(.variant_count)[eid];
            var has_payload = false;
            var max_payload_sz: u32 = 0;
            var max_al: u32 = 8;
            const p_starts = self.enum_variants.items(.payload_start);
            const p_lens = self.enum_variants.items(.payload_len);
            // A generic layout can visit an enum before its variants are published.
            // Leave it pending so the full payload can be computed later.
            if (v_count == 0 or v_start > p_lens.len or v_count > p_lens.len - v_start) {
                // Enclosing generic types must not cache offsets derived from this estimate.
                if (state == .unpublished or v_count != 0) self.provisional_layout = true;
                return layoutOfDepth(self, self.enums.items(.unit_ty)[eid], depth + 1);
            }
            self.enums.items(.layout_state)[eid] = .computing;
            for (v_start..v_start + v_count) |vi| {
                const pl = p_lens[vi];
                if (pl > 0) {
                    has_payload = true;
                    var off: u32 = 0;
                    for (self.enum_payload_tys.items[p_starts[vi] .. p_starts[vi] + pl]) |pt| {
                        const fl = layoutOfDepth(self, pt, depth + 1);
                        const al = @max(fl.@"align", 1);
                        off = alignUp(off, al);
                        off +|= fl.size;
                        if (al > max_al) max_al = al;
                    }
                    if (off > max_payload_sz) max_payload_sz = off;
                }
            }
            const payload_off = alignUp(8, max_al);
            const total = if (has_payload)
                alignUp(payload_off +| max_payload_sz, max_al)
            else
                layoutOfDepth(self, self.enums.items(.unit_ty)[eid], depth + 1).size;
            const final_al = if (has_payload) max_al else total;
            if (self.provisional_layout) {
                self.enums.items(.layout_state)[eid] = .pending;
                return .{ .size = total, .@"align" = final_al };
            }
            self.enums.items(.has_payload)[eid] = has_payload;
            self.enums.items(.size)[eid] = total;
            self.enums.items(.@"align")[eid] = final_al;
            self.enums.items(.layout_state)[eid] = .done;
            return .{ .size = total, .@"align" = final_al };
        },
        .slice => return .{ .size = 16, .@"align" = 8 },
        .array => {
            const elem = layoutOfDepth(self, a, depth + 1);
            const stride = alignUp(elem.size, @max(elem.@"align", 1));
            return .{ .size = stride *| b, .@"align" = @max(elem.@"align", 1) };
        },
        .option_ty, .once_lock_ty, .mutex_ty, .lazy_lock_ty => {
            const inner = layoutOfDepth(self, a, depth + 1);
            const payload_off = alignUp(8, @max(inner.@"align", 8));
            const total = alignUp(payload_off +| inner.size, @max(inner.@"align", 8));
            return .{ .size = total, .@"align" = @max(inner.@"align", 8) };
        },
        .result_ty => {
            const ok_l = layoutOfDepth(self, a, depth + 1);
            const err_l = layoutOfDepth(self, b, depth + 1);
            const max_sz = @max(ok_l.size, err_l.size);
            const max_al = @max(@as(u32, 8), @max(ok_l.@"align", err_l.@"align"));
            const payload_off = alignUp(8, max_al);
            return .{ .size = alignUp(payload_off +| max_sz, max_al), .@"align" = max_al };
        },
        .tuple => {
            var off: u32 = 0;
            var max_al: u32 = 1;
            for (self.extra_types.items[a .. a + b]) |et| {
                const el = layoutOfDepth(self, et, depth + 1);
                const al = @max(el.@"align", 1);
                off = alignUp(off, al);
                off +|= el.size;
                if (al > max_al) max_al = al;
            }
            return .{ .size = alignUp(off, max_al), .@"align" = max_al };
        },
        .struct_ty => {
            const sid: StructId = a;
            const state = self.structs.items(.layout_state)[sid];
            if (state == .done) {
                return .{
                    .size = self.structs.items(.size)[sid],
                    .@"align" = self.structs.items(.@"align")[sid],
                };
            }
            if (state == .unpublished) {
                self.provisional_layout = true;
                return .{ .size = 8, .@"align" = @max(self.structs.items(.@"align")[sid], 1) };
            }
            if (state == .computing) {
                // Recursive cycle guard (e.g. indirect/cyclic generic struct in real-world crate).
                return .{ .size = 8, .@"align" = 8 };
            }
            self.structs.items(.layout_state)[sid] = .computing;
            const f_start = self.structs.items(.field_start)[sid];
            const f_len = self.structs.items(.field_len)[sid];
            var off: u32 = 0;
            var max_al = self.structs.items(.@"align")[sid];
            const is_union = self.structs.items(.is_union)[sid];
            const tail = sliceTailIndex(self, ty);
            for (f_start..f_start + f_len) |fi| {
                const ft = self.fields.items(.ty)[fi];
                // A slice tail stores inline elements. Only the pointer
                // carries the length. Compute the zero-element layout here.
                const fl: Layout = if (tail != null and fi == f_start + tail.?)
                    .{ .size = 0, .@"align" = layoutOfDepth(self, self.types.items(.a)[ft], depth + 1).@"align" }
                else
                    layoutOfDepth(self, ft, depth + 1);
                const al = @max(fl.@"align", 1);
                const offset = if (is_union) 0 else alignUp(off, al);
                self.fields.items(.offset)[fi] = offset;
                self.fields.items(.size)[fi] = fl.size;
                self.fields.items(.@"align")[fi] = al;
                off = @max(off, offset +| fl.size);
                if (al > max_al) max_al = al;
            }
            const total = alignUp(off, max_al);
            if (self.provisional_layout) {
                self.structs.items(.layout_state)[sid] = .pending;
                return .{ .size = total, .@"align" = max_al };
            }
            self.structs.items(.size)[sid] = total;
            self.structs.items(.@"align")[sid] = max_al;
            self.structs.items(.layout_state)[sid] = .done;
            return .{ .size = total, .@"align" = max_al };
        },
    }
}

pub fn lookupStructField(self: *TypeContext, ty_in: TypeId, field_name: SymId) ?FieldLoc {
    const ty = self.derefType(self.resolveType(ty_in));
    if (ty >= self.types.len or self.types.items(.tag)[ty] != .struct_ty) return null;
    _ = self.layoutOf(ty);
    const sid = self.types.items(.a)[ty];
    const f_start = self.structs.items(.field_start)[sid];
    const f_len = self.structs.items(.field_len)[sid];
    const names = self.fields.items(.name);
    const offsets = self.fields.items(.offset);
    const tys = self.fields.items(.ty);
    for (0..f_len) |idx| {
        const fi = f_start + idx;
        if (names[fi] == field_name) {
            return .{ .index = @intCast(idx), .offset = offsets[fi], .ty = tys[fi] };
        }
    }
    return null;
}

pub fn lookupStructFieldByIndex(self: *TypeContext, ty_in: TypeId, field_idx: u32) ?FieldLoc {
    const ty = self.derefType(self.resolveType(ty_in));
    if (ty >= self.types.len or self.types.items(.tag)[ty] != .struct_ty) return null;
    _ = self.layoutOf(ty);
    const sid = self.types.items(.a)[ty];
    const f_start = self.structs.items(.field_start)[sid];
    const f_len = self.structs.items(.field_len)[sid];
    if (field_idx >= f_len) return null;
    const fi = f_start + field_idx;
    return .{
        .index = field_idx,
        .offset = self.fields.items(.offset)[fi],
        .ty = self.fields.items(.ty)[fi],
    };
}
