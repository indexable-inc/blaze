const std = @import("std");
const Allocator = std.mem.Allocator;
const workspace = @import("../workspace/mod.zig");
const resolve = @import("../resolve/mod.zig");
const types_mod = @import("types.zig");
const SymId = types_mod.SymId;
const TypeId = types_mod.TypeId;
const NONE = types_mod.NONE;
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
const TY_STR = types_mod.TY_STR;
const TY_SLICE_U8 = types_mod.TY_SLICE_U8;
const TY_ERROR = types_mod.TY_ERROR;
const TY_U128 = types_mod.TY_U128;
const TY_I128 = types_mod.TY_I128;
const TY_CHAR = types_mod.TY_CHAR;
const TY_ORDERING = types_mod.TY_ORDERING;
const EnumVariantLoc = types_mod.EnumVariantLoc;
const FieldLoc = types_mod.FieldLoc;
const intern_mod = @import("intern.zig");
const internRaw = intern_mod.internRaw;
const context_mod = @import("context.zig");
const TypeContext = context_mod.TypeContext;

pub fn freshVar(self: *TypeContext, gpa: Allocator) !TypeId {
    const vid: u32 = @intCast(self.uf_parent.items.len);
    try self.uf_parent.append(gpa, vid);
    try self.uf_bound.append(gpa, NONE);
    return internRaw(self, gpa, .type_var, vid, 0);
}

pub fn ufFind(self: *TypeContext, v_in: u32) u32 {
    var v = v_in;
    while (self.uf_parent.items[v] != v) {
        const p = self.uf_parent.items[v];
        self.uf_parent.items[v] = self.uf_parent.items[p];
        v = p;
    }
    return v;
}

pub fn resolveType(self: *TypeContext, ty_in: TypeId) TypeId {
    var ty = ty_in;
    var steps: u32 = 0;
    while (steps < 32 and ty < self.types.len) : (steps += 1) {
        if (self.types.items(.tag)[ty] != .type_var) return ty;
        const root = self.ufFind(self.types.items(.a)[ty]);
        const bound = self.uf_bound.items[root];
        if (bound == NONE) return ty;
        ty = bound;
    }
    return ty;
}

fn occursIn(self: *TypeContext, root: u32, ty: TypeId) bool {
    return occursInDepth(self, root, ty, 0);
}

fn occursInDepth(self: *TypeContext, root: u32, input: TypeId, depth: u32) bool {
    // Reject a binding if we cannot prove the variable absent.
    if (depth >= 64) return true;
    const ty = self.resolveType(input);
    if (ty >= self.types.len) return true;
    const tag = self.types.items(.tag)[ty];
    const a = self.types.items(.a)[ty];
    const b = self.types.items(.b)[ty];
    switch (tag) {
        .type_var => return self.ufFind(a) == root,
        .via, .ref_imm, .ref_mut, .ptr_const, .ptr_mut, .slice, .array, .option_ty, .vec_ty, .range_ty, .box_ty, .set_ty, .cow_ty, .cell_ty, .mutex_ty, .weak_ty, .once_lock_ty, .lazy_lock_ty, .atomic_ty, .dyn_callable => return occursInDepth(self, root, a, depth + 1),
        .result_ty, .map_ty => return occursInDepth(self, root, a, depth + 1) or
            occursInDepth(self, root, b, depth + 1),
        .closure_ty => return occursInDepth(self, root, b, depth + 1),
        .dyn_trait => return b != 0 and self.iterator_sym != null and self.iterator_sym.?.index() == a and
            occursInDepth(self, root, b - 1, depth + 1),
        .tuple, .fn_ptr => {
            const count = b + @as(u32, @intFromBool(tag == .fn_ptr));
            for (self.extra_types.items[a .. a + count]) |child| {
                if (occursInDepth(self, root, child, depth + 1)) return true;
            }
        },
        .struct_ty, .enum_ty => {
            // Synthetic wrappers store their arguments directly in fields.
            if (tag == .struct_ty and self.structs.items(.item_id)[a] == NONE) {
                const start = self.structs.items(.field_start)[a];
                const len = self.structs.items(.field_len)[a];
                for (self.fields.items(.ty)[start .. start + len]) |field| {
                    if (occursInDepth(self, root, field, depth + 1)) return true;
                }
            }
            if (self.boundElem(ty)) |elem| return occursInDepth(self, root, elem, depth + 1);
            // Follow arguments, never recursive nominal definitions.
            const subst = self.nominalSubst(ty).?;
            for (subst.args[0..subst.len]) |arg| {
                if (occursInDepth(self, root, arg, depth + 1)) return true;
            }
        },
        .prim, .generic_param, .string_ty, .read_dir_ty, .dir_entry_ty, .metadata_ty => {},
    }
    return false;
}

pub fn unify(self: *TypeContext, a_in: TypeId, b_in: TypeId) bool {
    const a = self.resolveType(a_in);
    const b = self.resolveType(b_in);
    if (a == b) return true;
    if (a == TY_ERROR or b == TY_ERROR or a == TY_NEVER or b == TY_NEVER) return true;

    const tags = self.types.items(.tag);
    const as = self.types.items(.a);
    const bs = self.types.items(.b);

    if (tags[a] == .type_var) {
        const ra = self.ufFind(as[a]);
        if (tags[b] == .type_var) {
            const rb = self.ufFind(as[b]);
            if (ra != rb) self.uf_parent.items[ra] = rb;
        } else {
            if (occursIn(self, ra, b)) return false;
            self.uf_bound.items[ra] = b;
        }
        return true;
    }
    if (tags[b] == .type_var) {
        const rb = self.ufFind(as[b]);
        if (occursIn(self, rb, a)) return false;
        self.uf_bound.items[rb] = a;
        return true;
    }
    if (tags[a] == tags[b]) {
        return switch (tags[a]) {
            .ref_imm, .ref_mut, .ptr_const, .ptr_mut, .weak_ty, .slice, .atomic_ty, .option_ty => self.unify(as[a], as[b]),
            .via, .array, .cow_ty => bs[a] == bs[b] and self.unify(as[a], as[b]),
            .result_ty => self.unify(as[a], as[b]) and self.unify(bs[a], bs[b]),
            else => a == b,
        };
    }
    return false;
}

pub fn isSigned(self: *const TypeContext, ty: TypeId) bool {
    _ = self;
    return switch (ty) {
        TY_I8, TY_I16, TY_I32, TY_I64, TY_I128, TY_ISIZE, TY_ORDERING => true,
        else => false,
    };
}

pub fn isInt(self: *const TypeContext, ty: TypeId) bool {
    return (ty >= TY_U8 and ty <= TY_ISIZE) or self.isInt128(ty);
}

pub fn isInt128(self: *const TypeContext, ty: TypeId) bool {
    _ = self;
    return ty == TY_I128 or ty == TY_U128;
}

pub fn isFloat(self: *const TypeContext, ty: TypeId) bool {
    _ = self;
    return ty == TY_F32 or ty == TY_F64;
}

pub fn isFatDyn(self: *const TypeContext, ty: TypeId) bool {
    // Only direct owners and borrows of dyn are fat. &Arc<dyn T> points at the pair.
    if (ty >= self.types.len) return false;
    switch (self.types.items(.tag)[ty]) {
        .ref_imm, .ref_mut, .box_ty => {},
        else => return false,
    }
    const inner = self.types.items(.a)[ty];
    if (inner >= self.types.len) return false;
    return switch (self.types.items(.tag)[inner]) {
        .dyn_trait, .dyn_callable => true,
        else => false,
    };
}

pub fn dynIteratorItem(self: *const TypeContext, ws: *const workspace.Workspace, ty: TypeId) ?TypeId {
    const base = self.derefAll(ty);
    if (base >= self.types.len or self.types.items(.tag)[base] != .dyn_trait or
        self.dynTraitSym(base) != ws.interner.lookup("Iterator")) return null;
    const encoded = self.types.items(.b)[base];
    return if (encoded == 0) null else encoded - 1;
}

pub fn dynTraitSym(self: *const TypeContext, ty: TypeId) ?SymId {
    if (ty >= self.types.len) return null;
    var inner = switch (self.types.items(.tag)[ty]) {
        .ref_imm, .ref_mut => self.types.items(.a)[ty],
        else => ty,
    };
    if (inner < self.types.len and self.types.items(.tag)[inner] == .box_ty)
        inner = self.types.items(.a)[inner];
    if (inner >= self.types.len) return null;
    const sym = switch (self.types.items(.tag)[inner]) {
        .dyn_trait => self.types.items(.a)[inner],
        .dyn_callable => self.types.items(.b)[inner],
        else => return null,
    };
    return @as(SymId, @fromBackingInt(@intCast(sym)));
}

pub fn sliceTailIndex(self: *const TypeContext, ty: TypeId) ?u32 {
    if (ty >= self.types.len or self.types.items(.tag)[ty] != .struct_ty) return null;
    const sid = self.types.items(.a)[ty];
    if (self.structs.items(.is_union)[sid]) return null;
    const count = self.structs.items(.field_len)[sid];
    if (count == 0) return null;
    const last = self.structs.items(.field_start)[sid] + (count - 1);
    const tail = self.fields.items(.ty)[last];
    if (tail >= self.types.len or self.types.items(.tag)[tail] != .slice) return null;
    return count - 1;
}

pub fn sliceTail(self: *TypeContext, ty: TypeId) ?FieldLoc {
    const index = sliceTailIndex(self, ty) orelse return null;
    return self.lookupStructFieldByIndex(ty, index);
}

pub fn isDstRef(self: *const TypeContext, ty: TypeId) bool {
    const inner = self.derefType(ty);
    return inner != ty and sliceTailIndex(self, inner) != null;
}

pub fn isFatSlice(self: *const TypeContext, ty: TypeId) bool {
    if (ty == TY_SLICE_U8) return true;
    if (ty >= self.types.len) return false;
    const tag = self.types.items(.tag)[ty];
    if (tag == .ref_imm or tag == .ref_mut or tag == .ptr_const or tag == .ptr_mut or tag == .box_ty) {
        const inner = self.types.items(.a)[ty];
        if (inner == TY_STR) return true;
        if (inner < self.types.len and self.types.items(.tag)[inner] == .slice) return true;
    }
    return false;
}

pub fn sliceElemType(self: *const TypeContext, ty: TypeId) ?TypeId {
    if (ty == TY_SLICE_U8) return TY_U8;
    if (ty >= self.types.len) return null;
    const tag = self.types.items(.tag)[ty];
    if (self.isFatSlice(ty)) {
        const inner = self.types.items(.a)[ty];
        if (inner == TY_STR) return TY_U8;
        if (inner < self.types.len and self.types.items(.tag)[inner] == .slice) {
            return self.types.items(.a)[inner];
        }
    }
    if (tag == .slice) return self.types.items(.a)[ty];
    return null;
}

pub fn isAggregate(self: *const TypeContext, ty: TypeId) bool {
    if (ty >= self.types.len) return false;
    return switch (self.types.items(.tag)[ty]) {
        .struct_ty, .array, .option_ty, .result_ty, .tuple, .vec_ty, .string_ty, .range_ty, .closure_ty, .map_ty, .set_ty, .cow_ty, .read_dir_ty, .dir_entry_ty, .metadata_ty, .cell_ty, .atomic_ty, .mutex_ty, .once_lock_ty, .lazy_lock_ty => true,
        .dyn_callable => true,
        .enum_ty => self.enumHasPayload(ty),
        else => false,
    };
}

pub fn enumHasPayload(self: *const TypeContext, ty: TypeId) bool {
    if (ty >= self.types.len or self.types.items(.tag)[ty] != .enum_ty) return false;
    const eid = self.types.items(.a)[ty];
    return self.enums.items(.has_payload)[eid];
}

pub fn derefType(self: *const TypeContext, ty: TypeId) TypeId {
    if (ty >= self.types.len) return ty;
    return switch (self.types.items(.tag)[ty]) {
        .ref_imm, .ref_mut, .ptr_const, .ptr_mut, .box_ty => self.types.items(.a)[ty],
        else => ty,
    };
}

pub fn derefAll(self: *const TypeContext, ty_in: TypeId) TypeId {
    var ty = ty_in;
    var steps: u32 = 0;
    while (steps < 8 and ty < self.types.len) : (steps += 1) {
        const next = self.derefType(ty);
        if (next == ty) break;
        ty = next;
    }
    return ty;
}

pub fn builtinOwner(self: *const TypeContext, deref_ty: TypeId) ?[]const u8 {
    if (deref_ty >= self.types.len) return null;
    if (self.isIoError(deref_ty)) return resolve.io_error_owner;
    if (self.x86_vectors[0] == deref_ty) return "__m128i";
    if (self.x86_vectors[1] == deref_ty) return "__m256i";
    return switch (deref_ty) {
        TY_BOOL => "bool",
        TY_CHAR => "char",
        TY_STR => "str",
        TY_U8 => "u8",
        TY_U16 => "u16",
        TY_U32 => "u32",
        TY_U64 => "u64",
        TY_U128 => "u128",
        TY_USIZE => "usize",
        TY_I8 => "i8",
        TY_I16 => "i16",
        TY_I32 => "i32",
        TY_I64 => "i64",
        TY_I128 => "i128",
        TY_ISIZE => "isize",
        TY_F32 => "f32",
        TY_F64 => "f64",
        else => switch (self.types.items(.tag)[deref_ty]) {
            .ptr_const => "*const",
            .ptr_mut => "*mut",
            .array => blk: {
                for (self.neon_types, std.enums.values(resolve.NeonType)) |ty, kind| {
                    if (ty == deref_ty) break :blk @tagName(kind);
                }
                break :blk null;
            },
            .option_ty => "Option",
            .result_ty => "Result",
            .vec_ty => switch (self.types.items(.b)[deref_ty]) {
                0 => "Vec",
                2 => "VecDeque",
                else => null,
            },
            else => null,
        },
    };
}

pub fn structNameSym(self: *const TypeContext, ty_in: TypeId) ?SymId {
    const ty = self.derefAll(ty_in);
    if (ty >= self.types.len) return null;
    return switch (self.types.items(.tag)[ty]) {
        .struct_ty => self.structs.items(.name)[self.types.items(.a)[ty]],
        .enum_ty => self.enums.items(.name)[self.types.items(.a)[ty]],
        else => null,
    };
}

pub fn lookupEnumVariant(self: *const TypeContext, ty_in: TypeId, variant_name: SymId) ?EnumVariantLoc {
    const ty = self.derefAll(ty_in);
    if (ty >= self.types.len or self.types.items(.tag)[ty] != .enum_ty) return null;
    const eid = self.types.items(.a)[ty];
    const v_start = self.enums.items(.variant_start)[eid];
    const v_count = self.enums.items(.variant_count)[eid];
    const names = self.enum_variants.items(.name);
    const discrs = self.enum_variants.items(.discr);
    const p_starts = self.enum_variants.items(.payload_start);
    const p_lens = self.enum_variants.items(.payload_len);
    const is_structs = self.enum_variants.items(.is_struct);
    for (0..v_count) |idx| {
        const vi = v_start + idx;
        if (names[vi] == variant_name) {
            return .{
                .index = @intCast(idx),
                .discr = discrs[vi],
                .payload_tys = self.enum_payload_tys.items[p_starts[vi] .. p_starts[vi] + p_lens[vi]],
                .field_names = self.enum_payload_field_names.items[p_starts[vi] .. p_starts[vi] + p_lens[vi]],
                .is_struct = is_structs[vi],
            };
        }
    }
    return null;
}
