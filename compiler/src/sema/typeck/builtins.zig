const std = @import("std");
const Allocator = std.mem.Allocator;
const workspace = @import("../workspace.zig");
const resolve = @import("../resolve.zig");
const types_mod = @import("types.zig");
const SymId = types_mod.SymId;
const TypeId = types_mod.TypeId;
const NONE = types_mod.NONE;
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
const Layout = types_mod.Layout;
const GenericTypeKey = types_mod.GenericTypeKey;
const context_mod = @import("context.zig");
const TypeContext = context_mod.TypeContext;

pub fn primitiveFromName(name: []const u8) ?TypeId {
    if (std.mem.eql(u8, name, "f32")) return TY_F32;
    if (std.mem.eql(u8, name, "f64")) return TY_F64;
    if (std.mem.eql(u8, name, "u128")) return TY_U128;
    if (std.mem.eql(u8, name, "i128")) return TY_I128;

    if (std.mem.eql(u8, name, "u8")) return TY_U8;
    if (std.mem.eql(u8, name, "u16")) return TY_U16;
    if (std.mem.eql(u8, name, "u32")) return TY_U32;
    if (std.mem.eql(u8, name, "u64")) return TY_U64;
    if (std.mem.eql(u8, name, "usize")) return TY_USIZE;
    if (std.mem.eql(u8, name, "i8")) return TY_I8;
    if (std.mem.eql(u8, name, "i16")) return TY_I16;
    if (std.mem.eql(u8, name, "i32")) return TY_I32;
    if (std.mem.eql(u8, name, "i64")) return TY_I64;
    if (std.mem.eql(u8, name, "isize")) return TY_ISIZE;
    return null;
}

/// AtomicPtr needs its generic pointee and is resolved separately.
pub fn atomicScalarType(name: []const u8) ?TypeId {
    if (!std.mem.startsWith(u8, name, "Atomic")) return null;
    const suffix = name["Atomic".len..];
    if (std.mem.eql(u8, suffix, "Bool")) return TY_BOOL;
    if (std.mem.eql(u8, suffix, "I8")) return TY_I8;
    if (std.mem.eql(u8, suffix, "I16")) return TY_I16;
    if (std.mem.eql(u8, suffix, "I32")) return TY_I32;
    if (std.mem.eql(u8, suffix, "I64")) return TY_I64;
    if (std.mem.eql(u8, suffix, "Isize")) return TY_ISIZE;
    if (std.mem.eql(u8, suffix, "U8")) return TY_U8;
    if (std.mem.eql(u8, suffix, "U16")) return TY_U16;
    if (std.mem.eql(u8, suffix, "U32")) return TY_U32;
    if (std.mem.eql(u8, suffix, "U64")) return TY_U64;
    if (std.mem.eql(u8, suffix, "Usize")) return TY_USIZE;
    return null;
}

pub fn isOnceType(name: []const u8) bool {
    return std.mem.eql(u8, name, "OnceLock") or std.mem.eql(u8, name, "OnceCell");
}

pub fn neonType(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, name: []const u8) !?TypeId {
    const kind = std.meta.stringToEnum(resolve.NeonType, name) orelse return null;
    const slot = &self.neon_types[@backingInt(kind)];
    if (slot.*) |ty| return ty;
    _ = ws;
    const elem: TypeId = switch (kind) {
        .uint8x8_t, .uint8x16_t => TY_U8,
        .int8x8_t, .int8x16_t => TY_I8,
        .uint16x4_t, .uint16x8_t => TY_U16,
        .int16x4_t, .int16x8_t => TY_I16,
        .uint32x2_t, .uint32x4_t => TY_U32,
        .int32x2_t, .int32x4_t => TY_I32,
        .uint64x1_t, .uint64x2_t => TY_U64,
        .int64x1_t, .int64x2_t => TY_I64,
    };
    const bytes: u32 = switch (kind) {
        .uint8x8_t, .int8x8_t, .uint16x4_t, .int16x4_t, .uint32x2_t, .int32x2_t, .uint64x1_t, .int64x1_t => 8,
        .uint8x16_t, .int8x16_t, .uint16x8_t, .int16x8_t, .uint32x4_t, .int32x4_t, .uint64x2_t, .int64x2_t => 16,
    };
    slot.* = try self.internArray(gpa, elem, bytes / self.layoutOf(elem).size);
    return slot.*;
}

pub fn internAllocLayout(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
    if (self.alloc_layout) |ty| return ty;
    const names = [_]SymId{ try ws.interner.intern(gpa, "size"), try ws.interner.intern(gpa, "align") };
    const ty = try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::alloc::Layout"), &names, &.{ TY_USIZE, TY_USIZE });
    self.alloc_layout = ty;
    return ty;
}

pub fn internIoAdapter(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, kind: TypeContext.IoAdapter) !TypeId {
    // Empty uses the same two-word cursor and Read vtable as &[u8].
    const slot = switch (kind) {
        .Empty => return TY_SLICE_U8,
        .Sink => &self.io_sink,
        .Repeat => &self.io_repeat,
    };
    if (slot.*) |ty| return ty;
    const ty = if (kind == .Sink)
        try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::io::Sink"), &.{}, &.{})
    else
        try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::io::Repeat"), &.{.empty}, &.{TY_U8});
    slot.* = ty;
    return ty;
}

pub fn internChars(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
    var key = GenericTypeKey{ .item_id = NONE };
    key.const_args[0] = 3; // Host types 0..2 are IO adapters.
    if (self.generic_type_cache.get(key)) |ty| return ty;
    const names = [_]SymId{ try ws.interner.intern(gpa, "ptr"), try ws.interner.intern(gpa, "len"), try ws.interner.intern(gpa, "pos") };
    const ty = try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::str::Chars"), &names, &.{ TY_U64, TY_USIZE, TY_USIZE });
    try self.generic_type_cache.put(gpa, key, ty);
    return ty;
}

pub fn internCharIndices(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
    var key = GenericTypeKey{ .item_id = NONE };
    key.const_args[0] = 5;
    if (self.generic_type_cache.get(key)) |ty| return ty;
    const names = [_]SymId{ try ws.interner.intern(gpa, "ptr"), try ws.interner.intern(gpa, "len"), try ws.interner.intern(gpa, "pos") };
    const ty = try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::str::CharIndices"), &names, &.{ TY_U64, TY_USIZE, TY_USIZE });
    try self.generic_type_cache.put(gpa, key, ty);
    return ty;
}

pub fn internSyncOnce(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
    var key = GenericTypeKey{ .item_id = NONE };
    key.const_args[0] = 6;
    if (self.generic_type_cache.get(key)) |ty| return ty;
    const names = [_]SymId{try ws.interner.intern(gpa, "state")};
    const ty = try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::sync::Once"), &names, &.{TY_U64});
    try self.generic_type_cache.put(gpa, key, ty);
    return ty;
}

pub fn wrappingInner(self: *const TypeContext, ty: TypeId) ?TypeId {
    const name = self.wrapping_name orelse return null;
    if (ty >= self.types.len or self.types.items(.tag)[ty] != .struct_ty) return null;
    const sid = self.types.items(.a)[ty];
    if (self.structs.items(.name)[sid] != name) return null;
    return self.fields.items(.ty)[self.structs.items(.field_start)[sid]];
}

pub fn internWrapping(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, inner: TypeId) !TypeId {
    const name = self.wrapping_name orelse try ws.interner.intern(gpa, "$std::num::Wrapping");
    self.wrapping_name = name;
    return internWrappingType(self, gpa, name, inner);
}

pub fn internWrappingType(self: *TypeContext, gpa: Allocator, name: SymId, inner: TypeId) !TypeId {
    var key = GenericTypeKey{ .item_id = NONE };
    key.const_args[0] = 7;
    key.setTypeArg(0, inner);
    if (self.generic_type_cache.get(key)) |ty| return ty;
    const ty = try self.createAnonStruct(gpa, name, &.{.empty}, &.{inner});
    self.structs.items(.is_tuple)[self.types.items(.a)[ty]] = true;
    try self.generic_type_cache.put(gpa, key, ty);
    return ty;
}

pub fn internPeekable(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, inner: TypeId, item: TypeId) !TypeId {
    var key = GenericTypeKey{ .item_id = NONE };
    key.const_args[0] = 4;
    key.setTypeArg(0, inner);
    key.setTypeArg(1, item);
    if (self.generic_type_cache.get(key)) |ty| return ty;
    const names = [_]SymId{ try ws.interner.intern(gpa, "inner"), try ws.interner.intern(gpa, "has_peeked"), try ws.interner.intern(gpa, "peeked") };
    const cached = try self.internOption(gpa, item);
    const ty = try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::iter::Peekable"), &names, &.{ inner, TY_U64, cached });
    try self.generic_type_cache.put(gpa, key, ty);
    return ty;
}

pub fn internTake(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, inner: TypeId) !TypeId {
    var key = GenericTypeKey{ .item_id = NONE };
    key.setTypeArg(0, inner);
    key.const_args[0] = 1; // Distinguish Take<R> from BufReader<R>.
    if (self.generic_type_cache.get(key)) |ty| return ty;
    const names = [_]SymId{ try ws.interner.intern(gpa, "limit"), try ws.interner.intern(gpa, "inner") };
    const ty = try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::io::Take"), &names, &.{ TY_U64, inner });
    try self.generic_type_cache.put(gpa, key, ty);
    return ty;
}

pub fn internBufWriter(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, inner: TypeId) !TypeId {
    var key = GenericTypeKey{ .item_id = NONE };
    key.setTypeArg(0, inner);
    key.const_args[0] = 2; // BufReader and Take use 0 and 1.
    if (self.generic_type_cache.get(key)) |ty| return ty;
    const ty = try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::io::BufWriter"), &.{ try ws.interner.intern(gpa, "buf_ptr"), try ws.interner.intern(gpa, "len"), try ws.interner.intern(gpa, "cap"), try ws.interner.intern(gpa, "inner") }, &.{ TY_U64, TY_USIZE, TY_USIZE, inner });
    try self.generic_type_cache.put(gpa, key, ty);
    return ty;
}

pub fn internBufReader(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, inner: TypeId) !TypeId {
    // Host generic types have no source item.
    var key = GenericTypeKey{ .item_id = NONE };
    key.setTypeArg(0, inner);
    if (self.generic_type_cache.get(key)) |ty| return ty;
    var names: [5]SymId = undefined;
    for ([_][]const u8{ "buf", "pos", "end", "cap", "inner" }, 0..) |field, i|
        names[i] = try ws.interner.intern(gpa, field);
    const ty = try self.createAnonStruct(gpa, try ws.interner.intern(gpa, "$std::io::BufReader"), &names, &.{ TY_U64, TY_USIZE, TY_USIZE, TY_USIZE, inner });
    try self.generic_type_cache.put(gpa, key, ty);
    return ty;
}
