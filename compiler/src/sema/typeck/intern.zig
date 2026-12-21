const std = @import("std");
const Allocator = std.mem.Allocator;
const workspace = @import("../workspace/mod.zig");
const resolve = @import("../resolve/mod.zig");
const types_mod = @import("types.zig");
const SymId = types_mod.SymId;
const FileId = types_mod.FileId;
const TypeId = types_mod.TypeId;
const NONE = types_mod.NONE;
const TY_VOID = types_mod.TY_VOID;
const TY_U8 = types_mod.TY_U8;
const TY_USIZE = types_mod.TY_USIZE;
const TY_STR = types_mod.TY_STR;
const TY_SLICE_U8 = types_mod.TY_SLICE_U8;
const TypeTag = types_mod.TypeTag;
const StructId = types_mod.StructId;
const EnumId = types_mod.EnumId;
const GenericTypeKey = types_mod.GenericTypeKey;
const Diagnostic = types_mod.Diagnostic;
const context_mod = @import("context.zig");
const TypeContext = context_mod.TypeContext;

pub fn recordError(self: *TypeContext, gpa: Allocator, ws: *const workspace.Workspace, fi: FileId, tok: u32, kind: []const u8, message: []const u8) Allocator.Error!void {
    var arena = self.diag_strings.promote(gpa);
    defer self.diag_strings = arena.state;
    const alloc = arena.allocator();
    const src = ws.files.items(.src)[fi];
    const lexed = &ws.files.items(.lexed)[fi];
    var diag = Diagnostic{
        .kind = kind,
        .message = try alloc.dupe(u8, message),
        .file = try alloc.dupe(u8, ws.interner.get(ws.files.items(.path)[fi])),
        .fn_name = try alloc.dupe(u8, ws.interner.get(self.signature_name)),
    };
    if (tok < lexed.tokens.len) {
        const prefix = src[0..lexed.tokens.items(.start)[tok]];
        diag.line = @intCast(1 + std.mem.countScalar(u8, prefix, '\n'));
        const start = if (std.mem.lastIndexOfScalar(u8, prefix, '\n')) |i| i + 1 else 0;
        diag.col = @intCast(1 + prefix.len - start);
        diag.symbol = try alloc.dupe(u8, resolve.tokText(src, lexed, tok));
    }
    try self.diagnostics.append(gpa, diag);
    self.error_count += 1;
}

pub fn internRef(self: *TypeContext, gpa: Allocator, inner: TypeId, is_mut: bool) !TypeId {
    if (!is_mut and inner == TY_U8) {
        // Note: `&u8` is ref_imm(u8), `&[u8]` is ref_imm(slice(u8)) == TY_SLICE_U8!
    }
    if (!is_mut) {
        const tags = self.types.items(.tag);
        const as = self.types.items(.a);
        if (tags[inner] == .slice and as[inner] == TY_U8) {
            return TY_SLICE_U8;
        }
    }
    return internRaw(self, gpa, if (is_mut) .ref_mut else .ref_imm, inner, 0);
}

pub fn internPathComponent(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
    if (self.path_component) |ty| return ty;
    // Unix paths have no Windows prefix. Only Normal carries a borrowed OsStr.
    const ty = try internLastPayloadEnum(self, gpa, ws, "Component", &.{ "RootDir", "CurDir", "ParentDir", "Normal" }, try self.internRef(gpa, TY_STR, false));
    self.path_component = ty;
    return ty;
}

pub fn internNonZeroUsize(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
    if (self.nonzero_usize) |ty| return ty;
    const name = try ws.interner.intern(gpa, "std::num::NonZeroUsize");
    const ty = try self.createAnonStruct(gpa, name, &.{.empty}, &.{TY_USIZE});
    self.nonzero_usize = ty;
    return ty;
}

pub fn internVarError(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
    if (self.var_error) |ty| return ty;
    const os = try self.internOwnedBuffer(gpa, try ws.interner.intern(gpa, "OsString"));
    const ty = try internLastPayloadEnum(self, gpa, ws, "VarError", &.{ "NotPresent", "NotUnicode" }, os);
    self.var_error = ty;
    return ty;
}

fn internLastPayloadEnum(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, owner: []const u8, comptime names: []const []const u8, inner: TypeId) !TypeId {
    var variants: [names.len]SymId = undefined;
    for (names, &variants) |name, *sym| sym.* = try ws.interner.intern(gpa, name);
    return internPayloadEnum(self, gpa, try ws.interner.intern(gpa, owner), &variants, inner, names.len - 1, names.len);
}

pub fn internBound(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, elem: TypeId) !TypeId {
    if (self.bound_names == null) self.bound_names = .{
        try ws.interner.intern(gpa, "Bound"),
        try ws.interner.intern(gpa, "Included"),
        try ws.interner.intern(gpa, "Excluded"),
        try ws.interner.intern(gpa, "Unbounded"),
    };
    return boundType(self, gpa, elem);
}

pub fn boundType(self: *TypeContext, gpa: Allocator, elem: TypeId) Allocator.Error!TypeId {
    if (self.bounds.get(elem)) |ty| return ty;
    const names = self.bound_names.?;
    const ty = try internPayloadEnum(self, gpa, names[0], names[1..], elem, 0, 2);
    try self.bounds.put(gpa, elem, ty);
    return ty;
}

pub fn boundElem(self: *const TypeContext, ty: TypeId) ?TypeId {
    const names = self.bound_names orelse return null;
    if (ty >= self.types.len or self.types.items(.tag)[ty] != .enum_ty) return null;
    const eid = self.types.items(.a)[ty];
    if (self.enums.items(.item_id)[eid] != NONE or self.enums.items(.name)[eid] != names[0]) return null;
    return self.enum_payload_tys.items[self.enum_variants.items(.payload_start)[self.enums.items(.variant_start)[eid]]];
}

fn internPayloadEnum(self: *TypeContext, gpa: Allocator, owner: SymId, names: []const SymId, inner: TypeId, begin: usize, end: usize) Allocator.Error!TypeId {
    const payload: u32 = @intCast(self.enum_payload_tys.items.len);
    try self.enum_payload_tys.append(gpa, inner);
    try self.enum_payload_field_names.append(gpa, .empty);
    const first: u32 = @intCast(self.enum_variants.len);
    for (names, 0..) |name, i| {
        try self.enum_variants.append(gpa, .{
            .name = name,
            .discr = i,
            .payload_start = payload,
            .payload_len = @intFromBool(i >= begin and i < end),
        });
    }
    const eid: EnumId = @intCast(self.enums.len);
    try self.enums.append(gpa, .{
        .item_id = NONE,
        .name = owner,
        .variant_start = first,
        .variant_count = @intCast(names.len),
        .has_payload = true,
        .size = 0,
        .@"align" = 1,
        .layout_state = .pending,
    });
    const ty = try internRaw(self, gpa, .enum_ty, eid, 0);
    _ = self.layoutOf(ty);
    return ty;
}

pub fn internJoinHandle(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, ret_ty: TypeId) !TypeId {
    const signature = try self.internFnPtr(gpa, ret_ty, &.{});
    const marker = try ws.interner.intern(gpa, TypeContext.join_handle_name);
    return self.internBox(gpa, try internRaw(self, gpa, .dyn_callable, signature, marker.index()));
}

pub fn createAnonStruct(self: *TypeContext, gpa: Allocator, name: SymId, field_names: []const SymId, field_tys: []const TypeId) !TypeId {
    const sid: StructId = @intCast(self.structs.len);
    const f_start: u32 = @intCast(self.fields.len);
    for (field_names, field_tys) |fn_sym, fty| {
        try self.fields.append(gpa, .{
            .name = fn_sym,
            .ty = fty,
            .offset = 0,
            .size = 0,
            .@"align" = 1,
        });
    }
    try self.appendStruct(gpa, .{
        .item_id = NONE,
        .name = name,
        .is_tuple = false,
        .field_start = f_start,
        .field_len = @intCast(field_tys.len),
        .size = 0,
        .@"align" = 1,
        .layout_state = .pending,
    });
    const tid = try internRaw(self, gpa, .struct_ty, sid, 0);
    _ = self.layoutOf(tid);
    return tid;
}

pub fn internIpv6Addr(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace) !TypeId {
    if (self.ipv6_addr) |ty| return ty;
    const sym = try ws.interner.intern(gpa, "$net::Ipv6Addr");
    const octets = try self.internArray(gpa, TY_U8, 16);
    const ty = try self.createAnonStruct(gpa, sym, &.{sym}, &.{octets});
    self.ipv6_addr = ty;
    return ty;
}

pub fn channelEndpoint(self: *TypeContext, gpa: Allocator, ws: *workspace.Workspace, name: []const u8, elem: TypeId) !TypeId {
    const sender = std.mem.eql(u8, name, "Sender");
    const slot = &self.channel_names[@intFromBool(sender)];
    const sym = slot.* orelse try ws.interner.intern(gpa, if (sender) "$mpsc::Sender" else "$mpsc::Receiver");
    slot.* = sym;
    return internChannelEndpoint(self, gpa, sym, elem);
}

pub fn internChannelEndpoint(self: *TypeContext, gpa: Allocator, sym: SymId, elem: TypeId) Allocator.Error!TypeId {
    var key = GenericTypeKey{ .item_id = NONE };
    key.const_args[0] = if (sym == self.channel_names[1]) 8 else 9;
    key.setTypeArg(0, elem);
    if (self.lookupGeneric(key)) |ty| return ty;
    const ptr = try self.internPtr(gpa, try self.internVec(gpa, elem), true);
    const ty = try self.createAnonStruct(gpa, sym, &.{sym}, &.{ptr});
    try self.generic_type_cache.put(gpa, key, ty);
    return ty;
}

pub fn channelElem(self: *const TypeContext, ty: TypeId) ?TypeId {
    if (ty >= self.types.len or self.types.items(.tag)[ty] != .struct_ty) return null;
    const sid = self.types.items(.a)[ty];
    const sym = self.structs.items(.name)[sid];
    if (sym != self.channel_names[0] and sym != self.channel_names[1]) return null;
    const ptr = self.fields.items(.ty)[self.structs.items(.field_start)[sid]];
    return self.types.items(.a)[self.types.items(.a)[ptr]];
}

pub fn internTuple(self: *TypeContext, gpa: Allocator, elems: []const TypeId) !TypeId {
    if (elems.len == 0) return TY_VOID;
    const start: u32 = @intCast(self.extra_types.items.len);
    try self.extra_types.appendSlice(gpa, elems);
    return internRaw(self, gpa, .tuple, start, @intCast(elems.len));
}

pub fn internFnPtr(self: *TypeContext, gpa: Allocator, ret_ty: TypeId, params: []const TypeId) !TypeId {
    const start: u32 = @intCast(self.extra_types.items.len);
    try self.extra_types.append(gpa, ret_ty);
    try self.extra_types.appendSlice(gpa, params);
    return internRaw(self, gpa, .fn_ptr, start, @intCast(params.len));
}

pub fn internRaw(self: *TypeContext, gpa: Allocator, tag: TypeTag, a: u32, b: u32) Allocator.Error!TypeId {
    if (self.slots.len == 0) try rehash(self, gpa, 128);
    if ((self.types.len + 1) * 10 >= self.slots.len * 7) {
        try rehash(self, gpa, self.slots.len * 2);
    }

    const h = hashTypeKey(self, tag, a, b);
    const pos = probe(self, tag, a, b, h);
    if (self.slots[pos] != 0) return self.slots[pos] - 1;

    const new_id: TypeId = @intCast(self.types.len);
    try self.types.append(gpa, .{ .tag = tag, .a = a, .b = b, .hash = h });
    self.slots[pos] = new_id + 1;
    return new_id;
}

/// Query the frozen interner without allocating in body workers.
pub fn lookup(self: *const TypeContext, tag: TypeTag, a: u32, b: u32) ?TypeId {
    if (self.slots.len == 0) return null;
    const slot = self.slots[probe(self, tag, a, b, hashTypeKey(self, tag, a, b))];
    return if (slot == 0) null else slot - 1;
}

fn probe(self: *const TypeContext, tag: TypeTag, a: u32, b: u32, h: u64) usize {
    const mask = self.slots.len - 1;
    var pos: usize = @truncate(h & mask);

    const tags = self.types.items(.tag);
    const as = self.types.items(.a);
    const bs = self.types.items(.b);
    const hashes = self.types.items(.hash);

    while (true) {
        const slot = self.slots[pos];
        if (slot == 0) break;
        const tid = slot - 1;
        if (hashes[tid] == h and tags[tid] == tag and typeRowEql(self, tag, as[tid], bs[tid], a, b)) {
            break;
        }
        pos = (pos + 1) & mask;
    }

    return pos;
}

fn hashTypeKey(self: *const TypeContext, tag: TypeTag, a: u32, b: u32) u64 {
    const pair = [_]u32{ a, b };
    const words: []const u32 = switch (tag) {
        .tuple => self.extra_types.items[a .. a + b],
        .fn_ptr => self.extra_types.items[a .. a + 1 + b],
        else => return std.hash.Wyhash.hash(@backingInt(tag), std.mem.asBytes(&pair)),
    };
    return std.hash.Wyhash.hash(@backingInt(tag), std.mem.sliceAsBytes(words));
}

fn typeRowEql(self: *const TypeContext, tag: TypeTag, a1: u32, b1: u32, a2: u32, b2: u32) bool {
    switch (tag) {
        .tuple => {
            if (b1 != b2) return false;
            return std.mem.eql(TypeId, self.extra_types.items[a1 .. a1 + b1], self.extra_types.items[a2 .. a2 + b2]);
        },
        .fn_ptr => {
            if (b1 != b2) return false;
            return std.mem.eql(TypeId, self.extra_types.items[a1 .. a1 + 1 + b1], self.extra_types.items[a2 .. a2 + 1 + b2]);
        },
        else => return a1 == a2 and b1 == b2,
    }
}

pub fn rehash(self: *TypeContext, gpa: Allocator, new_cap: usize) Allocator.Error!void {
    const cap = std.math.ceilPowerOfTwo(usize, @max(128, new_cap)) catch std.math.maxInt(usize);
    const new_slots = try gpa.alloc(u32, cap);
    @memset(new_slots, 0);
    const mask = cap - 1;
    const hashes = self.types.items(.hash);
    for (0..self.types.len) |i| {
        var pos: usize = @truncate(hashes[i] & mask);
        while (new_slots[pos] != 0) pos = (pos + 1) & mask;
        new_slots[pos] = @intCast(i + 1);
    }
    if (self.slots.len > 0) gpa.free(self.slots);
    self.slots = new_slots;
}
