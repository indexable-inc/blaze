const root = @import("../../lower.zig");
const std = root.std;
const lexer = root.lexer;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const primitiveFromName = root.primitiveFromName;

fn avalanche(self: *FnLowerer, seed: ValueId) !ValueId {
    const b = &self.b;
    var x = seed;
    for ([_]u64{ 0xbf58476d1ce4e5b9, 0x94d049bb133111eb }, [_]u64{ 30, 27 }) |factor, shift| {
        x = try b.mul(try b.bitXor(x, try b.lsr(x, try b.constU64(shift))), try b.constU64(factor));
    }
    return b.bitXor(x, try b.lsr(x, try b.constU64(31)));
}

pub fn hashState(self: *FnLowerer, comptime random: bool, seed: ?ValueId) !Val {
    const sym = try self.ws.interner.intern(self.gpa, if (random) "$hash::RandomState" else "$hash::DefaultHasher");
    const ty = for (self.tctx.types.items(.tag), 0..) |tag, i| {
        if (tag == .struct_ty and self.tctx.structNameSym(@intCast(i)) == sym) break @as(TypeId, @intCast(i));
    } else try self.tctx.createAnonStruct(self.gpa, sym, &.{try self.ws.interner.intern(self.gpa, "state")}, &.{typeck.TY_U64});
    const slot = try self.emitEntryAlloca(8, 8);
    const state = seed orelse try avalanche(self, try self.b.bitXor(try self.nowNanos(), slot));
    try self.b.store64(slot, state, 0);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn randomConstructor(self: *FnLowerer, node: NodeIndex) bool {
    const a = self.ast();
    if (a.nodes.items(.tag)[node] != .expr_call or a.callArgs(node).len != 0) return false;
    const callee = a.nodes.items(.lhs)[node];
    if (a.nodes.items(.tag)[callee] != .expr_path) return false;
    const path = self.collectPathSegments(a.nodes.items(.lhs)[callee], a.nodes.items(.rhs)[callee]);
    if (path.len < 2 or !std.mem.eql(u8, self.tokSlice(path.toks[path.len - 2]), "RandomState")) return false;
    const method = self.tokSlice(path.toks[path.len - 1]);
    return std.mem.eql(u8, method, "new") or std.mem.eql(u8, method, "default");
}

pub fn hashMethod(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const ty = self.tctx.derefAll(recv.ty);
    const b = &self.b;
    if (args.len == 0 and std.mem.eql(u8, name, "build_hasher") and self.tctx.types.items(.tag)[ty] == .generic_param and
        std.mem.eql(u8, self.ws.interner.get(@fromBackingInt(@intCast(self.tctx.types.items(.a)[ty]))), "RandomState"))
        return try hashState(self, false, (try self.loadThroughRefs(recv)).val);
    const owner = self.ws.interner.get(self.tctx.structNameSym(ty) orelse return null);
    if (args.len == 0 and std.mem.eql(u8, name, "build_hasher") and std.mem.eql(u8, owner, "$hash::RandomState"))
        return try hashState(self, false, try b.load64((try self.loadThroughRefs(recv)).val, 0));
    if (!std.mem.eql(u8, owner, "$hash::DefaultHasher")) return null;
    const slot = (try self.loadThroughRefs(recv)).val;
    if (args.len == 0 and std.mem.eql(u8, name, "finish"))
        return .{ .kind = .scalar, .ty = typeck.TY_U64, .val = try avalanche(self, try b.load64(slot, 0)) };
    if (args.len != 1) return null;
    // Integer writes use the same FNV-1a stream as their native byte representation.
    const bytes: Val = if (std.mem.eql(u8, name, "write"))
        try self.coerceToByteSlice(try self.lowerExprWithHint(args[0], typeck.TY_SLICE_U8))
    else blk: {
        if (!std.mem.startsWith(u8, name, "write_")) return null;
        const int = primitiveFromName(name[6..]) orelse return null;
        if (!self.tctx.isInt(int)) return null;
        const layout = self.tctx.layoutOf(int);
        const ptr = try self.emitEntryAlloca(layout.size, layout.@"align");
        try self.emitStoreTyped(ptr, 0, int, try self.lowerExprWithHint(args[0], int));
        break :blk .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = ptr, .len = try b.constU64(layout.size) };
    };
    const cursor = try self.iteratorCounter();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(cursor, head);
    try b.branch(try b.cmp(.cmp_ult, i, bytes.len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const byte = try b.load8(try b.gep(bytes.val, i, 1), 0);
    const x = try b.bitXor(try b.load64(slot, 0), byte);
    try b.store64(slot, try b.mul(x, try b.constU64(0x100000001b3)), 0);
    try b.writeVar(cursor, body, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}

pub fn literalAddressType(self: *FnLowerer, node: NodeIndex) !TypeId {
    if (self.ast().nodes.items(.tag)[node] != .expr_literal) return typeck.TY_ERROR;
    const tok = self.ast().nodes.items(.main_tok)[node];
    const tag = self.lexed().tokens.items(.tag)[tok];
    if (tag != .str_lit and tag != .raw_str_lit) return typeck.TY_ERROR;
    const bytes = try lexer.unescapeStringLit(self.gpa, self.tokSlice(tok), tag);
    defer self.gpa.free(bytes);
    // Infer only the shape. parseValue checks octet and port bounds at runtime.
    var parts = std.mem.splitScalar(u8, bytes, ':');
    var octets = std.mem.splitScalar(u8, parts.first(), '.');
    for (0..4) |_| {
        const octet = octets.next() orelse return typeck.TY_ERROR;
        if (octet.len == 0) return typeck.TY_ERROR;
        for (octet) |byte| if (!std.ascii.isDigit(byte)) return typeck.TY_ERROR;
    }
    if (octets.next() != null) return typeck.TY_ERROR;
    const port = parts.next();
    if (port) |digits| {
        if (digits.len == 0 or parts.next() != null) return typeck.TY_ERROR;
        for (digits) |byte| if (!std.ascii.isDigit(byte)) return typeck.TY_ERROR;
    }
    const name = try self.ws.interner.intern(self.gpa, if (port != null) "$net::SocketAddr" else "$net::Ipv4Addr");
    for (self.tctx.types.items(.tag), 0..) |kind, i| {
        if (kind == .struct_ty and self.tctx.structNameSym(@intCast(i)) == name) return @intCast(i);
    }
    const ip = try self.ws.interner.intern(self.gpa, "ip");
    if (port == null) return self.tctx.createAnonStruct(self.gpa, name, &.{ip}, &.{typeck.TY_U32});
    const port_name = try self.ws.interner.intern(self.gpa, "port");
    return self.tctx.createAnonStruct(self.gpa, name, &.{ ip, port_name }, &.{ typeck.TY_U32, typeck.TY_U16 });
}

// The generic Debug formatter has no implicit fixed-point precision.
// Keep custom Debug implementations authoritative and give direct f64
// fields an explicit precision when rendering a derived record.
pub fn formatBuilderField(self: *FnLowerer, dest: Val, arg: Val) anyerror!void {
    const v = try self.loadThroughRefs(arg);
    const ctx = self.tctx;
    if (v.ty == typeck.TY_F64) return self.formatFixed(dest, v.val, ".6");
    if (v.ty >= ctx.types.len or ctx.types.items(.tag)[v.ty] != .struct_ty)
        return self.formatValue(dest, arg, "?");
    const id = ctx.types.items(.a)[v.ty];
    const start = ctx.structs.items(.field_start)[id];
    const count = ctx.structs.items(.field_len)[id];
    if (ctx.structs.items(.is_tuple)[id] or std.mem.indexOfScalar(TypeId, ctx.fields.items(.ty)[start..][0..count], typeck.TY_F64) == null)
        return self.formatValue(dest, arg, "?");
    if (self.formatMethod(v.ty, "Debug")) |method| {
        return self.callFormatter(dest, v, method);
    } else |err| if (err != error.UnknownFunction) return err;
    try self.formatLiteral(dest, self.ws.interner.get(ctx.structs.items(.name)[id]));
    try self.formatLiteral(dest, " { ");
    for (0..count) |i| {
        const field = ctx.lookupStructFieldByIndex(v.ty, @intCast(i)) orelse return error.UnsupportedConstruct;
        const name = ctx.fields.items(.name)[start + i];
        if (field.ty != typeck.TY_F64) {
            try self.debugField(dest, i, name, v.val, field.offset, field.ty);
        } else {
            if (i != 0) try self.formatLiteral(dest, ", ");
            try self.formatLiteral(dest, self.ws.interner.get(name));
            try self.formatLiteral(dest, ": ");
            try self.formatFixed(dest, try self.b.load64(v.val, field.offset), ".6");
        }
    }
    try self.formatLiteral(dest, " }");
}

// Standalone packages can import BuildHasher without loading core's
// default bodies. Compose its three operations on the actual impl.
pub fn hashOne(self: *FnLowerer, receiver: Val, arg: NodeIndex) anyerror!?Val {
    const ty = self.tctx.derefAll(receiver.ty);
    const owner = self.tctx.structNameSym(ty) orelse return null;
    const trait = self.ws.interner.lookup("BuildHasher") orelse return null;
    const build = self.ws.interner.lookup("build_hasher") orelse return null;
    const method = self.lookupTraitMethod(ty, owner, trait, build) orelse return null;
    const hasher = try self.emitGenericItemCall(method, ty, receiver, &.{}, null, typeck.TY_ERROR);
    const key = try self.lowerExpr(arg);
    try @import("../traits.zig").emitDerivedHash(self, key, hasher, key.ty);
    if (try hashMethod(self, hasher, "finish", &.{})) |value| return value;
    const finish = self.ws.interner.lookup("finish") orelse return error.UnsupportedConstruct;
    const target = self.tctx.structNameSym(hasher.ty) orelse return error.UnsupportedConstruct;
    const item = self.lookupReceiverMethod(hasher.ty, target, finish) orelse return error.UnsupportedConstruct;
    return try self.emitGenericItemCall(item, hasher.ty, hasher, &.{}, null, typeck.TY_U64);
}
