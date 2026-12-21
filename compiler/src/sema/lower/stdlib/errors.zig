const enter = @import("../../runtime_helpers/common.zig").enter;
const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const IterSpec = FnLowerer.IterSpec;

pub fn isAnyhowError(self: *FnLowerer, ty: TypeId) bool {
    if (ty >= self.tctx.types.len or self.tctx.types.items(.tag)[ty] != .string_ty) return false;
    const owner = self.ws.interner.lookup("anyhow::Error") orelse return false;
    return self.tctx.types.items(.a)[ty] == owner.index();
}

// The error keeps an immutable display slice and a pointer to its
// tagged payload. References returned by downcast borrow that payload.
pub fn eraseError(self: *FnLowerer, input: Val, ty: TypeId) anyerror!Val {
    if (input.ty == ty) return input;
    return self.errorWithCause(input, ty, .{ .cause = null });
}

// Payload header: concrete type, then a nullable pointer to the next
// owned error header. Keep the cause in the same allocation as context.
pub fn errorWithCause(self: *FnLowerer, input: Val, ty: TypeId, context: union(enum) { cause: ?Val, io_kind: ValueId }) anyerror!Val {
    const cause = switch (context) {
        .cause => |value| value,
        .io_kind => null,
    };
    const message = try self.newBuffer(ty);
    try self.formatValue(message, input, "");
    const layout = self.tctx.layoutOf(input.ty);
    const cause_offset = std.mem.alignForward(u64, @as(u64, layout.size) + 16, 8);
    // Coallocate the escaping io::Error header and its concrete payload.
    const prefix: u64 = if (context == .io_kind) 32 else 0;
    const b = &self.b;
    const msg_ptr = try b.load64(message.val, 0);
    const msg_len = try b.load64(message.val, 8);
    const msg_cap = try b.load64(message.val, 16);
    // Keep the interior string off the allocator's 16-byte pointer alignment.
    const end = prefix + cause_offset + (if (cause != null) @as(u64, 24) else 0);
    const msg_offset = try b.constU64(end | 8);
    const bytes = try b.add(msg_offset, msg_len);
    const base = try self.b.call(try self.helper(.box_alloc), .ptr, &.{bytes});
    const payload = if (prefix == 0) base else try self.b.gep(base, try self.b.constU64(prefix), 1);
    try self.b.store64(payload, try self.b.constU64(try self.tctx.runtimeType(input.ty)), 0);
    const next = if (cause) |source| blk: {
        const ptr = try self.b.gep(payload, try self.b.constU64(cause_offset), 1);
        try self.emitStoreTyped(ptr, 0, ty, source);
        break :blk ptr;
    } else try self.b.constU64(0);
    try self.b.store64(payload, next, 8);
    try self.emitStoreTyped(payload, 16, input.ty, input);
    const text = try b.gep(base, msg_offset, 1);
    try self.moveBytes(text, msg_ptr, msg_len, null);
    const release = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ne, msg_cap, try b.constU64(0)), release, done);
    try enter(b, release);
    _ = try b.call(try self.helper(.box_free), .void, &.{msg_ptr});
    try b.jump(done);
    try enter(b, done);
    try b.store64(message.val, text, 0);
    try b.store64(message.val, msg_len, 8);
    try b.store64(message.val, payload, 16);
    if (context == .io_kind) {
        try self.emitStoreTyped(base, 0, ty, message);
        try self.b.store64(base, context.io_kind, 24);
        return .{ .kind = .agg_ptr, .ty = ty, .val = base };
    }
    return message;
}

pub fn nextCause(self: *FnLowerer, spec: IterSpec) !Val {
    const ptr = try self.b.readVar(spec.index, self.b.current_block);
    const reference = try self.tctx.internRef(self.gpa, spec.source.ty, false);
    const result = try self.emitOptionSome(.{ .kind = .scalar, .ty = reference, .val = ptr }, typeck.TY_ERROR);
    const present = try self.b.cmp(.cmp_ne, ptr, try self.b.constU64(0));
    try self.b.store64(result.val, present, 0);
    const advance = try self.b.createBlock();
    const done = try self.b.createBlock();
    try self.b.branch(present, advance, done);
    self.b.switchToBlock(advance);
    try self.b.sealBlock(advance);
    const payload = try self.b.load64(ptr, 16);
    try self.b.writeVar(spec.index, advance, try self.b.load64(payload, 8));
    try self.b.jump(done);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    return result;
}
