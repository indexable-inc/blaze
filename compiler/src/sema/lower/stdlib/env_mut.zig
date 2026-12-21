const root = @import("../../lower.zig");
const enter = @import("../../runtime_helpers/common.zig").enter;
const FnLowerer = root.FnLowerer;
const Val = root.Val;
const typeck = root.typeck;

fn validate(self: *FnLowerer, bytes: Val, comptime key: bool) !void {
    const b = &self.b;
    const zero = try b.constU64(0);
    if (key) try self.emitBoundsCheck(try b.cmp(.cmp_ne, bytes.len, zero));
    const index = self.allocVarId();
    try b.writeVar(index, b.current_block, zero);
    const head = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.jump(head);
    b.switchToBlock(head);
    const i = try b.readVar(index, head);
    try b.branch(try b.cmp(.cmp_ult, i, bytes.len), body, done);
    try enter(b, body);
    const byte = try b.load8(try b.gep(bytes.val, i, 1), 0);
    try self.emitBoundsCheck(try b.cmp(.cmp_ne, byte, zero));
    if (key) try self.emitBoundsCheck(try b.cmp(.cmp_ne, byte, try b.constU64('=')));
    try b.writeVar(index, b.current_block, try b.add(i, try b.constU64(1)));
    try b.jump(head);
    try b.sealBlock(head);
    try enter(b, done);
}

fn push(self: *FnLowerer, vec: Val, ptr: root.ValueId) !void {
    try self.pushVec(vec, .{ .kind = .scalar, .ty = typeck.TY_U64, .val = ptr });
}

// processEnvp, env::var and child spawning share the guest's argv/NULL/envp/NULL
// vector. Publish only complete replacements. Existing Args iterators retain
// pointers into earlier generations, so their storage has process lifetime.
pub fn mutate(self: *FnLowerer, key: Val, value: ?Val) !Val {
    try validate(self, key, true);
    if (value) |v| try validate(self, v, false);
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const eq = try b.constU64('=');
    const globals = try b.globalAddr(0);
    const argc = try b.load64(globals, 0);
    const argv = try b.load64(globals, 8);
    const vec = try self.newVec(typeck.TY_U64);
    const index = self.allocVarId();
    try b.writeVar(index, b.current_block, zero);
    const args = try b.createBlock();
    const arg = try b.createBlock();
    const env = try b.createBlock();
    try b.jump(args);
    b.switchToBlock(args);
    const i = try b.readVar(index, args);
    try b.branch(try b.cmp(.cmp_ult, i, argc), arg, env);
    try enter(b, arg);
    try push(self, vec, try b.load64(try b.gep(argv, i, 8), 0));
    try b.writeVar(index, b.current_block, try b.add(i, one));
    try b.jump(args);
    try b.sealBlock(args);
    try enter(b, env);
    try push(self, vec, zero);

    const scan = try b.createBlock();
    const inspect = try b.createBlock();
    const check = try b.createBlock();
    const compare = try b.createBlock();
    const boundary = try b.createBlock();
    const keep = try b.createBlock();
    const done = try b.createBlock();
    const cursor = try self.emitEntryAlloca(8, 8);
    const offset = try self.emitEntryAlloca(8, 8);
    try b.store64(cursor, try b.gep(argv, try b.add(argc, one), 8), 0);
    try b.branch(try b.cmp(.cmp_eq, argv, zero), done, scan);
    b.switchToBlock(scan);
    const slot = try b.load64(cursor, 0);
    const item = try b.load64(slot, 0);
    try b.branch(try b.cmp(.cmp_eq, item, zero), done, inspect);
    try enter(b, inspect);
    try b.store64(cursor, try b.gep(slot, one, 8), 0);
    try b.store64(offset, zero, 0);
    try b.jump(check);
    b.switchToBlock(check);
    const j = try b.load64(offset, 0);
    const c = try b.load8(try b.gep(item, j, 1), 0);
    try b.branch(try b.cmp(.cmp_eq, j, key.len), boundary, compare);
    try enter(b, compare);
    try b.store64(offset, try b.add(j, one), 0);
    try b.branch(try b.cmp(.cmp_eq, c, try b.load8(try b.gep(key.val, j, 1), 0)), check, keep);
    try b.sealBlock(check);
    try enter(b, boundary);
    try b.branch(try b.cmp(.cmp_eq, c, eq), scan, keep);
    try enter(b, keep);
    try push(self, vec, item);
    try b.jump(scan);
    try b.sealBlock(scan);
    try enter(b, done);
    if (value) |v| {
        const pair = try self.newVec(typeck.TY_U8);
        try self.extendVec(pair, key);
        try self.pushVec(pair, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = eq });
        try self.extendVec(pair, v);
        try self.pushVec(pair, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = zero });
        try push(self, vec, try b.load64(pair.val, 0));
    }
    try push(self, vec, zero);
    try b.store64(globals, try b.load64(vec.val, 0), 8);
    return .{ .kind = .void_val, .ty = typeck.TY_VOID };
}
