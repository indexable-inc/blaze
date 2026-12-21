const emitCall = @import("../call/abi.zig").emitCall;
const root = @import("../../lower.zig");
const std = root.std;
const ssa = root.ssa;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const LvalueAddr = FnLowerer.LvalueAddr;
const isTcpStream = @import("resolve_method/mod.zig").isTcpStream;

pub fn readExact(self: *FnLowerer, node: NodeIndex, reader: Val, place: ?LvalueAddr, arg: NodeIndex) anyerror!Val {
    const b = &self.b;
    const indirect = reader.kind == .scalar and !self.tctx.isFatDyn(reader.ty) and self.tctx.derefType(reader.ty) != reader.ty;
    const ty = if (indirect) self.tctx.derefType(reader.ty) else reader.ty;
    const source = if (indirect) reader.val else if (place) |lv| lv.ptr else (try self.referenceValue(reader, true)).val;
    var dest = try self.readDestination(arg, false);
    const result = try self.ioOk(.{ .kind = .void_val, .ty = typeck.TY_VOID });
    const offset = self.allocVarId();
    const zero = try b.constU64(0);
    const head = try b.createBlock();
    const body = try b.createBlock();
    const fail = try b.createBlock();
    const report = try b.createBlock();
    const done = try b.createBlock();
    try b.writeVar(offset, b.current_block, zero);
    try b.jump(head);
    b.switchToBlock(head);
    const pos = try b.readVar(offset, head);
    try b.branch(try b.cmp(.cmp_ult, pos, dest.len), body, done);
    b.switchToBlock(body);
    try b.sealBlock(body);
    dest.val = try b.gep(dest.val, pos, 1);
    dest.len = try b.sub(dest.len, pos);
    const base = self.tctx.derefAll(ty);
    const step = if (isTcpStream(self, base))
        try self.fdReadBuffer(try @import("../stdlib.zig").netWord(self, reader, base), dest)
    else
        try self.readFromPlace(source, ty, dest);
    const n = try b.load64(step.val, 8);
    const failed = try b.load64(step.val, 0);
    try b.writeVar(offset, b.current_block, try b.select(.u64, failed, pos, try b.add(pos, n)));
    try b.branch(try b.bitOr(failed, try b.cmp(.cmp_eq, n, zero)), fail, head);
    b.switchToBlock(fail);
    try b.sealBlock(fail);
    const code = try b.select(.u64, failed, n, try b.constU64(FnLowerer.invalid_data_code - 1));
    try b.branch(try b.cmp(.cmp_eq, code, try b.constU64(FnLowerer.interrupted_code)), head, report);
    try b.sealBlock(head);
    b.switchToBlock(report);
    try b.sealBlock(report);
    try b.store64(result.val, try b.constU64(1), 0);
    try b.store64(result.val, code, 8);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    if (reader.kind == .slice and place == null) {
        if (self.lookupLocal(try self.localPathSym(node))) |local| {
            if (local.kind == .slice_var) {
                try b.writeVar(local.slot_a, done, try b.load64(source, 0));
                try b.writeVar(local.slot_b, done, try b.load64(source, 8));
            }
        }
    }
    return result;
}

pub fn yieldAndRetry(self: *FnLowerer, retry: ssa.BlockId) !void {
    const os = self.ws.files.items(.ast)[self.file_id].cfg_env.target_os;
    if (std.mem.eql(u8, os, "macos") or std.mem.eql(u8, os, "linux")) {
        const sym = try self.out.module.internExternSym(self.gpa, "sched_yield");
        _ = try emitCall(&self.b, .{ .indirect = try self.b.externAddr(sym) }, .u64, &.{});
    }
    try self.b.jump(retry);
    try self.b.sealBlock(retry);
}
