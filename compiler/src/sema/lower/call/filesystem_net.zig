const emitCall = @import("abi.zig").emitCall;
const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;

pub fn removeDirAll(self: *FnLowerer, path: Val) !Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const rc = self.allocVarId();
    const validate = try b.createBlock();
    const inspect = try b.createBlock();
    const classify = try b.createBlock();
    const remove = try b.createBlock();
    const failed = try b.createBlock();
    const done = try b.createBlock();
    const buf = try self.emitEntryAlloca(1024, 8);
    const stat = try self.emitEntryAlloca(144, 8);
    try b.writeVar(rc, b.current_block, try b.sub(zero, try b.constU64(63))); // ENAMETOOLONG
    try b.branch(try b.cmp(.cmp_ult, path.len, try b.constU64(1024)), validate, done);
    b.switchToBlock(validate);
    try b.sealBlock(validate);
    try b.writeVar(rc, validate, try b.sub(zero, try b.constU64(22))); // EINVAL
    const nul = try b.memchr(path.val, zero, path.len);
    try b.branch(try b.cmp(.cmp_ult, nul, path.len), done, inspect);

    b.switchToBlock(inspect);
    try b.sealBlock(inspect);
    const copy = try self.out.module.internExternSym(self.gpa, "memcpy");
    _ = try emitCall(b, .{ .indirect = try b.externAddr(copy) }, .ptr, &.{ buf, path.val, path.len });
    try b.store8(try b.gep(buf, path.len, 1), zero, 0);
    const status = try b.syscall(340, &.{ buf, stat }); // Darwin lstat64
    try b.writeVar(rc, inspect, status);
    try b.branch(try b.cmp(.cmp_lt, status, zero), done, classify);

    // removefile also accepts regular files. Only recurse on directories and
    // remove a root symlink itself without visiting its target.
    b.switchToBlock(classify);
    try b.sealBlock(classify);
    const mode = try b.bitAnd(try b.load32(stat, 4), try b.constU64(0xf000));
    const directory = try b.cmp(.cmp_eq, mode, try b.constU64(0x4000));
    const link = try b.cmp(.cmp_eq, mode, try b.constU64(0xa000));
    try b.writeVar(rc, classify, try b.sub(zero, try b.constU64(20))); // ENOTDIR
    try b.branch(try b.bitOr(directory, link), remove, done);
    b.switchToBlock(remove);
    try b.sealBlock(remove);
    const flags = try b.select(.u64, directory, try b.constU64(1), zero); // REMOVEFILE_RECURSIVE
    const sym = try self.out.module.internExternSym(self.gpa, "removefile");
    const result = try emitCall(b, .{ .indirect = try b.externAddr(sym) }, .u64, &.{ buf, zero, flags });
    try b.writeVar(rc, remove, zero);
    try b.branch(try b.cmp(.cmp_ne, try self.maskToWidth(result, typeck.TY_I32), zero), failed, done);
    b.switchToBlock(failed);
    try b.sealBlock(failed);
    const errno = try self.out.module.internExternSym(self.gpa, "__error");
    const ptr = try emitCall(b, .{ .indirect = try b.externAddr(errno) }, .ptr, &.{});
    try b.writeVar(rc, failed, try b.sub(zero, try b.load32(ptr, 0)));
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    const ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, try self.tctx.internIoError(self.gpa));
    return self.fdSyscallResult(ty, try b.readVar(rc, done));
}

fn netSingleField(self: *FnLowerer, name: []const u8, field: []const u8, ty: TypeId) !TypeId {
    const sym = try self.ws.interner.intern(self.gpa, name);
    for (self.tctx.types.items(.tag), 0..) |tag, i| {
        if (tag == .struct_ty and self.tctx.structNameSym(@intCast(i)) == sym) return @intCast(i);
    }
    return self.tctx.createAnonStruct(self.gpa, sym, &.{try self.ws.interner.intern(self.gpa, field)}, &.{ty});
}

pub fn ipv4Call(self: *FnLowerer, args: []const NodeIndex) anyerror!Val {
    const slot = try self.emitEntryAlloca(4, 4);
    if (args.len == 4) {
        for (args, 0..) |arg, i| {
            const byte = try self.toScalar(try self.lowerExprWithHint(arg, typeck.TY_U8));
            try self.b.store8(slot, byte, @intCast(i));
        }
    } else {
        const octets = try self.tctx.internArray(self.gpa, typeck.TY_U8, 4);
        var bytes = try self.lowerExprWithHint(args[0], octets);
        if (bytes.ty == typeck.TY_U32)
            bytes = (try self.integerMethod(bytes, "to_be_bytes", &.{})) orelse return error.UnsupportedConstruct;
        if (bytes.ty != octets or bytes.kind != .agg_ptr) return error.UnsupportedConstruct;
        try self.b.store32(slot, try self.b.load32(bytes.val, 0), 0);
    }
    return .{ .kind = .agg_ptr, .ty = try netSingleField(self, "$net::Ipv4Addr", "ip", typeck.TY_U32), .val = slot };
}

// Keep the first errno when a prerequisite syscall failed.
fn tcpStep(self: *FnLowerer, previous: ValueId, number: u32, args: []const ValueId) !ValueId {
    const b = &self.b;
    const slot = try self.emitEntryAlloca(8, 8);
    try b.store64(slot, previous, 0);
    const run = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_le, try b.constU64(0), previous), run, done);
    b.switchToBlock(run);
    try b.sealBlock(run);
    try b.store64(slot, try b.syscall(number, args), 0);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return b.load64(slot, 0);
}

pub fn tcpCall(self: *FnLowerer, args: []const NodeIndex, listen: bool) anyerror!Val {
    const net = @import("../stdlib.zig");
    const addr = try self.loadThroughRefs(try self.lowerExpr(args[0]));
    if (net.netOwner(self, addr.ty) != .SocketAddr and net.netOwner(self, addr.ty) != .SocketAddrV4)
        return error.UnsupportedConstruct;
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const four = try b.constU64(4);
    const sa = try self.emitEntryAlloca(16, 8);
    try b.store64(sa, try b.constU64(0x0210), 0);
    try b.store64(sa, zero, 8);
    const port = if (addr.kind == .agg_ptr) try b.load32(addr.val, 4) else try b.udiv(addr.val, try b.constU64(1 << 32));
    try b.store8(sa, try b.udiv(port, try b.constU64(256)), 2);
    try b.store8(sa, port, 3);
    try b.store32(sa, try net.netWord(self, addr, addr.ty), 4);
    const ns = if (args.len == 2) try self.toScalar(try self.lowerExprWithHint(args[1], typeck.TY_DURATION)) else null;
    const valid = if (ns) |n| try b.select(.u64, try b.cmp(.cmp_eq, n, zero), try b.sub(zero, try b.constU64(22)), zero) else zero;
    // A tagged IPv6 address cannot be sent through an AF_INET socket.
    const checked = if (addr.kind == .scalar) try b.select(.u64, try b.cmp(.cmp_lt, addr.val, zero), try b.sub(zero, try b.constU64(47)), valid) else valid;
    const fd = try tcpStep(self, checked, 97, &.{ try b.constU64(2), one, zero });
    const start = if (ns != null) try tcpStep(self, fd, 92, &.{ fd, four, four }) else fd;
    var rc = try tcpStep(self, start, if (listen) 104 else 98, &.{ fd, sa, try b.constU64(16) });
    if (listen) rc = try tcpStep(self, rc, 106, &.{ fd, try b.constU64(128) });
    if (ns) |n| {
        // Nonblocking connect returns EINPROGRESS. Check SO_ERROR after POLLOUT.
        const pending = try b.cmp(.cmp_eq, rc, try b.sub(zero, try b.constU64(36)));
        const pollfd = try self.emitEntryAlloca(8, 8);
        try b.store32(pollfd, fd, 0);
        try b.store32(pollfd, four, 4);
        const ms = try b.add(one, try b.udiv(try b.sub(n, one), try b.constU64(std.time.ns_per_ms)));
        const max = try b.constU64(std.math.maxInt(i32));
        const skip = try b.sub(zero, one);
        const count = try tcpStep(self, try b.select(.u64, pending, zero, skip), 230, &.{ pollfd, one, try b.select(.u64, try b.cmp(.cmp_ult, ms, max), ms, max) });
        const ready = try b.select(.u64, try b.cmp(.cmp_eq, count, zero), try b.sub(zero, try b.constU64(60)), count);
        try b.store64(pollfd, four, 0);
        const status = try tcpStep(self, ready, 118, &.{ fd, try b.constU64(0xffff), try b.constU64(0x1007), try b.gep(pollfd, four, 1), pollfd });
        const result = try b.select(.u64, try b.cmp(.cmp_lt, status, zero), status, try b.sub(zero, try b.load32(pollfd, 4)));
        rc = try tcpStep(self, try b.select(.u64, pending, result, rc), 92, &.{ fd, four, zero });
    }
    const failed = try b.cmp(.cmp_lt, rc, zero);
    _ = try tcpStep(self, try b.select(.u64, failed, fd, try b.sub(zero, one)), 6, &.{fd});
    const socket = try netSingleField(self, if (listen) "$net::TcpListener" else "$net::TcpStream", "fd", typeck.TY_I32);
    const result_ty = try self.tctx.internResult(self.gpa, socket, try self.tctx.internIoError(self.gpa));
    return self.fdSyscallResult(result_ty, try b.select(.u64, failed, rc, fd));
}
