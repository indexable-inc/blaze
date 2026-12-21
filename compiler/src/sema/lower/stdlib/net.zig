const root = @import("../../lower.zig");
const std = root.std;
const ssa = root.ssa;
const typeck = root.typeck;
const runtime_helpers = root.runtime_helpers;
const SymId = root.SymId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const byteBufferArg = @import("io.zig").byteBufferArg;

pub fn netStruct(self: *FnLowerer, name: []const u8, fields: []const []const u8, types: []const TypeId) !TypeId {
    const sym = try self.ws.interner.intern(self.gpa, name);
    const ctx = self.tctx;
    for (ctx.structs.items(.name), 0..) |candidate, sid| {
        if (candidate != sym) continue;
        for (ctx.types.items(.tag), ctx.types.items(.a), 0..) |tag, owner, tid| {
            if (tag == .struct_ty and owner == sid) return @intCast(tid);
        }
        return error.UnsupportedConstruct;
    }
    var names: [2]SymId = undefined;
    for (fields, 0..) |field, i| names[i] = try self.ws.interner.intern(self.gpa, field);
    return ctx.createAnonStruct(self.gpa, sym, names[0..fields.len], types);
}

fn udpSocketType(self: *FnLowerer) !TypeId {
    return self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, "UdpSocket"));
}

fn socketAddrType(self: *FnLowerer) !TypeId {
    return self.tctx.internGenericParam(self.gpa, try self.ws.interner.intern(self.gpa, "SocketAddr"));
}

pub fn netSwapPort(self: *FnLowerer, port: ValueId) !ValueId {
    const b = &self.b;
    const radix = try b.constU64(256);
    return b.bitOr(try b.mul(try b.urem(port, radix), radix), try b.urem(try b.udiv(port, radix), radix));
}

fn emitFillSockaddrIn(self: *FnLowerer, addr_val: Val, sa_buf: ValueId) anyerror!ValueId {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const ty = self.tctx.derefAll(addr_val.ty);
    try b.store64(sa_buf, try b.constU64(0x0210), 0);
    try b.store64(sa_buf, zero, 8);
    try b.store64(sa_buf, zero, 16);
    try b.store64(sa_buf, zero, 24);
    if (netOwner(self, ty) == .SocketAddr or netOwner(self, ty) == .SocketAddrV4) {
        const addr = try netAddress(self, addr_val);
        const port = try netSwapPort(self, try b.load32(addr, 4));
        try b.store32(sa_buf, try b.bitOr(try b.constU64(0x0210), try b.shl(port, try b.constU64(16))), 0);
        try b.store32(sa_buf, try b.load32(addr, 0), 4);
        const value = try self.loadThroughRefs(addr_val);
        if (value.kind == .scalar) {
            const wide = try b.createBlock();
            const done = try b.createBlock();
            try b.branch(try b.lsr(value.val, try b.constU64(63)), wide, done);
            b.switchToBlock(wide);
            try b.sealBlock(wide);
            try b.store32(sa_buf, try b.bitOr(try b.constU64(0x1e1c), try b.shl(port, try b.constU64(16))), 0);
            try b.store32(sa_buf, zero, 4);
            inline for (.{ 8, 16 }) |off| try b.store64(sa_buf, try b.load64(addr, off), off);
            try b.jump(done);
            b.switchToBlock(done);
            try b.sealBlock(done);
        }
        return one;
    }

    const tuple = self.tctx.types.items(.tag)[ty] == .tuple;
    var input = addr_val;
    var tuple_port = zero;
    if (tuple) {
        if (self.tctx.types.items(.b)[ty] != 2) return error.UnsupportedConstruct;
        const host = self.tupleField(ty, 0) orelse return error.UnsupportedConstruct;
        const port = self.tupleField(ty, 1) orelse return error.UnsupportedConstruct;
        input = try self.emitLoadTyped(addr_val.val, host.offset, host.ty);
        tuple_port = (try self.emitLoadTyped(addr_val.val, port.offset, port.ty)).val;
    }
    const host_ty = self.tctx.derefAll(input.ty);
    if (tuple and isIpv4Word(self, host_ty)) {
        const port = try netSwapPort(self, tuple_port);
        try b.store32(sa_buf, try b.bitOr(try b.constU64(0x0210), try b.shl(port, try b.constU64(16))), 0);
        try b.store32(sa_buf, try netWord(self, input, host_ty), 4);
        return one;
    }
    const bytes = try self.coerceToByteSlice(input);

    return parseSockaddrBytes(self, bytes, sa_buf, tuple, tuple_port, true);
}

pub fn parseSockaddrBytes(self: *FnLowerer, bytes: Val, sa_buf: ValueId, tuple: bool, tuple_port: ValueId, comptime dual_stack: bool) !ValueId {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    // State holds the cursor, field number, current decimal value and digit count.
    const state = try self.emitEntryAlloca(32, 8);
    for (0..4) |i| try b.store64(state, zero, @intCast(i * 8));
    const head = try b.createBlock();
    const read = try b.createBlock();
    const digit = try b.createBlock();
    const separator = try b.createBlock();
    const commit = try b.createBlock();
    const finish = try b.createBlock();
    const invalid = try b.createBlock();
    const done = try b.createBlock();
    const three = try b.constU64(3);
    const four = try b.constU64(4);
    const port_max = try b.constU64(65535);
    // Bracketed IPv6 shares the decimal port parser with IPv4. Copy only
    // the host into a bounded C string for the platform numeric parser.
    if (dual_stack and !tuple) {
        const inspect = try b.createBlock();
        const scan = try b.createBlock();
        const step = try b.createBlock();
        const copy = try b.createBlock();
        const close = try b.createBlock();
        const host = try self.emitEntryAlloca(46, 1);
        try b.branch(try b.cmp(.cmp_ule, try b.constU64(6), bytes.len), inspect, head);
        b.switchToBlock(inspect);
        try b.sealBlock(inspect);
        try b.branch(try b.cmp(.cmp_eq, try b.load8(bytes.val, 0), try b.constU64('[')), scan, head);
        b.switchToBlock(scan);
        const n = try b.load64(state, 0);
        const suffix = try b.add(n, three);
        try b.branch(try b.bitAnd(try b.cmp(.cmp_ult, suffix, bytes.len), try b.cmp(.cmp_ule, n, try b.constU64(45))), step, invalid);
        b.switchToBlock(step);
        try b.sealBlock(step);
        const current = try b.gep(bytes.val, n, 1);
        const byte = try b.load8(current, 1);
        const dst = try b.gep(host, n, 1);
        try b.branch(try b.cmp(.cmp_eq, byte, try b.constU64(']')), close, copy);
        b.switchToBlock(copy);
        try b.sealBlock(copy);
        try b.store8(dst, byte, 0);
        try b.store64(state, try b.add(n, one), 0);
        try b.branch(byte, scan, invalid);
        try b.sealBlock(scan);
        b.switchToBlock(close);
        try b.sealBlock(close);
        try b.store8(dst, zero, 0);
        const sym = try self.out.module.internExternSym(self.gpa, "inet_pton");
        const rc = try b.callIndirect(try b.externAddr(sym), .u64, &.{ try b.constU64(30), host, try b.gep(sa_buf, one, 8) });
        const colon = try b.cmp(.cmp_eq, try b.load8(current, 2), try b.constU64(':'));
        try b.store32(sa_buf, try b.constU64(0x1e1c), 0);
        try b.store64(state, suffix, 0);
        try b.store64(state, four, 8);
        try b.branch(try b.bitAnd(colon, try b.cmp(.cmp_eq, rc, one)), head, invalid);
    } else {
        try b.jump(head);
    }
    b.switchToBlock(head);
    const pos = try b.load64(state, 0);
    const field = try b.load64(state, 8);
    const acc = try b.load64(state, 16);
    const count = try b.load64(state, 24);
    const nonempty = try b.cmp(.cmp_ne, count, zero);
    const next = try b.add(pos, one);
    try b.branch(try b.cmp(.cmp_ult, pos, bytes.len), read, finish);
    b.switchToBlock(read);
    try b.sealBlock(read);
    const ch = try b.load8(try b.gep(bytes.val, pos, 1), 0);
    const d = try b.sub(ch, try b.constU64('0'));
    const ten = try b.constU64(10);
    try b.branch(try b.cmp(.cmp_ult, d, ten), digit, separator);
    b.switchToBlock(digit);
    try b.sealBlock(digit);
    const value = try b.add(try b.mul(acc, ten), d);
    const is_port = try b.cmp(.cmp_eq, field, four);
    const limit = try b.select(.u64, is_port, port_max, try b.constU64(255));
    const leading_zero = try b.bitAnd(nonempty, try b.cmp(.cmp_eq, acc, zero));
    const valid_prefix = try b.bitOr(is_port, try b.cmp(.cmp_eq, leading_zero, zero));
    try b.store64(state, next, 0);
    try b.store64(state, value, 16);
    try b.store64(state, try b.add(count, one), 24);
    try b.branch(try b.bitAnd(valid_prefix, try b.cmp(.cmp_ule, value, limit)), head, invalid);
    b.switchToBlock(separator);
    try b.sealBlock(separator);
    const expected = try b.select(.u64, try b.cmp(.cmp_eq, field, three), try b.constU64(':'), try b.constU64('.'));
    const allowed = try b.bitAnd(nonempty, try b.cmp(.cmp_ult, field, if (tuple) three else four));
    try b.branch(try b.bitAnd(allowed, try b.cmp(.cmp_eq, ch, expected)), commit, invalid);
    b.switchToBlock(commit);
    try b.sealBlock(commit);
    try b.store8(try b.gep(sa_buf, field, 1), acc, 4);
    try b.store64(state, next, 0);
    try b.store64(state, try b.add(field, one), 8);
    try b.store64(state, zero, 16);
    try b.store64(state, zero, 24);
    try b.jump(head);
    try b.sealBlock(head);
    b.switchToBlock(finish);
    try b.sealBlock(finish);
    if (tuple) try b.store8(sa_buf, acc, 7);
    const port = if (tuple) tuple_port else acc;
    const swapped = try netSwapPort(self, port);
    try b.store32(sa_buf, try b.bitOr(if (dual_stack) try b.load32(sa_buf, 0) else try b.constU64(0x0210), try b.shl(swapped, try b.constU64(16))), 0);
    const complete = try b.bitAnd(nonempty, try b.cmp(.cmp_eq, field, if (tuple) three else four));
    try b.store64(state, try b.bitAnd(complete, try b.cmp(.cmp_ule, port, port_max)), 0);
    try b.jump(done);
    b.switchToBlock(invalid);
    try b.sealBlock(invalid);
    try b.store64(state, zero, 0);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return b.load64(state, 0);
}

fn netCall(self: *FnLowerer, valid: ValueId, failure: ValueId, number: u32, args: []const ValueId) !ValueId {
    const b = &self.b;
    const slot = try self.emitEntryAlloca(8, 8);
    try b.store64(slot, failure, 0);
    const run = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(valid, run, done);
    b.switchToBlock(run);
    try b.sealBlock(run);
    try b.store64(slot, try b.syscall(number, args), 0);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return b.load64(slot, 0);
}

fn netResult(self: *FnLowerer, payload: TypeId) !TypeId {
    return self.tctx.internResult(self.gpa, payload, try self.tctx.internIoError(self.gpa));
}

pub fn udpBind(self: *FnLowerer, args: []const NodeIndex) anyerror!Val {
    if (args.len != 1) return error.UnsupportedConstruct;
    const b = &self.b;
    const sa = try self.emitEntryAlloca(32, 8);
    const valid = try emitFillSockaddrIn(self, try self.lowerExpr(args[0]), sa);
    const zero = try b.constU64(0);
    const two = try b.constU64(2);
    const fd = try netCall(self, valid, try b.sub(zero, try b.constU64(22)), 97, &.{ try b.load8(sa, 1), two, zero });
    const opened = try b.cmp(.cmp_le, zero, fd);
    const rc = try netCall(self, opened, fd, 104, &.{ fd, sa, try b.load8(sa, 0) });
    const failed = try b.cmp(.cmp_lt, rc, zero);
    _ = try netCall(self, try b.bitAnd(opened, failed), zero, 6, &.{fd});
    return self.fdSyscallResult(try netResult(self, try udpSocketType(self)), try b.select(.u64, failed, rc, fd));
}

const NetOwner = enum { SocketAddr, SocketAddrV4, UdpSocket, TcpStream, TcpListener, Ipv4Addr, IpAddr, Ipv6Addr };

pub fn netOwner(self: *FnLowerer, ty: TypeId) ?NetOwner {
    if (ty >= self.tctx.types.len) return null;
    if (self.tctx.types.items(.tag)[ty] == .generic_param) {
        const sym: SymId = @fromBackingInt(@intCast(self.tctx.types.items(.a)[ty]));
        return std.meta.stringToEnum(NetOwner, self.ws.interner.get(sym));
    }
    const name = self.ws.interner.get(self.tctx.structNameSym(ty) orelse return null);
    const prefix = "$net::";
    if (!std.mem.startsWith(u8, name, prefix)) return null;
    return std.meta.stringToEnum(NetOwner, name[prefix.len..]);
}

// Keep the generic SocketAddr ABI one word wide. IPv4 stores network
// octets and port directly. Bit 63 tags a pointer to an immutable IPv6
// record with the same port offset followed by its sixteen network bytes.
fn packSocketV6(self: *FnLowerer, ip: ValueId, port: ValueId) !ValueId {
    const b = &self.b;
    const ptr = try b.call(try self.helper(.box_alloc), .ptr, &.{try b.constU64(24)});
    try b.store64(ptr, try b.shl(port, try b.constU64(32)), 0);
    try b.store64(ptr, try b.load64(ip, 0), 8);
    try b.store64(ptr, try b.load64(ip, 8), 16);
    return b.bitOr(ptr, try b.constU64(1 << 63));
}

pub fn socketFromPair(self: *FnLowerer, host: NodeIndex, service: NodeIndex) anyerror!Val {
    const octets = try self.tctx.internArray(self.gpa, typeck.TY_U8, 4);
    const ip = try self.lowerExprWithHint(host, octets);
    const port = try self.toScalar(try self.lowerExprWithHint(service, typeck.TY_U16));
    const ty = try socketAddrType(self);
    const b = &self.b;
    if (netOwner(self, ip.ty) == .Ipv6Addr or ip.ty == try self.tctx.internArray(self.gpa, typeck.TY_U8, 16)) {
        if (ip.kind != .agg_ptr) return error.UnsupportedConstruct;
        return .{ .kind = .scalar, .ty = ty, .val = try packSocketV6(self, ip.val, port) };
    }
    if (ip.ty != octets and !isIpv4Word(self, ip.ty)) return error.UnsupportedConstruct;
    const high = try b.shl(try b.bitAnd(port, try b.constU64(65535)), try b.constU64(32));
    return .{ .kind = .scalar, .ty = ty, .val = try b.bitOr(try netWord(self, ip, ip.ty), high) };
}

pub fn socketEqual(self: *FnLowerer, left: Val, right: Val) !ValueId {
    const b = &self.b;
    const lhs = try self.loadThroughRefs(left);
    const rhs = try self.loadThroughRefs(right);
    if (lhs.kind != .scalar or rhs.kind != .scalar) return error.UnsupportedConstruct;
    const same = self.allocVarId();
    try b.writeVar(same, b.current_block, try b.cmp(.cmp_eq, lhs.val, rhs.val));
    const wide = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.lsr(try b.bitAnd(lhs.val, rhs.val), try b.constU64(63)), wide, done);
    b.switchToBlock(wide);
    try b.sealBlock(wide);
    const mask = try b.constU64(0x7fff_ffff_ffff_ffff);
    const a = try b.bitAnd(lhs.val, mask);
    const c = try b.bitAnd(rhs.val, mask);
    var equal = try b.cmp(.cmp_eq, try b.load64(a, 0), try b.load64(c, 0));
    inline for (.{ 8, 16 }) |off| equal = try b.bitAnd(equal, try b.cmp(.cmp_eq, try b.load64(a, off), try b.load64(c, off)));
    try b.writeVar(same, wide, equal);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return b.readVar(same, done);
}

fn netAddress(self: *FnLowerer, recv: Val) !ValueId {
    const addr = try self.loadThroughRefs(recv);
    if (addr.kind == .agg_ptr) return addr.val;
    const slot = try self.emitEntryAlloca(8, 8);
    const b = &self.b;
    try b.store64(slot, addr.val, 0);
    const wide = try b.lsr(addr.val, try b.constU64(63));
    return b.select(.u64, wide, try b.bitAnd(addr.val, try b.constU64(0x7fff_ffff_ffff_ffff)), slot);
}

pub fn netWord(self: *FnLowerer, recv: Val, base: TypeId) !ValueId {
    var v = recv;
    while (v.kind == .scalar and v.ty != base) {
        const inner = self.tctx.derefType(v.ty);
        if (inner == base) return if (netOwner(self, base) == .IpAddr) self.b.load64(v.val, 0) else self.b.load32(v.val, 0);
        v = try self.emitLoadTyped(v.val, 0, inner);
    }
    if (v.kind == .agg_ptr) return self.b.load32(v.val, 0);
    return v.val;
}

fn shutdownMode(self: *FnLowerer, arg: NodeIndex) anyerror!ValueId {
    const a = self.ast();
    if (a.nodes.items(.tag)[arg] == .expr_path) {
        const path = self.collectPathSegments(a.nodes.items(.lhs)[arg], a.nodes.items(.rhs)[arg]);
        if (path.len >= 2 and std.mem.eql(u8, self.tokSlice(path.toks[path.len - 2]), "Shutdown")) {
            inline for (.{ "Read", "Write", "Both" }, 0..) |variant, mode| {
                if (std.mem.eql(u8, self.tokSlice(path.toks[path.len - 1]), variant)) return self.b.constU64(mode);
            }
        }
    }
    return self.toScalar(try self.lowerExpr(arg));
}

fn isIpv4Word(self: *FnLowerer, ty: TypeId) bool {
    const owner = netOwner(self, ty);
    return ty == typeck.TY_U32 or owner == .Ipv4Addr or owner == .IpAddr;
}

fn ipv4Predicate(b: *ssa.SsaBuilder, ip: ValueId, name: []const u8) !?Val {
    const zero = try b.constU64(0);
    if (std.mem.eql(u8, name, "is_unspecified"))
        return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.cmp_eq, try b.bitAnd(ip, try b.constU64(0xFFFF_FFFF)), zero) };
    if (std.mem.eql(u8, name, "is_loopback"))
        return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.cmp_eq, try b.bitAnd(ip, try b.constU64(0xFF)), try b.constU64(127)) };
    if (std.mem.eql(u8, name, "is_multicast"))
        return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.cmp_eq, try b.bitAnd(ip, try b.constU64(0xF0)), try b.constU64(0xE0)) };
    return null;
}

// The socket representation is IPv4-only. Fold its family test before
// lowering the branches so the unreachable IPv6 aggregate never joins a u32.
fn socketIpArgument(self: *FnLowerer, node: NodeIndex) anyerror!Val {
    const a = self.ast();
    const tags = a.nodes.items(.tag);
    const lhs = a.nodes.items(.lhs);
    const rhs = a.nodes.items(.rhs);
    var value = node;
    if (tags[node] == .expr_if) {
        const parts = a.extra_data.items[lhs[node]..rhs[node]];
        const cond = parts[0];
        if (tags[cond] == .expr_method_call and a.methodCallArgs(cond).len == 0 and
            std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[cond]), "is_ipv4"))
        {
            if (self.lookupLocal(try self.localPathSym(lhs[cond]))) |local| {
                const owner = netOwner(self, self.tctx.derefAll(local.ty));
                if (owner == .SocketAddr or owner == .SocketAddrV4) value = parts[1];
            }
        }
    }
    if (tags[value] == .expr_block and rhs[value] == lhs[value] + 1) {
        const stmt = a.extra_data.items[lhs[value]];
        if (tags[stmt] == .stmt_expr) value = lhs[stmt];
    }
    if (tags[value] == .expr_method_call and a.methodCallArgs(value).len == 0 and
        std.mem.eql(u8, self.tokSlice(a.nodes.items(.main_tok)[value]), "into") and tags[lhs[value]] == .expr_path)
    {
        const path = self.collectPathSegments(lhs[lhs[value]], rhs[lhs[value]]);
        if (path.len >= 2 and std.mem.eql(u8, self.tokSlice(path.toks[path.len - 2]), "Ipv4Addr") and
            std.mem.eql(u8, self.tokSlice(path.toks[path.len - 1]), "LOCALHOST"))
            return .{ .kind = .scalar, .ty = typeck.TY_U32, .val = try self.b.constU64(0x0100007f) };
    }
    return self.lowerExprWithHint(value, typeck.TY_U32);
}

pub fn netMethod(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const ty = self.tctx.derefAll(recv.ty);
    const b = &self.b;
    if (isIpv4Word(self, ty) and args.len == 0) {
        const raw = try netWord(self, recv, ty);
        if (std.mem.eql(u8, name, "to_ipv6_mapped")) {
            const slot = try self.emitEntryAlloca(16, 8);
            try b.store64(slot, try b.constU64(0), 0);
            try b.store32(slot, try b.constU64(0xffff0000), 8);
            try b.store32(slot, raw, 12);
            return Val{ .kind = .agg_ptr, .ty = try self.tctx.internIpv6Addr(self.gpa, self.ws), .val = slot };
        }
        if (std.mem.eql(u8, name, "octets")) {
            const slot = try self.emitEntryAlloca(4, 4);
            try b.store32(slot, raw, 0);
            return Val{ .kind = .agg_ptr, .ty = try self.tctx.internArray(self.gpa, typeck.TY_U8, 4), .val = slot };
        }
        if (try ipv4Predicate(b, raw, name)) |pred| {
            if (netOwner(self, ty) != .IpAddr) return pred;
            const v6 = try b.cmp(.cmp_ult, try b.constU64((1 << 63) - 1), raw);
            const addr = try b.bitAnd(raw, try b.constU64((1 << 63) - 1));
            const empty = try self.emitEntryAlloca(16, 8);
            const zero = try b.constU64(0);
            try b.store64(empty, zero, 0);
            try b.store64(empty, zero, 8);
            const ptr = try b.select(.ptr, v6, addr, empty);
            const first = try b.load64(ptr, 0);
            const matches = if (std.mem.eql(u8, name, "is_multicast"))
                try b.cmp(.cmp_eq, try b.bitAnd(first, try b.constU64(255)), try b.constU64(255))
            else blk: {
                const end = try b.constU64(if (std.mem.eql(u8, name, "is_loopback")) 1 << 56 else 0);
                break :blk try b.bitAnd(try b.cmp(.cmp_eq, first, zero), try b.cmp(.cmp_eq, try b.load64(ptr, 8), end));
            };
            return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.select(.u64, v6, matches, pred.val) };
        }
        return null;
    }
    const owner = netOwner(self, ty) orelse return null;
    if (owner == .Ipv6Addr and args.len == 0) {
        const addr = try self.loadThroughRefs(recv);
        if (addr.kind != .agg_ptr or self.tctx.layoutOf(ty).size != 16) return error.UnsupportedConstruct;
        const first = try b.load64(addr.val, 0);
        const last = try b.load64(addr.val, 8);
        if (std.mem.eql(u8, name, "octets")) {
            const slot = try self.emitEntryAlloca(16, 8);
            try b.store64(slot, first, 0);
            try b.store64(slot, last, 8);
            return Val{ .kind = .agg_ptr, .ty = try self.tctx.internArray(self.gpa, typeck.TY_U8, 16), .val = slot };
        }
        const loopback = std.mem.eql(u8, name, "is_loopback");
        if (!loopback and !std.mem.eql(u8, name, "is_unspecified")) return null;
        // ::1 has a single one in the final network-order byte.
        const expected = try b.constU64(if (loopback) 0x0100_0000_0000_0000 else 0);
        const high_ok = try b.cmp(.cmp_eq, first, try b.constU64(0));
        return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.bitAnd(high_ok, try b.cmp(.cmp_eq, last, expected)) };
    }
    const socket_addr = owner == .SocketAddr or owner == .SocketAddrV4;
    if (socket_addr and args.len == 1) {
        const port = std.mem.eql(u8, name, "set_port");
        if (!port and !std.mem.eql(u8, name, "set_ip")) return null;
        if (recv.ty != ty) {
            if (self.tctx.types.items(.tag)[recv.ty] != .ref_mut or self.tctx.derefType(recv.ty) != ty) return error.UnsupportedConstruct;
        } else if (recv.kind != .agg_ptr) return error.UnsupportedConstruct;
        if (port) {
            const value = try self.lowerExprWithHint(args[0], typeck.TY_U16);
            try self.emitStoreTyped(recv.val, 4, typeck.TY_U16, value);
        } else {
            const ip = try socketIpArgument(self, args[0]);
            const base = self.tctx.derefAll(ip.ty);
            if (!isIpv4Word(self, base)) return error.UnsupportedConstruct;
            try b.store32(recv.val, try netWord(self, ip, base), 0);
        }
        return Val{ .kind = .void_val, .ty = typeck.TY_VOID };
    }
    if (args.len == 0 and socket_addr) {
        const addr = try netAddress(self, recv);
        if (std.mem.eql(u8, name, "port")) return Val{ .kind = .scalar, .ty = typeck.TY_U16, .val = try b.bitAnd(try b.load32(addr, 4), try b.constU64(65535)) };
        if (std.mem.eql(u8, name, "ip")) return try self.emitLoadTyped(addr, 0, typeck.TY_U32);
        const ipv4 = std.mem.eql(u8, name, "is_ipv4");
        if (ipv4 or std.mem.eql(u8, name, "is_ipv6")) {
            const value = try self.loadThroughRefs(recv);
            const wide = if (value.kind == .scalar) try b.lsr(value.val, try b.constU64(63)) else try b.constU64(0);
            return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try b.cmp(.cmp_eq, wide, try b.constU64(@intFromBool(!ipv4))) };
        }
        return null;
    }
    if (owner != .UdpSocket and owner != .TcpStream and owner != .TcpListener) return null;
    const fd = try netWord(self, recv, ty);
    const zero = try b.constU64(0);
    const size = try b.constU64(28);
    if (args.len == 0 and std.mem.eql(u8, name, "try_clone")) {
        const socket = if (owner == .UdpSocket) try udpSocketType(self) else try netStruct(self, if (owner == .TcpListener) "$net::TcpListener" else "$net::TcpStream", &.{"fd"}, &.{typeck.TY_I32});
        return try self.fdSyscallResult(try netResult(self, socket), try runtime_helpers.cloneFd(b, fd));
    }
    if (args.len == 1 and owner == .UdpSocket and std.mem.eql(u8, name, "connect")) {
        const sa = try self.emitEntryAlloca(32, 8);
        const valid = try emitFillSockaddrIn(self, try self.lowerExpr(args[0]), sa);
        const rc = try netCall(self, valid, try b.sub(zero, try b.constU64(22)), 98, &.{ fd, sa, try b.load8(sa, 0) });
        return try self.fdSyscallResult(try netResult(self, typeck.TY_VOID), rc);
    }
    if (args.len == 1 and owner == .TcpStream and std.mem.eql(u8, name, "shutdown")) {
        const rc = try b.syscall(134, &.{ fd, try shutdownMode(self, args[0]) });
        return try self.fdSyscallResult(try netResult(self, typeck.TY_VOID), rc);
    }
    if (args.len == 1 and owner == .TcpStream and std.mem.eql(u8, name, "set_nodelay")) {
        const on = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_BOOL));
        const opt = try self.emitEntryAlloca(4, 4);
        try b.store32(opt, try b.select(.u64, on, try b.constU64(1), zero), 0);
        const rc = try b.syscall(105, &.{ fd, try b.constU64(6), try b.constU64(1), opt, try b.constU64(4) });
        return try self.fdSyscallResult(try netResult(self, typeck.TY_VOID), rc);
    }
    const accept = owner == .TcpListener and args.len == 0 and std.mem.eql(u8, name, "accept");
    const local_addr = args.len == 0 and std.mem.eql(u8, name, "local_addr");
    if (owner == .TcpListener and !accept and !local_addr and !std.mem.eql(u8, name, "set_nonblocking")) return null;
    if (args.len == 1 and (std.mem.eql(u8, name, "recv") or std.mem.eql(u8, name, "peek"))) {
        const dst = try self.readDestination(args[0], false);
        const flags = if (std.mem.eql(u8, name, "peek")) try b.constU64(2) else zero;
        const n = try b.syscall(29, &.{ fd, dst.val, dst.len, flags, zero, zero });
        return try self.fdSyscallResult(try netResult(self, typeck.TY_USIZE), n);
    }
    const connected = args.len == 1 and std.mem.eql(u8, name, "send");
    if (connected or (args.len == 2 and std.mem.eql(u8, name, "send_to"))) {
        const buf = try byteBufferArg(self, args[0], false);
        if (connected) {
            const n = try b.syscall(133, &.{ fd, buf.val, buf.len, zero, zero, zero });
            return try self.fdSyscallResult(try netResult(self, typeck.TY_USIZE), n);
        }
        const sa = try self.emitEntryAlloca(32, 8);
        const valid = try emitFillSockaddrIn(self, try self.lowerExpr(args[1]), sa);
        const n = try netCall(self, valid, try b.sub(zero, try b.constU64(22)), 133, &.{ fd, buf.val, buf.len, zero, sa, try b.load8(sa, 0) });
        return try self.fdSyscallResult(try netResult(self, typeck.TY_USIZE), n);
    }
    const peek = std.mem.eql(u8, name, "peek_from");
    const receive = owner == .UdpSocket and args.len == 1 and (peek or std.mem.eql(u8, name, "recv_from"));
    if (receive or accept or local_addr) {
        const sa = try self.emitEntryAlloca(32, 8);
        const len = try self.emitEntryAlloca(4, 4);
        try b.store32(len, size, 0);
        const n = if (receive) blk: {
            const dst = try self.readDestination(args[0], false);
            break :blk try b.syscall(29, &.{ fd, dst.val, dst.len, if (peek) try b.constU64(2) else zero, sa, len });
        } else try b.syscall(if (accept) 30 else 32, &.{ fd, sa, len });
        const addr = try socketAddrType(self);
        const first = if (accept) try netStruct(self, "$net::TcpStream", &.{"fd"}, &.{typeck.TY_I32}) else typeck.TY_USIZE;
        const payload = if (local_addr) addr else try self.tctx.internTuple(self.gpa, &.{ first, addr });
        const addr_offset: u32 = if (local_addr) 8 else 8 + (self.tupleField(payload, 1) orelse return error.UnsupportedConstruct).offset;
        const slot = try self.emitEntryAlloca(if (local_addr) 16 else 24, 8);
        const failed = try b.cmp(.cmp_lt, n, zero);
        try b.store64(slot, failed, 0);
        try b.store64(slot, try b.sub(zero, n), 8);
        const success = try b.createBlock();
        const done = try b.createBlock();
        try b.branch(failed, done, success);
        b.switchToBlock(success);
        try b.sealBlock(success);
        if (receive) try b.store64(slot, n, 8);
        if (accept) try b.store32(slot, n, 8);
        try b.store32(slot, try b.load32(sa, 4), addr_offset);
        const port = try b.udiv(try b.load32(sa, 0), try b.constU64(65536));
        const host_port = try netSwapPort(self, port);
        try b.store32(slot, host_port, addr_offset + 4);
        const wide = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, try b.load8(sa, 1), try b.constU64(30)), wide, done);
        b.switchToBlock(wide);
        try b.sealBlock(wide);
        const ip = try b.gep(sa, try b.constU64(8), 1);
        try b.store64(slot, try packSocketV6(self, ip, host_port), addr_offset);
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return Val{ .kind = .agg_ptr, .ty = try netResult(self, payload), .val = slot };
    }
    if (args.len != 1) return null;
    if (std.mem.eql(u8, name, "set_nonblocking")) {
        const on = try self.toScalar(try self.lowerExprWithHint(args[0], typeck.TY_BOOL));
        const flags = try b.syscall(92, &.{ fd, try b.constU64(3), zero });
        const mask = try b.constU64(4);
        const updated = try b.select(.u64, on, try b.bitOr(flags, mask), try b.bitAnd(flags, try b.constU64(~@as(u64, 4))));
        const rc = try netCall(self, try b.cmp(.cmp_le, zero, flags), flags, 92, &.{ fd, mask, updated });
        return try self.fdSyscallResult(try netResult(self, typeck.TY_VOID), rc);
    }
    const read = std.mem.eql(u8, name, "set_read_timeout");
    if (!read and !std.mem.eql(u8, name, "set_write_timeout")) return null;
    const opt = try self.lowerExprWithHint(args[0], try self.tctx.internOption(self.gpa, typeck.TY_DURATION));
    const some = try b.load64(opt.val, 0);
    const ns = try b.select(.u64, some, try b.load64(opt.val, 8), zero);
    const second = try b.constU64(std.time.ns_per_s);
    const tv = try self.emitEntryAlloca(16, 8);
    try b.store64(tv, try b.udiv(ns, second), 0);
    const us = try b.udiv(try b.urem(ns, second), try b.constU64(1000));
    const tiny = try b.bitAnd(some, try b.cmp(.cmp_ult, ns, try b.constU64(1000)));
    try b.store64(tv, try b.select(.u64, tiny, try b.constU64(1), us), 8);
    const invalid = try b.bitAnd(some, try b.cmp(.cmp_eq, ns, zero));
    const rc = try netCall(self, try b.cmp(.cmp_eq, invalid, zero), try b.sub(zero, try b.constU64(22)), 105, &.{ fd, try b.constU64(0xffff), try b.constU64(if (read) 0x1006 else 0x1005), tv, try b.constU64(16) });
    return try self.fdSyscallResult(try netResult(self, typeck.TY_VOID), rc);
}
