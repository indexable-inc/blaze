const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const VarId = root.VarId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const KeyOrder = FnLowerer.KeyOrder;

pub fn pathBufType(self: *FnLowerer) !TypeId {
    return self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "PathBuf"));
}

// Unix absolute is lexical. Only the relative branch queries the filesystem.
pub fn absolutePath(self: *FnLowerer, input: Val) anyerror!Val {
    const path = try self.borrowedPath(try self.loadThroughRefs(input));
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const two = try b.constU64(2);
    const slash = try b.constU64('/');
    const buf_ty = try self.pathBufType();
    const ty = try self.tctx.internResult(self.gpa, buf_ty, try self.tctx.internIoError(self.gpa));
    const layout = self.tctx.layoutOf(ty);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const buf = Val{ .kind = .agg_ptr, .ty = buf_ty, .val = try b.gep(slot, try b.constU64(8), 1) };
    const empty = try b.createBlock();
    const inspect = try b.createBlock();
    const rooted = try b.createBlock();
    const relative = try b.createBlock();
    const scan = try b.createBlock();
    const component = try b.createBlock();
    const append = try b.createBlock();
    const tail = try b.createBlock();
    const trailing = try b.createBlock();
    const done = try b.createBlock();
    const cursor = self.allocVarId();
    try b.branch(try b.cmp(.cmp_eq, path.len, zero), empty, inspect);
    b.switchToBlock(empty);
    try b.sealBlock(empty);
    try b.store64(slot, one, 0);
    try b.store64(slot, try b.constU64(22), 8); // EINVAL
    try b.jump(done);
    b.switchToBlock(inspect);
    try b.sealBlock(inspect);
    try b.branch(try b.cmp(.cmp_eq, try b.load8(path.val, 0), slash), rooted, relative);
    b.switchToBlock(relative);
    try b.sealBlock(relative);
    const cwd = try self.literalBytes(".", typeck.TY_SLICE_U8);
    _ = try b.call(try self.helper(.fs_canonicalize), .void, &.{ slot, cwd.val, cwd.len });
    try b.writeVar(cursor, relative, zero);
    try b.branch(try b.cmp(.cmp_eq, try b.load64(slot, 0), zero), scan, done);
    b.switchToBlock(rooted);
    try b.sealBlock(rooted);
    // POSIX preserves exactly two leading slashes. Clamp short reads to byte zero.
    const has_second = try b.cmp(.cmp_ult, one, path.len);
    const has_third = try b.cmp(.cmp_ult, two, path.len);
    const second = try b.load8(try b.gep(path.val, try b.select(.u64, has_second, one, zero), 1), 0);
    const third = try b.load8(try b.gep(path.val, try b.select(.u64, has_third, two, zero), 1), 0);
    const double = try b.bitAnd(has_second, try b.cmp(.cmp_eq, second, slash));
    const triple = try b.bitAnd(has_third, try b.cmp(.cmp_eq, third, slash));
    const root_len = try b.select(.u64, try b.bitAnd(double, try b.cmp(.cmp_eq, triple, zero)), two, one);
    inline for (.{ 0, 8, 16, 24 }) |off| try b.store64(slot, zero, off);
    try self.extendVec(buf, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = path.val, .len = root_len });
    try b.writeVar(cursor, b.current_block, root_len);
    try b.jump(scan);
    b.switchToBlock(scan);
    const part = try self.nextPathPart(path, cursor, false);
    try b.branch(try b.cmp(.cmp_eq, part.len, zero), tail, component);
    b.switchToBlock(component);
    try b.sealBlock(component);
    // Components retains an initial dot. Drop it here but keep every "..".
    const dot = try b.cmp(.cmp_eq, try b.load8(part.val, 0), try b.constU64('.'));
    try b.branch(try b.bitAnd(dot, try b.cmp(.cmp_eq, part.len, one)), scan, append);
    b.switchToBlock(append);
    try b.sealBlock(append);
    try self.pathPush(buf, part);
    try b.jump(scan);
    try b.sealBlock(scan);
    b.switchToBlock(tail);
    try b.sealBlock(tail);
    const last = try b.gep(path.val, try b.sub(path.len, one), 1);
    try b.branch(try b.cmp(.cmp_eq, try b.load8(last, 0), slash), trailing, done);
    b.switchToBlock(trailing);
    try b.sealBlock(trailing);
    try self.pathPush(buf, .{ .kind = .slice, .ty = typeck.TY_SLICE_U8, .val = path.val, .len = zero });
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .agg_ptr, .ty = ty, .val = slot };
}

pub fn pathPush(self: *FnLowerer, dest: Val, other: Val) !void {
    const part = try self.coerceToByteSlice(other);
    const zero = try self.b.constU64(0);
    const one = try self.b.constU64(1);
    const slash = try self.b.constU64('/');
    const first = try self.b.createBlock();
    const replace = try self.b.createBlock();
    const relative = try self.b.createBlock();
    const last = try self.b.createBlock();
    const add_sep = try self.b.createBlock();
    const append = try self.b.createBlock();
    try self.b.branch(try self.b.cmp(.cmp_eq, part.len, zero), relative, first);
    self.b.switchToBlock(first);
    try self.b.sealBlock(first);
    try self.b.branch(try self.b.cmp(.cmp_eq, try self.b.load8(part.val, 0), slash), replace, relative);
    self.b.switchToBlock(replace);
    try self.b.sealBlock(replace);
    try self.b.store64(dest.val, zero, 8);
    try self.b.jump(append);
    self.b.switchToBlock(relative);
    try self.b.sealBlock(relative);
    const len = try self.b.load64(dest.val, 8);
    try self.b.branch(try self.b.cmp(.cmp_eq, len, zero), append, last);
    self.b.switchToBlock(last);
    try self.b.sealBlock(last);
    const end = try self.b.gep(try self.b.load64(dest.val, 0), try self.b.sub(len, one), 1);
    try self.b.branch(try self.b.cmp(.cmp_eq, try self.b.load8(end, 0), slash), append, add_sep);
    self.b.switchToBlock(add_sep);
    try self.b.sealBlock(add_sep);
    try self.pushVec(dest, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = slash });
    try self.b.jump(append);
    self.b.switchToBlock(append);
    try self.b.sealBlock(append);
    try self.extendVec(dest, part);
}

pub fn pathComponent(self: *FnLowerer, path: Val, name: []const u8, owner: ValueId) !Val {
    const zero = try self.b.constU64(0);
    const one = try self.b.constU64(1);
    const cursor = self.allocVarId();
    try self.b.writeVar(cursor, self.b.current_block, path.len);
    const part = try self.nextPathPart(path, cursor, true);
    var start = try self.b.readVar(cursor, self.b.current_block);
    const base_len = part.len;
    var end = try self.b.add(start, base_len);
    const slash = try self.b.memchr(part.val, try self.b.constU64('/'), base_len);
    const present = try self.b.bitAnd(try self.b.cmp(.cmp_ne, base_len, zero), try self.b.cmp(.cmp_ne, slash, zero));
    if (std.mem.eql(u8, name, "pop") or std.mem.eql(u8, name, "parent")) {
        const prev = try self.nextPathPart(path, cursor, true);
        const parent = try self.b.add(try self.b.readVar(cursor, self.b.current_block), prev.len);
        if (std.mem.eql(u8, name, "pop")) {
            try self.b.store64(owner, try self.b.select(.u64, present, parent, path.len), 8);
            return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = present };
        }
        const result = try self.emitOptionSome(.{ .kind = .slice, .ty = path.ty, .val = path.val, .len = parent }, typeck.TY_ERROR);
        try self.b.store64(result.val, present, 0);
        return result;
    }
    // Neither "." nor ".." names a file. Only inspect the first two bytes.
    const two = try self.b.constU64(2);
    const short = try self.b.cmp(.cmp_ult, base_len, try self.b.constU64(3));
    const prefix = try self.b.select(.u64, short, base_len, two);
    const base = try self.b.gep(path.val, start, 1);
    const dots = try self.b.call(try self.helper(.memchr_count), .u64, &.{ base, try self.b.constU64('.'), prefix });
    var has = try self.b.bitAnd(present, try self.b.cmp(.cmp_ne, dots, base_len));
    const extension = std.mem.eql(u8, name, "extension");
    if (extension or std.mem.eql(u8, name, "file_stem")) {
        const reverse = try self.helper(.memrchr);
        const dot = try self.b.call(reverse, .u64, &.{ path.val, try self.b.constU64('.'), end });
        const valid = try self.b.bitAnd(try self.b.cmp(.cmp_ult, start, dot), try self.b.cmp(.cmp_ult, dot, end));
        if (extension) {
            has = try self.b.bitAnd(has, valid);
            start = try self.b.add(dot, one);
        } else end = try self.b.select(.u64, valid, dot, end);
    }
    const ptr = try self.b.gep(path.val, start, 1);
    const len = try self.b.sub(end, start);
    const opt = try self.emitOptionSome(.{ .kind = .slice, .ty = path.ty, .val = ptr, .len = len }, typeck.TY_ERROR);
    try self.b.store64(opt.val, has, 0);
    return opt;
}

pub fn replacePathPart(self: *FnLowerer, dest: Val, arg: Val, extension: bool) !void {
    const path = try self.borrowedPath(dest);
    const part = try self.pathComponent(path, if (extension) "file_stem" else "file_name", dest.val);
    const zero = try self.b.constU64(0);
    const change = try self.b.createBlock();
    const done = try self.b.createBlock();
    try self.b.branch(try self.b.load64(part.val, 0), change, done);
    self.b.switchToBlock(change);
    try self.b.sealBlock(change);
    if (extension) {
        const slash = try self.b.memchr(arg.val, try self.b.constU64('/'), arg.len);
        const invalid = try self.b.createBlock();
        const valid = try self.b.createBlock();
        try self.b.branch(try self.b.cmp(.cmp_ult, slash, arg.len), invalid, valid);
        self.b.switchToBlock(invalid);
        try self.b.sealBlock(invalid);
        try self.emitTrap(101);
        self.b.switchToBlock(valid);
        try self.b.sealBlock(valid);
        const offset = try self.b.sub(try self.b.load64(part.val, 8), path.val);
        try self.b.store64(dest.val, try self.b.add(offset, try self.b.load64(part.val, 16)), 8);
        const append = try self.b.createBlock();
        try self.b.branch(try self.b.cmp(.cmp_eq, arg.len, zero), done, append);
        self.b.switchToBlock(append);
        try self.b.sealBlock(append);
        try self.pushVec(dest, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = try self.b.constU64('.') });
        try self.extendVec(dest, arg);
    } else {
        _ = try self.pathComponent(path, "pop", dest.val);
    }
    try self.b.jump(done);
    self.b.switchToBlock(done);
    try self.b.sealBlock(done);
    if (!extension) try self.pathPush(dest, arg);
}

pub fn isBorrowedPathConstructor(owner: []const u8, name: []const u8) bool {
    if (std.mem.eql(u8, owner, "OsStr")) return std.mem.eql(u8, name, "from_bytes") or std.mem.eql(u8, name, "new");
    return std.mem.eql(u8, owner, "Path") and std.mem.eql(u8, name, "new");
}

pub fn borrowedConstructor(self: *FnLowerer, owner: []const u8, input: Val) !Val {
    var view = try self.borrowedPath(input);
    if (std.mem.eql(u8, owner, "OsStr")) view.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
    return view;
}

pub fn borrowedPath(self: *FnLowerer, input: Val) !Val {
    var view = try self.coerceToByteSlice(input);
    view.ty = try self.tctx.internPathRef(self.gpa, false);
    return view;
}

// Empty means exhausted. Keep the root and leading dot but skip interior dots.
pub fn nextPathPart(self: *FnLowerer, path: Val, cursor: VarId, reverse: bool) !Val {
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const slash = try b.constU64('/');
    const scan = try b.createBlock();
    const inspect = try b.createBlock();
    const done = try b.createBlock();
    const pos = self.allocVarId();
    const size = self.allocVarId();
    try b.jump(scan);
    b.switchToBlock(scan);
    const i = try b.readVar(cursor, scan);
    try b.writeVar(pos, scan, i);
    try b.writeVar(size, scan, zero);
    try b.branch(try b.cmp(.cmp_eq, i, if (reverse) zero else path.len), done, inspect);
    b.switchToBlock(inspect);
    try b.sealBlock(inspect);
    const edge = if (reverse) try b.sub(i, one) else i;
    const ptr = try b.gep(path.val, edge, 1);
    const byte = try b.load8(ptr, 0);
    const separator = try b.cmp(.cmp_eq, byte, slash);
    var start = i;
    var end = i;
    if (reverse) {
        const prev = try b.call(try self.helper(.memrchr), .u64, &.{ path.val, slash, edge });
        start = try b.select(.u64, separator, edge, try b.add(prev, one));
    } else {
        const remaining = try b.sub(path.len, i);
        const offset = try b.memchr(ptr, slash, remaining);
        const len = try b.select(.u64, try b.cmp(.cmp_ult, offset, remaining), offset, remaining);
        end = try b.add(i, try b.select(.u64, separator, one, len));
    }
    const length = try b.sub(end, start);
    const dot = try b.bitAnd(try b.cmp(.cmp_eq, byte, try b.constU64('.')), try b.cmp(.cmp_eq, length, one));
    const skip = try b.bitAnd(try b.cmp(.cmp_ne, start, zero), try b.bitOr(separator, dot));
    try b.writeVar(pos, b.current_block, start);
    try b.writeVar(size, b.current_block, length);
    try b.writeVar(cursor, b.current_block, if (reverse) start else end);
    try b.branch(skip, scan, done);
    try b.sealBlock(scan);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .kind = .slice, .ty = path.ty, .val = try b.gep(path.val, try b.readVar(pos, done), 1), .len = try b.readVar(size, done) };
}

pub fn pathPartRank(self: *FnLowerer, part: Val) !ValueId {
    const b = &self.b;
    // Both callers branch on exhaustion first. Only the root component
    // starts with '/', and a second byte is needed only for "..".
    const one = try b.constU64(1);
    const two = try b.constU64(2);
    const dot = try b.constU64('.');
    const first = try b.load8(part.val, 0);
    const pair = try b.cmp(.cmp_eq, part.len, two);
    const last = try b.load8(try b.gep(part.val, pair, 1), 0);
    const parent = try b.bitAnd(pair, try b.cmp(.cmp_eq, last, dot));
    const normal = try b.constU64(3);
    const dotted = try b.select(.u64, try b.cmp(.cmp_eq, part.len, one), one, try b.select(.u64, parent, two, normal));
    const relative = try b.select(.u64, try b.cmp(.cmp_eq, first, dot), dotted, normal);
    return b.select(.u64, try b.cmp(.cmp_eq, first, try b.constU64('/')), try b.constU64(0), relative);
}

// Unix Path::cmp compares Component variants first, then OsStr bytes.
pub fn comparePaths(self: *FnLowerer, x: Val, y: Val, depth: u8) anyerror!KeyOrder {
    const b = &self.b;
    const left = try self.iteratorCounter();
    const right = try self.iteratorCounter();
    const scan = try b.createBlock();
    const less = self.allocVarId();
    const equal = self.allocVarId();
    const zero = try b.constU64(0);
    try b.jump(scan);
    b.switchToBlock(scan);
    var a = try self.nextPathPart(x, left, false);
    var d = try self.nextPathPart(y, right, false);
    // Both component scans emit loops. Keep their results before their
    // consumers in linear SSA order, including the exhaustion edge.
    const body = try b.createBlock();
    const done = try b.createBlock();
    try b.writeVar(less, b.current_block, try b.cmp(.cmp_ult, a.len, d.len));
    try b.writeVar(equal, b.current_block, try b.cmp(.cmp_eq, a.len, d.len));
    try b.branch(try b.bitOr(try b.cmp(.cmp_eq, a.len, zero), try b.cmp(.cmp_eq, d.len, zero)), done, body);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const first = try self.pathPartRank(a);
    const second = try self.pathPartRank(d);
    const same = try b.cmp(.cmp_eq, first, second);
    a.ty = try self.tctx.internRef(self.gpa, typeck.TY_STR, false);
    d.ty = a.ty;
    const bytes = try self.compareKeyFields(a, d, depth + 1);
    try b.writeVar(less, b.current_block, try b.select(.u64, same, bytes.less, try b.cmp(.cmp_ult, first, second)));
    try b.writeVar(equal, b.current_block, zero);
    try b.branch(try b.bitAnd(same, bytes.equal), scan, done);
    try b.sealBlock(scan);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return .{ .less = try b.readVar(less, done), .equal = try b.readVar(equal, done) };
}

pub fn pathSequence(self: *FnLowerer, recv: Val, name: []const u8, args: []const NodeIndex) anyerror!?Val {
    const collect = args.len == 0 and std.mem.eql(u8, name, "components");
    const strip = std.mem.eql(u8, name, "strip_prefix");
    const reverse = std.mem.eql(u8, name, "ends_with");
    if (!collect) {
        if (args.len != 1 or !(strip or reverse or std.mem.eql(u8, name, "starts_with"))) return null;
        const ty = self.tctx.derefAll(recv.ty);
        if (!self.tctx.isPathRef(recv.ty) and ty != try self.pathBufType()) return null;
    }
    const path = try self.borrowedPath(recv);
    const b = &self.b;
    const zero = try b.constU64(0);
    const cursor = self.allocVarId();
    try b.writeVar(cursor, b.current_block, if (reverse) path.len else zero);
    const scan = try b.createBlock();
    const body = try b.createBlock();
    const done = try b.createBlock();
    if (collect) {
        const component = try self.tctx.internPathComponent(self.gpa, self.ws);
        const parts = try self.newVec(component);
        try b.jump(scan);
        b.switchToBlock(scan);
        const part = try self.nextPathPart(path, cursor, false);
        try b.branch(try b.cmp(.cmp_eq, part.len, zero), done, body);
        b.switchToBlock(body);
        try b.sealBlock(body);
        const discr = try self.pathPartRank(part);
        const slot = try self.emitEnumSlot(component, 0);
        try b.store64(slot, discr, 0);
        // Retain the source view for as_os_str even on unit variants.
        try b.store64(slot, part.val, 8);
        try b.store64(slot, part.len, 16);
        try self.pushVec(parts, .{ .kind = .agg_ptr, .ty = component, .val = slot });
        try b.jump(scan);
        try b.sealBlock(scan);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return try self.vecIntoIter(parts, component);
    }
    const pattern = try self.borrowedPath(try self.lowerExpr(args[0]));
    const other = self.allocVarId();
    try b.writeVar(other, b.current_block, if (reverse) pattern.len else zero);
    try b.jump(scan);
    b.switchToBlock(scan);
    const expected = try self.nextPathPart(pattern, other, reverse);
    const matched = try b.cmp(.cmp_eq, expected.len, zero);
    try b.branch(matched, done, body);
    b.switchToBlock(body);
    try b.sealBlock(body);
    const actual = try self.nextPathPart(path, cursor, reverse);
    try b.branch(try self.sequenceEq(actual, expected), scan, done);
    try b.sealBlock(scan);
    b.switchToBlock(done);
    try b.sealBlock(done);
    if (!strip) return Val{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = matched };
    const first = try self.nextPathPart(path, cursor, false);
    const back = self.allocVarId();
    try b.writeVar(back, b.current_block, path.len);
    const last = try self.nextPathPart(path, back, true);
    const span = try b.sub(try b.add(last.val, last.len), first.val);
    const len = try b.select(.u64, try b.cmp(.cmp_eq, first.len, zero), zero, span);
    const result = try self.emitResultOk(.{ .kind = .slice, .ty = path.ty, .val = first.val, .len = len }, typeck.TY_ERROR);
    try b.store64(result.val, try b.cmp(.cmp_eq, matched, zero), 0);
    return result;
}
