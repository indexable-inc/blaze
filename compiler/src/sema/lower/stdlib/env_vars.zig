const root = @import("../../lower.zig");
const enter = @import("../../runtime_helpers/common.zig").enter;
const ensureValidateUtf8Fn = @import("runtime_fns.zig").ensureValidateUtf8Fn;
const FnLowerer = root.FnLowerer;
const Val = root.Val;

/// Snapshot the guest's envp, which immediately follows argv's null terminator.
/// Copy both fields so subsequent environment changes cannot affect the iterator.
pub fn variables(self: *FnLowerer, os: bool) !Val {
    const b = &self.b;
    const string = if (os)
        try self.tctx.internOwnedBuffer(self.gpa, try self.ws.interner.intern(self.gpa, "OsString"))
    else
        try self.tctx.internString(self.gpa);
    const pair = try self.tctx.internTuple(self.gpa, &.{ string, string });
    const layout = self.tctx.layoutOf(pair);
    const slot = try self.emitEntryAlloca(layout.size, layout.@"align");
    const entries = try self.newVec(pair);
    const cursor = try self.emitEntryAlloca(8, 8);
    const offset = try self.emitEntryAlloca(8, 8);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const globals = try b.globalAddr(0);
    const argv = try b.load64(globals, 8);
    const start = try b.add(try b.load64(globals, 0), one);
    try b.store64(cursor, try b.gep(argv, start, 8), 0);

    const scan = try b.createBlock();
    const inspect = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, argv, zero), done, scan);
    b.switchToBlock(scan);
    const current = try b.load64(cursor, 0);
    const entry = try b.load64(current, 0);
    try b.branch(try b.cmp(.cmp_eq, entry, zero), done, inspect);
    try enter(b, inspect);
    try b.store64(cursor, try b.gep(current, one, 8), 0);

    // Skip malformed entries and split only on the first '=' after byte zero.
    const nonempty = try b.createBlock();
    try b.branch(try b.cmp(.cmp_eq, try b.load8(entry, 0), zero), scan, nonempty);
    try enter(b, nonempty);
    var ptr = entry;
    inline for (0..2) |field| {
        const check = try b.createBlock();
        const advance = try b.createBlock();
        const found = try b.createBlock();
        try b.store64(offset, if (field == 0) one else zero, 0);
        try b.jump(check);
        b.switchToBlock(check);
        const len = try b.load64(offset, 0);
        const byte = try b.load8(try b.gep(ptr, len, 1), 0);
        if (field == 0) {
            const separator = try b.createBlock();
            try b.branch(try b.cmp(.cmp_eq, byte, zero), scan, separator);
            try enter(b, separator);
        }
        try b.branch(try b.cmp(.cmp_eq, byte, if (field == 0) try b.constU64('=') else zero), found, advance);
        try enter(b, advance);
        try b.store64(offset, try b.add(len, one), 0);
        try b.jump(check);
        try b.sealBlock(check);
        try enter(b, found);
        if (!os) try self.emitBoundsCheck(try b.call(try ensureValidateUtf8Fn(self.gpa, self.out), .u64, &.{ ptr, len }));
        const owned = try self.newBuffer(string);
        try self.extendBuffer(owned, .{ .kind = .slice, .ty = root.typeck.TY_SLICE_U8, .val = ptr, .len = len }, .clone);
        const loc = self.tupleField(pair, field) orelse return error.UnsupportedConstruct;
        try self.emitStoreTyped(slot, loc.offset, string, owned);
        if (field == 0) ptr = try b.gep(ptr, try b.add(len, one), 1);
    }
    try self.pushVec(entries, .{ .kind = .agg_ptr, .ty = pair, .val = slot });
    try b.jump(scan);
    try b.sealBlock(scan);
    try enter(b, done);
    return self.iteratorHandle((try self.iteratorSource(entries, false)) orelse return error.UnsupportedConstruct);
}
