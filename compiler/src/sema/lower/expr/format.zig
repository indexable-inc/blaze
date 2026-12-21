const root = @import("../../lower.zig");
const std = root.std;
const lexer = root.lexer;
const typeck = root.typeck;
const SymId = root.SymId;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const BlockId = root.BlockId;
const FnId = root.FnId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;
const interrupted_code = FnLowerer.interrupted_code;
const write_zero_code = FnLowerer.write_zero_code;
const invalid_data_code = FnLowerer.invalid_data_code;
const io_tag_mask = FnLowerer.io_tag_mask;
const io_custom_tag = FnLowerer.io_custom_tag;
const io_kind_tag = FnLowerer.io_kind_tag;
const receiveError = @import("patterns.zig").receiveError;

// A counted loop with an unsealed backedge so its body may carry other SSA variables.
pub const FormatLoop = struct {
    head: BlockId,
    done: BlockId,
    index: ValueId,
    cursor: root.VarId,

    pub fn begin(self: *FnLowerer, count: ValueId) !FormatLoop {
        const b = &self.b;
        const cursor = self.allocVarId();
        try b.writeVar(cursor, b.current_block, try b.constU64(0));
        const head = try b.createBlock();
        const body = try b.createBlock();
        const done = try b.createBlock();
        try b.jump(head);
        b.switchToBlock(head);
        const index = try b.readVar(cursor, head);
        try b.branch(try b.cmp(.cmp_ult, index, count), body, done);
        b.switchToBlock(body);
        try b.sealBlock(body);
        return .{ .cursor = cursor, .head = head, .done = done, .index = index };
    }

    pub fn end(loop: FormatLoop, self: *FnLowerer) !void {
        const b = &self.b;
        try b.writeVar(loop.cursor, b.current_block, try b.add(loop.index, try b.constU64(1)));
        try b.jump(loop.head);
        try b.sealBlock(loop.head);
        b.switchToBlock(loop.done);
        try b.sealBlock(loop.done);
    }
};

fn formatFill(self: *FnLowerer, dest: Val, fill: []const u8, count: ValueId) !void {
    const literal = try self.literalBytes(fill, typeck.TY_SLICE_U8);
    const loop = try FormatLoop.begin(self, count);
    try self.extendVec(dest, literal);
    const advance = try self.b.createBlock();
    try self.b.branch(try writerError(self, dest), loop.done, advance);
    self.b.switchToBlock(advance);
    try self.b.sealBlock(advance);
    try loop.end(self);
}

fn formatField(self: *FnLowerer, dest: Val, value: Val, ty: TypeId, spec: []const u8) anyerror!void {
    const floating = self.tctx.isFloat(ty);
    const numeric = floating or self.tctx.isInt(ty);
    var alignment: u8 = if (numeric) '>' else '<';
    var fill: []const u8 = " ";
    var rest = spec;
    var first: usize = 1;
    while (first < spec.len and spec[first] & 0xc0 == 0x80) first += 1;
    if (first < spec.len and std.mem.indexOfScalar(u8, "<^>", spec[first]) != null) {
        fill = spec[0..first];
        rest = spec[first..];
    }
    if (std.mem.indexOfScalar(u8, "<^>", rest[0]) != null) {
        alignment = rest[0];
        rest = rest[1..];
    }
    const point = std.mem.indexOfScalar(u8, rest, '.') orelse rest.len;
    const width = if (point == 0) 0 else try std.fmt.parseInt(u32, rest[0..point], 10);
    const limit: u64 = if (point == rest.len or numeric) std.math.maxInt(u64) else try std.fmt.parseInt(u32, rest[point + 1 ..], 10);
    if (floating and width == 0) return self.formatFixed(dest, value.val, rest[point..]);
    const tag = self.tctx.types.items(.tag)[ty];
    const string = ty == typeck.TY_STR or tag == .string_ty or (tag == .cow_ty and self.tctx.types.items(.a)[ty] == typeck.TY_STR);
    var text = if (string) try self.coerceToByteSlice(value) else blk: {
        const tmp = try self.newBuffer(try self.tctx.internString(self.gpa));
        if (floating) {
            try self.formatFixed(tmp, value.val, rest[point..]);
        } else try self.formatValue(tmp, value, "");
        break :blk try self.coerceToByteSlice(tmp);
    };
    const b = &self.b;
    const zero = try b.constU64(0);
    const chars = self.allocVarId();
    const bytes = self.allocVarId();
    try b.writeVar(chars, b.current_block, zero);
    try b.writeVar(bytes, b.current_block, zero);
    // Include continuation bytes of the final accepted scalar.
    const loop = try FormatLoop.begin(self, text.len);
    const byte = try b.load8(try b.add(text.val, loop.index), 0);
    const lead = try b.cmp(.cmp_ne, try b.bitAnd(byte, try b.constU64(192)), try b.constU64(128));
    const n = try b.add(try b.readVar(chars, b.current_block), lead);
    try b.writeVar(chars, b.current_block, n);
    const keep = try b.cmp(.cmp_ule, n, try b.constU64(limit));
    try b.writeVar(bytes, b.current_block, try b.add(try b.readVar(bytes, b.current_block), keep));
    try loop.end(self);
    text.len = try b.readVar(bytes, b.current_block);
    const total = try b.readVar(chars, b.current_block);
    const cap = try b.constU64(limit);
    const used = try b.select(.u64, try b.cmp(.cmp_ult, total, cap), total, cap);
    const target = try b.constU64(width);
    const pad = try b.select(.u64, try b.cmp(.cmp_ult, used, target), try b.sub(target, used), zero);
    const left = if (alignment == '^') try b.lsr(pad, try b.constU64(1)) else if (alignment == '>') pad else zero;
    if (alignment != '<') try formatFill(self, dest, fill, left);
    try self.extendVec(dest, text);
    if (alignment != '>') try formatFill(self, dest, fill, try b.sub(pad, left));
}

pub fn formatValue(self: *FnLowerer, dest: Val, arg: Val, spec: []const u8) anyerror!void {
    return emitValue(self, dest, arg, spec, null);
}

const Failure = struct {
    done: BlockId,
    result: Val,

    fn check(failure: Failure, self: *FnLowerer, tag: ValueId) !void {
        const b = &self.b;
        try b.store64(failure.result.val, tag, 0);
        const next = try b.createBlock();
        try b.branch(tag, failure.done, next);
        b.switchToBlock(next);
        try b.sealBlock(next);
    }
};

fn writerError(self: *FnLowerer, dest: Val) !ValueId {
    const b = &self.b;
    const marker = @import("../../runtime_helpers/vector.zig").TextWriter.marker;
    const stream = try b.cmp(.cmp_eq, try b.load64(dest.val, 16), try b.constU64(marker));
    return b.select(.u64, stream, try b.load64(dest.val, 8), try b.constU64(0));
}

// The erased Formatter can be reached through several layers of &mut.
pub fn writerResult(self: *FnLowerer, receiver: Val) anyerror!Val {
    const dest = try self.loadThroughRefs(receiver);
    const result = try self.formatOk();
    try self.b.store64(result.val, try writerError(self, dest), 0);
    return result;
}

fn emitValue(self: *FnLowerer, dest: Val, arg: Val, spec: []const u8, failure: ?Failure) anyerror!void {
    // Preserve Box<dyn Error>'s owned message when formatting a borrowed field.
    const value = try self.loadThroughRefs(arg);
    const debug = std.mem.eql(u8, spec, "?") or std.mem.eql(u8, spec, "#?");
    if (spec.len != 0 and !debug and !std.mem.eql(u8, spec, "#")) {
        const target_ty = self.tctx.derefAll(value.ty);
        const last = spec[spec.len - 1];
        const integer_spec = self.tctx.isInt(target_ty) and (last == 'x' or last == 'X' or
            (spec[0] == '0' and std.mem.indexOfAny(u8, spec, "<^>.") == null));
        if (!integer_spec) return formatField(self, dest, value, target_ty, spec);
    }
    if (self.isBoxedError(value.ty))
        return self.extendVec(dest, .{ .kind = .agg_ptr, .ty = try self.tctx.internString(self.gpa), .val = value.val });
    const ty = self.tctx.derefAll(value.ty);
    const net = @import("../stdlib.zig");
    const family = net.netOwner(self, ty);
    if (spec.len == 0) {
        if (receiveError(self, ty)) |kind| {
            const disconnected = "receiving on a closed channel";
            if (kind == .RecvError) return self.formatLiteral(dest, disconnected);
            const closed = try self.b.load64(value.val, 0);
            const a = try self.literalBytes(disconnected, typeck.TY_SLICE_U8);
            var msg = try self.literalBytes(if (kind == .RecvTimeoutError) "timed out waiting on channel" else "receiving on an empty channel", typeck.TY_SLICE_U8);
            msg.val = try self.b.select(.u64, closed, a.val, msg.val);
            msg.len = try self.b.select(.u64, closed, a.len, msg.len);
            return self.extendVec(dest, msg);
        }
    }
    const socket = family == .SocketAddr or family == .SocketAddrV4;
    if ((socket or family == .Ipv4Addr or family == .IpAddr) and (spec.len == 0 or debug)) {
        var ip = try net.netWord(self, value, ty);
        for (0..4) |i| {
            if (i != 0) {
                try self.formatLiteral(dest, ".");
                ip = try self.b.udiv(ip, try self.b.constU64(256));
            }
            const octet = try self.b.bitAnd(ip, try self.b.constU64(255));
            try self.formatInteger(dest, .{ .kind = .scalar, .ty = typeck.TY_U8, .val = octet }, "");
        }
        if (socket) {
            try self.formatLiteral(dest, ":");
            const port = try self.fsMethod(value, "port", &.{}) orelse return error.UnsupportedConstruct;
            try self.formatInteger(dest, port, "");
        }
        return;
    }
    if (ty == try self.tctx.internIoError(self.gpa)) {
        const b = &self.b;
        const custom = try b.createBlock();
        const raw = try b.createBlock();
        const done = try b.createBlock();
        const tag = try b.bitAnd(value.val, try b.constU64(io_tag_mask));
        const non_custom = try b.createBlock();
        const simple = try b.createBlock();
        try b.branch(try b.cmp(.cmp_eq, tag, try b.constU64(io_custom_tag)), custom, non_custom);
        b.switchToBlock(non_custom);
        try b.sealBlock(non_custom);
        try b.branch(try b.cmp(.cmp_eq, tag, try b.constU64(io_kind_tag)), simple, raw);
        b.switchToBlock(simple);
        try b.sealBlock(simple);
        const code = try self.signExtendFromType(value.val, typeck.TY_I32);
        var description = try self.literalBytes("other error", typeck.TY_SLICE_U8);
        inline for (.{ invalid_data_code, write_zero_code, interrupted_code, 32 }, .{
            "invalid data", "write zero", "operation interrupted", "broken pipe",
        }) |kind_code, label| {
            const matches = try b.cmp(.cmp_eq, code, try b.constU64(kind_code));
            const literal = try self.literalBytes(label, typeck.TY_SLICE_U8);
            description.val = try b.select(.u64, matches, literal.val, description.val);
            description.len = try b.select(.u64, matches, literal.len, description.len);
        }
        try self.extendVec(dest, description);
        try b.jump(done);
        b.switchToBlock(custom);
        try b.sealBlock(custom);
        try self.extendVec(dest, .{ .kind = .agg_ptr, .ty = try self.tctx.internString(self.gpa), .val = try b.bitAnd(value.val, try b.constU64(~io_tag_mask)) });
        try b.jump(done);
        b.switchToBlock(raw);
        try b.sealBlock(raw);
        try self.formatLiteral(dest, "os error ");
        try self.formatInteger(dest, .{ .kind = .scalar, .ty = typeck.TY_I64, .val = value.val }, "");
        try b.jump(done);
        b.switchToBlock(done);
        try b.sealBlock(done);
        return;
    }
    if (ty == typeck.TY_BOOL) {
        const yes = try self.literalBytes("true", typeck.TY_SLICE_U8);
        const no = try self.literalBytes("false", typeck.TY_SLICE_U8);
        return self.extendVec(dest, .{
            .kind = .slice,
            .ty = typeck.TY_SLICE_U8,
            .val = try self.b.select(.u64, value.val, yes.val, no.val),
            .len = try self.b.select(.u64, value.val, yes.len, no.len),
        });
    }
    if (self.tctx.types.items(.tag)[ty] == .generic_param) {
        const name = self.ws.interner.get(@fromBackingInt(@intCast(self.tctx.types.items(.a)[ty])));
        const messages: []const []const u8 = if (std.mem.eql(u8, name, "ParseIntError"))
            &.{ "cannot parse integer from empty string", "invalid digit found in string", "number too large to fit in target type", "number too small to fit in target type" }
        else if (std.mem.eql(u8, name, "ParseFloatError"))
            &.{ "cannot parse float from empty string", "invalid float literal" }
        else if (debug and self.tctx.layoutOf(ty).size == 0)
            return self.formatLiteral(dest, "...")
        else
            return error.UnsupportedConstruct;
        var text = try self.literalBytes(messages[0], typeck.TY_SLICE_U8);
        for (messages[1..], 1..) |msg, code| {
            const other = try self.literalBytes(msg, typeck.TY_SLICE_U8);
            const matches = try self.b.cmp(.cmp_eq, value.val, try self.b.constU64(code));
            text.val = try self.b.select(.u64, matches, other.val, text.val);
            text.len = try self.b.select(.u64, matches, other.len, text.len);
        }
        return self.extendVec(dest, text);
    }
    if (debug) return self.formatDerivedDebug(dest, value, ty);
    if (ty == typeck.TY_CHAR) return self.pushChar(dest, value.val);
    if (self.tctx.isInt(ty)) return self.formatInteger(dest, value, spec);
    if (self.tctx.isFloat(ty)) return self.formatFixed(dest, value.val, spec);
    if (ty == typeck.TY_STR or self.tctx.types.items(.tag)[ty] == .string_ty or
        (self.tctx.types.items(.tag)[ty] == .cow_ty and self.tctx.types.items(.a)[ty] == typeck.TY_STR))
        return self.extendVec(dest, value);
    if (self.tctx.structNameSym(ty) != null)
        return callFormatterWithFlags(self, dest, value, try self.formatMethod(ty, "Display"), std.mem.eql(u8, spec, "#"), failure);
    return error.UnsupportedConstruct;
}

pub fn callFormatter(self: *FnLowerer, dest: Val, value: Val, id: FnId) anyerror!void {
    return callFormatterWithFlags(self, dest, value, id, false, null);
}

// Formatter erases to &mut String. Place its 8-aligned descriptor at
// offset 0 or 8 modulo 16, so reborrows (including through Option) carry
// alternate without changing the writer ABI or reading past a String.
// A nested write! gets its own descriptor and copies back any growth.
const alternate_bit = 8;
fn callFormatterWithFlags(self: *FnLowerer, dest: Val, value: Val, id: FnId, alternate: bool, failure: ?Failure) anyerror!void {
    const string = try self.tctx.internString(self.gpa);
    const size = self.tctx.layoutOf(string).size;
    const formatter = try self.tctx.internRef(self.gpa, string, true);
    const storage = try self.emitEntryAlloca(size + alternate_bit, 8);
    const bit = try self.b.constU64(alternate_bit);
    const low = try self.b.bitAnd(storage, bit);
    const offset = if (alternate) try self.b.sub(bit, low) else low;
    const slot = try self.b.gep(storage, offset, 1);
    try self.emitCopyBytes(slot, dest.val, size);
    const result = try self.emitPreEvaluatedCall(id, value, &.{.{ .kind = .scalar, .ty = formatter, .val = slot }});
    try self.emitCopyBytes(dest.val, slot, size);
    if (self.tctx.types.items(.tag)[result.ty] == .result_ty) {
        const tag = try self.b.load64(result.val, 0);
        if (failure) |exit| return exit.check(self, tag);
        // format! promises an owned String and cannot return fmt::Error.
        try self.emitBoundsCheck(try self.b.cmp(.cmp_eq, tag, try self.b.constU64(0)));
    }
}

pub fn formatterAlternate(self: *FnLowerer, receiver: Val) anyerror!Val {
    const writer = try self.loadThroughRefs(receiver);
    const flag = try self.b.bitAnd(writer.val, try self.b.constU64(alternate_bit));
    return .{ .kind = .scalar, .ty = typeck.TY_BOOL, .val = try self.b.cmp(.cmp_ne, flag, try self.b.constU64(0)) };
}

pub fn lowerFormat(self: *FnLowerer, args: []const NodeIndex, mode: enum { format, write, writeln }) anyerror!Val {
    const write = mode != .format;
    const index: usize = @intFromBool(write);
    if (args.len <= index and !(mode == .writeln and args.len == 1)) return error.UnsupportedConstruct;
    // Keep the writer's address for &mut self. Loading a fieldless enum
    // through the last reference would pass its discriminant as a pointer.
    const target: ?Val = if (!write) null else if (try self.lowerPlaceAddr(args[0], .mutable)) |lv|
        .{ .kind = .scalar, .ty = try self.tctx.internRef(self.gpa, lv.ty, true), .val = lv.ptr }
    else
        try self.lowerExpr(args[0]);
    const writer = if (target) |v| switch (self.tctx.types.items(.tag)[self.tctx.derefAll(v.ty)]) {
        .struct_ty, .enum_ty => v,
        else => try self.loadThroughRefs(v),
    } else null;
    const fmt = if (args.len > index) try decodeFormat(self, args[index]) else null;
    defer if (fmt) |text| self.gpa.free(text);
    // Preserve one write for literal-only writeln!, including its newline.
    // A field may recurse arbitrarily deeply before producing its last byte.
    const fields = if (fmt) |text| std.mem.indexOfScalar(u8, text, '{') != null else false;
    const direct: ?Val = if (writer) |w| switch (self.tctx.types.items(.tag)[w.ty]) {
        .string_ty => w,
        .vec_ty => switch (self.bufferElem(w.ty)) {
            typeck.TY_U8 => w,
            typeck.TY_ERROR => try self.inferVecReceiver(args[0], w, typeck.TY_U8),
            else => return error.UnsupportedConstruct,
        },
        else => if (fields) try @import("../stdlib/io.zig").textWriter(self, w) else null,
    } else null;
    const dest = direct orelse try self.newBuffer(try self.tctx.internString(self.gpa));
    const failure: ?Failure = if (direct != null and fields) .{ .done = try self.b.createBlock(), .result = try self.formatOk() } else null;
    if (fmt) |text| emitFormat(self, dest, text, args[index + 1 ..], failure) catch |err| switch (err) {
        error.PoisonedOperand => return self.poisonVal(),
        else => return err,
    };
    if (mode == .writeln) try self.formatLiteral(dest, "\n");
    const receiver = writer orelse return dest;
    if (failure) |exit| {
        try self.b.store64(exit.result.val, try writerError(self, dest), 0);
        try self.b.jump(exit.done);
        self.b.switchToBlock(exit.done);
        try self.b.sealBlock(exit.done);
        return exit.result;
    }
    if (direct != null) return writerResult(self, dest);
    const bytes = try self.coerceToByteSlice(dest);
    return self.emitWriterAll(receiver, bytes, .formatted);
}

pub fn formatInto(self: *FnLowerer, dest: Val, args: []const NodeIndex) anyerror!void {
    if (args.len == 0) return error.UnsupportedConstruct;
    const fmt = try decodeFormat(self, args[0]);
    defer self.gpa.free(fmt);
    return emitFormat(self, dest, fmt, args[1..], null);
}

fn decodeFormat(self: *FnLowerer, node: NodeIndex) ![]u8 {
    const tok = self.ast().nodes.items(.main_tok)[node];
    const tag = self.lexed().tokens.items(.tag)[tok];
    if (tag != .str_lit and tag != .raw_str_lit) return error.UnsupportedConstruct;
    return lexer.unescapeStringLit(self.gpa, self.tokSlice(tok), tag);
}

fn emitFormat(self: *FnLowerer, dest: Val, fmt: []const u8, args: []const NodeIndex, failure: ?Failure) anyerror!void {
    // Named arguments are bindings, not assignments. Evaluate each expression
    // once in source order even when a field is repeated or reordered.
    const values = try self.gpa.alloc(struct { name: SymId, value: Val }, args.len);
    defer self.gpa.free(values);
    for (args, values) |node, *entry| {
        const nodes = self.ast().nodes;
        if (nodes.items(.tag)[node] == .expr_assign) {
            if (self.lexed().tokens.items(.tag)[nodes.items(.main_tok)[node]] != .eq) return error.UnsupportedConstruct;
            entry.name = try self.localPathSym(nodes.items(.lhs)[node]);
            if (entry.name == .empty) return error.UnsupportedConstruct;
            entry.value = try self.lowerExpr(nodes.items(.rhs)[node]);
        } else {
            entry.* = .{ .name = .empty, .value = try self.lowerExpr(node) };
        }
    }
    var pos: usize = 0;
    var start: usize = 0;
    while (start < fmt.len) {
        var open = start;
        while (open < fmt.len and fmt[open] != '{' and fmt[open] != '}') open += 1;
        if (open == fmt.len) break;
        try self.formatLiteral(dest, fmt[start..open]);
        if (open + 1 < fmt.len and fmt[open + 1] == fmt[open]) {
            try self.formatLiteral(dest, fmt[open..][0..1]);
            start = open + 2;
            continue;
        }
        if (fmt[open] != '{') return error.UnsupportedConstruct;
        const close = std.mem.indexOfScalarPos(u8, fmt, open + 1, '}') orelse return error.UnsupportedConstruct;
        const field = fmt[open + 1 .. close];
        const split = std.mem.indexOfScalar(u8, field, ':') orelse field.len;
        const arg = if (split == 0) blk: {
            if (pos >= values.len or values[pos].name != .empty) return error.UnsupportedConstruct;
            pos += 1;
            break :blk values[pos - 1].value;
        } else blk: {
            const sym = try self.ws.interner.intern(self.gpa, field[0..split]);
            for (values) |entry| if (entry.name == sym) break :blk entry.value;
            if (self.lookupLocal(sym)) |loc| break :blk try self.readLocal(loc);
            if (self.subst.lookupConst(sym)) |val| break :blk Val{ .kind = .scalar, .ty = typeck.TY_USIZE, .val = try self.b.constU64(val) };
            break :blk try self.lowerConstItem(self.lookupScopedConst(sym) orelse return error.UnsupportedConstruct);
        };
        // Implicit captures can refer to a failed initializer in an earlier statement.
        if (self.recovering and arg.ty == typeck.TY_ERROR) return error.PoisonedOperand;
        if (failure) |exit| try exit.check(self, try writerError(self, dest));
        try emitValue(self, dest, arg, if (split < field.len) field[split + 1 ..] else "", failure);
        if (failure) |exit| try exit.check(self, try writerError(self, dest));
        start = close + 1;
    }
    try self.formatLiteral(dest, fmt[start..]);
}
