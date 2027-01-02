//! Keep operand expressions in the caller's token buffer until body lowering.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const tt = @import("../tt.zig");
const ids = @import("../../ids.zig");
const syntax = @import("../../syntax/parse.zig");
const cfg = @import("../cfg.zig");
const lexer = @import("../../syntax/lexer.zig");
const Tag = @import("../../syntax/tokens.zig").Tag;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const mem = std.mem;
pub const Kind = enum { inline_, global, naked };
pub const Range = struct { start: u32, end: u32, constant: bool = false };

const Mode = enum { in, out, lateout, inout, inlateout, @"const", sym, label };
const Written = struct {
    mode: Mode,
    reg: ?Reg = null,
    value: ?Range = null,
    place: ?Range = null,
    split: bool = false,
    used: bool = false,
};

pub const Input = struct {
    kind: Kind,
    template: []const Part,
    operands: []const Written,
    ranges: []const Range,
    clobber_abis: []const ids.Symbol,
    options: Options,

    pub fn lower(self: Input, comptime Path: type, a: A, cb: anytype) !Asm(Path) {
        const out = try a.alloc(Asm(Path).Operand, self.operands.len);
        for (out, self.operands) |*dst, op| {
            dst.* = switch (op.mode) {
                .in => .{ .in = .{ .reg = op.reg.?, .value = try cb.expr(op.value.?) } },
                .out, .lateout => .{ .out = .{
                    .reg = op.reg.?,
                    .late = op.mode == .lateout,
                    .place = if (op.place) |r| .of(try cb.expr(r)) else .none,
                } },
                .inout, .inlateout => blk: {
                    const value = try cb.expr(op.value.?);
                    break :blk .{ .in_out = .{
                        .reg = op.reg.?,
                        .late = op.mode == .inlateout,
                        .value = value,
                        .place = if (!op.split) .of(value) else if (op.place) |r| .of(try cb.expr(r)) else .none,
                    } };
                },
                .@"const" => .{ .const_ = try cb.constant(op.value.?) },
                .sym => .{ .sym = try cb.symbol(op.value.?) },
                .label => .{ .label = try cb.expr(op.value.?) },
            };
        }
        return .{
            .kind = self.kind,
            .template = self.template,
            .operands = out,
            .clobber_abis = self.clobber_abis,
            .options = self.options,
        };
    }
};

const Context = struct { c: *@import("../crate.zig").Crate, owner: ids.Def, place: @import("../defs.zig").Place };
const Parser = struct {
    context: ?Context,
    a: A,
    v: tt.View,
    i: u32,
    end: u32,
    kind: Kind,
    ops: ArrayList(Written) = .empty,
    ranges: ArrayList(Range) = .empty,
    abis: ArrayList(ids.Symbol) = .empty,
    named: IdMap(ids.Symbol, u32) = .empty,
    options: Options = .{},
    positional: u32 = 0,
    explicit: bool = false,
    outputs: bool = false,
    returns_value: bool = false,
    labels: bool = false,
    generic_output: bool = false,

    fn tag(p: *Parser) Tag {
        return if (p.i == p.end) .eof else p.v.tokens.tags[p.i];
    }

    fn eat(p: *Parser, t: Tag) bool {
        if (p.tag() != t) return false;
        p.i += 1;
        return true;
    }

    fn word(p: *Parser, s: []const u8) bool {
        return p.i < p.end and mem.eql(u8, p.v.word(p.i), s);
    }

    /// Whether the argument at `i` stays. Passes its `cfg` attributes, and the whole argument when one is false.
    fn active(p: *Parser) !bool {
        var stays = true;
        while (p.tag() == .pound) {
            const open = p.i + 1;
            if (open + 1 >= p.end or p.v.tokens.tags[open] != .l_bracket) return error.InvalidAsmAttribute;
            const close = p.v.mate(open);
            p.i = open + 1;
            if (!p.word("cfg")) return error.UnsupportedAsmAttribute;
            const ctx = p.context orelse return error.UnsupportedAsmAttribute;
            var needs: cfg.Needs = .{};
            stays = (try cfg.expand(p.a, p.v, p.i, close, ctx.c.outside_body_key.cfg, &needs)) != null and stays;
            try ctx.c.gate(ctx.place, &needs);
            p.i = close + 1;
        }
        if (stays) return true;
        while (p.i < p.end and p.tag() != .comma) p.i = @max(p.i, p.v.mate(p.i)) + 1;
        return false;
    }

    fn string(p: *Parser) ![]const u8 {
        const t = p.tag();
        if (t != .str_lit and t != .raw_str_lit) return error.ExpectedAsmString;
        defer p.i += 1;
        return lexer.unescapeStringLit(p.a, p.v.word(p.i), @fromBackingInt(@backingInt(t)));
    }

    fn templatePart(p: *Parser) ![]const u8 {
        if (p.tag() == .str_lit or p.tag() == .raw_str_lit) return p.string();
        const ctx = p.context orelse return error.ExpectedAsmString;
        const input = @import("input.zig");
        const stop = try input.delimiter(p.v, p.i, p.end);
        defer p.i = stop;
        return input.message(ctx.c, ctx.owner, ctx.place, p.v, p.i, stop);
    }

    fn expression(p: *Parser, mode: Mode) !Range {
        if (p.i >= p.end or p.word("_")) return error.ExpectedAsmExpression;
        var parsed = try syntax.parse(p.a, &p.v.tokens, if (mode == .label) .block else .expr, p.i);
        defer parsed.tree.deinit(p.a);
        if (parsed.end <= p.i or parsed.end > p.end or parsed.tree.faults().len != 0)
            return error.InvalidAsmExpression;
        if (mode == .sym and parsed.tree.tag(parsed.node) != .expr_path) return error.ExpectedAsmPath;
        const r: Range = .{ .start = p.i, .end = parsed.end, .constant = mode == .@"const" };
        try p.ranges.append(p.a, r);
        p.i = parsed.end;
        return r;
    }

    fn output(p: *Parser) !?Range {
        if (p.word("_")) {
            p.i += 1;
            return null;
        }
        return try p.expression(.out);
    }

    fn operand(p: *Parser) !void {
        var name: ?ids.Symbol = null;
        if (p.end - p.i >= 2 and tt.ident(p.tag()) and p.v.tokens.tags[p.i + 1] == .eq) {
            name = try p.v.symbols.intern(p.v.word(p.i));
            p.i += 2;
        }
        if (p.i == p.end) return error.MissingAsmOperand;
        const mode = std.meta.stringToEnum(Mode, p.v.word(p.i)) orelse return error.InvalidAsmOperand;
        p.i += 1;
        if (p.kind != .inline_ and mode != .sym and mode != .@"const") return error.InvalidStaticAsmOperand;
        var op: Written = .{ .mode = mode };
        switch (mode) {
            .sym, .@"const", .label => {
                op.value = try p.expression(mode);
                p.labels = p.labels or mode == .label;
            },
            .in, .out, .lateout, .inout, .inlateout => {
                if (!p.eat(.l_paren)) return error.ExpectedAsmRegister;
                if (tt.ident(p.tag())) {
                    op.reg = .{ .name = try p.v.symbols.intern(p.v.word(p.i)), .explicit = false };
                    p.i += 1;
                } else {
                    op.reg = .{ .name = try p.v.symbols.intern(try p.string()), .explicit = true };
                    if (name != null) return error.NamedExplicitRegister;
                    p.explicit = true;
                    op.used = true;
                }
                if (!p.eat(.r_paren)) return error.ExpectedAsmRegister;
                if (mode != .out and mode != .lateout) op.value = try p.expression(mode);
                if (mode != .in) {
                    p.outputs = true;
                    p.generic_output = p.generic_output or !op.reg.?.explicit;
                    op.split = op.value != null and p.eat(.fat_arrow);
                    if (op.value == null or op.split) op.place = try p.output();
                    p.returns_value = p.returns_value or op.place != null or (op.value != null and !op.split);
                }
            },
        }
        if (name) |n| {
            if (p.explicit) return error.NamedAfterExplicitRegister;
            const entry = try p.named.getOrPut(p.a, n);
            if (entry.found_existing) return error.DuplicateAsmName;
            entry.value_ptr.* = @intCast(p.ops.items.len);
        } else if (!op.used) {
            if (p.explicit or p.named.count() != 0) return error.MisplacedPositionalOperand;
            p.positional += 1;
        }
        try p.ops.append(p.a, op);
    }

    fn option(p: *Parser) !void {
        const name = p.v.word(p.i);
        inline for (comptime std.meta.fieldNames(Options)) |f| {
            if (@FieldType(Options, f) != bool) continue;
            if (mem.eql(u8, name, f)) {
                if (p.kind != .inline_ and !p.word("att_syntax") and !p.word("raw")) {
                    return error.InvalidStaticAsmOption;
                }
                if (@field(p.options, f)) return error.DuplicateAsmOption;
                @field(p.options, f) = true;
                p.i += 1;
                return;
            }
        }
        return error.UnknownAsmOption;
    }

    fn group(p: *Parser, abi: bool) !void {
        p.i += 1;
        if (!p.eat(.l_paren)) return error.ExpectedAsmGroup;
        if (abi and p.kind != .inline_) return error.InvalidStaticClobber;
        if (abi and p.tag() == .r_paren) return error.EmptyClobberAbi;
        while (p.tag() != .r_paren) {
            if (p.i == p.end) return error.ExpectedAsmGroup;
            if (abi) {
                try p.abis.append(p.a, try p.v.symbols.intern(try p.string()));
            } else try p.option();
            if (!p.eat(.comma)) break;
        }
        if (!p.eat(.r_paren)) return error.ExpectedAsmGroup;
    }

    fn validate(p: *Parser) !void {
        const o = p.options;
        if (o.nomem and o.readonly) return error.ConflictingAsmMemoryOptions;
        if (o.noreturn and p.outputs) return error.ReturningAsmOutputs;
        if (o.pure and (o.noreturn or !(o.nomem or o.readonly) or !p.returns_value)) return error.InvalidPureAsm;
        if (p.labels and p.outputs) return error.AsmLabelWithOutput;
        if (p.generic_output and p.abis.items.len != 0) return error.AsmClobberNeedsExplicitOutput;
    }

    fn template(p: *Parser, src: []const u8) ![]const Part {
        var parts: ArrayList(Part) = .empty;
        var text: ArrayList(u8) = .empty;
        var next: u32 = 0;
        var i: usize = 0;
        while (i < src.len) {
            const ch = src[i];
            i += 1;
            if (p.options.raw or (ch != '{' and ch != '}')) {
                try text.append(p.a, ch);
                continue;
            }
            if (i < src.len and src[i] == ch) {
                i += 1;
                try text.append(p.a, ch);
                continue;
            }
            if (ch == '}') return error.UnexpectedAsmBrace;
            if (text.items.len != 0) {
                try parts.append(p.a, .{ .text = try p.v.symbols.intern(text.items) });
                text.clearRetainingCapacity();
            }
            const close = mem.findScalarPos(u8, src, i, '}') orelse return error.UnclosedAsmPlaceholder;
            const field = mem.trimEnd(u8, src[i..close], " \t\n\r");
            const colon = mem.findScalar(u8, field, ':') orelse field.len;
            const name = field[0..colon];
            var modifier: ?u8 = null;
            if (colon != field.len) {
                if (field.len - colon != 2 or !std.ascii.isAlphabetic(field[colon + 1])) {
                    return error.InvalidAsmModifier;
                }
                modifier = field[colon + 1];
            }
            const index: u32 = if (name.len == 0) blk: {
                if (next >= p.positional) return error.MissingAsmOperand;
                next += 1;
                break :blk next - 1;
            } else if (std.ascii.isDigit(name[0])) blk: {
                for (name) |b| if (!std.ascii.isDigit(b)) return error.InvalidAsmIndex;
                const n = std.fmt.parseInt(u32, name, 10) catch return error.InvalidAsmIndex;
                if (n >= p.positional) return error.InvalidAsmIndex;
                break :blk n;
            } else p.named.get(try p.v.symbols.intern(name)) orelse return error.UnknownAsmOperand;
            p.ops.items[index].used = true;
            try parts.append(p.a, .{ .operand = .{ .index = index, .modifier = modifier } });
            i = close + 1;
        }
        if (text.items.len != 0) try parts.append(p.a, .{ .text = try p.v.symbols.intern(text.items) });
        for (p.ops.items) |op| if (!op.used) return error.UnusedAsmOperand;
        return parts.items;
    }
};

pub fn parse(a: A, v: tt.View, start: u32, end: u32, kind: Kind) !Input {
    return parseIn(null, a, v, start, end, kind);
}

pub fn parseIn(ctx: ?Context, a: A, v: tt.View, start: u32, end: u32, kind: Kind) !Input {
    if (start >= end or end >= v.tokens.tags.len) return error.ExpectedAsmString;
    var p: Parser = .{ .context = ctx, .a = a, .v = v, .i = start, .end = end, .kind = kind };
    var src: ArrayList(u8) = .empty;
    var started = false;
    var grouped = false;
    while (p.i < end) {
        if (p.i != start and !p.eat(.comma)) return error.ExpectedAsmComma;
        if (p.i == end) break;
        if (!try p.active()) continue;
        if (!started) {
            started = true;
            try src.appendSlice(a, try p.templatePart());
        } else if (p.word("options") or p.word("clobber_abi")) {
            grouped = true;
            try p.group(p.word("clobber_abi"));
        } else if (grouped) {
            return error.OperandAfterAsmOptions;
        } else if (p.ops.items.len == 0 and
            (p.tag() == .str_lit or
                p.tag() == .raw_str_lit or
                p.tag() == .open_none or
                p.tag() == .colon_colon or
                (p.i + 1 < end and (v.tokens.tags[p.i + 1] == .bang or v.tokens.tags[p.i + 1] == .colon_colon))))
        {
            try src.append(a, '\n');
            try src.appendSlice(a, try p.templatePart());
        } else try p.operand();
    }
    if (!started) return error.ExpectedAsmString;
    try p.validate();
    return .{
        .kind = kind,
        .template = try p.template(src.items),
        .ranges = p.ranges.items,
        .operands = p.ops.items,
        .clobber_abis = p.abis.items,
        .options = p.options,
    };
}

test "rust.builtin asm ordered operands, static restrictions and template errors" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const view = try tt.lex(a, symbols,
        \\"{{}} {0:e}", "{n}", inlateout(reg) f(x, y) => z, n = const 5, out("r") _, options(nostack)
    , .rust2024);
    const input = try parse(a, view, 0, @intCast(view.tokens.tags.len - 1), .inline_);
    try t.expectEqual(3, input.ranges.len);
    const Callback = struct {
        fn expr(_: @This(), r: Range) !ids.Expr {
            return @fromBackingInt(r.start);
        }

        fn constant(_: @This(), r: Range) !ids.Def {
            return .fromRaw(r.start);
        }

        fn symbol(_: @This(), _: Range) !*const void {
            return error.UnexpectedSymbol;
        }
    };
    const result = try input.lower(void, a, Callback{});
    try t.expect(result.options.nostack);
    try t.expectEqualStrings("{} ", symbols.get(result.template[0].text));
    try t.expectEqual('e', result.template[1].operand.modifier.?);
    try t.expectEqualStrings("\n", symbols.get(result.template[2].text));
    try t.expectEqual(1, result.template[3].operand.index);
    try t.expectEqual(input.ranges[1].start, @backingInt(result.operands[0].in_out.place.unwrap().?));
    try t.expect(result.operands[0].in_out.late);
    try t.expectEqual(input.ranges[2].start, result.operands[1].const_.raw());
    try t.expect(result.operands[2].out.place == .none);
    for ([_]struct { Kind, []const u8, anyerror }{
        .{ .inline_, "\"{}\", in(reg) x, in(reg) y", error.UnusedAsmOperand },
        .{ .inline_, "\"{x}\"", error.UnknownAsmOperand },
        .{ .inline_, "\"{0}\", in(\"r\") x", error.InvalidAsmIndex },
        .{ .inline_, "\"\", options(nomem, readonly)", error.ConflictingAsmMemoryOptions },
        .{ .global, "\"{}\", out(reg) y", error.InvalidStaticAsmOperand },
        .{ .naked, "\"\", options(pure)", error.InvalidStaticAsmOption },
    }) |case| {
        const v = try tt.lex(a, symbols, case[1], .rust2024);
        try t.expectError(case[2], parse(a, v, 0, @intCast(v.tokens.tags.len - 1), case[0]));
    }
}

pub const Reg = struct { name: ids.Symbol, explicit: bool };
pub const Part = union(enum) { text: ids.Symbol, operand: struct { index: u32, modifier: ?u8 } };
pub const Options = packed struct(u16) {
    pure: bool = false,
    nomem: bool = false,
    readonly: bool = false,
    preserves_flags: bool = false,
    noreturn: bool = false,
    nostack: bool = false,
    att_syntax: bool = false,
    raw: bool = false,
    may_unwind: bool = false,
    _: u7 = 0,
};

/// `Path`: how the caller resolves the path of a `sym` operand.
pub fn Asm(comptime Path: type) type {
    return struct {
        kind: Kind,
        template: []const Part,
        operands: []const Operand,
        clobber_abis: []const ids.Symbol,
        options: Options,

        pub const Operand = union(enum) {
            in: struct { reg: Reg, value: ids.Expr },
            out: struct { reg: Reg, late: bool, place: ids.Opt(ids.Expr) },
            in_out: struct { reg: Reg, late: bool, value: ids.Expr, place: ids.Opt(ids.Expr) },
            const_: ids.Def,
            sym: *const Path,
            label: ids.Expr,
        };
    };
}
