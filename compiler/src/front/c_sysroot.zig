//! Freestanding C shim ABI. The object driver hashes the exact header set into
//! its include directory name. Publish each file atomically for racing builds.
const std = @import("std");
const S = []const u8;
pub const Abi = struct {
    long_size: u8 = 8,
    long_align: u8 = 8,
    ptr_size: u8 = 8,
    ptr_align: u8 = 8,
    os_define: S,
    arch_define: S = "__x86_64__",
};
const targets = std.StaticStringMap(Abi).initComptime(.{
    .{ "aarch64-macos", Abi{ .os_define = "__APPLE__", .arch_define = "__aarch64__" } },
    .{ "x86_64-linux-gnu", Abi{ .os_define = "__linux__" } },
    .{ "x86_64-windows-gnu", Abi{ .os_define = "_WIN32", .long_size = 4, .long_align = 4 } },
});
pub fn abi(target: S) ?Abi {
    return targets.get(target);
}
pub const Header = struct { name: S, bytes: S };
fn headerSet(comptime os: S, comptime arch: S, comptime again: S, comptime off: S) []const Header {
    const pre = "#pragma once\n#ifndef " ++ os ++ "\n#define " ++ os ++ " 1\n#endif\n#ifndef " ++ arch ++ "\n#define " ++ arch ++ " 1\n#endif\n";
    return &.{
        .{ .name = "stdint.h", .bytes = pre ++
            \\typedef __INT8_TYPE__ int8_t; typedef __UINT8_TYPE__ uint8_t;
            \\typedef __INT16_TYPE__ int16_t; typedef __UINT16_TYPE__ uint16_t;
            \\typedef __INT32_TYPE__ int32_t; typedef __UINT32_TYPE__ uint32_t;
            \\typedef __INT64_TYPE__ int64_t; typedef __UINT64_TYPE__ uint64_t;
            \\typedef __INTPTR_TYPE__ intptr_t; typedef __UINTPTR_TYPE__ uintptr_t;
            \\typedef __INTMAX_TYPE__ intmax_t; typedef __UINTMAX_TYPE__ uintmax_t;
            \\#define UINT8_MAX 255
            \\#define UINT16_MAX 65535
            \\#define UINT32_MAX 4294967295U
            \\#define UINT64_MAX __UINT64_MAX__
            \\#define INT8_MAX 127
            \\#define INT16_MAX 32767
            \\#define INT32_MAX 2147483647
            \\#define INT64_MAX __INT64_MAX__
            \\#define INT8_MIN (-127-1)
            \\#define INT16_MIN (-32767-1)
            \\#define INT32_MIN (-INT32_MAX-1)
            \\#define INT64_MIN (-INT64_MAX-1)
            \\#define SIZE_MAX __SIZE_MAX__
            \\#define UINT32_C(x) x##U
            \\#if defined(__linux__)
            \\#define UINT64_C(x) x##UL
            \\#else
            \\#define UINT64_C(x) x##ULL
            \\#endif
            \\
        },
        .{ .name = "stddef.h", .bytes = pre ++
            "typedef __SIZE_TYPE__ size_t; typedef __PTRDIFF_TYPE__ ptrdiff_t;\n#ifndef __cplusplus\ntypedef __WCHAR_TYPE__ wchar_t;\n#define NULL ((void*)0)\n#else\n#define NULL nullptr\n#endif\n#define offsetof(t,m) __builtin_offsetof(t,m)\n" },
        .{ .name = "stdbool.h", .bytes = pre ++ "#if !defined(__cplusplus) && __STDC_VERSION__ < 202311L\n#define bool _Bool\n#define true 1\n#define false 0\n#endif\n#define __bool_true_false_are_defined 1\n" },
        .{ .name = "limits.h", .bytes = pre ++
            \\#define CHAR_BIT 8
            \\#define SCHAR_MAX 127
            \\#define SCHAR_MIN (-127-1)
            \\#define CHAR_MAX SCHAR_MAX
            \\#define CHAR_MIN SCHAR_MIN
            \\#define UCHAR_MAX 255
            \\#define SHRT_MAX 32767
            \\#define SHRT_MIN (-32767-1)
            \\#define USHRT_MAX 65535
            \\#define INT_MAX __INT_MAX__
            \\#define INT_MIN (-INT_MAX-1)
            \\#define UINT_MAX (INT_MAX*2U+1U)
            \\#define LONG_MAX __LONG_MAX__
            \\#define LONG_MIN (-LONG_MAX-1L)
            \\#define ULONG_MAX (LONG_MAX*2UL+1UL)
            \\#define LLONG_MAX __LONG_LONG_MAX__
            \\#define LLONG_MIN (-LLONG_MAX-1LL)
            \\#define ULLONG_MAX (LLONG_MAX*2ULL+1ULL)
            \\
        },
        .{ .name = "errno.h", .bytes = pre ++ "#define EINVAL 22\n#define ENOMEM 12\n#define ENOENT 2\n#define EDOM 33\n#define ERANGE 34\n#define EAGAIN " ++ again ++ "\n#if defined(__APPLE__)\n#define errno (*__error())\nint *__error(void);\n#elif defined(_WIN32)\n#define errno (*_errno())\nint *_errno(void);\n#else\n#define errno (*__errno_location())\nint *__errno_location(void);\n#endif\n" },
        .{ .name = "sys/types.h", .bytes = pre ++ "#include <stddef.h>\ntypedef __PTRDIFF_TYPE__ ssize_t; typedef int pid_t; typedef " ++ off ++ " off_t;\n" },
    };
}
pub fn headers(target: S) ?[]const Header {
    const info = abi(target) orelse return null;
    if (info.long_size == 4) return headerSet("_WIN32", "__x86_64__", "11", "long");
    if (std.mem.eql(u8, info.os_define, "__APPLE__")) return headerSet("__APPLE__", "__aarch64__", "35", "long long");
    return headerSet("__linux__", "__x86_64__", "11", "long");
}
pub fn materializeSysroot(io: std.Io, target: S, dir: std.Io.Dir) !void {
    const files = headers(target) orelse return error.UnsupportedTarget;
    try dir.createDirPath(io, "sys");
    for (files) |file| {
        var tmp = try dir.createFileAtomic(io, file.name, .{ .replace = true });
        defer tmp.deinit(io);
        try tmp.file.writeStreamingAll(io, file.bytes);
        try tmp.replace(io);
    }
}

const ssa = @import("../ir/ssa/mod.zig");
const A = std.mem.Allocator;
const E = error{ Unsupported, OutOfMemory };
const bad = error.Unsupported;
fn eq(x: S, y: S) bool {
    return std.mem.eql(u8, x, y);
}
const T = enum {
    byte,
    int,
    uint,
    wide,
    size,
    fn width(t: T) u32 {
        return switch (t) {
            .byte => 1,
            .int, .uint => 4,
            .wide, .size => 8,
        };
    }
    fn signed(t: T) bool {
        return t == .int or t == .wide;
    }
    fn ir(t: T) ssa.IrType {
        return if (t.width() == 8) .u64 else .u32;
    }
};
const Val = struct { id: u32, t: T };
const Var = struct { name: S, t: T, ptr: bool = false, table: ?u32 = null };
const types = std.StaticStringMap(T).initComptime(.{
    .{ "uint8_t", T.byte }, .{ "uint32_t", T.uint }, .{ "int32_t", T.int },    .{ "uint64_t", T.size }, .{ "int64_t", T.wide },
    .{ "int", T.int },      .{ "size_t", T.size },   .{ "uintptr_t", T.size }, .{ "unsigned", T.uint }, .{ "long", T.wide },
});
const Parser = struct {
    a: A,
    src: S,
    model: Abi,
    m: ssa.Module = .{},
    b: ssa.SsaBuilder = undefined,
    vars: [64]Var = undefined,
    n: u32 = 0,
    depth: u8 = 0,
    fn peek(p: *Parser) S {
        const s = std.mem.trimStart(u8, p.src, " \t\r\n");
        p.src = s;
        if (s.len == 0) return s;
        var i: usize = 0;
        while (i < s.len and (std.ascii.isAlphanumeric(s[i]) or s[i] == '_')) i += 1;
        if (i != 0) return s[0..i];
        if (s.len >= 2 and ((s[1] == '=' and std.mem.indexOfScalar(u8, "!=<>+-^", s[0]) != null) or (s[0] == s[1] and std.mem.indexOfScalar(u8, "+-<>&|", s[0]) != null))) return s[0..2];
        return s[0..1];
    }
    fn pop(p: *Parser) S {
        const x = p.peek();
        p.src = p.src[x.len..];
        return x;
    }
    fn eat(p: *Parser, x: S) bool {
        if (!eq(p.peek(), x)) return false;
        _ = p.pop();
        return true;
    }
    fn need(p: *Parser, x: S) E!void {
        if (!p.eat(x)) return bad;
    }
    fn lookup(p: *Parser, x: S) ?u32 {
        for (p.vars[0..p.n], 0..) |v, i| if (eq(v.name, x)) return @intCast(i);
        return null;
    }
    fn name(p: *Parser) E!S {
        const x = p.pop();
        if (x.len == 0 or !(std.ascii.isAlphabetic(x[0]) or x[0] == '_') or p.lookup(x) != null or types.has(x)) return bad;
        for (p.m.functions.items) |f| if (eq(f.name, x)) return bad;
        return x;
    }
    fn ty(p: *Parser) E!T {
        const x = p.pop();
        const unsigned = eq(x, "unsigned");
        if (eq(x, "long") or (unsigned and p.eat("long"))) {
            const large = p.eat("long") or p.model.long_size == 8;
            _ = p.eat("int");
            return if (unsigned) (if (large) T.size else T.uint) else if (large) T.wide else T.int;
        }
        if (unsigned) _ = p.eat("int");
        return types.get(x) orelse bad;
    }
    fn declare(p: *Parser, param: bool) E!u32 {
        if (p.n == p.vars.len) return bad;
        const qualified = param and p.eat("const");
        const t = try p.ty();
        const ptr = param and p.eat("*");
        if ((qualified or t == .byte) and !ptr) return bad;
        p.vars[p.n] = .{ .name = try p.name(), .t = t, .ptr = ptr };
        p.n += 1;
        return p.n - 1;
    }
    fn number(x: S) E!u64 {
        const s = std.mem.trimEnd(u8, x, "uU");
        if (s.len == 0 or !std.ascii.isDigit(s[0]) or x.len - s.len > 1 or std.mem.indexOfScalar(u8, s, '_') != null) return bad;
        return std.fmt.parseInt(u64, s, if (s.len > 1 and s[0] == '0' and std.ascii.toLower(s[1]) != 'x') 8 else 0) catch bad;
    }
    fn table(p: *Parser) E!void {
        try p.need("const");
        const v = &p.vars[try p.declare(false)];
        try p.need("[");
        try p.need("]");
        try p.need("=");
        try p.need("{");
        const w = v.t.width();
        v.ptr = true;
        v.table = try p.m.addAlignedRodata(p.a, "", w);
        while (true) {
            var buf: [8]u8 = undefined;
            std.mem.writeInt(u64, &buf, try number(p.pop()), .little);
            try p.m.rodata.appendSlice(p.a, buf[0..w]);
            if (!p.eat(",") or eq(p.peek(), "}")) break;
        }
        try p.need("}");
        try p.need(";");
    }
    // Canonicalize promoted integers at arithmetic and assignment boundaries.
    fn cast(p: *Parser, id: u32, t: T) E!u32 {
        const b = &p.b;
        return switch (t) {
            .byte, .uint => b.bitAnd(id, try b.constU64(if (t == .byte) 255 else 0xffffffff)),
            .int => b.asr(try b.shl(id, try b.constU64(32)), try b.constU64(32)),
            .wide, .size => id,
        };
    }
    fn atom(p: *Parser) E!Val {
        const b = &p.b;
        if (p.eat("(")) {
            const v = try p.expr(0);
            try p.need(")");
            return v;
        }
        if (p.eat("sizeof")) {
            try p.need("(");
            const t = try p.ty();
            const w = if (p.eat("*")) p.model.ptr_size else t.width();
            try p.need(")");
            return .{ .id = try b.constU64(w), .t = .size };
        }
        const x = p.pop();
        if (x.len != 0 and std.ascii.isDigit(x[0])) {
            const n = try number(x);
            if (n > 0xffffffff or (n > 0x7fffffff and x[0] != '0' and std.ascii.isDigit(x[x.len - 1]))) return bad;
            return .{ .id = try b.constU64(n), .t = if (n > 0x7fffffff or std.ascii.toLower(x[x.len - 1]) == 'u') .uint else .int };
        }
        const i = p.lookup(x) orelse return bad;
        const v = p.vars[i];
        const base = if (v.table) |off| try b.strPtr(off, @intCast(p.m.rodata.items.len - off)) else try b.readVar(i, b.current_block);
        if (!v.ptr) return .{ .id = base, .t = v.t };
        try p.need("[");
        const addr = try b.gep(base, (try p.expr(0)).id, v.t.width());
        try p.need("]");
        const id = switch (v.t) {
            .byte => try b.load8(addr, 0),
            .uint, .int => try b.load32(addr, 0),
            .wide, .size => try b.load64(addr, 0),
        };
        return .{ .id = try p.cast(id, v.t), .t = v.t };
    }

    const Op = struct { prec: u8, op: ssa.Op };
    const ops = std.StaticStringMap(Op).initComptime(.{
        .{ "|", Op{ .prec = 1, .op = .bit_or } },  .{ "^", Op{ .prec = 2, .op = .bit_xor } }, .{ "&", Op{ .prec = 3, .op = .bit_and } },
        .{ "==", Op{ .prec = 4, .op = .cmp_eq } }, .{ "!=", Op{ .prec = 4, .op = .cmp_ne } }, .{ "<", Op{ .prec = 5, .op = .cmp_lt } },
        .{ ">", Op{ .prec = 5, .op = .cmp_lt } },  .{ "<=", Op{ .prec = 5, .op = .cmp_le } }, .{ ">=", Op{ .prec = 5, .op = .cmp_le } },
        .{ "<<", Op{ .prec = 6, .op = .shl } },    .{ ">>", Op{ .prec = 6, .op = .lsr } },    .{ "+", Op{ .prec = 7, .op = .add } },
        .{ "-", Op{ .prec = 7, .op = .sub } },     .{ "*", Op{ .prec = 8, .op = .mul } },
    });
    fn expr(p: *Parser, min: u8) E!Val {
        if (p.depth >= 48) return bad;
        p.depth += 1;
        defer p.depth -= 1;
        const b = &p.b;
        var l = try p.atom();
        while (ops.get(p.peek())) |o| {
            if (o.prec < min) break;
            const reverse = p.pop()[0] == '>';
            const r = try p.expr(o.prec + 1);
            const t: T = @fromBackingInt(@intCast(@max(@backingInt(T.int), @backingInt(l.t), if (o.prec == 6) 0 else @backingInt(r.t))));
            if (o.op.isCompare()) {
                const op: ssa.Op = if (t.signed() or o.prec == 4) o.op else if (o.op == .cmp_lt) .cmp_ult else .cmp_ule;
                const x = try p.cast(l.id, t);
                const y = try p.cast(r.id, t);
                const c = try b.cmp(op, if (reverse) y else x, if (reverse) x else y);
                l = .{ .t = .int, .id = try b.select(.u64, c, try b.constU64(1), try b.constU64(0)) };
            } else {
                const op: ssa.Op = if (o.op == .lsr and t.signed()) .asr else o.op;
                l = .{ .t = t, .id = try p.cast(try b.binop(op, .u64, l.id, r.id), t) };
            }
        }
        return l;
    }
    fn enter(p: *Parser, id: u32) E!void {
        try p.b.sealBlock(id);
        p.b.switchToBlock(id);
    }
    fn statement(p: *Parser, ret: T) E!bool {
        if (p.depth >= 32) return bad;
        p.depth += 1;
        defer p.depth -= 1;
        const b = &p.b;
        if (p.eat("{")) {
            const mark = p.n;
            defer p.n = mark;
            var done = false;
            while (!p.eat("}")) {
                if (done) return bad;
                done = try p.statement(ret);
            }
            return done;
        }
        if (p.eat("return")) {
            try b.ret(try p.cast((try p.expr(0)).id, ret));
            try p.need(";");
            return true;
        }
        const counted = p.eat("for");
        const loop = counted or p.eat("while");
        if (loop or p.eat("if")) {
            const mark = p.n;
            defer p.n = mark;
            try p.need("(");
            if (counted) {
                if (!types.has(p.peek()) or try p.statement(ret)) return bad;
            }
            const head = if (loop) try b.createBlock() else b.current_block;
            if (loop) {
                try b.jump(head);
                b.switchToBlock(head);
            }
            const cond = try b.cmp(.cmp_ne, (try p.expr(0)).id, try b.constU64(0));
            var step: ?u32 = null;
            if (counted) {
                try p.need(";");
                const pre = p.eat("++");
                step = p.lookup(p.pop()) orelse return bad;
                if (p.vars[step.?].ptr) return bad;
                if (!pre) try p.need("++");
            }
            try p.need(")");
            const yes = try b.createBlock();
            const end = try b.createBlock();
            try b.branch(cond, yes, end);
            try p.enter(yes);
            if (types.has(p.peek())) return bad;
            const done = try p.statement(ret);
            if (step) |i| {
                if (done) return bad;
                const next = try b.add(try b.readVar(i, b.current_block), try b.constU64(1));
                try b.writeVar(i, b.current_block, try p.cast(next, p.vars[i].t));
            }
            if (!done) try b.jump(if (loop) head else end);
            if (loop) try b.sealBlock(head);
            try p.enter(end);
            if (!loop and p.eat("else")) {
                if (!done or types.has(p.peek())) return bad;
                return p.statement(ret);
            }
            return false;
        }
        const init = types.has(p.peek());
        const i = if (init) try p.declare(false) else p.lookup(p.pop()) orelse return bad;
        const v = p.vars[i];
        if (v.ptr) return bad;
        if (init) p.n -= 1;
        const token = p.pop();
        const id = if (eq(token, "=")) (try p.expr(0)).id else blk: {
            if (init or token.len != 2 or (token[0] != '+' and token[0] != '-' and token[0] != '^')) return bad;
            const rhs = if (token[1] == '=') (try p.expr(0)).id else try b.constU64(1);
            break :blk try b.binop(ops.get(token[0..1]).?.op, .u64, try b.readVar(i, b.current_block), rhs);
        };
        if (init) p.n += 1;
        try b.writeVar(i, b.current_block, try p.cast(id, v.t));
        try p.need(";");
        return false;
    }
    fn function(p: *Parser) E!void {
        const mark = p.n;
        defer p.n = mark;
        const ret = try p.ty();
        if (ret == .byte) return bad;
        const symbol = try p.name();
        try p.need("(");
        var args: [ssa.MAX_PARAMS]ssa.IrType = undefined;
        if (!p.eat("void") and !eq(p.peek(), ")")) while (true) {
            if (p.n - mark == args.len) return bad;
            const i = try p.declare(true);
            const v = p.vars[i];
            args[i - mark] = if (v.ptr) .ptr else v.t.ir();
            if (!p.eat(",")) break;
        };
        try p.need(")");
        const b = &p.b;
        b.* = try ssa.SsaBuilder.init(p.a, symbol, args[0 .. p.n - mark], ret.ir());
        defer b.deinit();
        try p.enter(try b.createBlock());
        for (mark..p.n) |i| {
            const id = try b.param(@intCast(i - mark));
            try b.writeVar(@intCast(i), 0, if (p.vars[i].ptr) id else try p.cast(id, p.vars[i].t));
        }
        if (!eq(p.peek(), "{") or !try p.statement(ret)) return bad;
        var f = try b.finish();
        errdefer f.deinit(p.a);
        _ = try p.m.addFunction(p.a, f);
    }
    fn unit(p: *Parser, target: S) E!void {
        while (p.eat("#")) {
            try p.need("include");
            const end = std.mem.indexOfScalar(u8, p.src, '\n') orelse return bad;
            const path = std.mem.trim(u8, p.src[0..end], " \r\t");
            if (path.len < 3 or path[0] != '<' or path[path.len - 1] != '>') return bad;
            for (headers(target).?) |h| {
                if (eq(h.name, path[1 .. path.len - 1])) break;
            } else return bad;
            p.src = p.src[end + 1 ..];
        }
        while (p.peek().len != 0) {
            if (p.eat("static")) try p.table() else try p.function();
        }
        if (p.m.functions.items.len == 0) return bad;
    }
};
/// Function names borrow the input. Reject the entire translation unit on any miss.
pub fn tryCompileCShimToSsa(a: A, src: S, target: S) !?ssa.Module {
    if (src.len > 65536) return null;
    var p: Parser = .{ .a = a, .src = src, .model = abi(target) orelse return null };
    p.unit(target) catch |err| {
        p.m.deinit(a);
        return if (err == bad) null else err;
    };
    return p.m;
}
