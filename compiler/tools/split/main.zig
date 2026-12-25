//! Splits one LLVM module into parts that are optimised at the same time, because LLVM uses one core for a module.
//!   split IN.bc DIR --parts=N [--inline=WORDS]     writes DIR/0.bc .. DIR/N-1.bc
//! Every part is the whole module less the bodies that another part has. So the numbers of types, values and metadata
//! stay the same, and nothing is encoded again: a body goes away as a whole block, which is aligned to a word, and a
//! symbol changes by its fixed-width fields, in place. It reads what std.zig.llvm.Builder writes and refuses the rest.
const std = @import("std");
const Linkage = std.zig.llvm.Builder.Linkage;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const mem = std.mem;

/// Codes and field places from LLVM's bitcode format, after the code of the record.
const block = struct {
    const identification = 13;
    const module = 8;
    const constants = 11;
    const function = 12;
    const strtab = 23;
};
const record = struct {
    const assembly = 4;
    const variable = 7;
    const function = 8;
    const alias = 14;
};
/// Codes of a constant.
const constant = struct {
    const set_type = 1;
    const aggregate = 7;
    const block_address = 21;
};
const VariableField = enum(u8) {
    name,
    name_len,
    type,
    is_const,
    init,
    linkage,
    alignment,
    section,
    visibility,
    thread_local,
    unnamed_addr,
    externally_initialized,
    dll,
    comdat,
    attributes,
    preemption,
};
const FunctionField = enum(u8) {
    name,
    name_len,
    type,
    call_conv,
    is_proto,
    linkage,
    attributes,
    alignment,
    section,
    visibility,
    gc,
    unnamed_addr,
    prologue,
    dll,
    comdat,
    prefix,
    personality,
    preemption,
    addr_space,
};
const AliasField = enum(u8) {
    name,
    name_len,
    type,
    addr_space,
    aliasee,
    linkage,
    visibility,
    dll,
    thread_local,
    unnamed_addr,
    preemption,
};
const hidden = 1;
const dso_local = 1;

const Cursor = struct {
    words: []align(1) u32,
    bit: usize = 0,

    fn get(c: *Cursor, n: usize) !u64 {
        if (n > 64 or c.bit + n > c.words.len * 32) return error.TruncatedBitcode;
        var out: u64 = 0;
        for (0..n) |i| {
            const at = c.bit + i;
            out |= @as(u64, mem.littleToNative(u32, c.words[at / 32]) >> @intCast(at % 32) & 1) << @intCast(i);
        }
        c.bit += n;
        return out;
    }

    fn vbr(c: *Cursor, n: usize) !u64 {
        var out: u64 = 0;
        var shift: usize = 0;
        while (true) : (shift += n - 1) {
            const chunk = try c.get(n);
            if (shift > 63) return error.InvalidBitcode;
            const top = @as(u64, 1) << @intCast(n - 1);
            out |= (chunk & (top - 1)) << @intCast(shift);
            if (chunk & top == 0) return out;
        }
    }

    fn set(c: *Cursor, at: usize, n: usize, value: u64) void {
        for (0..n) |i| {
            const bit = at + i;
            const mask = mem.nativeToLittle(u32, @as(u32, 1) << @intCast(bit % 32));
            const word = &c.words[bit / 32];
            word.* = if (value >> @intCast(i) & 1 == 1) word.* | mask else word.* & ~mask;
        }
    }

    /// A zero as long as the number that is there.
    fn clearVbr(c: *Cursor, f: Field) void {
        var at = f.bit;
        while (at < f.end) : (at += f.chunk) {
            c.set(at, f.chunk, 0);
            if (at + f.chunk < f.end) c.set(at + f.chunk - 1, 1, 1);
        }
    }

    fn alignWord(c: *Cursor) void {
        c.bit = mem.alignForward(usize, c.bit, 32);
    }
};

const Op = union(enum) { literal: u64, fixed: u8, vbr: u8, array, char6, blob };
/// Width 0: the value is not one fixed field, so it cannot change in place.
const Field = struct { value: u64, bit: usize = 0, width: u8 = 0, chunk: u8 = 0, end: usize = 0 };

fn readScalar(c: *Cursor, op: Op) !Field {
    const at = c.bit;
    return switch (op) {
        .literal => |v| .{ .value = v },
        .fixed => |n| .{ .value = try c.get(n), .bit = at, .width = n },
        .vbr => |n| .{ .value = try c.vbr(n), .bit = at, .chunk = n, .end = c.bit },
        .char6 => .{ .value = try c.get(6) },
        .array, .blob => error.InvalidBitcode,
    };
}

const Symbol = struct {
    kind: enum { variable, function, alias },
    name: [2]u64,
    linkage: Field,
    visibility: Field,
    preemption: Field,
    is_proto: Field = .{ .value = 0 },
    init: Field = .{ .value = 0 },
    /// Another part cannot have it at all: a function whose block addresses are taken, and the table of them.
    alone: bool = false,
    /// Every part has it whole: the target of an alias, since an alias cannot stand for a declaration.
    everywhere: bool = false,
    /// Of its body.
    from: usize = 0,
    to: usize = 0,
    owner: usize = 0,
    /// Its owner is that of this symbol.
    beside: ?usize = null,

    /// Neither a declaration nor a constant without a name, of which each part has its own copy.
    fn defined(s: Symbol) bool {
        return switch (s.kind) {
            .function => s.is_proto.value == 0,
            .variable => s.init.value != 0 and s.name[1] != 0,
            .alias => true,
        };
    }

    fn copied(s: Symbol, inlined: usize) bool {
        return !s.alone and (s.everywhere or s.kind != .function or s.to - s.from <= inlined);
    }

    fn set(s: Symbol, c: *Cursor, linkage: Linkage) !void {
        for ([_]Field{
            s.linkage,
            s.visibility,
            s.preemption,
        }, [_]u64{ @backingInt(linkage), hidden, dso_local }) |f, value| {
            if (f.width == 0) return error.UnsupportedSymbolField;
            c.set(f.bit, f.width, value);
        }
    }
};

const Module = struct {
    words: []align(1) u32,
    /// The word that holds the length of the module block.
    length: usize,
    symbols: []Symbol,
    /// The characters of the module's assembly, which defines its symbols in one part only.
    assembly: []const Field,

    fn parse(a: A, words: []align(1) u32) !Module {
        var c = Cursor{ .words = words };
        if (try c.get(32) != 0xdec04342) return error.NotBitcode;
        var symbols: ArrayList(Symbol) = .empty;
        var assembly: ArrayList(Field) = .empty;
        var bodies: ArrayList([2]usize) = .empty;
        // The function that a constant is a block address of, by the number of the constant.
        var blocks: std.AutoHashMapUnmanaged(u64, u64) = .empty;
        var length: ?usize = null;
        var named = false;
        while (c.bit < words.len * 32) {
            const b = try enter(&c, 2);
            const end = b.end;
            switch (b.id) {
                block.module => {
                    if (length != null) return error.UnsupportedSecondModule;
                    length = b.body - 1;
                    try readModule(a, &c, b, &symbols, &assembly, &bodies, &blocks);
                },
                block.identification => {},
                block.strtab => named = true,
                // A symbol table would name what a part no longer has.
                else => return error.UnsupportedTopBlock,
            }
            c.bit = end * 32;
        }
        if (!named) return error.TruncatedBitcode;
        var next: usize = 0;
        for (symbols.items) |*s| {
            if (s.kind != .function or s.is_proto.value == 1) continue;
            if (next == bodies.items.len) return error.MissingFunctionBody;
            s.from, s.to = bodies.items[next];
            next += 1;
        }
        if (next != bodies.items.len) return error.FunctionBodyWithoutName;
        var of = blocks.valueIterator();
        while (of.next()) |f| symbols.items[@intCast(f.*)].alone = true;
        for (symbols.items) |*s| switch (s.kind) {
            .function => {},
            .variable => if (s.init.value != 0) if (blocks.get(s.init.value - 1)) |f| {
                s.alone = true;
                s.beside = @intCast(f);
            },
            .alias => {
                const to = &symbols.items[s.beside.?];
                if (to.kind == .alias or !to.defined() or to.alone) return error.UnsupportedAlias;
                to.everywhere = true;
            },
        };
        return .{
            .words = words,
            .length = length orelse return error.NoModule,
            .symbols = symbols.items,
            .assembly = assembly.items,
        };
    }

    const Block = struct { id: u64, width: usize, start: usize, body: usize, end: usize };

    /// `width` is the width of an abbreviation id around the block.
    fn enter(c: *Cursor, width: usize) !Block {
        const start = c.bit;
        if (try c.get(width) != 1) return error.InvalidBitcode;
        const id = try c.vbr(8);
        const inner = try c.vbr(4);
        c.alignWord();
        const len = try c.get(32);
        const body = c.bit / 32;
        if (len > c.words.len - body) return error.TruncatedBitcode;
        return .{
            .id = id,
            .width = @intCast(inner),
            .start = start,
            .body = body,
            .end = body + @as(usize, @intCast(len)),
        };
    }

    fn readModule(
        a: A,
        c: *Cursor,
        module: Block,
        symbols: *ArrayList(Symbol),
        assembly: *ArrayList(Field),
        bodies: *ArrayList([2]usize),
        blocks: *std.AutoHashMapUnmanaged(u64, u64),
    ) !void {
        var records = Records{ .a = a, .c = c, .width = module.width };
        while (try records.next()) |item| switch (item) {
            .record => |fields| if (fields[0].value == record.assembly)
                try assembly.appendSlice(a, fields[1..])
            else
                try addSymbol(a, fields[0].value, fields[1..], symbols),
            .block => |b| {
                switch (b.id) {
                    block.function => {
                        // Only then can the block go without a change to what is around it.
                        if (b.start % 32 != 0) return error.UnalignedFunctionBody;
                        try bodies.append(a, .{ b.start / 32, b.end });
                    },
                    block.constants => try readConstants(a, c, b, symbols.items, blocks),
                    else => {},
                }
                c.bit = b.end * 32;
            },
        };
    }

    fn readConstants(
        a: A,
        c: *Cursor,
        constants: Block,
        symbols: []const Symbol,
        blocks: *std.AutoHashMapUnmanaged(u64, u64),
    ) !void {
        var records = Records{ .a = a, .c = c, .width = constants.width };
        var id: u64 = symbols.len;
        while (try records.next()) |item| switch (item) {
            .block => return error.UnsupportedConstants,
            .record => |fields| {
                switch (fields[0].value) {
                    constant.set_type => continue,
                    constant.block_address => {
                        if (fields.len != 4 or fields[2].value >= symbols.len) return error.InvalidBitcode;
                        try blocks.put(a, id, fields[2].value);
                    },
                    constant.aggregate => if (fields.len > 1) if (blocks.get(fields[1].value)) |f| {
                        for (fields[1..]) |f2| if (blocks.get(f2.value) != f) return error.UnsupportedBlockAddress;
                        try blocks.put(a, id, f);
                    },
                    else => {},
                }
                id += 1;
            },
        };
    }

    /// The records and blocks directly in one block.
    const Records = struct {
        a: A,
        c: *Cursor,
        width: usize,
        abbrevs: ArrayList([]const Op) = .empty,
        fields: ArrayList(Field) = .empty,

        /// The first field of a record is its code. The caller moves past a block.
        fn next(r: *Records) !?union(enum) { record: []const Field, block: Block } {
            const c = r.c;
            while (true) {
                const at = c.bit;
                const id = try c.get(r.width);
                switch (id) {
                    0 => return null,
                    1 => {
                        c.bit = at;
                        return .{ .block = try enter(c, r.width) };
                    },
                    2 => {
                        var ops: ArrayList(Op) = .empty;
                        const n = try c.vbr(5);
                        while (ops.items.len < n) {
                            try ops.append(
                                r.a,
                                if (try c.get(1) == 1) .{ .literal = try c.vbr(8) } else switch (try c.get(3)) {
                                    1 => .{ .fixed = std.math.cast(u8, try c.vbr(5)) orelse
                                        return error.InvalidBitcode },
                                    2 => .{ .vbr = std.math.cast(u8, try c.vbr(5)) orelse return error.InvalidBitcode },
                                    3 => .array,
                                    4 => .char6,
                                    5 => .blob,
                                    else => return error.InvalidBitcode,
                                },
                            );
                        }
                        try r.abbrevs.append(r.a, ops.items);
                    },
                    3 => {
                        r.fields.clearRetainingCapacity();
                        try r.fields.append(r.a, .{ .value = try c.vbr(6) });
                        for (0..@intCast(try c.vbr(6))) |_| try r.fields.append(r.a, try readScalar(c, .{ .vbr = 6 }));
                        return .{ .record = r.fields.items };
                    },
                    else => {
                        if (id - 4 >= r.abbrevs.items.len) return error.InvalidBitcode;
                        const ops = r.abbrevs.items[@intCast(id - 4)];
                        r.fields.clearRetainingCapacity();
                        for (ops, 0..) |op, i| switch (op) {
                            .array => {
                                if (i + 2 != ops.len) return error.InvalidBitcode;
                                for (0..@intCast(try c.vbr(6))) |_| {
                                    try r.fields.append(r.a, try readScalar(c, ops[i + 1]));
                                }
                                break;
                            },
                            .blob => return error.UnsupportedBlob,
                            else => try r.fields.append(r.a, try readScalar(c, op)),
                        };
                        if (r.fields.items.len == 0) return error.InvalidBitcode;
                        return .{ .record = r.fields.items };
                    },
                }
            }
        }
    };

    /// Every symbol, since values are numbered in their order.
    fn addSymbol(a: A, code: u64, fields: []const Field, symbols: *ArrayList(Symbol)) !void {
        const f = Fields{ .all = fields };
        switch (code) {
            record.function => try symbols.append(a, .{
                .kind = .function,
                .name = try f.name(FunctionField),
                .linkage = f.get(FunctionField.linkage),
                .visibility = f.get(FunctionField.visibility),
                .preemption = f.get(FunctionField.preemption),
                .is_proto = f.get(FunctionField.is_proto),
            }),
            record.variable => {
                const s: Symbol = .{
                    .kind = .variable,
                    .name = try f.name(VariableField),
                    .linkage = f.get(VariableField.linkage),
                    .visibility = f.get(VariableField.visibility),
                    .preemption = f.get(VariableField.preemption),
                    .init = f.get(VariableField.init),
                };
                // Each part has its own copy, which nobody may notice.
                if (s.name[1] == 0 and
                    (f.get(VariableField.is_const).value & 1 == 0 or f.get(VariableField.unnamed_addr).value != 1))
                {
                    return error.UnsupportedVariableWithoutName;
                }
                try symbols.append(a, s);
            },
            record.alias => {
                const s: Symbol = .{
                    .kind = .alias,
                    .name = try f.name(AliasField),
                    .linkage = f.get(AliasField.linkage),
                    .visibility = f.get(AliasField.visibility),
                    .preemption = f.get(AliasField.preemption),
                    .beside = @intCast(f.get(AliasField.aliasee).value),
                };
                // Functions and variables come before.
                if (s.beside.? >= symbols.items.len) return error.UnsupportedAlias;
                try symbols.append(a, s);
            },
            else => {},
        }
    }

    const Fields = struct {
        all: []const Field,

        fn name(f: Fields, comptime Names: type) ![2]u64 {
            if (f.all.len != @typeInfo(Names).@"enum".field_names.len) return error.InvalidBitcode;
            return .{ f.get(Names.name).value, f.get(Names.name_len).value };
        }

        fn get(f: Fields, field: anytype) Field {
            return f.all[@backingInt(field)];
        }
    };

    /// Neighbours stay together, since the compiler that wrote the module put a caller near what it calls.
    fn share(m: Module, parts: usize) void {
        var total: usize = 0;
        for (m.symbols) |s| total += s.to - s.from;
        var before: usize = 0;
        for (m.symbols) |*s| {
            s.owner = @min(parts - 1, before * parts / @max(total, 1));
            before += s.to - s.from;
        }
        for (m.symbols) |*s| {
            if (s.beside) |of| {
                s.owner = m.symbols[of].owner;
            }
        }
    }

    /// `inlined`: bodies up to this many words are in every part, for inlining only.
    fn part(m: Module, a: A, index: usize, inlined: usize) ![]const u32 {
        const words = try a.alloc(u32, m.words.len);
        @memcpy(words, m.words);
        var c = Cursor{ .words = words };
        var out: ArrayList(u32) = try .initCapacity(a, words.len);
        var from: usize = 0;
        if (index != 0) {
            for (m.assembly) |char| {
                if (char.width != 8) return error.UnsupportedAssembly;
                c.set(char.bit, char.width, ' ');
            }
        }
        for (m.symbols) |s| {
            if (!s.defined()) continue;
            const linkage: Linkage = @fromBackingInt(@intCast(s.linkage.value));
            const mine = s.owner == index;
            switch (linkage) {
                .private, .internal => {},
                .external, .weak_odr => if (mine) continue,
                .weak,
                .linkonce,
                .linkonce_odr,
                .available_externally,
                .appending,
                .common,
                .extern_weak,
                => return error.UnsupportedLinkage,
            }
            if (mine) {
                // Nothing outside its function names a table of blocks.
                if (s.kind != .variable or !s.alone) try s.set(&c, .external);
            } else if (s.copied(inlined)) {
                try s.set(&c, .available_externally);
            } else {
                try s.set(&c, .external);
                if (s.kind == .function) c.set(s.is_proto.bit, s.is_proto.width, 1) else c.clearVbr(s.init);
            }
        }
        for (m.symbols) |s| {
            if (s.kind != .function or !s.defined() or s.owner == index or s.copied(inlined)) continue;
            out.appendSliceAssumeCapacity(words[from..s.from]);
            from = s.to;
        }
        const dropped = from - out.items.len;
        out.appendSliceAssumeCapacity(words[from..]);
        const length = mem.littleToNative(u32, out.items[m.length]);
        out.items[m.length] = mem.nativeToLittle(u32, length - @as(u32, @intCast(dropped)));
        return out.items;
    }
};

pub fn main(init: std.process.Init) !void {
    const a = init.arena.allocator();
    const io = init.io;
    const args = try init.minimal.args.toSlice(a);
    if (args.len < 4) return error.ExpectedModuleDirectoryAndParts;
    var parts: usize = 0;
    var inlined: usize = 0;
    for (args[3..]) |arg| {
        if (mem.startsWith(u8, arg, "--parts=")) {
            parts = try std.fmt.parseInt(usize, arg["--parts=".len..], 10);
        } else if (mem.startsWith(u8, arg, "--inline=")) {
            inlined = try std.fmt.parseInt(usize, arg["--inline=".len..], 10);
        } else return error.UnknownArgument;
    }
    if (parts == 0) return error.ExpectedParts;
    const cwd = std.Io.Dir.cwd();
    const bytes = try cwd.readFileAlloc(io, args[1], a, .limited(1 << 30));
    if (bytes.len % 4 != 0) return error.NotBitcode;
    const m = try Module.parse(a, mem.bytesAsSlice(u32, bytes));
    m.share(parts);
    try cwd.createDirPath(io, args[2]);
    for (0..parts) |i| {
        const words = try m.part(a, i, inlined);
        try cwd.writeFile(io, .{
            .sub_path = try std.fmt.allocPrint(a, "{s}/{d}.bc", .{ args[2], i }),
            .data = mem.sliceAsBytes(words),
        });
    }
}

test "each part has its own bodies, and numbers stay in place" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Builder = std.zig.llvm.Builder;
    var b = try Builder.init(.{ .allocator = a });
    const ty = try b.fnType(.void, &.{}, .normal);
    const names = [_]S{ "first", "second", "third" };
    for (names, 0..) |name, i| {
        const f = try b.addFunction(ty, try b.strtabString(name), .default);
        f.setLinkage(.internal, &b);
        var wip = try Builder.WipFunction.init(&b, .{ .function = f, .strip = true });
        wip.cursor = .{ .block = try wip.block(0, "Entry") };
        // The last is the longest.
        for (0..if (i == 2) 40 else 1) |_| _ = try wip.call(.normal, .ccc, .none, ty, f.toValue(&b), &.{}, "");
        _ = try wip.retVoid();
        try wip.finish();
    }
    const v = try b.addVariable(try b.strtabString("count"), .i32, .default);
    try v.setInitializer(try b.intConst(.i32, 7), &b);
    v.ptrConst(&b).global.setLinkage(.internal, &b);
    const words = try a.dupe(
        u32,
        try b.toBitcode(a, .{ .name = "t", .version = .{ .major = 0, .minor = 1, .patch = 0 } }),
    );
    const m = try Module.parse(a, words);
    try t.expectEqual(4, m.symbols.len);
    m.share(2);
    try t.expectEqualSlices(
        usize,
        &.{ 0, 0, 0, 1 },
        &.{ m.symbols[0].owner, m.symbols[1].owner, m.symbols[2].owner, 1 },
    );
    m.symbols[3].owner = 1;
    for (0..2) |i| {
        for ([_]usize{ 0, 1 << 20 }) |inlined| {
            const part = try Module.parse(a, @constCast(try m.part(a, i, inlined)));
            try t.expect(inlined == 0 or part.words.len == words.len);
            for (m.symbols, part.symbols) |old, new| {
                const mine = old.owner == i;
                const copied = old.kind == .variable or inlined != 0;
                try t.expectEqualSlices(u64, &old.name, &new.name);
                try t.expectEqual(
                    @as(u64, @backingInt(@as(Linkage, if (mine or !copied) .external else .available_externally))),
                    new.linkage.value,
                );
                try t.expectEqual(hidden, new.visibility.value);
                try t.expectEqual(old.defined() and (mine or copied), new.defined());
            }
        }
    }
    // Truncated anywhere: an error, never a read past the end.
    for (1..words.len) |n| try t.expect(std.meta.isError(Module.parse(a, words[0..n])));
}

test "a number can become a zero of the same length" {
    const t = std.testing;
    var words: [4]u32 = @splat(0xffffffff);
    var c = Cursor{ .words = &words, .bit = 3 };
    for ([_]u64{ 0x21, 0x22, 0x1 }) |chunk| {
        c.set(c.bit, 6, chunk);
        c.bit += 6;
    }
    c.bit = 3;
    const f = try readScalar(&c, .{ .vbr = 6 });
    try t.expectEqual(1 | 2 << 5 | 1 << 10, f.value);
    c.clearVbr(f);
    c.bit = 3;
    try t.expectEqual(0, try c.vbr(6));
    try t.expectEqual(f.end, c.bit);
    try t.expectEqual(1, try c.get(1));
}
