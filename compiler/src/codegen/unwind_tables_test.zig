//! Reads the tables as the unwinder and Rust's personality do, with code of its own.
const std = @import("std");
const tables = @import("unwind_tables.zig");
const macho = @import("macho_unwind.zig");
const elf64 = @import("elf64.zig");
const t = std.testing;
const mem = std.mem;

const Reader = struct {
    b: []const u8,
    at: usize,

    fn byte(r: *Reader) u8 {
        defer r.at += 1;
        return r.b[r.at];
    }

    fn word(r: *Reader) u32 {
        defer r.at += 4;
        return mem.readInt(u32, r.b[r.at..][0..4], .little);
    }

    fn relative(r: *Reader) usize {
        const from: i64 = @intCast(r.at);
        return @intCast(from + @as(i32, @bitCast(r.word())));
    }

    fn uleb(r: *Reader) u64 {
        var out: u64 = 0;
        var shift: u6 = 0;
        while (true) : (shift += 7) {
            const b = r.byte();
            out |= @as(u64, b & 0x7f) << shift;
            if (b & 0x80 == 0) return out;
        }
    }
};

const Found = struct { lsda: ?usize, personality: ?usize, size: u64, saved: [80]?u64 };

/// The entry at `at` of `.eh_frame`, checked to belong to `start..end`.
fn frame(image: []const u8, machine: tables.Machine, at: usize, start: usize, end: usize) !Found {
    var r: Reader = .{ .b = image, .at = at };
    const stop = r.word() + r.at;
    const back = r.at;
    var cie: Reader = .{ .b = image, .at = back - r.word() };
    var out: Found = .{ .lsda = null, .personality = null, .size = 0, .saved = @splat(null) };
    _ = cie.word();
    try t.expectEqual(0, cie.word());
    try t.expectEqual(1, cie.byte());
    const augmentation = mem.sliceTo(image[cie.at..], 0);
    cie.at += augmentation.len + 1;
    try t.expectEqual(1, cie.uleb());
    try t.expectEqual(0x78, cie.byte());
    try t.expectEqual(machine.ret, cie.byte());
    _ = cie.uleb();
    for (augmentation[1..]) |c| switch (c) {
        'P' => {
            try t.expectEqual(0x1b, cie.byte());
            out.personality = cie.relative();
        },
        'L', 'R' => try t.expectEqual(0x1b, cie.byte()),
        else => return error.Augmentation,
    };
    // The call itself leaves the return address on an Intel stack.
    if (machine.ret == 16) try t.expectEqualSlices(u8, &.{ 0x80 | 16, 1 }, image[cie.at..][0..2]);
    try t.expectEqual(start, r.relative());
    try t.expectEqual(end - start, r.word());
    const extra = r.uleb();
    const rules = r.at + extra;
    if (augmentation.len == 4) out.lsda = r.relative();
    try t.expectEqual(rules, r.at);
    while (r.at < stop) switch (r.byte()) {
        0 => {},
        0x0c => {
            try t.expectEqual(@as(u64, if (machine.ret == 16) 6 else 29), r.uleb());
            out.size = r.uleb();
        },
        0x05 => {
            const reg = r.uleb();
            try t.expect(reg >= 64);
            out.saved[reg] = r.uleb() * 8;
        },
        0x80...0xbf => |op| out.saved[op & 0x3f] = r.uleb() * 8,
        else => return error.Rule,
    };
    try t.expectEqual(stop, r.at);
    return out;
}

/// What the personality does at `ip`, an offset in the function: its search, which ends the program at a gap.
const Answer = union(enum) { terminate, pass, cleanup: u64, catches: u64 };

fn lookup(image: []const u8, lsda: usize, ip: u64) !Answer {
    var r: Reader = .{ .b = image, .at = lsda };
    try t.expectEqual(0xff, r.byte());
    try t.expectEqual(0xff, r.byte());
    try t.expectEqual(1, r.byte());
    const size = r.uleb();
    const actions = r.at + size;
    while (r.at < actions) {
        const start = r.uleb();
        const len = r.uleb();
        const pad = r.uleb();
        const action = r.uleb();
        if (ip < start) return .terminate;
        if (ip >= start + len) continue;
        if (pad == 0) return .pass;
        if (action == 0) return .{ .cleanup = pad };
        try t.expectEqual(1, image[actions + action - 1]);
        return .{ .catches = pad };
    }
    return .terminate;
}

/// The hint for `at`, found by halves as the system does.
fn indexed(info: []const u8, at: u32) ?u32 {
    const w = struct {
        fn f(b: []const u8, o: usize) u32 {
            return mem.readInt(u32, b[o..][0..4], .little);
        }
    }.f;
    const index = w(info, 20);
    const n = w(info, 24);
    var page: usize = 0;
    while (page + 1 < n and w(info, index + (page + 1) * 12) <= at) page += 1;
    if (page + 1 == n) return null;
    const second = w(info, index + page * 12 + 4);
    const count = mem.readInt(u16, info[second + 6 ..][0..2], .little);
    var low: usize = 0;
    var high: usize = count;
    while (high - low > 1) {
        const mid = (low + high) / 2;
        if (w(info, second + 8 + mid * 8) <= at) low = mid else high = mid;
    }
    const code = w(info, second + 8 + low * 8 + 4);
    return if (code == 0) null else code & 0xff_ffff;
}

test "rust.code unwind tables lead every address of a call to its frame and its pad" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const code = 0x1000;
    // Enough functions for several pages of the index and for numbers of two and three bytes.
    const functions = try a.alloc(tables.Function, 1300);
    var at: u32 = 0;
    for (functions, 0..) |*f, i| {
        const words: u32 = if (i % 97 == 5) 0 else @intCast(4 + i * 31 % 400 * @as(usize, if (i % 50 == 0) 60 else 1));
        f.* = .{ .start = at, .end = at + words * 4, .frame = null };
        at = f.end;
        if (words == 0 or i % 5 > 2) continue;
        const own = try a.create(tables.Frame);
        own.* = .{ .base = 29, .size = @intCast(16 + i % 300 * 16) };
        own.save(29, 0);
        own.save(30, 8);
        if (own.size >= 32) own.save(19, 16);
        // The low half of v9.
        if (own.size >= 48) own.save(tables.arm_vectors + 9, 32);
        f.frame = own;
        if (i % 5 != 1) continue;
        var list: std.ArrayList(@import("common.zig").Landing) = .empty;
        // The first call returns after one unit, the last as the function ends, and two follow each other.
        for ([_]u32{ 1, 2, words / 2 + 1, words }, 0..) |returns, k| {
            if (list.items.len != 0 and returns <= list.getLast().returns) continue;
            try list.append(a, .{ .returns = returns, .pad = 1 + returns % (words - 1), .catches = k % 2 == i % 2 });
        }
        f.landings = list.items;
    }
    var bytes: std.ArrayListUnmanaged(u8) = .empty;
    const made = try tables.write(a, &bytes, at, .arm, functions[1].start, functions);
    try t.expect(made.pads);
    try t.expectEqual(at + bytes.items.len, made.frames + made.len);
    const image = try a.alloc(u8, at + bytes.items.len);
    @memset(image[0..at], 0);
    @memcpy(image[at..], bytes.items);
    const info = try a.alloc(u8, @intCast(macho.size(&made)));
    macho.write(&made, info, code, code + at);

    for (functions) |f| {
        for ([_]u32{ f.start, f.end -| 1 }) |ip| {
            if (f.start == f.end) continue;
            const hint = indexed(info, code + ip) orelse {
                try t.expect(f.frame == null);
                continue;
            };
            const got = try frame(image, .arm, made.frames + hint, f.start, f.end);
            const want = f.frame.?;
            try t.expectEqual(want.size, got.size);
            try t.expectEqual(want.size, got.saved[29]);
            try t.expectEqual(want.size - 8, got.saved[30]);
            try t.expectEqual(if (want.size >= 32) @as(?u64, want.size - 16) else null, got.saved[19]);
            try t.expectEqual(
                if (want.size >= 48) @as(?u64, want.size - 32) else null,
                got.saved[tables.arm_vectors + 9],
            );
            try t.expectEqual(f.landings.len != 0, got.lsda != null);
            const lsda = got.lsda orelse continue;
            try t.expectEqual(functions[1].start, got.personality);
            var next: usize = 0;
            var word: u32 = 1;
            while (word * 4 <= f.end - f.start) : (word += 1) {
                const answer = try lookup(image, lsda, word * 4 - 1);
                if (next == f.landings.len or f.landings[next].returns != word) {
                    try t.expectEqual(Answer.pass, answer);
                    continue;
                }
                const l = f.landings[next];
                next += 1;
                try t.expectEqual(
                    if (l.catches) Answer{ .catches = l.pad * 4 } else Answer{ .cleanup = l.pad * 4 },
                    answer,
                );
            }
            try t.expectEqual(f.landings.len, next);
        }
    }
    try t.expectEqual(null, indexed(info, code + at));

    // In a Linux program the unwinder starts at a program header.
    const program = try elf64.emitLinkedElf(a, .aarch64, .{
        .code = image[0..at],
        .rodata = image[at..],
        .unwind = made,
    });
    const elf = std.elf;
    const top = mem.bytesToValue(elf.Elf64_Ehdr, program[0..64]);
    const headers = mem.bytesAsSlice(
        elf.Elf64.Phdr,
        program[@intCast(top.e_phoff)..][0 .. @as(usize, top.e_phnum) * 56],
    );
    const base = headers[0].vaddr;
    const header: elf.Elf64.Phdr = for (headers) |h| {
        if (h.type == elf.PT.GNU_EH_FRAME) break h;
    } else return error.NoUnwindHeader;
    try t.expect(headers[0].type == .LOAD and
        header.offset + header.filesz <= headers[0].filesz and
        header.vaddr == base + header.offset);
    const start: usize = @intCast(for (mem.bytesAsSlice(
        elf.Elf64_Shdr,
        program[@intCast(top.e_shoff)..][0 .. @as(usize, top.e_shnum) * 64],
    )) |h| {
        if (h.sh_flags & elf.SHF_EXECINSTR != 0 and h.sh_size == at) break h.sh_offset;
    } else return error.NoText);
    const origin: i64 = @intCast(header.offset);
    var h: Reader = .{ .b = program, .at = @intCast(header.offset) };
    try t.expectEqual([4]u8{ 1, 0x1b, 0x03, 0x3b }, [4]u8{ h.byte(), h.byte(), h.byte(), h.byte() });
    try t.expectEqual(start + made.frames, h.relative());
    var left = h.word();
    for (functions) |f| {
        if (f.frame) |want| {
            left -= 1;
            try t.expectEqual(@as(i64, @intCast(start + f.start)), origin + @as(i32, @bitCast(h.word())));
            const got = try frame(
                program,
                .arm,
                @intCast(origin + @as(i32, @bitCast(h.word()))),
                start + f.start,
                start + f.end,
            );
            try t.expectEqual(want.size, got.size);
            if (got.personality) |p| try t.expectEqual(start + functions[1].start, p);
        }
    }
    try t.expectEqual(0, left);
    try t.expectEqual(header.offset + header.filesz, h.at);

    // A pad that the personality would read as none, a return outside the function, and pads without a frame.
    const frame_: tables.Frame = .{ .base = 29, .size = 16 };
    for ([_]tables.Function{
        .{ .start = 0, .end = 16, .frame = &frame_, .landings = &.{.{ .returns = 1, .pad = 0, .catches = false }} },
        .{ .start = 0, .end = 16, .frame = &frame_, .landings = &.{.{ .returns = 5, .pad = 1, .catches = false }} },
        .{
            .start = 0,
            .end = 16,
            .frame = &frame_,
            .landings = &.{
                .{ .returns = 2, .pad = 1, .catches = false },
                .{ .returns = 2, .pad = 3, .catches = false },
            },
        },
        .{ .start = 0, .end = 16, .frame = null, .landings = &.{.{ .returns = 1, .pad = 2, .catches = false }} },
    }) |bad| {
        var out: std.ArrayListUnmanaged(u8) = .empty;
        try t.expectError(error.InvalidLanding, tables.write(a, &out, 16, .arm, 0, &.{bad}));
    }
}

test "rust.code unwind tables of x86-64 say where its prologue keeps each register" {
    const ssa = @import("../ir/ssa/mod.zig");
    const x86 = @import("x86_64.zig");
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]u32{ 8, 64 }) |alignment| {
        var m: ssa.Module = .{};
        var b = try ssa.SsaBuilder.init(a, "caller", &.{.u64}, .u64);
        b.switchToBlock(try b.createBlock());
        try b.sealBlock(0);
        const own = try b.stackAlloc(64, alignment);
        const x = try b.param(0);
        const y = try b.mul(x, x);
        const z = try b.mul(y, x);
        const w = try b.add(z, x);
        const u = try b.add(w, y);
        const got = try b.call(1, .u64, &.{ try b.reinterpret(own, .u64), y, z });
        const normal = try b.createBlock();
        const pad = try b.createBlock();
        try b.unwind(normal, pad);
        for ([_]u32{ normal, pad }) |block| {
            try b.sealBlock(block);
            b.switchToBlock(block);
            const first = if (block == pad) try b.reinterpret(try b.caught(.cleanup), .u64) else got;
            try b.ret(try b.add(try b.add(first, x), try b.add(try b.add(y, z), try b.add(w, u))));
        }
        _ = try m.addFunction(a, try b.finish());
        var leaf = try ssa.SsaBuilder.init(a, "leaf", &.{ .u64, .u64, .u64 }, .u64);
        leaf.switchToBlock(try leaf.createBlock());
        try leaf.sealBlock(0);
        try leaf.ret(try leaf.param(0));
        m.personality = try m.addFunction(a, try leaf.finish());
        const c = try x86.compileModule(a, &m, .native);
        try t.expect(c.unwind.pads and c.unwind.entries[1].at == null);
        const code = c.functionBytes(0);
        const found = try frame(c.asBytes(), .x86_64, c.unwind.frames + c.unwind.entries[0].at.?, 0, code.len);
        try t.expectEqual(c.fn_byte_offsets.items[1], found.personality);
        try t.expectEqual(16, found.size);
        try t.expectEqual(16, found.saved[6]);
        const call = for (0..code.len - 5) |i| {
            if (code[i] == 0xe8 and
                mem.readInt(i32, code[i + 1 ..][0..4], .little) + @as(i64, @intCast(i + 5)) == found.personality.?)
            {
                break i;
            }
        } else return error.NoCall;
        // Decode the prologue up to `call` and verify every DWARF save offset matches either `push r` or `mov
        // [rbp+disp], r`.
        const decode = @import("x86_64/regalloc_decode.zig");
        const check = @import("regalloc_check.zig");
        const dec = decode.Decoder{ .code = code };
        var saved_below: [16]?u64 = @splat(null);
        var sp_below_rbp: i64 = 0;
        var has_rbp = false;
        var pos: u32 = 0;
        while (pos < call) {
            const s = dec.decode(pos).?;
            if (!has_rbp) {
                if (s.kind == .move and s.rd == 5 and s.a == check.SP) has_rbp = true;
            } else switch (s.kind) {
                .push => {
                    sp_below_rbp += 8;
                    if (s.a < 16) saved_below[s.a] = @intCast(16 + sp_below_rbp);
                },
                .store => if (s.base == 5 and s.a < 16 and s.width == 8) {
                    saved_below[s.a] = @intCast(16 - s.disp);
                },
                else => {},
            }
            pos = s.next;
        }
        var kept: usize = 0;
        for ([_]struct { u8, u8 }{ .{ 3, 3 }, .{ 12, 12 }, .{ 13, 13 }, .{ 14, 14 } }) |r| {
            const below = found.saved[r[0]] orelse continue;
            const actual = saved_below[r[1]] orelse return error.NotKeptThere;
            try t.expectEqual(below, actual);
            kept += 1;
        }
        try t.expect(kept >= 3);
        // The pad belongs to the byte before the return address.
        const returns = call + 5;
        try t.expect(try lookup(c.asBytes(), found.lsda.?, returns - 1) == .cleanup);
        try t.expectEqual(Answer.pass, try lookup(c.asBytes(), found.lsda.?, returns));
        _ = try elf64.emitExecutable(a, .{ .x86_64 = &c }, 0);
    }
}

test "rust.code unwind tables stay exact for shrink-wrapped x86-64 functions with landing pads" {
    const ssa = @import("../ir/ssa/mod.zig");
    const x86 = @import("x86_64.zig");
    const decode = @import("x86_64/regalloc_decode.zig");
    const check = @import("regalloc_check.zig");
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    var m: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "guarded_caller", &.{ .u64, .u64 }, .u64);
    const entry = try b.createBlock();
    const fast = try b.createBlock();
    const slow = try b.createBlock();
    const normal = try b.createBlock();
    const done = try b.createBlock();
    const pad = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const x = try b.param(0);
    const y = try b.param(1);
    try b.writeVar(0, entry, x);
    try b.writeVar(1, entry, y);
    try b.branch(try b.cmp(.cmp_eq, x, try b.constU64(0)), fast, slow);
    try b.sealBlock(fast);
    b.switchToBlock(fast);
    try b.ret(y);
    b.switchToBlock(slow);
    const i = try b.readVar(0, slow);
    const acc = try b.readVar(1, slow);
    const z = try b.mul(i, acc);
    const w = try b.add(z, x);
    const got = try b.call(1, .u64, &.{ i, acc, z });
    try b.unwind(normal, pad);
    try b.sealBlock(normal);
    b.switchToBlock(normal);
    const next_acc = try b.add(try b.add(got, acc), try b.add(z, w));
    const next_i = try b.sub(i, try b.constU64(1));
    try b.writeVar(0, normal, next_i);
    try b.writeVar(1, normal, next_acc);
    try b.branch(try b.cmp(.cmp_ne, next_i, try b.constU64(0)), slow, done);
    try b.sealBlock(slow);
    try b.sealBlock(done);
    b.switchToBlock(done);
    try b.ret(next_acc);
    try b.sealBlock(pad);
    b.switchToBlock(pad);
    const caught = try b.reinterpret(try b.caught(.cleanup), .u64);
    try b.ret(try b.add(try b.add(caught, x), try b.add(y, w)));
    _ = try m.addFunction(a, try b.finish());

    var leaf = try ssa.SsaBuilder.init(a, "leaf", &.{ .u64, .u64, .u64 }, .u64);
    leaf.switchToBlock(try leaf.createBlock());
    try leaf.sealBlock(0);
    try leaf.ret(try leaf.param(0));
    m.personality = try m.addFunction(a, try leaf.finish());

    const c = try x86.compileModule(a, &m, .native);
    try t.expect(c.unwind.pads and c.unwind.entries[1].at == null);
    const code = c.functionBytes(0);
    // Shrink-wrapping defers `push rbp` (`0x55`) off the entry instruction!
    if (code[0] == 0x55) return error.NotShrinkWrapped;

    const found = try frame(c.asBytes(), .x86_64, c.unwind.frames + c.unwind.entries[0].at.?, 0, code.len);
    try t.expectEqual(c.fn_byte_offsets.items[1], found.personality);
    try t.expectEqual(16, found.size);
    try t.expectEqual(16, found.saved[6]);
    const call = for (0..code.len - 5) |idx| {
        if (code[idx] == 0xe8 and
            mem.readInt(i32, code[idx + 1 ..][0..4], .little) + @as(i64, @intCast(idx + 5)) == found.personality.?)
        {
            break idx;
        }
    } else return error.NoCall;
    const dec = decode.Decoder{ .code = code };
    var saved_below: [16]?u64 = @splat(null);
    var sp_below_rbp: i64 = 0;
    var has_rbp = false;
    var pos: u32 = 0;
    while (pos < call) {
        const s = dec.decode(pos).?;
        if (!has_rbp) {
            if (s.kind == .move and s.rd == 5 and s.a == check.SP) has_rbp = true;
        } else if (s.kind == .push) {
            sp_below_rbp += 8;
            if (s.a < 16) saved_below[s.a] = @intCast(16 + sp_below_rbp);
        }
        pos = s.next;
    }
    if (!has_rbp) return error.NoRbp;
    var kept: usize = 0;
    for ([_]struct { u8, u8 }{ .{ 3, 3 }, .{ 12, 12 }, .{ 13, 13 }, .{ 14, 14 } }) |r| {
        const below = found.saved[r[0]] orelse continue;
        const actual = saved_below[r[1]] orelse return error.NotKeptThere;
        try t.expectEqual(below, actual);
        kept += 1;
    }
    if (kept < 3) return error.TooFewKept;
    const returns = call + 5;
    try t.expect(try lookup(c.asBytes(), found.lsda.?, returns - 1) == .cleanup);
    try t.expectEqual(Answer.pass, try lookup(c.asBytes(), found.lsda.?, returns));
    _ = try elf64.emitExecutable(a, .{ .x86_64 = &c }, 0);
}
