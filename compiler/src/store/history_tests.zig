const std = @import("std");
const t = std.testing;
const gpa = t.allocator;
const item = @import("item_store.zig");
const h = @import("history.zig");
const History = h.SymbolHistoryStore;

test "rollback restores B's last green machine code and leaves A and C untouched" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = ".zig-cache/tmp/" ++ tmp.sub_path;
    var store = try item.ItemStore.init(gpa, root);
    defer store.deinit(gpa);
    var log = try History.open(gpa, root);
    defer log.deinit(gpa);

    const symbols = [_]h.SymbolHash{ h.hashSymbol("A"), h.hashSymbol("B"), h.hashSymbol("C") };
    // MOV W0, #n followed by RET.
    const code = [_][2]u32{
        .{ 0x52800020, 0xd65f03c0 },
        .{ 0x52800040, 0xd65f03c0 },
        .{ 0x52800060, 0xd65f03c0 },
        .{ 0x52800080, 0xd65f03c0 },
        .{ 0x528000a0, 0xd65f03c0 },
    };
    var commits: [code.len]h.HistoryRecord = undefined;
    for (&code, &commits, 0..) |*words, *record, i| {
        const key = item.computeBzoKey(@splat(@intCast(i)), @splat(0), .jit, 1);
        const symbol = if (i < symbols.len) symbols[i] else symbols[1];
        record.* = try log.commitSymbolBzo(&store, gpa, symbol, key, .{
            .code_words = words,
            .rodata = "",
            .relocs = &.{},
        }, if (i < symbols.len) .green else .broken, i);
        try t.expectEqualSlices(u32, words, (try log.resolveBzo(&store, gpa, symbol)).codeWords());
    }
    store.evictCache();
    const restored = try log.rollbackSymbol(gpa, symbols[1], 5);
    try t.expectEqual(commits[4].val_id, restored.prev_val_id);
    for (symbols, 0..) |symbol, i| {
        try t.expectEqual(commits[i].val_id, log.currentValId(symbol).?);
        try t.expectEqualSlices(u32, &code[i], (try log.resolveBzo(&store, gpa, symbol)).codeWords());
        const chain = try log.symbolHistory(gpa, symbol);
        defer gpa.free(chain);
        try t.expectEqual(@as(usize, if (i == 1) 4 else 1), chain.len);
        try t.expectEqualDeep(commits[i], chain[chain.len - 1]);
    }
}

test "newest first audit trail skips unrelated commits and preserves broken versions" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var log = try History.open(gpa, ".zig-cache/tmp/" ++ tmp.sub_path);
    defer log.deinit(gpa);
    const s = h.hashSymbol("target");
    const other = h.hashSymbol("other");
    _ = try log.commitSymbol(gpa, s, @splat(1), .green, 11);
    _ = try log.commitSymbol(gpa, other, @splat(7), .broken, 22);
    try t.expectError(error.NoGreenVersion, log.rollbackSymbol(gpa, other, 23));
    _ = try log.commitSymbol(gpa, s, @splat(2), .green, 33);
    _ = try log.commitSymbol(gpa, s, @splat(3), .broken, 44);
    _ = try log.rollbackSymbol(gpa, s, 55);
    _ = try log.rollbackSymbol(gpa, s, 66);
    try t.expectError(error.NoRollbackTarget, log.rollbackSymbol(gpa, s, 77));

    const chain = try log.symbolHistory(gpa, s);
    defer gpa.free(chain);
    const values = [_]u8{ 1, 2, 3, 2, 1 };
    const seqs = [_]u64{ 6, 5, 4, 3, 1 };
    const statuses = [_]h.Status{ .rolled_back, .rolled_back, .broken, .green, .green };
    try t.expectEqual(values.len, chain.len);
    for (chain, 0..) |r, i| {
        const root = i + 1 == values.len;
        try t.expectEqual(s, r.symbol_hash);
        try t.expectEqual(@as(h.ValId, @splat(values[i])), r.val_id);
        try t.expectEqual(@as(h.ValId, @splat(if (root) 0 else values[i + 1])), r.prev_val_id);
        try t.expectEqual(if (root) h.NO_PREV_RECORD else seqs[i + 1] - 1, r.prev_record_idx);
        try t.expectEqual(@backingInt(statuses[i]), r.status);
        try t.expectEqual(seqs[i], r.seq);
        try t.expectEqual(seqs[i] * 11, r.timestamp_ns);
    }
}

test "reopen reconstructs heads without explicit sync and rejects one flipped root bit" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = ".zig-cache/tmp/" ++ tmp.sub_path;
    const s = h.hashSymbol("persist");
    const before = blk: {
        var log = try History.open(gpa, root);
        defer log.deinit(gpa);
        _ = try log.commitSymbol(gpa, s, @splat(5), .green, 1);
        _ = try log.commitSymbol(gpa, s, @splat(6), .broken, 2);
        break :blk try log.symbolHistory(gpa, s);
    };
    defer gpa.free(before);
    {
        var log = try History.open(gpa, root);
        defer log.deinit(gpa);
        try t.expectEqual(before[0].val_id, log.currentValId(s).?);
        const after = try log.symbolHistory(gpa, s);
        defer gpa.free(after);
        try t.expectEqualDeep(before, after);
        try t.expectEqual(before[1].val_id, (try log.rollbackSymbol(gpa, s, 3)).val_id);
        try log.sync();
    }
    const file = try tmp.dir.openFile(t.io, "symbol_history.bzh", .{ .mode = .read_write });
    defer file.close(t.io);
    try file.writePositionalAll(t.io, &.{s[0] ^ 1}, 64);
    try t.expectError(error.CorruptDigest, History.open(gpa, root));
}

test "remapping preserves lineage through multiple capacity doublings" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = ".zig-cache/tmp/" ++ tmp.sub_path;
    const s = h.hashSymbol("grow");
    {
        var log = try History.open(gpa, root);
        defer log.deinit(gpa);
        for (0..1024) |i| _ = try log.commitSymbol(gpa, s, @splat(@truncate(i)), .green, i);
    }
    var log = try History.open(gpa, root);
    defer log.deinit(gpa);
    const chain = try log.symbolHistory(gpa, s);
    defer gpa.free(chain);
    try t.expectEqual(1024, chain.len);
    for (chain, 0..) |r, i| try t.expectEqual(1023 - i, r.timestamp_ns);
    try t.expectEqual(@as(h.ValId, @splat(254)), (try log.rollbackSymbol(gpa, s, 1024)).val_id);
}

test "broken commit after multi-step rollback reverts to rolled-back green, not stale newer green" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = ".zig-cache/tmp/" ++ tmp.sub_path;
    const s = h.hashSymbol("multi_rollback");
    {
        var log = try History.open(gpa, root);
        defer log.deinit(gpa);
        _ = try log.commitSymbol(gpa, s, @splat(1), .green, 1);
        _ = try log.commitSymbol(gpa, s, @splat(2), .green, 2);
        _ = try log.commitSymbol(gpa, s, @splat(3), .broken, 3);
        try t.expectEqual(@as(h.ValId, @splat(2)), (try log.rollbackSymbol(gpa, s, 4)).val_id);
        try t.expectEqual(@as(h.ValId, @splat(1)), (try log.rollbackSymbol(gpa, s, 5)).val_id);
        _ = try log.commitSymbol(gpa, s, @splat(4), .broken, 6);
        try t.expectEqual(@as(h.ValId, @splat(1)), (try log.rollbackSymbol(gpa, s, 7)).val_id);
    }
    var reopened = try History.open(gpa, root);
    defer reopened.deinit(gpa);
    try t.expectEqual(@as(h.ValId, @splat(1)), reopened.currentValId(s).?);
}

fn now() std.Io.Clock.Timestamp {
    return std.Io.Clock.Timestamp.now(t.io, .boot);
}

test "rollback latency from broken head over 10000 commits" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var log = try History.open(gpa, ".zig-cache/tmp/" ++ tmp.sub_path);
    defer log.deinit(gpa);
    const s = h.hashSymbol("bench");
    const green: h.ValId = @splat(1);
    _ = try log.commitSymbol(gpa, s, green, .green, 0);
    var samples: [10_000]u64 = undefined;
    var total: u64 = 0;
    for (&samples, 0..) |*ns, i| {
        _ = try log.commitSymbol(gpa, s, @splat(2), .broken, 2 * i + 1);
        const start = now();
        const record = try log.rollbackSymbol(gpa, s, 2 * i + 2);
        ns.* = @intCast(start.durationTo(now()).raw.toNanoseconds());
        total += ns.*;
        try t.expectEqual(green, record.val_id);
    }
    std.mem.sortUnstable(u64, &samples, {}, std.sort.asc(u64));
    std.debug.print("[history_rollback] avg={d} ns p99={d} ns\n", .{ total / samples.len, samples[9899] });
    if (@import("builtin").mode == .fast) try t.expect(total < samples.len * 1000);
}
