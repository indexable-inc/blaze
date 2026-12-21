const fixture = @import("fixture.zig");
const n = fixture.n;
const std = @import("std");
const builtin = @import("builtin");
const t = std.testing;
const a = t.allocator;
const smp = std.heap.smp_allocator;
const lex = @import("../simd_lex.zig");
const wp = @import("../work_pool.zig");
const fast = builtin.mode == .fast;
const mode = @tagName(builtin.mode);
const print = std.debug.print;

fn parity(src: []const u8) !usize {
    var scalar = try lex.lexScalar(a, src);
    defer scalar.deinit(a);
    var vector = try lex.lex(a, src);
    defer vector.deinit(a);
    const tags = try a.alloc(u8, src.len + 1);
    defer a.free(tags);
    const starts = try a.alloc(u32, src.len + 1);
    defer a.free(starts);
    try t.expectEqual(0, scalar.invalid_count);
    for ([_]lex.TokenStream{ vector, lex.lexIntoBuffers(src, tags, starts) }) |actual| {
        try t.expectEqual(0, actual.invalid_count);
        try t.expectEqual(scalar.len, actual.len);
        try t.expectEqualSlices(u8, scalar.tags, actual.tags);
        try t.expectEqualSlices(u32, scalar.starts, actual.starts);
    }
    return scalar.len;
}

test "simd_lex: 5 bytes/token SoA layout & edge cases exact equivalence with scalar reference" {
    comptime {
        if (lex.bytes_per_token != 5) @compileError("expected five bytes per token");
    }
    const rust =
        \\r"..." r#"..."# r##"a"#b"## br#"..."# cr#"..."#
        \\/* /* /* nested */ */ */
        \\/// outer
        \\//! inner
        \\/** */ fn café<'a>(变量: &'a str) -> &'static str { "λ" }
        \\'a 'static '_ 'a' '\\' '\'' '\x7f' '\u{1F600}' b'x' b'\\'
        \\1..2 1..=2 1.abs() 1.0 1.5e-3 0xDEAD_BEEF_usize 0b1010_0101
        \\..= ... .. :: -> => <<= >>= << >> <= >= == != += -= *= /= %= &= |= ^= && ||
    ;
    for ([_][]const u8{ "", rust, "\xef\xbb\xbf" ++ rust, "#!/usr/bin/env rust\nfn main() {}", "#![allow(dead_code)]\nfn main() {}" }) |src| _ = try parity(src);
    inline for (0..16) |tail| {
        const run = @as([48 + tail]u8, @splat('a'));
        _ = try parity(@as([48 + tail]u8, @splat(' ')) ++ run ++ " " ++ @as([48 + tail]u8, @splat('9')) ++ " \"" ++ run ++ "\\n\" r##\"" ++ run ++ "\"## /*" ++ run ++ "*/ //" ++ run ++ "\nend");
    }
}

test "simd_lex: ALL 105 unmodified ripgrep files exact scalar parity + 1-core MB/s + 18-core parallel lex benchmark" {
    var c = try fixture.Corpus.load();
    defer c.deinit();
    const pool = try wp.WorkPool.init(smp, t.io, 18);
    defer pool.deinit();
    const files = try wp.readFilesParallel(pool, smp, c.paths, .mmap);
    defer fixture.release(files);
    var expected: usize = 0;
    for (files, c.paths) |file, path| {
        errdefer print("parity failed for {s}\n", .{path});
        expected += try parity(file.data);
    }
    var scratch = try wp.BumpArena.init(a, wp.DEFAULT_ARENA_BYTES);
    defer scratch.deinit(a);
    const rounds = if (fast) 50 else 2;
    var one = std.math.inf(f64);
    for (0..rounds + 1) |round| {
        var total: usize = 0;
        const start = fixture.now();
        for (files) |file| total += try fixture.scan(file.data, &scratch);
        const elapsed = fixture.us(start);
        try t.expectEqual(expected, total);
        if (round != 0) one = @min(one, elapsed);
    }
    const throughput = @as(f64, @floatFromInt(c.bytes)) / one;
    print("[ARCH3 LEX 1-CORE] mode={s} files={d} bytes={d} tokens={d} elapsed={d:.3}ms throughput={d:.1} MB/s/core\n", .{ mode, n, c.bytes, expected, one / 1000, throughput });
    var batch = fixture.Batch{ .files = files };
    var many = std.math.inf(f64);
    for (0..rounds + 1) |round| {
        pool.resetAllArenas();
        const start = fixture.now();
        const total = try batch.run(pool);
        const elapsed = fixture.us(start);
        try t.expectEqual(expected, total);
        if (round != 0) many = @min(many, elapsed);
    }
    print("[ARCH3 LEX 18-CORE] mode={s} threads={d} files={d} bytes={d} tokens={d} elapsed={d:.3}ms speedup={d:.2}x\n", .{ mode, pool.threadCount(), n, c.bytes, expected, many / 1000, one / many });
    if (fast) {
        // Generous CI/multi-agent load-resilient floors; headline M5 Max targets (>1,000 MB/s/core, <0.25ms 18-core) are printed above.
        try t.expect(throughput > 200);
        try t.expect(many < 5000);
    }
}

test "bulk workspace token and hash parity across dispatch boundaries" {
    const pages = std.heap.page_allocator;
    var bulk = lex.Bulk{ .prefer_streaming = true };
    defer bulk.deinit();
    const line = "fn foo() { /* outer /* inner */ end */ log(\"/*\"); } // }\n";
    const large = 16 * 1024 * 1024;
    const input = try pages.alloc(u8, large + 63);
    defer pages.free(input);
    for (input, 0..) |*b, i| b.* = line[i % line.len];
    const masks = try pages.alloc(lex.Masks, lex.maskCount(input.len));
    defer pages.free(masks);
    const tags = try pages.alloc(u8, input.len + 1);
    defer pages.free(tags);
    const starts = try pages.alloc(u32, input.len + 1);
    defer pages.free(starts);
    for ([_]usize{ 0, 63, 64, 65, 4095, 4096, 8195, large + 63 }) |len| {
        const src = input[0..len];
        var expected = try lex.lexScalar(pages, src);
        defer expected.deinit(pages);
        const actual = try bulk.tokenize(src, masks[0..lex.maskCount(len)], tags, starts);
        try t.expectEqual(expected.invalid_count, actual.invalid_count);
        try t.expectEqualSlices(u8, expected.tags, actual.tags);
        try t.expectEqualSlices(u32, expected.starts, actual.starts);
    }
    for ([_]usize{ 0, 1025, large }) |len| {
        var digest: [32]u8 = undefined;
        std.crypto.hash.Blake3.hash(input[0..len], &digest, .{});
        try t.expectEqualSlices(u8, &digest, &try bulk.hash(input[0..len]));
    }
}

const WorkspaceLexBatch = @import("../../front/workspace_lex.zig").WorkspaceLexBatch;

test "WorkspaceLexBatch: 105 unmodified ripgrep sources match on parallel NEON and forced Metal" {
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    var corpus = try fixture.Corpus.load();
    defer corpus.deinit();
    const pool = try wp.WorkPool.init(smp, t.io, 18);
    defer pool.deinit();
    const files = try wp.readFilesParallel(pool, smp, corpus.paths, .mmap);
    defer fixture.release(files);
    var sources: [n][]const u8 = undefined;
    var reference = std.crypto.hash.Blake3.init(.{});
    for (files, &sources) |file, *source| {
        source.* = file.data;
        reference.update(file.data);
    }
    var digest: [32]u8 = undefined;
    reference.final(&digest);
    const neon = try measureWorkspace("ripgrep", &sources, corpus.bytes, .gpu);
    try t.expectEqualSlices(u8, &digest, &neon.workspace_blake3);
}

// Cold means the first dispatch for this corpus. Earlier tests may have populated the process cache.
fn measureWorkspace(label: []const u8, sources: []const []const u8, bytes: usize, route: WorkspaceLexBatch.Mode) !WorkspaceLexBatch.Telemetry {
    var cpu = try WorkspaceLexBatch.init(a, sources);
    defer cpu.deinit();
    var gpu = try WorkspaceLexBatch.init(a, sources);
    defer gpu.deinit();
    const neon = try cpu.run(t.io, .cpu);
    try t.expect(neon.backend == .neon_parallel);
    try t.expectEqual(sources.len, neon.file_count);
    try t.expectEqual(bytes, neon.total_bytes);
    try t.expectEqual(lex.maskCount(bytes), cpu.masks.len);
    try t.expect(neon.structural_tokens > 0);

    var runs: [2]WorkspaceLexBatch.Telemetry = undefined;
    for (&runs) |*stats| {
        @memset(std.mem.sliceAsBytes(gpu.masks), 0xff);
        stats.* = try gpu.run(t.io, route);
        try t.expect(stats.backend == .metal_gpu);
        try t.expectEqual(sources.len, stats.file_count);
        try t.expectEqual(bytes, stats.total_bytes);
        try t.expectEqualSlices(u8, &neon.workspace_blake3, &stats.workspace_blake3);
        try t.expectEqual(neon.structural_tokens, stats.structural_tokens);
        try t.expectEqualSlices(lex.Masks, cpu.masks, gpu.masks);
    }
    const first_run, const warm_run = runs;
    print("[WorkspaceLexBatch {s}] neon_us={d} neon_gb_s={d:.6} cold_metal_us={d} warm_metal_us={d} warm_metal_gb_s={d:.6}\n", .{
        label, neon.elapsed_us, neon.throughput_gb_s, first_run.elapsed_us, warm_run.elapsed_us, warm_run.throughput_gb_s,
    });
    return neon;
}

test "WorkspaceLexBatch: 16 MiB concatenated Rust routes automatically to Metal" {
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    const source = "pub fn add(x: i32) -> i32 { x + 1 } // Rust\n";
    const bytes = 16 * 1024 * 1024;
    var page: [16384]u8 = @splat(32);
    for (0..page.len / source.len) |i| @memcpy(page[i * source.len ..][0..source.len], source);
    const sources: [bytes / page.len][]const u8 = @splat(&page);
    _ = try measureWorkspace("16 MiB", &sources, bytes, .auto);
}

test "workspace directory prelex honors GPU override before parsing" {
    if (!lex.metal_supported) return error.SkipZigTest;
    const Workspace = @import("../../sema/workspace/mod.zig").Workspace;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data = "[package]\nname = \"example\"\nversion = \"0.1.0\"\n" });
    try tmp.dir.createDir(io, "src", .default_dir);
    const src = "pub fn example() {}\n";
    try tmp.dir.writeFile(io, .{ .sub_path = "src/lib.rs", .data = src });
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    defer a.free(root);
    var digest: [32]u8 = undefined;
    std.crypto.hash.Blake3.hash(src, &digest, .{});
    for ([_][*:0]const u8{ "BLAZE_GPU_LEX=0", "BLAZE_GPU_LEX=1" }, 0..) |value, i| {
        const env = [_:null]?[*:0]const u8{value};
        var ws = try Workspace.loadFromPathWithOptions(a, io, root, .{ .environ = .{ .block = .{ .slice = &env } } });
        defer ws.deinit(a);
        const stats = ws.lex_telemetry orelse return error.MissingTelemetry;
        try std.testing.expectEqual(i == 1, stats.backend == .metal_gpu);
        try std.testing.expectEqual(1, stats.file_count);
        try std.testing.expectEqual(3, stats.structural_tokens);
        try std.testing.expectEqual(digest, stats.workspace_blake3);
        try std.testing.expectEqual(1, ws.totalFns());
    }
}

const prefix_parse = @import("../../accel/mod.zig").metal_prefix_parse;

test "metal_prefix_parse: file-local spans and lexical state across block boundaries" {
    const files = [_][]const u8{
        \\fn f() { let a = "}"; /* } /* } */ } */ let b = r##"{ } }"##; // }
        \\    let c = '{'; }
        \\struct S { v: u8 }
        \\impl S { fn m() {} }
        ,
        "struct T;",
    };
    const expected = [_]prefix_parse.ItemSpan{
        .{ .file_idx = 0, .start_byte = 0, .end_byte = 85, .body_start = 7, .body_end = 85 },
        .{ .file_idx = 0, .start_byte = 86, .end_byte = 104, .body_start = 95, .body_end = 104 },
        .{ .file_idx = 0, .start_byte = 105, .end_byte = 125, .body_start = 112, .body_end = 125 },
        .{ .file_idx = 1, .start_byte = 0, .end_byte = 9, .body_start = 9, .body_end = 9 },
    };
    inline for (.{ .cpu, .metal }) |backend| {
        if (backend == .metal and !lex.metal_supported) continue;
        var result = try prefix_parse.index(a, &files, backend);
        defer result.deinit();
        try t.expectEqualSlices(i32, &.{ 1, 0, 0 }, result.depths);
        try t.expectEqualSlices(prefix_parse.ItemSpan, &expected, result.items);
    }
}

fn comparePrefix(files: []const []const u8, bytes: usize) !void {
    const start = fixture.now();
    var cpu = try prefix_parse.index(smp, files, .cpu);
    defer cpu.deinit();
    const cpu_us = fixture.us(start);
    const dispatch = fixture.now();
    var gpu = try prefix_parse.index(smp, files, .metal);
    defer gpu.deinit();
    const metal_us = fixture.us(dispatch);
    try t.expect(cpu.items.len > 0);
    try t.expectEqualSlices(i32, cpu.depths, gpu.depths);
    try t.expectEqualSlices(prefix_parse.ItemSpan, cpu.items, gpu.items);
    print("[metal_prefix_parse] bytes={d} items={d} cpu_ms={d:.6} warm_metal_ms={d:.6} GB/s={d:.6} speedup={d:.4}x\n", .{
        bytes, gpu.items.len, cpu_us / 1000, metal_us / 1000, @as(f64, @floatFromInt(bytes)) / (metal_us * 1000), cpu_us / metal_us,
    });
}

test "metal_prefix_parse: live Metal parity on 105 ripgrep files and warm 16/64 MiB throughput" {
    if (!lex.metal_supported) return error.SkipZigTest;
    var corpus = try fixture.Corpus.load();
    defer corpus.deinit();
    const pool = try wp.WorkPool.init(smp, t.io, 18);
    defer pool.deinit();
    const files = try wp.readFilesParallel(pool, smp, corpus.paths, .mmap);
    defer fixture.release(files);
    var sources: [n][]const u8 = undefined;
    for (files, &sources) |file, *source| source.* = file.data;
    var warm = try prefix_parse.index(smp, sources[0..1], .metal);
    defer warm.deinit();
    try comparePrefix(&sources, corpus.bytes);

    // Preserve whole source files and fill the last partial file with whitespace.
    for ([_]usize{ 16, 64 }) |mib| {
        const size = mib << 20;
        const data = try smp.alloc(u8, size);
        defer smp.free(data);
        var batch: std.ArrayList([]const u8) = .empty;
        defer batch.deinit(smp);
        var tail = data;
        while (tail.len > 0) {
            const src = sources[batch.items.len % n];
            if (src.len > tail.len) {
                @memset(tail, ' ');
                try batch.append(smp, tail);
                break;
            }
            @memcpy(tail[0..src.len], src);
            try batch.append(smp, tail[0..src.len]);
            tail = tail[src.len..];
        }
        try comparePrefix(batch.items, size);
    }
}

test "metal_prefix_parse: empty files preserve the reset between incomplete sources" {
    if (!lex.metal_supported) return error.SkipZigTest;
    const files = [_][]const u8{ "{{ /* }", "", "}", "fn ok() {}" };
    const result = try prefix_parse.index(a, &files, .metal);
    defer result.deinit();
    try t.expectEqualSlices(i32, &.{ 2, -1, 0 }, result.depths);
    try t.expectEqualSlices(prefix_parse.ItemSpan, &.{.{ .file_idx = 3, .start_byte = 0, .end_byte = 10, .body_start = 8, .body_end = 10 }}, result.items);
}

test {
    _ = @import("../../accel/m5_alien.zig");
}
