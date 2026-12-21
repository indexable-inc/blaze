const std = @import("std");
const testing = std.testing;
const cas = @import("../../cas.zig");
const lexer = @import("../lexer.zig");
const parser = @import("../parser/mod.zig");
const manifest = @import("../manifest.zig");
const ripgrep_root = @import("fixtures").ripgrep_root;
const Workspace = @import("../../sema/workspace/mod.zig").Workspace;

pub fn blake3Vectors() !void {
    const empty_hex = cas.formatHex(cas.hashRaw(""));
    try testing.expectEqualStrings(
        "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
        &empty_hex,
    );

    const abc_hex = cas.formatHex(cas.hashRaw("abc"));
    try testing.expectEqualStrings(
        "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85",
        &abc_hex,
    );

    // Domain separation must prevent prefix collisions ("ab" || "c" != "a" || "bc").
    const d1 = cas.hashDomain("ab", "c");
    const d2 = cas.hashDomain("a", "bc");
    try testing.expect(!cas.idEql(d1, d2));

    const k1 = cas.computeItemKey(d1, "crate::foo::bar", d2, cas.zero_id);
    const k2 = cas.computeItemKey(d1, "crate::foo::baz", d2, cas.zero_id);
    try testing.expect(!cas.idEql(k1, k2));
}

pub fn stringInterner() !void {
    const gpa = testing.allocator;
    var interner = try cas.StringInterner.init(gpa);
    defer interner.deinit(gpa);

    const a1 = try interner.intern(gpa, "std::collections::HashMap");
    const b1 = try interner.intern(gpa, "grep_matcher::Matcher");
    const a2 = try interner.intern(gpa, "std::collections::HashMap");
    const empty = try interner.intern(gpa, "");

    try testing.expectEqual(a1, a2);
    try testing.expect(a1 != b1);
    try testing.expectEqual(cas.SymId.empty, empty);
    try testing.expectEqualStrings("std::collections::HashMap", interner.get(a1));
    try testing.expectEqualStrings("grep_matcher::Matcher", interner.get(b1));
    try testing.expectEqual(a1, interner.lookup("std::collections::HashMap").?);
    try testing.expect(interner.lookup("nonexistent") == null);

    // Stress rehash across 512 distinct symbols.
    var buf: [32]u8 = undefined;
    for (0..512) |i| {
        const s = std.fmt.bufPrint(&buf, "sym_{d}", .{i}) catch unreachable;
        const id = try interner.intern(gpa, s);
        try testing.expectEqualStrings(s, interner.get(id));
    }
    try testing.expectEqual(@as(usize, 515), interner.count());
}

pub fn packRoundTrip() !void {
    const gpa = testing.allocator;
    var slab = cas.PackSlab{};
    defer slab.deinit(gpa);

    const id_src = try slab.put(gpa, .source, "pub fn main() { println!(\"hello blaze\"); }");
    const id_ast = try slab.put(gpa, .ast, &[_]u8{ 0x01, 0x02, 0x03, 0x04, 0xAA, 0xBB });
    const id_dup = try slab.put(gpa, .source, "pub fn main() { println!(\"hello blaze\"); }");
    try testing.expect(cas.idEql(id_src, id_dup));
    try testing.expectEqual(@as(usize, 2), slab.count());

    const encoded = try slab.serialize(gpa);
    defer gpa.free(encoded);

    // Clean round-trip verification.
    var decoded = try cas.PackSlab.deserializeVerified(gpa, encoded);
    defer decoded.deinit(gpa);
    try testing.expectEqual(@as(usize, 2), decoded.count());
    try testing.expectEqualStrings("pub fn main() { println!(\"hello blaze\"); }", decoded.get(id_src).?);
    try testing.expectEqualSlices(u8, &[_]u8{ 0x01, 0x02, 0x03, 0x04, 0xAA, 0xBB }, decoded.get(id_ast).?);
    try testing.expectEqual(cas.EntryKind.source, decoded.getKind(id_src).?);

    // 1-bit tamper rejection across header, digest, entry table, AND payload!
    const probe_offsets = [_]usize{
        0, // magic
        4, // version
        8, // entry_count
        20, // slab_digest
        cas.PackSlab.header_size + 5, // entry table ContentId
        encoded.len - 1, // payload last byte
    };
    for (probe_offsets) |off| {
        const corrupted = try gpa.dupe(u8, encoded);
        defer gpa.free(corrupted);
        corrupted[off] ^= 0x01; // single 1-bit flip
        const res = cas.PackSlab.deserializeVerified(gpa, corrupted);
        try testing.expect(std.meta.isError(res));
    }

    // Measure single-core SIMD BLAKE3 throughput over 32 MiB buffer.
    const bench_bytes: usize = 32 * 1024 * 1024;
    const buf = try gpa.alloc(u8, bench_bytes);
    defer gpa.free(buf);
    @memset(buf, 0x5A);

    const io = testing.io;
    const t0 = std.Io.Clock.Timestamp.now(io, .boot);
    const digest = cas.hashRaw(buf);
    const t1 = std.Io.Clock.Timestamp.now(io, .boot);
    std.mem.doNotOptimizeAway(&digest);

    const elapsed_ns: i96 = @max(@as(i96, 1), t0.durationTo(t1).raw.nanoseconds);
    const elapsed_s: f64 = @as(f64, @floatFromInt(elapsed_ns)) / @as(f64, std.time.ns_per_s);
    const mb_per_s: f64 = (@as(f64, bench_bytes) / (1024.0 * 1024.0)) / elapsed_s;
    std.debug.print("\n[BLAZE CAS] BLAKE3 32 MiB single-core: {d:.2} ms ({d:.1} MB/s/core)\n", .{
        elapsed_s * 1000.0,
        mb_per_s,
    });
}

pub fn upstreamParse() !void {
    const gpa = testing.allocator;
    const io = testing.io;

    var dir = try std.Io.Dir.cwd().openDir(io, ripgrep_root, .{ .iterate = true });
    defer dir.close(io);

    const FileBuf = struct {
        path: []u8,
        bytes: []u8,
    };

    var files: std.ArrayListUnmanaged(FileBuf) = .empty;
    defer {
        for (files.items) |f| {
            gpa.free(f.path);
            gpa.free(f.bytes);
        }
        files.deinit(gpa);
    }

    var walker = try dir.walk(gpa);
    defer walker.deinit();

    var total_bytes: usize = 0;
    while (try walker.next(io)) |entry| {
        if (entry.kind != .file) continue;
        if (!std.mem.endsWith(u8, entry.basename, ".rs")) continue;
        const data = try dir.readFileAlloc(io, entry.path, gpa, .limited(32 * 1024 * 1024));
        const path_copy = try gpa.dupe(u8, entry.path);
        total_bytes += data.len;
        try files.append(gpa, .{ .path = path_copy, .bytes = data });
    }

    try testing.expectEqual(@as(usize, 105), files.items.len);

    // Cold lex + parse benchmark across ALL 105 real upstream ripgrep `.rs` files!
    var total_tokens: usize = 0;
    var total_nodes: usize = 0;
    var total_invalid: usize = 0;
    var total_errors: usize = 0;
    var total_fns: usize = 0;
    var total_structs: usize = 0;
    var total_enums: usize = 0;
    var total_traits: usize = 0;
    var total_impls: usize = 0;
    var total_unsafe: usize = 0;
    var total_extern: usize = 0;
    var no_std_files: usize = 0;
    var no_core_files: usize = 0;

    // Use a fast per-file ArenaAllocator for AST/token scratch (exactly how real parallel worker lanes run!).
    var arena_inst = std.heap.ArenaAllocator.init(gpa);
    defer arena_inst.deinit();

    const t0 = std.Io.Clock.Timestamp.now(io, .boot);
    for (files.items) |f| {
        _ = arena_inst.reset(.retain_capacity);
        const a = arena_inst.allocator();

        var lexed = try lexer.lex(a, f.bytes);
        var ast = try parser.parse(a, f.bytes, &lexed.tokens);

        total_tokens += lexed.tokens.len;
        total_nodes += ast.nodeCount();
        total_invalid += lexed.invalid_count;
        total_errors += ast.summary.error_count;
        total_fns += ast.summary.fn_count;
        total_structs += ast.summary.struct_count;
        total_enums += ast.summary.enum_count;
        total_traits += ast.summary.trait_count;
        total_impls += ast.summary.impl_count;
        total_unsafe += ast.summary.unsafe_count;
        total_extern += ast.summary.extern_count;
        if (ast.summary.has_no_std) no_std_files += 1;
        if (ast.summary.has_no_core) no_core_files += 1;

        if (ast.summary.error_count > 0) {
            std.debug.print("  [parse errors={d}] {s}", .{ ast.summary.error_count, f.path });
            var shown: usize = 0;
            const ntags = ast.nodes.items(.tag);
            const ntoks = ast.nodes.items(.main_tok);
            for (0..ast.nodes.len) |ni| {
                if (ntags[ni] == .error_node and shown < 3) {
                    const tok_i = ntoks[ni];
                    const tslice = lexed.slice(f.bytes, tok_i);
                    const prev_s = if (tok_i > 0) lexed.slice(f.bytes, tok_i - 1) else "";
                    const next_s = if (tok_i + 1 < lexed.tokens.len) lexed.slice(f.bytes, tok_i + 1) else "";
                    std.debug.print(" | @{d}: `{s}` `{s}` `{s}`", .{ tok_i, prev_s, tslice, next_s });
                    shown += 1;
                }
            }
            std.debug.print("\n", .{});
        }
    }
    const t1 = std.Io.Clock.Timestamp.now(io, .boot);

    const elapsed_ns: i96 = @max(@as(i96, 1), t0.durationTo(t1).raw.nanoseconds);
    const elapsed_ms: f64 = @as(f64, @floatFromInt(elapsed_ns)) / @as(f64, std.time.ns_per_ms);
    const elapsed_s: f64 = @as(f64, @floatFromInt(elapsed_ns)) / @as(f64, std.time.ns_per_s);
    const mb_per_s: f64 = (@as(f64, @floatFromInt(total_bytes)) / (1024.0 * 1024.0)) / elapsed_s;

    std.debug.print(
        "\n[BLAZE RIPGREP] files={d} bytes={d} tokens={d} nodes={d} invalid={d} parse_errors={d}\n" ++
            "  items: fns={d} structs={d} enums={d} traits={d} impls={d} unsafe={d} extern={d} no_std_files={d} no_core_files={d}\n" ++
            "  cold wall time: {d:.2} ms ({d:.1} MB/s)\n",
        .{
            files.items.len,
            total_bytes,
            total_tokens,
            total_nodes,
            total_invalid,
            total_errors,
            total_fns,
            total_structs,
            total_enums,
            total_traits,
            total_impls,
            total_unsafe,
            total_extern,
            no_std_files,
            no_core_files,
            elapsed_ms,
            mb_per_s,
        },
    );

    try testing.expectEqual(@as(usize, 0), total_invalid);
    try testing.expectEqual(@as(usize, 0), total_errors);
    try testing.expect(total_tokens > 200_000);
    try testing.expect(total_nodes > 50_000);
    try testing.expect(total_fns > 500);
    try testing.expect(total_unsafe > 0);
}

pub fn upstreamManifest() !void {
    const gpa = testing.allocator;
    const io = testing.io;

    var dir = try std.Io.Dir.cwd().openDir(io, ripgrep_root, .{});
    defer dir.close(io);

    const root_toml = try dir.readFileAlloc(io, "Cargo.toml", gpa, .limited(1024 * 1024));
    defer gpa.free(root_toml);

    var root_m = try manifest.parse(gpa, root_toml);
    defer root_m.deinit(gpa);

    try testing.expectEqualStrings("ripgrep", root_m.package.name);
    try testing.expectEqualStrings("16.0.0", root_m.package.version);
    try testing.expect(root_m.package.inherits.contains(.edition));
    try testing.expect(root_m.package.inherits.contains(.rust_version));
    try testing.expectEqualStrings("build.rs", root_m.package.build.?);
    try testing.expectEqual(@as(usize, 9), root_m.workspace_members.items.len);
    try testing.expectEqual(@as(usize, 1), root_m.bins.items.len);
    try testing.expectEqualStrings("rg", root_m.bins.items[0].name);
    try testing.expectEqualStrings("crates/core/main.rs", root_m.bins.items[0].path.?);
    try testing.expectEqual(@as(usize, 1), root_m.tests.items.len);
    try testing.expectEqualStrings("integration", root_m.tests.items[0].name);
    try testing.expect(root_m.dependencies.items.len >= 5);

    const matcher_toml = try dir.readFileAlloc(io, "crates/matcher/Cargo.toml", gpa, .limited(1024 * 1024));
    defer gpa.free(matcher_toml);

    var matcher_m = try manifest.parse(gpa, matcher_toml);
    defer matcher_m.deinit(gpa);

    try testing.expectEqualStrings("grep-matcher", matcher_m.package.name);
    try testing.expectEqualStrings("0.1.10", matcher_m.package.version);
    const memchr_dep = matcher_m.findDependency("memchr").?;
    try testing.expectEqualStrings("2.6.3", memchr_dep.version.?);
    const regex_dev = matcher_m.findDevDependency("regex").?;
    try testing.expectEqualStrings("1.9.5", regex_dev.version.?);
}

pub fn matcherDiscovery() !void {
    const gpa = testing.allocator;
    const searcher = ripgrep_root ++ "/crates/searcher";
    for ([_][]const u8{ searcher, searcher ++ "/src/lines.rs" }) |path| {
        var ws = try Workspace.loadFromPath(gpa, testing.io, path);
        defer ws.deinit(gpa);
        const matcher = ws.interner.lookup("grep_matcher") orelse return error.MissingMatcher;
        try testing.expectEqual(1, std.mem.countScalar(cas.SymId, ws.crates.items(.name), matcher));
        try testing.expect(ws.interner.lookup("grep_regex") == null);
    }
}

pub fn parallelParse() !void {
    const gpa = std.heap.smp_allocator;
    const t0 = std.Io.Clock.Timestamp.now(testing.io, .boot);
    var serial = try Workspace.loadFromPathWithOptions(gpa, testing.io, ripgrep_root, .{ .jobs = 1 });
    defer serial.deinit(gpa);
    const t1 = std.Io.Clock.Timestamp.now(testing.io, .boot);
    var parallel = try Workspace.loadFromPathWithOptions(gpa, testing.io, ripgrep_root, .{ .jobs = 0 });
    defer parallel.deinit(gpa);
    const t2 = std.Io.Clock.Timestamp.now(testing.io, .boot);
    const serial_ns: f64 = @floatFromInt(t0.durationTo(t1).raw.nanoseconds);
    const parallel_ns: f64 = @floatFromInt(@max(1, t1.durationTo(t2).raw.nanoseconds));
    std.debug.print("\n[ripgrep] jobs=1 {d:.2}ms jobs=auto {d:.2}ms speedup={d:.2}x\n", .{
        serial_ns / 1e6, parallel_ns / 1e6, serial_ns / parallel_ns,
    });
    try testing.expectEqual(105, serial.files.len);
    try testing.expectEqual(10, parallel.crates.len);
    try testing.expectEqual(0, parallel.totalInvalidTokens());
    try testing.expectEqual(0, parallel.totalParseErrors());
    try testing.expectEqual(serial.files.len, parallel.files.len);
    try testing.expectEqual(serial.totalItems(), parallel.totalItems());
    try testing.expectEqual(serial.totalFns(), parallel.totalFns());
    for (serial.files.items(.path), parallel.files.items(.path), 0..) |a, b, i| {
        try testing.expectEqualStrings(serial.interner.get(a), parallel.interner.get(b));
        try testing.expect(cas.idEql(serial.files.items(.content_id)[i], parallel.files.items(.content_id)[i]));
    }
    try testing.expectEqual(parallel.crates.len, parallel.crate_dag_order.items.len);
    try testing.expect(parallel.crate_dep_edges.items.len > 0);
    for (parallel.crate_dep_edges.items) |edge| {
        const order = parallel.crate_dag_order.items;
        try testing.expect(std.mem.findScalar(u32, order, edge.to).? < std.mem.findScalar(u32, order, edge.from).?);
    }
}
