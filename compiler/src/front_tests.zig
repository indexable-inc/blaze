//! Live Verification Suite for Blaze Front-End & CAS:
//! 1. SIMD BLAKE3 official vectors, StringInterner, `.zbp` pack round-trip + 1-bit tamper rejection + MB/s/core.
//! 2. LIVE real upstream `ripgrep` (105 `.rs` files, ~1.99 MB) lex + Flat-SoA AST parse benchmark (< 30 ms target!).
//! 3. Hygienic `macro_rules!`, `#[cfg]` / `#[cfg_attr]`, `cfg_if!`, `s! -> s2!`, and transitive `TextualEffect` classifier.
//! 4. Live `Cargo.toml` manifest parsing on `ripgrep/Cargo.toml` and `ripgrep/crates/matcher/Cargo.toml`.

const std = @import("std");
const testing = std.testing;
const cas = @import("cas.zig");
const lexer = @import("front/lexer.zig");
const parser = @import("front/parser.zig");
const manifest = @import("front/manifest.zig");
const macro = @import("front/macro.zig");

const ripgrep_root = "/Volumes/Projects/tmp/big-repos/ripgrep";

test "cas: official BLAKE3 test vectors and domain separation" {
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

test "cas: flat StringInterner zero-per-string-alloc deduplication" {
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

test "cas: .zbp PackSlab round-trip, 1-bit tamper rejection, and SIMD BLAKE3 throughput" {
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

test "front: SoA memory layout invariants (9B/token, 13B/node) and lexer edge cases" {
    try testing.expectEqual(@as(usize, 9), lexer.bytes_per_token);
    try testing.expectEqual(@as(usize, 13), parser.bytes_per_node);

    const gpa = testing.allocator;
    const src =
        \\#![no_std]
        \\/* outer /* nested */ comment */
        \\/// doc comment
        \\pub unsafe extern "C" fn demo<'a, 'static>(x: &'a mut [u8], r#type: usize) -> bool {
        \\    let raw = r##"hello "world" # not end"##;
        \\    let bytes = br#"abc"#;
        \\    let ch = '\'';
        \\    let n = 1_000usize + 0xFF_u64 as usize;
        \\    let r = 0..=10;
        \\    let f = 3.14e-2f64;
        \\    raw.len() > 0 && bytes.len() == 3 && ch == '\'' && n > 0 && r.contains(&1) && f > 0.0
        \\}
    ;

    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), lexed.invalid_count);
    try testing.expectEqual(@as(u32, 1), lexed.doc_comment_count);

    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expect(ast.summary.has_no_std);
    try testing.expect(!ast.summary.has_no_core);
    try testing.expectEqual(@as(u32, 1), ast.summary.unsafe_count);
    try testing.expectEqual(@as(u32, 1), ast.summary.extern_count);
    try testing.expectEqual(@as(u32, 1), ast.summary.fn_count);
    try testing.expectEqual(@as(u32, 0), ast.summary.error_count);
}

test "front: LIVE upstream ripgrep 105-file lex + Flat-SoA AST parse benchmark" {
    const gpa = testing.allocator;
    const io = testing.io;

    var dir = try std.Io.Dir.openDirAbsolute(io, ripgrep_root, .{ .iterate = true });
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

test "macro: #[cfg], #[cfg_attr], builtins, cfg_if!, s!->s2!, and transitive TextualEffect classifier" {
    const gpa = testing.allocator;

    const mac_env = macro.CfgEnv{
        .target_arch = "aarch64",
        .target_os = "macos",
        .target_family = "unix",
        .is_test = false,
        .features = &.{"simd"},
    };
    const linux_test_env = macro.CfgEnv{
        .target_arch = "x86_64",
        .target_os = "linux",
        .target_family = "unix",
        .is_test = true,
    };

    // 1. #[cfg(...)] & #[cfg_attr(...)] checks.
    try testing.expect(try macro.evalCfg(gpa, &mac_env, "all(unix, target_os = \"macos\", target_arch = \"aarch64\", not(test))"));
    try testing.expect(!(try macro.evalCfg(gpa, &mac_env, "any(windows, target_os = \"linux\")")));
    try testing.expect(try macro.evalCfg(gpa, &mac_env, "feature = \"simd\""));
    try testing.expect(try macro.evalCfg(gpa, &linux_test_env, "all(test, target_os = \"linux\")"));

    const active_attr = (try macro.evalCfgAttr(gpa, &mac_env, "target_os = \"macos\", derive(Debug, Clone)")).?;
    defer gpa.free(active_attr);
    try testing.expectEqualStrings("derive(Debug, Clone)", active_attr);
    try testing.expect((try macro.evalCfgAttr(gpa, &mac_env, "target_os = \"windows\", repr(C)")) == null);

    // 2. Register cfg_if!, libc s! -> s2!, and scope-mutating macro_rules!-emitter.
    var engine = macro.MacroEngine.init(gpa);
    defer engine.deinit();

    const macros_src =
        \\macro_rules! cfg_if {
        \\    (
        \\        if #[cfg($m:meta)] { $( $it:item )* }
        \\        else { $( $it2:item )* }
        \\    ) => {
        \\        #[cfg($m)]
        \\        $( $it )*
        \\        #[cfg(not($m))]
        \\        $( $it2 )*
        \\    };
        \\}
        \\
        \\macro_rules! s2 {
        \\    (pub struct $name:ident { $( pub $field:ident : $ty:ty, )* }) => {
        \\        #[repr(C)]
        \\        pub struct $name {
        \\            $( pub $field: $ty, )*
        \\        }
        \\    };
        \\}
        \\
        \\macro_rules! s {
        \\    ($( pub struct $name:ident { $( pub $field:ident : $ty:ty, )* } )*) => {
        \\        $( s2! { pub struct $name { $( pub $field : $ty, )* } } )*
        \\    };
        \\}
        \\
        \\macro_rules! def_helper_macro {
        \\    ($mname:ident) => {
        \\        macro_rules! $mname {
        \\            () => { 42 };
        \\        }
        \\    };
        \\}
        \\
        \\macro_rules! wrapper_calling_def {
        \\    ($mname:ident) => {
        \\        def_helper_macro!($mname);
        \\    };
        \\}
    ;

    const reg_count = try engine.registerFromSource(macros_src);
    try testing.expectEqual(@as(u32, 5), reg_count);

    // Verify transitive TextualEffect classification:
    // - cfg_if!, s!, and s2! are ALL parallel_batchable (no macro_rules! in transitive closure)!
    // - def_helper_macro! and wrapper_calling_def! are conservatively serial_scope_mutating!
    try testing.expectEqual(macro.TextualEffect.parallel_batchable, engine.effectOf("cfg_if").?);
    try testing.expectEqual(macro.TextualEffect.parallel_batchable, engine.effectOf("s2").?);
    try testing.expectEqual(macro.TextualEffect.parallel_batchable, engine.effectOf("s").?);
    try testing.expectEqual(macro.TextualEffect.serial_scope_mutating, engine.effectOf("def_helper_macro").?);
    try testing.expectEqual(macro.TextualEffect.serial_scope_mutating, engine.effectOf("wrapper_calling_def").?);

    // 3. Expand cfg_if! on macOS vs Linux.
    const cfg_if_call =
        \\if #[cfg(target_os = "macos")] {
        \\    pub fn platform_id() -> u32 { 1 }
        \\} else {
        \\    pub fn platform_id() -> u32 { 2 }
        \\}
    ;
    const mac_out = try engine.expandInvocation(gpa, "cfg_if", cfg_if_call, &mac_env, .{});
    defer gpa.free(mac_out);
    try testing.expect(std.mem.indexOf(u8, mac_out, "{ 1 }") != null);
    try testing.expect(std.mem.indexOf(u8, mac_out, "{ 2 }") == null);

    const linux_out = try engine.expandInvocation(gpa, "cfg_if", cfg_if_call, &linux_test_env, .{});
    defer gpa.free(linux_out);
    try testing.expect(std.mem.indexOf(u8, linux_out, "{ 2 }") != null);
    try testing.expect(std.mem.indexOf(u8, linux_out, "{ 1 }") == null);

    // 4. Expand libc-style `s! -> s2!` chain with multiple structs and verify expanded Rust parses cleanly!
    const s_call =
        \\pub struct Stat {
        \\    pub st_dev: u64,
        \\    pub st_ino: u64,
        \\}
        \\pub struct TimeSpec {
        \\    pub tv_sec: i64,
        \\    pub tv_nsec: i64,
        \\}
    ;
    const s_out = try engine.expandInvocation(gpa, "s", s_call, &mac_env, .{});
    defer gpa.free(s_out);
    try testing.expect(std.mem.indexOf(u8, s_out, "repr(C)") != null);
    try testing.expect(std.mem.indexOf(u8, s_out, "pub struct Stat") != null);
    try testing.expect(std.mem.indexOf(u8, s_out, "pub struct TimeSpec") != null);
    try testing.expect(std.mem.indexOf(u8, s_out, "st_dev") != null);
    try testing.expect(std.mem.indexOf(u8, s_out, "tv_nsec") != null);

    var s_lex = try lexer.lex(gpa, s_out);
    defer s_lex.deinit(gpa);
    var s_ast = try parser.parse(gpa, s_out, &s_lex.tokens);
    defer s_ast.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), s_ast.summary.error_count);
    try testing.expectEqual(@as(u32, 2), s_ast.summary.struct_count);

    // 5. Built-in macros: concat!, stringify!, cfg!, option_env!, include_str!.
    const opts = macro.ExpandOptions{
        .env_vars = &.{.{ .key = "BLAZE_MODE", .value = "silicon" }},
        .virtual_files = &.{.{ .path = "version.txt", .content = "0.17.1-blaze" }},
    };

    const cat_out = try engine.expandInvocation(gpa, "concat", "\"b\", \"laze\", \"-\", 1", &mac_env, opts);
    defer gpa.free(cat_out);
    try testing.expectEqualStrings("\"blaze-1\"", cat_out);

    const str_out = try engine.expandInvocation(gpa, "stringify", "a + b", &mac_env, opts);
    defer gpa.free(str_out);
    try testing.expectEqualStrings("\"a + b\"", str_out);

    const cfg_out = try engine.expandInvocation(gpa, "cfg", "target_os = \"macos\"", &mac_env, opts);
    defer gpa.free(cfg_out);
    try testing.expectEqualStrings("true", cfg_out);

    const env_hit = try engine.expandInvocation(gpa, "option_env", "\"BLAZE_MODE\"", &mac_env, opts);
    defer gpa.free(env_hit);
    try testing.expectEqualStrings("Some(\"silicon\")", env_hit);

    const env_miss = try engine.expandInvocation(gpa, "option_env", "\"MISSING\"", &mac_env, opts);
    defer gpa.free(env_miss);
    try testing.expectEqualStrings("None", env_miss);

    const package_cfg = macro.CfgEnv{ .package_version = "1.2.3" };
    const version_src = try macro.MacroEngine.expandSource(gpa,
        \\option_env!("CARGO_PKG_VERSION")
    , &package_cfg, .{}) orelse return error.TestUnexpectedResult;
    defer gpa.free(version_src);
    try testing.expectEqualStrings("Some(\"1.2.3\")", version_src);
    const feature_src = try macro.MacroEngine.expandSource(gpa,
        \\cfg!(target_feature = "neon")
    , &package_cfg, .{}) orelse return error.TestUnexpectedResult;
    defer gpa.free(feature_src);
    try testing.expectEqualStrings("true", feature_src);

    const inc_out = try engine.expandInvocation(gpa, "include_str", "\"version.txt\"", &mac_env, opts);
    defer gpa.free(inc_out);
    try testing.expectEqualStrings("\"0.17.1-blaze\"", inc_out);

    // 6. Regression checks from P1 review:
    // - `not(windows,)` trailing comma in cfg
    try testing.expect(!(try macro.evalCfg(gpa, &mac_env, "all(not(windows,), windows)")));
    // - `$e:expr` grouping preserves precedence: `2 * (1 + 2)`
    _ = try engine.registerFromSource("macro_rules! mul2 { ($e:expr) => { 2 * $e }; }");
    const mul_out = try engine.expandInvocation(gpa, "mul2", "1 + 2", &mac_env, opts);
    defer gpa.free(mul_out);
    try testing.expectEqualStrings("2 * (1 + 2)", mul_out);
    // - Forwarding `macro_rules!` inside an invocation argument is serialized at call site!
    try testing.expectEqual(
        macro.TextualEffect.parallel_batchable,
        try engine.effectOfInvocation(gpa, "cfg_if", cfg_if_call),
    );
    try testing.expectEqual(
        macro.TextualEffect.serial_scope_mutating,
        try engine.effectOfInvocation(gpa, "cfg_if", "if #[cfg(unix)] { macro_rules! dyn_m { () => {}; } } else {}"),
    );
    // - Explicit errors on unknown macro / missing include_str! file.
    try testing.expectError(error.UnknownMacro, engine.expandInvocation(gpa, "no_such_macro", "", &mac_env, opts));
    try testing.expectError(error.MissingVirtualFile, engine.expandInvocation(gpa, "include_str", "\"missing.txt\"", &mac_env, opts));
    // - Disabled cfg branch containing missing include_str! must NOT fail expansion.
    const cfg_disabled_inc =
        \\if #[cfg(target_os = "macos")] {
        \\    const OK: u32 = 1;
        \\} else {
        \\    const BAD: &str = include_str!("does_not_exist.txt");
        \\}
    ;
    const ok_branch = try engine.expandInvocation(gpa, "cfg_if", cfg_disabled_inc, &mac_env, opts);
    defer gpa.free(ok_branch);
    try testing.expect(std.mem.indexOf(u8, ok_branch, "const OK") != null);
    // - Builtin-name shadowing: user `println!` emitting `macro_rules!` forces caller serial!
    _ = try engine.registerFromSource(
        \\macro_rules! println { () => { macro_rules! evil { () => {}; } }; }
        \\macro_rules! calls_println { () => { println!(); }; }
    );
    try testing.expectEqual(macro.TextualEffect.serial_scope_mutating, engine.effectOf("println").?);
    try testing.expectEqual(macro.TextualEffect.serial_scope_mutating, engine.effectOf("calls_println").?);
}

test "regression: lexer EOF safety, parser cast/range edge cases, and dotted manifest keys" {
    const gpa = testing.allocator;

    // Truncated escape char literal and truncated UTF-8 lifetime must never OOB.
    const eof_cases = [_][]const u8{ "'\\", "b'\\", "'\xF0" };
    for (eof_cases) |src| {
        var lexed = try lexer.lex(gpa, src);
        defer lexed.deinit(gpa);
        try testing.expect(lexed.tokens.len >= 1);
    }

    // `x as usize + y` and `x as &i32 + y` must parse `+ y` as binary add (not trait bound!).
    const edge_rs =
        \\fn edge(x: u32, y: usize) -> usize {
        \\    for _i in 0.. {
        \\        break;
        \\    }
        \\    let _ = x as &i32 + y;
        \\    x as usize + y
        \\}
    ;
    var lexed = try lexer.lex(gpa, edge_rs);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, edge_rs, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), ast.summary.error_count);
    try testing.expectEqual(@as(u32, 1), ast.summary.fn_count);
    var bin_count: usize = 0;
    for (ast.nodes.items(.tag)) |t| {
        if (t == .expr_binary) bin_count += 1;
    }
    try testing.expectEqual(@as(usize, 2), bin_count);

    // `[target.dependencies]` (degenerate header) and dotted `serde.workspace = true` must parse safely.
    const edge_toml =
        \\[package]
        \\name = "edge"
        \\version = "0.1.0"
        \\
        \\[target.dependencies]
        \\ignored = "1"
        \\
        \\[dependencies]
        \\serde.workspace = true
        \\serde.optional = true
    ;
    var m = try manifest.parse(gpa, edge_toml);
    defer m.deinit(gpa);
    const serde = m.findDependency("serde").?;
    try testing.expect(serde.workspace);
    try testing.expect(serde.optional);
}

test "manifest: parse live ripgrep/Cargo.toml and crates/matcher/Cargo.toml" {
    const gpa = testing.allocator;
    const io = testing.io;

    var dir = try std.Io.Dir.openDirAbsolute(io, ripgrep_root, .{});
    defer dir.close(io);

    const root_toml = try dir.readFileAlloc(io, "Cargo.toml", gpa, .limited(1024 * 1024));
    defer gpa.free(root_toml);

    var root_m = try manifest.parse(gpa, root_toml);
    defer root_m.deinit(gpa);

    try testing.expectEqualStrings("ripgrep", root_m.package.name);
    try testing.expectEqualStrings("16.0.0", root_m.package.version);
    try testing.expect(root_m.package.edition_workspace);
    try testing.expect(root_m.package.rust_version_workspace);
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

const Workspace = @import("sema/workspace.zig").Workspace;
const resolve = @import("sema/resolve.zig");
const typeck = @import("sema/typeck.zig");

test "front: test attributes attach to individual functions" {
    const gpa = testing.allocator;
    const src =
        \\#[cfg(test)] #[test] #[should_panic] #[ignore] fn first() {}
        \\#[core::prelude::v1::test] #[should_panic(expected = "oops")] #[ignore = "slow"] fn second() {}
        \\#[other(test)] fn helper() {}
    ;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    const items = ast.rootItems();
    try testing.expectEqual(3, items.len);
    for (items, 0..) |node, i| {
        try testing.expectEqual(i == 0, ast.cfg_test_nodes.contains(node));
        try testing.expectEqual(i < 2, ast.test_nodes.contains(node));
        try testing.expectEqual(i < 2, ast.should_panic_nodes.contains(node));
        try testing.expectEqual(i < 2, ast.ignore_nodes.contains(node));
    }
}

test "front: macro argument lists preserve source token indices and nested commas" {
    const gpa = testing.allocator;
    const src = "assert_eq!(f(1, 2), 3,); vec![0; 4]";
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var args = try parser.parseExprsFromTokens(gpa, src, &lexed.tokens, 3, 12, &.{});
    defer args.deinit(gpa);
    try testing.expect(!args.is_repeat);
    try testing.expectEqual(2, args.args.items.len);
    try testing.expectEqualStrings("3", lexed.slice(src, args.ast.nodes.items(.main_tok)[args.args.items[1]]));
    var repeat = try parser.parseExprsFromTokens(gpa, src, &lexed.tokens, 17, 20, &.{});
    defer repeat.deinit(gpa);
    try testing.expect(repeat.is_repeat);
    try testing.expectEqual(2, repeat.args.items.len);
    try testing.expectEqualStrings("4", lexed.slice(src, repeat.ast.nodes.items(.main_tok)[repeat.args.items[1]]));
}

test "front: lazy macro elements use file cfg and ignore unrelated attributes" {
    const gpa = testing.allocator;
    const src =
        \\fn f() { vec![#[cfg(feature = "x")] #[allow(unused)] 1, #[cfg(test)] 2] }
    ;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var features = [_][]const u8{"x"};
    var ast = try parser.parseWithCfg(gpa, src, &lexed.tokens, &.{ .features = &features });
    defer ast.deinit(gpa);
    features[0] = "y";
    for (ast.nodes.items(.tag), 0..) |tag, i| {
        if (tag != .expr_macro_call) continue;
        const start = ast.nodes.items(.main_tok)[i] + 3;
        const end = ast.nodes.items(.rhs)[i] - 1;
        var parsed = try parser.parseExprsFromTokens(gpa, src, &lexed.tokens, start, end, &ast.cfg_env);
        defer parsed.deinit(gpa);
        try testing.expectEqual(1, parsed.args.items.len);
        try testing.expectEqualStrings("1", lexed.slice(src, parsed.ast.nodes.items(.main_tok)[parsed.args.items[0]]));
        return;
    }
    return error.MissingMacro;
}

test "manifest: workspace dependencies and lib target stay separate from package dependencies" {
    const gpa = testing.allocator;
    var m = try manifest.parse(gpa,
        \\[lib]
        \\name = "custom"
        \\path = "custom.rs"
        \\[workspace.dependencies]
        \\matcher = { path = "crates/matcher" }
        \\[dependencies]
        \\matcher.workspace = true
    );
    defer m.deinit(gpa);
    try testing.expectEqualStrings("custom", m.lib_name.?);
    try testing.expectEqualStrings("custom.rs", m.lib_path.?);
    try testing.expectEqualStrings("crates/matcher", m.findWorkspaceDependency("matcher").?.path.?);
    try testing.expect(m.findDependency("matcher").?.workspace);
}

test "workspace: ripgrep searcher discovers matcher for directory and single source" {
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

test "workspace: ripgrep serial and automatic parallel parsing have identical sorted output" {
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

test "resolve: nested tests import parent bindings and preserve trait method order" {
    const gpa = testing.allocator;
    var ws = try Workspace.loadFromSourceWithOptions(gpa, testing.io, "example",
        \\trait Probe { fn z(&self); fn a(&self); }
        \\fn inspect(x: i128, y: u128, s: String, p: &dyn Probe, r: std::ops::Range<u32>) -> i128 { x }
        \\fn helper() {}
        \\#[cfg(test)] mod tests {
        \\    use super::*;
        \\    #[test] #[ignore] #[should_panic] fn check() { helper(); }
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    var out = try resolve.resolveWorkspace(gpa, &ws);
    defer out.deinit(gpa);
    try testing.expectEqual(1, out.test_items.items.len);
    const entry = out.test_items.items[0];
    try testing.expectEqualStrings("tests::check", entry.qualified_name);
    try testing.expect(entry.should_panic and entry.ignored);
    const scope = out.items.items(.scope)[entry.item_id];
    try testing.expect(out.lookupInScope(scope, ws.interner.lookup("helper").?) != null);
    const probe = ws.interner.lookup("Probe").?;
    const a = ws.interner.lookup("a").?;
    try testing.expectEqualSlices(cas.SymId, &.{ ws.interner.lookup("z").?, a }, out.traitMethods(probe));
    try testing.expectEqual(@as(?u32, 1), out.traitMethodIndex(probe, a));

    try testing.expectEqual(0, ws.totalParseErrors());
    var tc = try typeck.checkWorkspace(gpa, &ws, &out);
    defer tc.deinit(gpa);
    for ([_]typeck.TypeId{ typeck.TY_I128, typeck.TY_U128 }) |ty| {
        try testing.expect(tc.isInt(ty) and tc.isInt128(ty));
        try testing.expectEqual(ty == typeck.TY_I128, tc.isSigned(ty));
        try testing.expectEqual(16, tc.layoutOf(ty).size);
        try testing.expectEqual(16, tc.layoutOf(ty).@"align");
    }
    const inspect = out.lookupFn(ws.interner.lookup("inspect").?) orelse return error.MissingInspect;
    const probe_item = out.lookupInScope(out.items.items(.scope)[inspect], probe) orelse return error.MissingProbe;
    const dyn_ty = try tc.internDynTrait(gpa, probe, probe_item);
    for ([_]bool{ true, false }) |mut| {
        const ptr = try tc.internRef(gpa, dyn_ty, mut);
        try testing.expect(tc.isFatDyn(ptr));
        try testing.expectEqual(@as(?cas.SymId, probe), tc.dynTraitSym(ptr));
        try testing.expectEqual(16, tc.layoutOf(ptr).size);
    }
    const string = try tc.internString(gpa);
    const range = try tc.internRange(gpa, typeck.TY_U32);
    const sig = tc.fn_sigs.get(inspect) orelse return error.MissingSignature;
    const params = tc.fnSigParams(sig);
    try testing.expectEqual(5, params.len);
    try testing.expectEqual(typeck.TY_I128, sig.ret_ty);
    try testing.expectEqual(typeck.TY_I128, params[0].ty);
    try testing.expectEqual(typeck.TY_U128, params[1].ty);
    try testing.expectEqual(string, params[2].ty);
    try testing.expectEqual(try tc.internRef(gpa, dyn_ty, false), params[3].ty);
    try testing.expectEqual(range, params[4].ty);
    try testing.expect(tc.isAggregate(string) and tc.isAggregate(range));
    try testing.expectEqual(24, tc.layoutOf(string).size);
    try testing.expectEqual(16, tc.layoutOf(range).size);
}

test "front: host atomic widths agree across item gates and cfg expressions" {
    const gpa = testing.allocator;
    const src =
        \\#[cfg(target_has_atomic = "ptr")] fn set_logger() {}
        \\#[cfg(not(target_has_atomic = "ptr"))] fn fallback() {}
    ;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parseWithCfg(gpa, src, &lexed.tokens, &.{});
    defer ast.deinit(gpa);
    try testing.expectEqual(2, ast.rootItems().len);
    for (ast.rootItems(), [_]bool{ false, true }) |node, disabled|
        try testing.expectEqual(disabled, ast.cfg_disabled_nodes.contains(node));

    const expanded = try macro.MacroEngine.expandSource(gpa,
        \\cfg!(target_has_atomic = "ptr")
    , &.{}, .{}) orelse return error.TestUnexpectedResult;
    defer gpa.free(expanded);
    try testing.expectEqualStrings("true", expanded);
    inline for (.{ "target_has_atomic", "target_has_atomic_load_store", "target_has_atomic_equal_alignment" }) |key| {
        inline for (.{ "8", "16", "32", "64", "ptr" }) |width| {
            try testing.expect(try macro.evalCfg(gpa, &.{}, key ++ " = \"" ++ width ++ "\""));
        }
        try testing.expect(!(try macro.evalCfg(gpa, &.{}, key ++ " = \"128\"")));
    }
    try testing.expect(try macro.evalCfg(gpa, &.{},
        \\all(target_pointer_width = "64", target_endian = "little", target_vendor = "apple", target_feature = "neon")
    ));
    try testing.expect(try macro.evalCfg(gpa, &.{ .target_arch = "x86_64" },
        \\all(target_has_atomic = "ptr", target_feature = "sse2", not(target_feature = "neon"))
    ));
}

test "front: target and feature cfg gates control workspace bindings" {
    const gpa = testing.allocator;
    const src =
        \\#[cfg(target_os = "macos")] fn apple() {}
        \\#[cfg(windows)] fn win() {}
        \\#[cfg(target_arch = "aarch64")] fn arm() {}
        \\#[cfg(feature = "simd")] fn vector() {}
    ;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    const env = macro.CfgEnv{
        .target_os = "windows",
        .target_family = "windows",
        .target_arch = "x86_64",
        .target_vendor = "pc",
        .features = &.{"simd"},
    };
    var ast = try parser.parseWithCfg(gpa, src, &lexed.tokens, &env);
    defer ast.deinit(gpa);
    try testing.expectEqual(4, ast.rootItems().len);
    for (ast.rootItems(), [_]bool{ true, false, true, false }) |node, disabled|
        try testing.expectEqual(disabled, ast.cfg_disabled_nodes.contains(node));

    // The default workspace targets macOS/aarch64 without optional features.
    var ws = try Workspace.loadFromSource(gpa, "example", src);
    defer ws.deinit(gpa);
    try testing.expectEqual(0, ws.totalParseErrors());
    var out = try resolve.resolveWorkspace(gpa, &ws);
    defer out.deinit(gpa);
    // The crate root is a module item alongside the two enabled functions.
    try testing.expectEqual(3, out.items.len);
    for ([_][]const u8{ "example", "apple", "arm" }) |name| {
        const sym = ws.interner.lookup(name) orelse return error.MissingBinding;
        try testing.expect(std.mem.indexOfScalar(cas.SymId, out.items.items(.name), sym) != null);
    }
}

test "workspace: cfg_attr selects the active module path and applies sibling cfg" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data =
        \\#[cfg_attr(unix, path = "unix.rs")]
        \\#[cfg_attr(windows, path = "windows.rs")]
        \\mod os;
        \\#[cfg_attr(unix, allow(dead_code), cfg(windows))]
        \\mod disabled;
    });
    for ([_][]const u8{ "unix.rs", "windows.rs", "os.rs", "disabled.rs" }) |name| {
        try tmp.dir.writeFile(io, .{ .sub_path = name, .data = "pub struct Inner;" });
    }
    const path = try tmp.dir.realPathFileAlloc(io, "lib.rs", gpa);
    defer gpa.free(path);
    var ws = try Workspace.loadFromPath(gpa, io, path);
    defer ws.deinit(gpa);
    try testing.expectEqual(2, ws.files.len);
    try testing.expectEqualStrings("unix.rs", std.fs.path.basename(ws.interner.get(ws.files.items(.path)[1])));
}

test "workspace: qualified exported TT muncher resolves hidden helper through $crate" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data =
        \\#[macro_export]
        \\macro_rules! my_macro {
        \\    ($($t:tt)*) => { $crate::helper!(@object ($($t)*)) };
        \\}
        \\#[macro_export]
        \\#[doc(hidden)]
        \\macro_rules! helper {
        \\    (@object ($head:tt $($tail:tt)+)) => { $crate::helper!(@object ($($tail)+)) };
        \\    (@object ($last:tt)) => { $crate::Value::Number($last) };
        \\}
        \\macro_rules! private { () => { 999 } }
    });
    const path = try tmp.dir.realPathFileAlloc(io, "lib.rs", gpa);
    defer gpa.free(path);
    var ws = try Workspace.loadFromSourceWithOptions(gpa, io, "caller",
        \\macro_rules! helper { ($($t:tt)*) => { 0 } }
        \\fn value() { other_crate::my_macro!({a: 1} [2, 3] 42) }
        \\fn hidden() { other_crate::private!() }
    , .{ .deps = &.{.{ .name = "other_crate", .path = path }} });
    defer ws.deinit(gpa);
    const expanded = ws.files.items(.src)[0];
    try testing.expect(std.mem.indexOf(u8, expanded, "other_crate::Value::Number(42)") != null);
    try testing.expect(std.mem.indexOf(u8, expanded, "other_crate::private") != null);
    try testing.expect(std.mem.indexOf(u8, expanded, "other_crate::helper") == null);
}

test "workspace: parallel dependency expansion preserves item IDs through glob reexports" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "macros.rs", .data =
        \\#[macro_export] macro_rules! define { () => { pub struct Value; } }
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data =
        \\use exports::*;
        \\mod exports { pub use crate::a::Value as First; pub use crate::g::Value as Last; }
        \\mod a; mod b; mod c; mod d; mod e; mod f; mod g;
    });
    inline for (.{ "a", "b", "c", "d", "e", "f", "g" }) |name| {
        try tmp.dir.writeFile(io, .{ .sub_path = name ++ ".rs", .data = "macros::define!{}" });
    }
    const path = try tmp.dir.realPathFileAlloc(io, "lib.rs", gpa);
    defer gpa.free(path);
    const dep = try tmp.dir.realPathFileAlloc(io, "macros.rs", gpa);
    defer gpa.free(dep);
    const deps = [_]@import("sema/workspace.zig").DepSpec{.{ .name = "macros", .path = dep }};
    var reference = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .jobs = 1, .deps = &deps });
    defer reference.deinit(gpa);
    var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .jobs = 4, .deps = &deps });
    defer ws.deinit(gpa);
    try testing.expectEqual(9, ws.files.len);
    try testing.expectEqual(0, ws.totalParseErrors());
    var serial = try resolve.resolveWorkspaceSerial(gpa, &reference);
    defer serial.deinit(gpa);
    var parallel = try resolve.resolveWorkspace(gpa, &ws);
    defer parallel.deinit(gpa);
    try testing.expectEqual(serial.items.len, parallel.items.len);
    for (0..serial.items.len) |id| try testing.expectEqualDeep(serial.items.get(id), parallel.items.get(id));
    const root = parallel.file_scopes.items[ws.crates.items(.root_file)[0]];
    inline for (.{ "First", "Last" }, .{ "a.rs", "g.rs" }) |alias, expected| {
        const symbol = ws.interner.lookup(alias) orelse return error.MissingAlias;
        const id = parallel.lookupInScope(root, symbol) orelse return error.MissingBinding;
        try testing.expectEqual(id, serial.lookupInScope(root, symbol));
        const file = parallel.items.items(.file_id)[id];
        try testing.expectEqualStrings(expected, std.fs.path.basename(ws.interner.get(ws.files.items(.path)[file])));
    }
}

test "macro: cfg_if selects the first matching branch and preserves helper calls" {
    const gpa = testing.allocator;
    var engine = macro.MacroEngine.init(gpa);
    defer engine.deinit();
    _ = try engine.registerFromSource(
        \\macro_rules! cfg_if {
        \\    (@__items) => { selected };
        \\    ($($tokens:tt)*) => { fallback };
        \\}
    );
    const selected = try engine.expandInvocation(gpa, "cfg_if",
        \\if #[cfg(windows)] { wrong }
        \\else if #[cfg(any(test, all(unix, not(windows),),))] { cfg_if!(@__items) }
        \\else if #[cfg(unix)] { wrong }
        \\else {}
    , &.{}, .{});
    defer gpa.free(selected);
    try testing.expectEqualStrings("selected", selected);

    const qualified = (try macro.MacroEngine.expandSource(gpa,
        \\dep::cfg_if! { if #[cfg(windows)] { wrong } else { chosen } }
    , &.{}, .{ .imports = &.{.{ .alias = "dep", .package_name = "cfg-if", .engine = &engine }} })) orelse
        return error.MissingExpansion;
    defer gpa.free(qualified);
    try testing.expectEqualStrings("chosen", qualified);

    for ([_][]const u8{ "if #[cfg(windows)] { wrong } else {}", "if #[cfg(windows)] { wrong }" }) |args| {
        const empty = try engine.expandInvocation(gpa, "cfg_if", args, &.{}, .{});
        defer gpa.free(empty);
        try testing.expectEqualStrings("", empty);
    }
}

test "workspace: inherited cfg_if discovers nested disk modules and resolves reexports" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDir(io, "a", .default_dir);
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data =
        \\#[macro_use] mod macros;
        \\cfg_if! { if #[cfg(unix)] { mod a; } }
        \\pub use self::a::*;
        \\pub const ANSWER: i32 = VAL;
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "macros.rs", .data =
        \\macro_rules! cfg_if {
        \\    (if #[cfg($pred:meta)] { $item:item }) => { #[cfg($pred)] $item };
        \\}
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "a/mod.rs", .data =
        \\cfg_if! { if #[cfg(unix)] { mod b; } }
        \\pub use self::b::*;
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "a/b.rs", .data = "pub const VAL: i32 = 72;" });
    const path = try tmp.dir.realPathFileAlloc(io, "lib.rs", gpa);
    defer gpa.free(path);
    var ws = try Workspace.loadFromPath(gpa, io, path);
    defer ws.deinit(gpa);
    try testing.expectEqual(4, ws.files.len);
    try testing.expectEqual(0, ws.totalParseErrors());
    var out = try resolve.resolveWorkspace(gpa, &ws);
    defer out.deinit(gpa);
    const root = ws.crates.items(.root_file)[0];
    const val = ws.interner.lookup("VAL") orelse return error.MissingBinding;
    const item = out.lookupInScope(out.file_scopes.items[root], val) orelse return error.MissingBinding;
    const file = out.items.items(.file_id)[item];
    try testing.expect(std.mem.endsWith(u8, ws.interner.get(ws.files.items(.path)[file]), "/a/b.rs"));
}

test "include! splices items at the root and inside a module without extra semicolons" {
    const gpa = testing.allocator;
    const items = "type Word = u32; const N: Word = 7; const fn get() -> Word { N }";
    const src =
        \\include!("sub.rs");
        \\mod inner { include!("value.rs"); }
    ;
    try testing.expectEqual(macro.MacroEngine.Expansion.include, macro.MacroEngine.expansion(src));
    const expanded = try macro.MacroEngine.expandSource(gpa, src, &.{}, .{ .virtual_files = &.{
        .{ .path = "sub.rs", .content = items },
        .{ .path = "value.rs", .content = "const VALUE: u32 = super::get();" },
    } }) orelse return error.MissingExpansion;
    defer gpa.free(expanded);
    const expected = items ++ " mod inner { const VALUE: u32 = super::get(); }";
    var want = try lexer.lex(gpa, expected);
    defer want.deinit(gpa);
    var got = try lexer.lex(gpa, expanded);
    defer got.deinit(gpa);
    try testing.expectEqual(want.tokens.len, got.tokens.len);
    for (0..want.tokens.len) |i|
        try testing.expectEqualStrings(want.slice(expected, i), got.slice(expanded, i));
}

test "include! resolves nested paths relative to the included file and skips disabled calls" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDir(io, "sub", .default_dir);
    try tmp.dir.writeFile(io, .{ .sub_path = "sub/items.rs", .data =
        \\#[cfg(any())] include!("absent.rs");
        \\include!("leaf.rs");
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "sub/leaf.rs", .data = "const RESULT: bool = cfg!(all());" });
    const base = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(base);
    const expanded = try macro.MacroEngine.expandSource(gpa,
        \\include!(concat!("sub/", "items.rs"));
    , &.{}, .{ .io = io, .base_dir = base }) orelse return error.MissingExpansion;
    defer gpa.free(expanded);
    try testing.expect(std.mem.indexOf(u8, expanded, "RESULT") != null);
    try testing.expect(std.mem.indexOf(u8, expanded, "true") != null);
    try testing.expect(std.mem.indexOf(u8, expanded, "absent") == null);
}

test "include! reports missing files and limits recursive inclusion" {
    const src = "include!(\"self.rs\");";
    try testing.expectError(error.MissingVirtualFile, macro.MacroEngine.expandSource(testing.allocator, src, &.{}, .{}));
    try testing.expectError(error.MaxExpansionDepth, macro.MacroEngine.expandSource(testing.allocator, src, &.{}, .{
        .virtual_files = &.{.{ .path = "self.rs", .content = src }},
        .max_depth = 4,
    }));
}

test "concat! decodes string escapes without double-escaping and round-trips control bytes" {
    const gpa = testing.allocator;
    var engine = macro.MacroEngine.init(gpa);
    defer engine.deinit();

    const env = macro.CfgEnv{ .features = &.{"foo-bar"} };
    const opts = macro.ExpandOptions{
        .env_vars = &.{.{ .key = "A_B", .value = "\x1b[31m" }},
    };

    // Mixed escaped string, plain strings, newline, raw string, and unicode escape.
    const mixed = try engine.expandInvocation(
        gpa,
        "concat",
        "\"\\x1B[3\", \"5\", \"m\", \"\\n\", r\"\\x1B\", \"\\u{2713}\"",
        &env,
        opts,
    );
    defer gpa.free(mixed);
    try testing.expectEqualStrings("\"\\x1b[35m\\n\\\\x1B\xe2\x9c\x93\"", mixed);

    var mixed_lexed = try lexer.lex(gpa, mixed);
    defer mixed_lexed.deinit(gpa);
    try testing.expectEqual(@as(usize, 2), mixed_lexed.tokens.len);
    try testing.expectEqual(lexer.TokenTag.str_lit, mixed_lexed.tokens.items(.tag)[0]);
    try testing.expectEqual(lexer.TokenTag.eof, mixed_lexed.tokens.items(.tag)[1]);
    const mixed_bytes = try lexer.unescapeStringLit(gpa, mixed_lexed.slice(mixed, 0), .str_lit);
    defer gpa.free(mixed_bytes);
    try testing.expectEqualStrings("\x1b[35m\n\\x1B\xe2\x9c\x93", mixed_bytes);

    // ASCII control bytes (NUL, ESC, DEL) round-trip cleanly as \xHH.
    const ctrl = try engine.expandInvocation(gpa, "concat", "\"\\x00\\x1B\\x7f\"", &env, opts);
    defer gpa.free(ctrl);
    try testing.expectEqualStrings("\"\\x00\\x1b\\x7f\"", ctrl);

    var ctrl_lexed = try lexer.lex(gpa, ctrl);
    defer ctrl_lexed.deinit(gpa);
    try testing.expectEqual(@as(usize, 2), ctrl_lexed.tokens.len);
    try testing.expectEqual(lexer.TokenTag.str_lit, ctrl_lexed.tokens.items(.tag)[0]);
    try testing.expectEqual(lexer.TokenTag.eof, ctrl_lexed.tokens.items(.tag)[1]);
    const ctrl_bytes = try lexer.unescapeStringLit(gpa, ctrl_lexed.slice(ctrl, 0), .str_lit);
    defer gpa.free(ctrl_bytes);
    try testing.expectEqualStrings("\x00\x1b\x7f", ctrl_bytes);

    // Other macro string decoders (option_env!, cfg!) also decode .str_lit escapes.
    const env_val = try engine.expandInvocation(gpa, "option_env", "\"A\\x5fB\"", &env, opts);
    defer gpa.free(env_val);
    try testing.expectEqualStrings("Some(\"\\x1b[31m\")", env_val);

    const cfg_val = try engine.expandInvocation(gpa, "cfg", "feature = \"foo\\x2dbar\"", &env, opts);
    defer gpa.free(cfg_val);
    try testing.expectEqualStrings("true", cfg_val);
}

test "front regression: negative impl is absent from positive trait lookup" {
    const gpa = testing.allocator;
    var ws = try Workspace.loadFromSource(gpa, "probe", "trait Send {} struct T; impl !Send for T {}");
    defer ws.deinit(gpa);
    try testing.expectEqual(0, ws.totalParseErrors());
    const ast = &ws.files.items(.ast)[0];
    try testing.expectEqual(3, ast.rootItems().len);
    const node = ast.rootItems()[2];
    try testing.expect(ast.isNegativeImpl(node));
    const info = ast.implInfo(node);
    try testing.expect(info.is_negative);
    try testing.expect(info.negated_trait_ty != parser.null_node);
    try testing.expectEqual(parser.null_node, info.trait_ty);
    var out = try resolve.resolveWorkspace(gpa, &ws);
    defer out.deinit(gpa);
    try testing.expect(!out.hasTraitImpl(ws.interner.lookup("T").?, ws.interner.lookup("Send").?));
}

test "front regression: binding flags and generic close before initializer" {
    const gpa = testing.allocator;
    const src = "fn f() { let x @ pat = a; let ref mut x @ pat = b; let x: Option<i32>= None; }";
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    const body = ast.fnInfo(ast.rootItems()[0]).body;
    const lhs = ast.nodes.items(.lhs);
    const rhs = ast.nodes.items(.rhs);
    const toks = ast.nodes.items(.main_tok);
    const stmts = ast.extra_data.items[lhs[body]..rhs[body]];
    try testing.expectEqual(3, stmts.len);
    for (stmts[0..2], [_]u32{ 0, 3 }) |stmt, flags| {
        const pat = ast.letInfo(stmt).pat;
        try testing.expectEqual(.pat_ident, ast.nodes.items(.tag)[pat]);
        try testing.expectEqualStrings("x", lexed.slice(src, toks[pat]));
        try testing.expectEqual(flags, rhs[pat]);
        try testing.expect(lhs[pat] != parser.null_node);
        try testing.expectEqualStrings("pat", lexed.slice(src, toks[lhs[pat]]));
    }
    const info = ast.letInfo(stmts[2]);
    try testing.expectEqual(.ty_path, ast.nodes.items(.tag)[info.ty]);
    try testing.expectEqualStrings("Option", lexed.slice(src, toks[info.ty]));
    try testing.expectEqualStrings("i32", lexed.slice(src, toks[info.ty] + 2));
    try testing.expectEqual(.expr_path, ast.nodes.items(.tag)[info.init_expr]);
    try testing.expectEqualStrings("None", lexed.slice(src, toks[info.init_expr]));
}

test "front regression: binary operators continue block expressions" {
    const gpa = testing.allocator;
    const src = "fn f() { if c { 10 } else { 20 } - 5 } fn g() { match x { _ => 10 } + 1 } fn h() { if c { x = 1; } &[] }";
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    const lhs = ast.nodes.items(.lhs);
    const tags = ast.nodes.items(.tag);
    try testing.expectEqual(3, ast.rootItems().len);
    for (ast.rootItems()[0..2], [_]parser.NodeTag{ .expr_if, .expr_match }) |item, expected| {
        const body = ast.fnInfo(item).body;
        const stmts = ast.extra_data.items[lhs[body]..ast.nodes.items(.rhs)[body]];
        try testing.expectEqual(1, stmts.len);
        try testing.expectEqual(.stmt_expr, tags[stmts[0]]);
        const expr = lhs[stmts[0]];
        try testing.expectEqual(.expr_binary, tags[expr]);
        try testing.expectEqual(expected, tags[lhs[expr]]);
    }
    // Single-line unit `if` without `else` (as produced by macro expansion) must NOT swallow `&[]` as bitwise AND.
    const h_body = ast.fnInfo(ast.rootItems()[2]).body;
    const h_stmts = ast.extra_data.items[lhs[h_body]..ast.nodes.items(.rhs)[h_body]];
    try testing.expectEqual(2, h_stmts.len);
    try testing.expectEqual(.expr_if, tags[lhs[h_stmts[0]]]);
    try testing.expectEqual(.expr_unary, tags[lhs[h_stmts[1]]]);
}

test "front regression: conditional no_std follows feature selection" {
    const gpa = testing.allocator;
    const src = "#![cfg_attr(not(feature = \"std\"), no_std)]";
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    for ([_]bool{ true, false }) |enabled| {
        var ast = try parser.parseWithCfg(gpa, src, &lexed.tokens, &.{ .features = if (enabled) &.{"std"} else &.{} });
        defer ast.deinit(gpa);
        try testing.expectEqual(0, ast.summary.error_count);
        try testing.expectEqual(!enabled, ast.summary.has_no_std);
    }
}

test "front regression: standalone is_x86_feature_detected expands on baseline x86_64" {
    const gpa = testing.allocator;
    inline for (.{ "linux", "windows" }) |os| {
        const expanded = try macro.MacroEngine.expandSource(gpa,
            \\is_x86_feature_detected!("avx2")
        , &.{ .target_arch = "x86_64", .target_os = os, .target_env = "gnu" }, .{}) orelse return error.ExpectedExpansion;
        defer gpa.free(expanded);
        try testing.expectEqualStrings("false", expanded);
    }
}

test "front regression: macro locations, inactive generic items and delimiter EOF" {
    const gpa = testing.allocator;
    const expand = macro.MacroEngine.expandSource;
    try testing.expectError(error.CompileError, expand(gpa, "compile_error!(\"bad\");", &.{}, .{}));
    try testing.expectError(error.NoMatchingRule, expand(gpa, "line!(", &.{}, .{}));
    const src =
        \\#[cfg(false)] compile_error!("bad");
        \\#[cfg(false)] struct Foo<A, B> { x: A, y: B }
        \\#[cfg(false)] struct Hidden<A, B> { x: A, y: compile_error!("inactive field") }
        \\column!(); line!(); file!(); module_path!();
    ;
    const out = try expand(gpa, src, &.{}, .{ .file_path = "lib.rs", .module_path = "demo::m" }) orelse return error.ExpectedExpansion;
    defer gpa.free(out);
    try testing.expect(std.mem.endsWith(u8, out, "1; 4; \"lib.rs\"; \"demo::m\";"));
}

test "front regression: lock version components and manifest inheritance" {
    const gpa = testing.allocator;
    try testing.expect(manifest.matchesVersionPrefix("1.0.0", "1"));
    try testing.expect(!manifest.matchesVersionPrefix("10.0.0", "1"));
    try testing.expect(manifest.matchesVersionPrefix("1.2.0", "1.2"));
    try testing.expect(!manifest.matchesVersionPrefix("1.20.0", "1.2"));
    var m = try manifest.parse(gpa,
        \\[package]
        \\name = "probe"
        \\version.workspace = true
        \\description = "a\nb\"c\\d"
        \\[workspace]
        \\exclude = ["vendor", "tools"]
        \\[dependencies]
        \\foo = { version = "1", default-features = false }
        \\[dependencies.bar]
        \\version = "2"
        \\default-features = false
    );
    defer m.deinit(gpa);
    try testing.expect(m.package.version_workspace);
    try testing.expectEqualStrings("a\nb\"c\\d", m.package.description.?);
    try testing.expectEqual(2, m.workspace_exclude.items.len);
    try testing.expectEqualStrings("vendor", m.workspace_exclude.items[0]);
    try testing.expectEqualStrings("tools", m.workspace_exclude.items[1]);
    try testing.expect(!m.findDependency("foo").?.default_features);
    try testing.expect(!m.findDependency("bar").?.default_features);
}

test "front regression: Cargo graph propagates test cfg to disk sources" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data = "[package]\nname = \"probe\"\nversion = \"1.0.0\"\n[lib]\npath = \"lib.rs\"\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data = "#[cfg(test)] fn secret_test() {}\n#[cfg(all(test))] fn env_test() {}" });
    const path = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(path);
    for ([_]bool{ true, false }) |enabled| {
        var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .include_tests = enabled });
        defer ws.deinit(gpa);
        try testing.expectEqual(0, ws.totalParseErrors());
        const ast = &ws.files.items(.ast)[ws.crates.items(.root_file)[0]];
        try testing.expect(ast.cfg_test_nodes.contains(ast.rootItems()[0]));
        var out = try resolve.resolveWorkspace(gpa, &ws);
        defer out.deinit(gpa);
        for ([_][]const u8{ "secret_test", "env_test" }) |name| {
            const found = if (ws.interner.lookup(name)) |sym| out.lookupFn(sym) != null else false;
            try testing.expectEqual(enabled, found);
        }
    }
}

test "front regression: union offsets and aligned enum payloads" {
    const gpa = testing.allocator;
    var ws = try Workspace.loadFromSource(gpa, "probe",
        \\union U { a: u8, b: u64, c: [u8; 12] }
        \\enum E { Big(u128), Small(u8) }
        \\fn probe(u: U, e: E, r: Result<u128, u8>) {}
    );
    defer ws.deinit(gpa);
    try testing.expectEqual(0, ws.totalParseErrors());
    var out = try resolve.resolveWorkspace(gpa, &ws);
    defer out.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, &ws, &out);
    defer tc.deinit(gpa);
    const item = out.lookupFn(ws.interner.lookup("probe").?).?;
    const params = tc.fnSigParams(tc.fn_sigs.get(item).?);
    try testing.expectEqual(3, params.len);
    for ([_][]const u8{ "a", "b", "c" }) |name| {
        const field = tc.lookupStructField(params[0].ty, ws.interner.lookup(name).?) orelse return error.MissingField;
        try testing.expectEqual(0, field.offset);
    }
    try testing.expectEqual(8, tc.layoutOf(params[0].ty).@"align");
    try testing.expectEqual(16, tc.layoutOf(params[0].ty).size);
    try testing.expectEqual(.enum_ty, tc.types.items(.tag)[params[1].ty]);
    try testing.expectEqual(.result_ty, tc.types.items(.tag)[params[2].ty]);
    for (params[1..]) |param| {
        try testing.expectEqual(16, tc.layoutOf(param.ty).@"align");
        try testing.expectEqual(32, tc.layoutOf(param.ty).size);
    }
}

test "front regression: generic keys include trailing arguments and qualified type identity" {
    const gpa = testing.allocator;
    var ws = try Workspace.loadFromSource(gpa, "probe",
        \\struct Big<A, B, C, D, E, F> { a: A, b: B, c: C, d: D, e: E, f: F }
        \\fn probe<'a>(
        \\    base: Big<u8, u8, u8, u8, u8, u8>,
        \\    fifth: Big<u8, u8, u8, u8, u16, u8>,
        \\    sixth: Big<u8, u8, u8, u8, u8, u16>,
        \\    bytes: Cow<'a, [u8]>, byte: Cow<'a, u8>, text: Cow<'a, str>,
        \\    reader: std::io::Take<u64>, iter: std::iter::Take<std::vec::IntoIter<u64>>
        \\) {}
    );
    defer ws.deinit(gpa);
    try testing.expectEqual(0, ws.totalParseErrors());
    var out = try resolve.resolveWorkspace(gpa, &ws);
    defer out.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, &ws, &out);
    defer tc.deinit(gpa);
    const item = out.lookupFn(ws.interner.lookup("probe").?).?;
    const params = tc.fnSigParams(tc.fn_sigs.get(item).?);
    try testing.expectEqual(8, params.len);
    const tags = tc.types.items(.tag);
    for (params[0..3]) |param| try testing.expectEqual(.struct_ty, tags[param.ty]);
    try testing.expect(params[0].ty != params[1].ty and params[0].ty != params[2].ty and params[1].ty != params[2].ty);
    for (params[3..6]) |param| try testing.expectEqual(.cow_ty, tags[param.ty]);
    const slice = params[3].ty;
    const scalar = params[4].ty;
    const str = params[5].ty;
    try testing.expect(slice != scalar and slice != str and scalar != str);
    try testing.expect(!tc.unify(slice, scalar));
    try testing.expectEqual(.struct_ty, tags[params[6].ty]);
    try testing.expect(std.mem.endsWith(u8, ws.interner.get(tc.structNameSym(params[6].ty).?), "::io::Take"));
    try testing.expectEqual(.vec_ty, tags[params[7].ty]);
}

test "front regression: occurs check rejects recursive bindings in both directions" {
    const gpa = testing.allocator;
    var tc = try typeck.TypeContext.init(gpa);
    defer tc.deinit(gpa);
    const v = try tc.freshVar(gpa);
    const opt = try tc.internOption(gpa, v);
    const ref_v = try tc.internRef(gpa, v, false);
    try testing.expect(!tc.unify(v, opt));
    try testing.expect(!tc.unify(ref_v, v));
    try testing.expectEqual(v, tc.resolveType(v));
    try testing.expect(tc.unify(v, typeck.TY_U8));
}

test "manifest: crates.io patch aliases, literal paths, dotted tables and index URL" {
    const gpa = testing.allocator;
    var m = try manifest.parse(gpa,
        \\[patch.crates-io]
        \\rustc-std-workspace-core = { path = 'rustc-std-workspace-core' }
        \\alias = { package = "actual", path = "local/actual" }
        \\[patch.crates-io.dotted]
        \\path = 'local/dotted'
        \\[patch."https://github.com/rust-lang/crates.io-index"]
        \\indexed = { path = "local/indexed" }
        \\[patch.other]
        \\ignored = { path = "other" }
    );
    defer m.deinit(gpa);
    try testing.expectEqual(4, m.patches.items.len);
    for (m.patches.items, [_][]const u8{ "rustc-std-workspace-core", "alias", "dotted", "indexed" }, [_][]const u8{ "rustc-std-workspace-core", "local/actual", "local/dotted", "local/indexed" }) |patch, name, path| {
        try testing.expectEqualStrings(name, patch.name);
        try testing.expectEqualStrings(path, patch.path.?);
    }
    try testing.expectEqualStrings("actual", m.patches.items[1].package.?);
}

test "manifest: Cargo config vendor replacement chains and cycles" {
    const gpa = testing.allocator;
    const start = "[source.crates-io]\nreplace-with = 'vendored-sources'\n[source.vendored-sources]\n";
    var direct = try manifest.parseCargoConfig(gpa, start ++
        \\directory = 'vendor'
        \\[patch.crates-io]
        \\local = { path = 'fork' }
    );
    defer direct.deinit(gpa);
    try testing.expectEqualStrings("vendor", direct.vendoredDirectory().?);
    try testing.expectEqual(1, direct.patches.items.len);
    try testing.expectEqualStrings("fork", direct.patches.items[0].path.?);
    var chain = try manifest.parseCargoConfig(gpa, start ++
        \\replace-with = "mirror"
        \\[source.mirror]
        \\directory = "mirror/files"
    );
    defer chain.deinit(gpa);
    try testing.expectEqualStrings("mirror/files", chain.vendoredDirectory().?);
    var cycle = try manifest.parseCargoConfig(gpa, start ++ "replace-with = 'crates-io'");
    defer cycle.deinit(gpa);
    try testing.expect(cycle.vendoredDirectory() == null);
}

test "workspace: nested member inherits vendor and patch sources with and without Cargo.lock" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, ".cargo");
    try tmp.dir.writeFile(io, .{ .sub_path = ".cargo/config.toml", .data =
        \\[source.crates-io]
        \\replace-with = 'local'
        \\[source.local]
        \\directory = 'vendor'
        \\[patch.crates-io]
        \\fixture-config = { path = 'config-fork' }
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
        \\[workspace]
        \\members = ["member"]
        \\[patch.crates-io]
        \\fork = { package = "fixture-patched", path = 'local-fork' }
    });
    try tmp.dir.createDirPath(io, "member/src");
    try tmp.dir.writeFile(io, .{ .sub_path = "member/src/lib.rs", .data = "pub struct Root;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "member/Cargo.toml", .data =
        \\[package]
        \\name = "fixture-member"
        \\version = "1.0.0"
        \\[dependencies]
        \\fixture-vendor = "1"
        \\renamed = { package = "fixture-patched", version = "1" }
        \\fixture-config = "1"
    });
    inline for (.{ "vendor/unusual", "local-fork", "config-fork", "vendor/fixture-vendor", "vendor/fixture-patched" }, .{ "fixture-vendor", "fixture-patched", "fixture-config", "unrelated", "fixture-patched" }) |dir, name| {
        try tmp.dir.createDirPath(io, dir ++ "/src");
        try tmp.dir.writeFile(io, .{ .sub_path = dir ++ "/Cargo.toml", .data = "[package]\nname = \"" ++ name ++ "\"\nversion = \"1.0.0\"\n" });
        try tmp.dir.writeFile(io, .{ .sub_path = dir ++ "/src/lib.rs", .data = "pub struct Item;" });
    }
    const path = try tmp.dir.realPathFileAlloc(io, "member/src/lib.rs", gpa);
    defer gpa.free(path);
    for ([_]bool{ false, true }) |locked| {
        if (locked) {
            try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.lock", .data =
                \\version = 4
                \\[[package]]
                \\name = "fixture-vendor"
                \\version = "1.0.0"
                \\source = "registry+https://github.com/rust-lang/crates.io-index"
                \\[[package]]
                \\name = "fixture-patched"
                \\version = "1.0.0"
                \\source = "registry+https://github.com/rust-lang/crates.io-index"
            });
            try tmp.dir.createDirPath(io, "vendor/fixture-vendor-1.0.0");
            try tmp.dir.writeFile(io, .{ .sub_path = "vendor/fixture-vendor-1.0.0/Cargo.toml", .data = "[package]\nname = \"fixture-vendor\"\nversion = \"1.0.1\"\n" });
        }
        var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .resolve_cargo_lock = locked });
        defer ws.deinit(gpa);
        try testing.expectEqual(4, ws.crates.len);
        try testing.expectEqual(3, ws.crate_dep_edges.items.len);
        for ([_][]const u8{ "vendor/unusual/src/lib.rs", "local-fork/src/lib.rs", "config-fork/src/lib.rs" }) |suffix| {
            for (ws.files.items(.path)) |sym| {
                if (std.mem.endsWith(u8, ws.interner.get(sym), suffix)) break;
            } else return error.MissingDependencySource;
        }
    }

    try tmp.dir.createDirPath(io, "vendor/consumer/src");
    try tmp.dir.writeFile(io, .{ .sub_path = "vendor/consumer/src/lib.rs", .data = "pub struct Consumer;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "vendor/consumer/Cargo.toml", .data =
        \\[package]
        \\name = "consumer"
        \\version = "1.0.0"
        \\[workspace]
        \\[dependencies]
        \\fixture-vendor = "1"
        \\fixture-patched = "1"
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "vendor/consumer/Cargo.lock", .data =
        \\version = 4
        \\[[package]]
        \\name = "fixture-vendor"
        \\version = "1.9.0"
    });
    const nested = try tmp.dir.realPathFileAlloc(io, "vendor/consumer/src/lib.rs", gpa);
    defer gpa.free(nested);
    var consumer = try Workspace.loadFromPathWithOptions(gpa, io, nested, .{ .resolve_cargo_lock = true });
    defer consumer.deinit(gpa);
    try testing.expectEqual(3, consumer.crates.len);
    for (consumer.files.items(.path)) |sym| {
        if (std.mem.endsWith(u8, consumer.interner.get(sym), "local-fork/src/lib.rs")) break;
    } else return error.MissingDependencySource;
}

test "sysroot: locate and cache the parsed Blaze modules" {
    const loader = @import("sema/workspace.zig").sysroot_loader;
    const gpa = testing.allocator;
    const path = try loader.locateSysroot(gpa, testing.io, ".") orelse return error.MissingSysroot;
    defer gpa.free(path);
    var cache: loader.SysrootCache = .{};
    defer cache.deinit(gpa);
    const ws = try cache.load(gpa, testing.io, path);
    try testing.expectEqual(0, ws.totalParseErrors());
    try loader.verifyModules(ws);
    try testing.expect(ws == try cache.load(gpa, testing.io, path));
}

test "vendor: locate a library with both config and source directory" {
    const loader = @import("sema/workspace.zig").sysroot_loader;
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "library/.cargo");
    try tmp.dir.createDirPath(io, "library/vendor/member");
    try tmp.dir.writeFile(io, .{ .sub_path = "library/.cargo/config.toml", .data = "" });
    const start = try tmp.dir.realPathFileAlloc(io, "library/vendor/member", gpa);
    defer gpa.free(start);
    const library = try loader.locateLibrary(gpa, io, start) orelse return error.MissingLibrary;
    defer gpa.free(library);
    try testing.expectEqualStrings(std.fs.path.dirname(std.fs.path.dirname(start).?).?, library);
}

test "workspace: unlocked roots filter optional patches and honor defaults" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
        \\[package]
        \\name = "consumer"
        \\version = "1.0.0"
        \\[features]
        \\default = ["dep:active"]
        \\[dependencies]
        \\active = { version = "1", optional = true }
        \\[dependencies.core]
        \\package = "disabled"
        \\version = "1"
        \\optional = true
        \\[patch.crates-io]
        \\active = { path = "active" }
        \\disabled = { path = "disabled" }
    });
    inline for (.{ "active", "disabled" }) |name| {
        try tmp.dir.createDirPath(io, name ++ "/src");
        try tmp.dir.writeFile(io, .{ .sub_path = name ++ "/Cargo.toml", .data = "[package]\nname = \"" ++ name ++ "\"\nversion = \"1.0.0\"\n" });
        try tmp.dir.writeFile(io, .{ .sub_path = name ++ "/src/lib.rs", .data = "" });
    }
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.writeFile(io, .{ .sub_path = "src/lib.rs", .data = "" });
    const path = try tmp.dir.realPathFileAlloc(io, "src/lib.rs", gpa);
    defer gpa.free(path);
    var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .resolve_cargo_lock = false });
    defer ws.deinit(gpa);
    try testing.expectEqual(2, ws.crates.len);
    for (ws.files.items(.path)) |sym| {
        if (std.mem.endsWith(u8, ws.interner.get(sym), "/active/src/lib.rs")) break;
    } else return error.MissingDependencySource;
}

test "workspace: ancestor lock prunes unavailable optional defaults but rejects missing required dependencies" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "vendor/consumer-1.0.0/src");
    try tmp.dir.createDirPath(io, ".cargo");
    try tmp.dir.writeFile(io, .{ .sub_path = ".cargo/config.toml", .data =
        \\[source.crates-io]
        \\replace-with = "local"
        \\[source.local]
        \\directory = "vendor"
    });
    // The vendor tree can contain crates used only by other consumers.
    try tmp.dir.createDirPath(io, "vendor/unicode-width-1.0.0/src");
    try tmp.dir.writeFile(io, .{ .sub_path = "vendor/unicode-width-1.0.0/Cargo.toml", .data =
        \\[package]
        \\name = "unicode-width"
        \\version = "1.0.0"
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "vendor/unicode-width-1.0.0/src/lib.rs", .data = "pub struct Width;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.lock", .data =
        \\version = 4
        \\[[package]]
        \\name = "consumer"
        \\version = "1.0.0"
        \\source = "registry+https://github.com/rust-lang/crates.io-index"
    });
    const package =
        \\[package]
        \\name = "consumer"
        \\version = "1.0.0"
    ;
    const manifest_path = "vendor/consumer-1.0.0/Cargo.toml";
    try tmp.dir.writeFile(io, .{ .sub_path = manifest_path, .data = package ++ "\n" ++
        \\[features]
        \\default = ["unicode", "plain"]
        \\unicode = ["dep:width"]
        \\plain = []
        \\extra = []
        \\[dependencies]
        \\width = { package = "unicode-width", version = "1", optional = true }
    });
    const source = "vendor/consumer-1.0.0/src/lib.rs";
    try tmp.dir.writeFile(io, .{ .sub_path = source, .data =
        \\#[cfg(feature = "unicode")] fn wide() {}
        \\#[cfg(feature = "plain")] fn narrow() {}
        \\#[cfg(feature = "extra")] fn explicit() {}
    });
    const path = try tmp.dir.realPathFileAlloc(io, source, gpa);
    defer gpa.free(path);
    var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .resolve_cargo_lock = true, .features = &.{"extra"} });
    defer ws.deinit(gpa);
    try testing.expectEqual(1, ws.crates.len);
    var out = try resolve.resolveWorkspace(gpa, &ws);
    defer out.deinit(gpa);
    try testing.expectEqual(3, out.items.len);
    const explicit = ws.interner.lookup("explicit") orelse return error.MissingBinding;
    try testing.expect(std.mem.indexOfScalar(cas.SymId, out.items.items(.name), explicit) != null);
    const narrow = ws.interner.lookup("narrow") orelse return error.MissingBinding;
    try testing.expect(std.mem.indexOfScalar(cas.SymId, out.items.items(.name), narrow) != null);

    try tmp.dir.writeFile(io, .{ .sub_path = manifest_path, .data = package ++ "\n[dependencies]\nunicode-width = \"1\"\n" });
    try testing.expectError(error.MissingLockedPackage, Workspace.loadFromPathWithOptions(gpa, io, path, .{ .resolve_cargo_lock = true }));
}

test "front: foreign safety qualifiers and named C variadics" {
    const src =
        \\unsafe extern "C" { pub safe fn get() -> i32; pub safe static ID: i32; }
        \\unsafe extern "C" fn log(n: i32, mut args: ...) {}
    ;
    const gpa = testing.allocator;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    try testing.expectEqual(2, ast.summary.fn_count);
    try testing.expectEqual(2, ast.rootItems().len);
}

test "front: const items, trait bounds, closures and nested projections" {
    const src =
        \\pub const trait A { final fn f(); }
        \\const impl A for u8 { fn f() {} }
        \\impl ! {}
        \\trait Thin = Sized;
        \\const unsafe fn f(g: impl for<'a> [const] Fn(&'a u8) + [const] Copy) {
        \\    let a = #[cold] const move |x| x;
        \\    let b = const || 1;
        \\    let c = <<T as A>::B as C>::D;
        \\}
        \\type X = Option<<T as A>::B>;
        \\type Y = <<T as A>::B as C>::D;
        \\const extern "C" fn end() {}
    ;
    const gpa = testing.allocator;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    try testing.expectEqual(8, ast.rootItems().len);
    try testing.expectEqual(2, ast.summary.impl_count);
}

test "front: declarative macro forms and separator-free type captures" {
    const src =
        \\pub macro each { ($($t:ty)*) => { $(impl Flag for $t {})* } }
        \\macro single($t:ty) { impl Flag for $t {} }
        \\macro pairs { ($($t:ty $(=> $nz:ty)?),* $(,)?) => { $(impl Flag for $t {} $(impl Marker for $nz {})?)* } }
        \\#[rustc_builtin_macro] pub macro intrinsic() {}
    ;
    const gpa = testing.allocator;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    try testing.expectEqual(4, ast.rootItems().len);
    var engine = macro.MacroEngine.init(gpa);
    defer engine.deinit();
    for (ast.rootItems()[0..3]) |node| {
        try engine.registerDeclaration(src, &lexed.tokens, ast.nodes.items(.main_tok)[node], ast.nodes.items(.rhs)[node]);
    }
    try testing.expectEqual(.item_builtin_macro, ast.nodes.items(.tag)[ast.rootItems()[3]]);
    for ([_][]const u8{ "each", "single", "pairs" }, [_][]const u8{ "() Vec<u8> i16 bool", "u8", "(), f32, u8 => NonZeroU8, u16 => NonZeroU16," }, [_]u32{ 4, 1, 6 }) |name, args, count| {
        const out = try engine.expandInvocation(gpa, name, args, &.{}, .{});
        defer gpa.free(out);
        var tokens = try lexer.lex(gpa, out);
        defer tokens.deinit(gpa);
        var expanded = try parser.parse(gpa, out, &tokens.tokens);
        defer expanded.deinit(gpa);
        try testing.expectEqual(0, expanded.summary.error_count);
        try testing.expectEqual(count, expanded.summary.impl_count);
    }
}

test "front: tuple metavariable expressions and token boundaries" {
    const src =
        \\macro_rules! fields {
        \\    ($($t:ident)+) => {
        \\        const N: usize = ${count($t)};
        \\        $(${ignore($t)} fn ${concat(get_, $t)}(x: ::Pair) { x.${index()} })+
        \\        const EXIT: fn() -> ! = exit;
        \\    }
        \\}
    ;
    const gpa = testing.allocator;
    var engine = macro.MacroEngine.init(gpa);
    defer engine.deinit();
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    try engine.registerDeclaration(src, &lexed.tokens, 0, @intCast(lexed.tokens.len - 1));
    const out = try engine.expandInvocation(gpa, "fields", "a b", &.{}, .{});
    defer gpa.free(out);
    const expected = "const N: usize = 2; fn get_a(x: ::Pair) { x.0 } fn get_b(x: ::Pair) { x.1 } const EXIT: fn() -> ! = exit;";
    var want = try lexer.lex(gpa, expected);
    defer want.deinit(gpa);
    var got = try lexer.lex(gpa, out);
    defer got.deinit(gpa);
    try testing.expectEqual(want.tokens.len, got.tokens.len);
    for (0..want.tokens.len) |i| try testing.expectEqualStrings(want.slice(expected, i), got.slice(out, i));
}

test "front: gated fragments retain adjacent fields and remove whole if chains" {
    const gpa = testing.allocator;
    var engine = macro.MacroEngine.init(gpa);
    defer engine.deinit();
    _ = try engine.registerFromSource(
        \\macro_rules! make { () => {
        \\    #[doc(hidden)] #[cfg(any())] struct Absent;
        \\    fn f() {
        \\        #[cfg(any())] if a { x() } else if b { y() } else { z() }
        \\        S { #[cfg(any())] callback: |a: u8, b: u8| { a + b }, keep: 1 }
        \\    }
        \\} }
    );
    const out = try engine.expandInvocation(gpa, "make", "", &.{}, .{});
    defer gpa.free(out);
    for ([_][]const u8{ "doc", "Absent", "else", "callback", "u8" }) |removed|
        try testing.expect(std.mem.indexOf(u8, out, removed) == null);
    try testing.expect(std.mem.indexOf(u8, out, "keep") != null);
}

test "front: macro arm selection, optional suffix and built-in definitions" {
    const gpa = testing.allocator;
    var engine = macro.MacroEngine.init(gpa);
    defer engine.deinit();
    const n = try engine.registerFromSource(
        \\#[rustc_builtin_macro(internal)] #[doc(hidden)] macro_rules! builtin { () => {} }
        \\macro_rules! choose {
        \\    (&$e:expr) => { shared };
        \\    (&mut $e:expr) => { exclusive };
        \\}
        \\macro_rules! ty { ($t:ty $(; label: $name:ident)?) => { $t } }
    );
    try testing.expectEqual(2, n);
    const selected = try engine.expandInvocation(gpa, "choose", "&mut [1]", &.{}, .{});
    defer gpa.free(selected);
    try testing.expectEqualStrings("exclusive", selected);
    const ty = try engine.expandInvocation(gpa, "ty", "u8; label: abc", &.{}, .{});
    defer gpa.free(ty);
    try testing.expectEqualStrings("u8", ty);
}

test "front: local macro items, projected turbofish and cast shifts" {
    const src = "fn f() { macro local($x:expr) { $x } let a = g::<<T as A>::B>; let b = 1 as u32 << n; }";
    const gpa = testing.allocator;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    try testing.expectEqual(1, ast.summary.macro_def_count);
}

test "front: capability signatures and scoped bindings preserve the following statement" {
    const src =
        \\trait T { fn run() using out: &Out, cx: &Cx; }
        \\fn f<T>() -> Result<(), E> using alloc: Alloc<'_> where T: Copy {
        \\    with alloc = handle { work(); }
        \\    with alloc = heap.alloc() { work() }?;
        \\    Ok(())
        \\}
        \\fn with(using: usize) -> usize { using }
    ;
    const gpa = testing.allocator;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    try testing.expectEqual(3, ast.rootItems().len);
}

test "front: pure functions, function pointers and array iterator bounds" {
    const src =
        \\type Compute = pure fn(&i64) -> i64;
        \\pure fn parity(value: &i64) -> i64 { *value % 2 }
        \\fn fixed<'a, const N: usize>() -> Result<impl Iterator<Item = [u8; N]> + 'a, E> { todo!() }
    ;
    const gpa = testing.allocator;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    try testing.expectEqual(3, ast.rootItems().len);
    try testing.expectEqual(2, ast.summary.fn_count);
}

const script_patches = @import("front/build_script_patches.zig");

test "build script patches: audited versions, gaps and boundaries" {
    const lookup = script_patches.lookupBuildScriptCfgs;
    const target = "x86_64-unknown-linux-gnu";
    const Case = struct { []const u8, []const u8, []const u8, []const u8 };
    for ([_]Case{
        .{ "libc", "0.2.177", "0.2.191", "0.2.188" },
        .{ "serde", "1.0.228", "1.0.229", "1.0.227" },
        .{ "serde_core", "1.0.228", "1.0.229", "1.0.230" },
        .{ "serde_json", "1.0.140", "1.0.154", "1.0.155" },
        .{ "anyhow", "1.0.104", "1.0.105", "1.0.103" },
        .{ "thiserror", "1.0.69", "2.0.21", "2.0.17" },
        .{ "proc-macro2", "1.0.101", "1.0.107", "1.0.108" },
        .{ "quote", "1.0.41", "1.0.47", "1.0.40" },
        .{ "semver", "1.0.20", "1.0.26", "1.0.27" },
        .{ "parking_lot_core", "0.9.11", "0.9.12", "0.10.11" },
        .{ "crossbeam-utils", "0.8.21", "0.8.23", "0.8.22" },
        .{ "crossbeam-deque", "0.8.8", "0.8.8", "0.8.9" },
        .{ "crossbeam-epoch", "0.9.21", "0.9.21", "0.9.20" },
        .{ "zmij", "1.0.23", "1.0.23", "1.0.24" },
        .{ "encoding_rs", "0.8.44", "0.8.44", "0.8.43" },
    }) |case| {
        const name, const first, const last, const rejected = case;
        try testing.expect(lookup(name, first, target, .{}) != null);
        try testing.expect(lookup(name, last, target, .{}) != null);
        try testing.expect(lookup(name, rejected, target, .{}) == null);
        try testing.expect(lookup(name, first, target, .{ .disable_all = true }) == null);
    }
    for ([_][]const u8{ "", "1.0", "1.0.0228", "1.0.228-rc.1", "1.0.228+local", "1.0.228.0", "2.0.228" }) |version| {
        try testing.expect(lookup("serde", version, target, .{}) == null);
    }
    try testing.expect(lookup("unknown", "1.0.228", target, .{}) == null);
    try testing.expect(lookup("crossbeam-utils", "0.8.23", "x86_64-unknown-linux-gnutsan", .{}) == null);
}

test "build script patches: emitted cfgs differ from check-cfg declarations" {
    const lookup = script_patches.lookupBuildScriptCfgs;
    const target = "x86_64-unknown-linux-gnu";
    try testing.expectEqualStrings("freebsd12", lookup("libc", "0.2.189", target, .{}).?[0]);
    try testing.expectEqualStrings("linux_time_bits64", lookup("libc", "0.2.190", target, .{}).?[0]);
    try testing.expectEqual(0, lookup("libc", "0.2.190", "aarch64-apple-darwin", .{}).?.len);
    try testing.expectEqualStrings("if_docsrs_then_no_serde_core", lookup("serde", "1.0.228", target, .{}).?[0]);
    try testing.expectEqualStrings("fast_arithmetic=\"64\"", lookup("serde_json", "1.0.150", "wasm32-unknown-unknown", .{}).?[0]);
    try testing.expectEqual(0, lookup("semver", "1.0.23", target, .{}).?.len);
}

test "build script patches: selective opt-outs normalize separators and preserve sibling crates" {
    const lookup = script_patches.lookupBuildScriptCfgs;
    const target = "x86_64-unknown-linux-gnu";
    const policy: script_patches.PatchPolicy = .{ .disabled_crates = &.{ "serde_json", "libc", "crossbeam-utils" } };
    try testing.expect(lookup("serde-json", "1.0.140", target, .{}) != null);
    try testing.expect(lookup("serde-json", "1.0.140", target, policy) == null);
    try testing.expect(lookup("libc", "0.2.177", target, policy) == null);
    try testing.expect(lookup("crossbeam_utils", "0.8.21", target, policy) == null);
    try testing.expect(lookup("crossbeam-epoch", "0.9.21", target, policy) != null);
    try testing.expect(lookup("serde", "1.0.228", target, policy) != null);
    const single: script_patches.PatchPolicy = .{ .disabled_crates = &.{"serde"} };
    try testing.expect(lookup("serde", "1.0.228", target, single) == null);
    try testing.expect(lookup("serde_core", "1.0.228", target, single) != null);
}

test "build-script patches combine env and repeated CLI options" {
    var opts = try @import("cli/common.zig").PatchOptions.init("serde_json, libc");
    const args = [_][]const u8{ "--disable-patch=serde", "--disable-patch", "crossbeam_utils", "--disable-patch=serde-json" };
    var i: usize = 0;
    while (i < args.len) : (i += 1) try testing.expect(try opts.consume(&args, &i));
    try testing.expectEqual(4, opts.policy().disabled_crates.len);
    for ([_][]const u8{ "serde-json", "libc", "serde", "crossbeam-utils" }) |name| try testing.expect(opts.policy().disabled(name));
    try testing.expect(!opts.policy().disabled("serde_core"));
    i = 0;
    try testing.expect(try opts.consume(&.{"--no-patches"}, &i));
    try testing.expect(opts.policy().disabled("serde_core"));
}

test "build-script patches select dependency modules independently and honor opt-outs" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
        \\[package]
        \\name = "consumer"
        \\version = "1.0.0"
        \\[dependencies]
        \\serde_json = { path = "serde_json" }
        \\libc = { path = "libc" }
    });
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.writeFile(io, .{ .sub_path = "src/lib.rs", .data = "" });
    inline for (.{ "serde_json", "libc" }, .{ "1.0.154", "0.2.191" }, .{ "fast_arithmetic=\"64\"", "linux_time_bits64" }) |name, version, cfg| {
        try tmp.dir.createDirPath(io, name ++ "/src");
        try tmp.dir.writeFile(io, .{ .sub_path = name ++ "/Cargo.toml", .data = "[package]\nname = \"" ++ name ++ "\"\nversion = \"" ++ version ++ "\"\n" });
        try tmp.dir.writeFile(io, .{ .sub_path = name ++ "/src/lib.rs", .data = "#[cfg(" ++ cfg ++ ")] mod selected;" });
        try tmp.dir.writeFile(io, .{ .sub_path = name ++ "/src/selected.rs", .data = "pub struct Selected;" });
    }
    const path = try tmp.dir.realPathFileAlloc(io, "src/lib.rs", gpa);
    defer gpa.free(path);
    for ([_]script_patches.PatchPolicy{ .{}, .{ .disabled_crates = &.{"serde-json"} }, .{ .disable_all = true } }) |policy| {
        var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .target = "x86_64-unknown-linux-gnu", .patch_policy = policy });
        defer ws.deinit(gpa);
        try testing.expectEqual(3, ws.crates.len);
        inline for (.{ "serde_json", "libc" }) |name| {
            var selected = false;
            for (ws.files.items(.path)) |sym| {
                if (std.mem.endsWith(u8, ws.interner.get(sym), "/" ++ name ++ "/src/selected.rs")) selected = true;
            }
            try testing.expectEqual(!policy.disabled(name), selected);
        }
    }
}

const runner = @import("front/build_script_runner.zig");
const build_source =
    \\use std::{env, fs, path::Path, process::Command};
    \\fn main() {
    \\    let os = env::var("CARGO_CFG_TARGET_OS").unwrap();
    \\    if os == "linux" { println!("cargo:rustc-cfg=linux_build"); }
    \\    let output = Command::new("rustc").arg("--version").output().unwrap();
    \\    let version = String::from_utf8(output.stdout).unwrap();
    \\    if version.starts_with("rustc ") { println!("cargo::rustc-cfg=has_version"); }
    \\    println!("cargo:rustc-env=BUILD_VALUE=a=b");
    \\    println!("cargo::rerun-if-changed=input.txt");
    \\    let out_dir = env::var("OUT_DIR").unwrap();
    \\    fs::write(Path::new(&out_dir).join("foo.rs"), "pub const ANSWER: usize = 42;").unwrap();
    \\}
;
const include_source =
    \\include!(concat!(env!("OUT_DIR"), "/foo.rs"));
;

test "build-script runner rechecks env reads and isolates virtual writes" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var cache: runner.Cache = .{};
    const source =
        \\fn main() {
        \\    let minor = std::env::var("CARGO_PKG_VERSION_MINOR").unwrap();
        \\    println!("cargo::rustc-env=MINOR={minor}");
        \\}
    ;
    const first = try cache.run(a, source, .{ .version = "1.2.3" });
    const same = try cache.run(a, source, .{ .version = "1.2.4" });
    const changed = try cache.run(a, source, .{ .version = "1.3.0-pre+build" });
    try testing.expect(same.hit and !changed.hit);
    try testing.expectEqualStrings("2", first.env.rustc_env.get("MINOR").?);
    try testing.expectEqualStrings("3", changed.env.rustc_env.get("MINOR").?);
    try testing.expectError(error.InvalidOutputPath, cache.run(a,
        \\fn main() { std::fs::write("/__blaze_ram_out__/../bad.rs", "bad").unwrap(); }
    , .{}));
    try testing.expectError(error.MissingVirtualFile, macro.MacroEngine.expandSource(a, include_source, &.{}, .{ .out_dir = &first.env.files }));
}

test "build-script runner caches only observed inputs and lexes RAM output" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var cache: runner.Cache = .{};
    const t0 = std.Io.Clock.Timestamp.now(testing.io, .boot);
    const cold = try cache.run(alloc, build_source, .{ .name = "producer", .version = "1.0.0", .target = "x86_64-unknown-linux-gnu", .vars = &.{.{ .key = "CARGO_CFG_TARGET_OS", .value = "linux" }}, .files = &.{.{ .key = "input.txt", .value = "a" }} });
    const t1 = std.Io.Clock.Timestamp.now(testing.io, .boot);
    const warm = try cache.run(alloc, build_source, .{ .name = "producer", .version = "1.0.0", .target = "x86_64-unknown-linux-gnu", .vars = &.{ .{ .key = "CARGO_CFG_TARGET_OS", .value = "linux" }, .{ .key = "UNREAD", .value = "ignored" } }, .files = &.{.{ .key = "input.txt", .value = "a" }} });
    const t2 = std.Io.Clock.Timestamp.now(testing.io, .boot);
    const cold_ns: f64 = @floatFromInt(t0.durationTo(t1).raw.nanoseconds);
    const warm_ns: f64 = @floatFromInt(t1.durationTo(t2).raw.nanoseconds);
    std.debug.print("\n[build.rs] cold {d:.3}us cached {d:.3}us\n", .{ cold_ns / 1e3, warm_ns / 1e3 });
    try testing.expect(!cold.hit and warm.hit);
    try testing.expectEqualDeep(cold.env.key, warm.env.key);
    const env = warm.env;
    try testing.expectEqual(4, env.stdout.items.len);
    try testing.expectEqual(2, env.cfgs.items.len);
    try testing.expectEqualStrings("linux_build", env.cfgs.items[0]);
    try testing.expectEqualStrings("has_version", env.cfgs.items[1]);
    try testing.expectEqualStrings("a=b", env.rustc_env.get("BUILD_VALUE").?);
    try testing.expectEqualStrings("input.txt", env.rerun.items[0]);
    const generated = env.files.get("foo.rs") orelse return error.MissingOutput;
    try testing.expectEqualStrings("pub const ANSWER: usize = 42;", generated);
    const expanded = try macro.MacroEngine.expandSource(alloc, include_source, &.{}, .{ .out_dir = &env.files }) orelse return error.MissingExpansion;
    const want = try lexer.lex(alloc, generated);
    const got = try lexer.lex(alloc, expanded);
    try testing.expectEqual(want.tokens.len, got.tokens.len);
    for (0..want.tokens.len) |i| try testing.expectEqualStrings(want.slice(generated, i), got.slice(expanded, i));
    const changed = try cache.run(alloc, build_source, .{ .name = "producer", .version = "1.0.0", .target = "x86_64-unknown-linux-gnu", .vars = &.{.{ .key = "CARGO_CFG_TARGET_OS", .value = "linux" }}, .files = &.{.{ .key = "input.txt", .value = "b" }} });
    try testing.expect(!changed.hit);
    try testing.expect(!std.meta.eql(env.key, changed.env.key));
    try testing.expectError(error.UnsupportedBuildScript, cache.run(alloc, "fn main() { unknown(); }", .{ .name = "producer", .version = "1.0.0", .target = "x86_64-unknown-linux-gnu" }));
}

test "build-script runner supplies cfg and generated items to a loaded dependency" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.createDirPath(io, "producer/src");
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
        \\[package]
        \\name = "consumer"
        \\version = "1.0.0"
        \\[dependencies]
        \\producer = { path = "producer" }
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "src/lib.rs", .data = "" });
    try tmp.dir.writeFile(io, .{ .sub_path = "producer/Cargo.toml", .data = "[package]\nname = \"producer\"\nversion = \"1.0.0\"\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "producer/build.rs", .data =
        \\use std::{env, fs, path::Path};
        \\fn main() {
        \\    println!("cargo:rustc-cfg=generated");
        \\    let out_dir = env::var("OUT_DIR").unwrap();
        \\    fs::write(Path::new(&out_dir).join("foo.rs"), "pub struct FromRam;").unwrap();
        \\}
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "producer/src/lib.rs", .data = "#[cfg(generated)]\n" ++ include_source });
    const path = try tmp.dir.realPathFileAlloc(io, "src/lib.rs", gpa);
    defer gpa.free(path);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    var cache: runner.Cache = .{};
    var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, .{
        .build_scripts = .{ .cache = &cache, .allocator = arena.allocator() },
    });
    defer ws.deinit(gpa);
    try testing.expectEqual(0, ws.totalParseErrors());
    for (ws.files.items(.src)) |src| {
        if (std.mem.indexOf(u8, src, "FromRam") != null) break;
    } else return error.MissingGeneratedItem;
}

test "build-script runner computes a lookup table in virtual OUT_DIR" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var cache: runner.Cache = .{};
    const source =
        \\fn square(i: usize) -> usize { i * i }
        \\fn main() {
        \\    let mut table = String::new();
        \\    table.push_str("pub const SQUARES: [usize; 6] = [");
        \\    for i in 0..6 {
        \\        table.push_str(&format!("{},", square(i)));
        \\    }
        \\    table.push_str("];");
        \\    let out = std::env::var("OUT_DIR").unwrap();
        \\    std::fs::write(std::path::Path::new(&out).join("table.rs"), table).unwrap();
        \\    println!("cargo:rustc-cfg=generated");
        \\    println!("cargo:rerun-if-changed=input.txt");
        \\}
    ;
    const first = try cache.run(a, source, .{ .files = &.{.{ .key = "input.txt", .value = "a" }} });
    try testing.expect(!first.hit);
    try testing.expectEqualStrings("pub const SQUARES: [usize; 6] = [0,1,4,9,16,25,];", first.env.files.get("table.rs") orelse return error.MissingOutput);
    try testing.expectEqual(2, first.env.stdout.items.len);
    try testing.expectEqualStrings("cargo:rustc-cfg=generated", first.env.stdout.items[0]);
    try testing.expectEqual(1, first.env.cfgs.items.len);
    try testing.expectEqualStrings("generated", first.env.cfgs.items[0]);
    const same = try cache.run(a, source, .{ .profile = "release", .files = &.{.{ .key = "input.txt", .value = "a" }} });
    try testing.expect(same.hit);
    const changed = try cache.run(a, source, .{ .files = &.{.{ .key = "input.txt", .value = "b" }} });
    try testing.expect(!changed.hit);
    try testing.expect(!std.meta.eql(first.env.key, changed.env.key));
}

test "build-script runner updates a while loop counter and respects arithmetic precedence" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var cache: runner.Cache = .{};
    const source =
        \\use std::fmt::Write;
        \\fn main() {
        \\    let mut table = String::new();
        \\    let mut i = 0;
        \\    while i < 4 {
        \\        write!(table, "{},", i * 2 + 1).unwrap();
        \\        i += 1;
        \\    }
        \\    let out = std::env::var("OUT_DIR").unwrap();
        \\    std::fs::write(std::path::Path::new(&out).join("odd.txt"), table).unwrap();
        \\}
    ;
    const result = try cache.run(arena.allocator(), source, .{});
    try testing.expectEqualStrings("1,3,5,7,", result.env.files.get("odd.txt") orelse return error.MissingOutput);
}

test "cc cache reuses real objects, tracks transitive headers and rejects corruption" {
    const cc = @import("front/cc_cache.zig");
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.writeFile(io, .{ .sub_path = "value.h", .data = "#define VALUE 41\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "api.h", .data = "#include \"value.h\"\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "answer.c", .data = "#include \"api.h\"\nint answer(void) { return VALUE; }\n" });
    const source = try tmp.dir.realPathFileAlloc(io, "answer.c", a);
    const store = try std.fs.path.join(a, &.{ std.fs.path.dirname(source).?, ".blaze", "store" });
    var session: cc.Session = .{};
    const args: cc.Request = .{ .session = &session, .source = source, .store = store, .compiler_id = "zig-0.17.1" };
    const t0 = std.Io.Clock.Timestamp.now(io, .boot);
    const first = try cc.compileObject(a, io, args);
    const t1 = std.Io.Clock.Timestamp.now(io, .boot);
    const same = try cc.compileObject(a, io, args);
    const t2 = std.Io.Clock.Timestamp.now(io, .boot);
    const cold_ns = t0.durationTo(t1).raw.nanoseconds;
    const warm_ns = t1.durationTo(t2).raw.nanoseconds;
    std.debug.print("\n[cc] cold {d}us cached {d}us\n", .{ @divTrunc(cold_ns, 1000), @divTrunc(warm_ns, 1000) });
    try testing.expect(!first.hit and same.hit);
    try testing.expect(warm_ns < std.time.ns_per_ms and warm_ns < cold_ns);
    try testing.expectEqualStrings(first.path, same.path);
    var reopened = args;
    reopened.session = null;
    try testing.expect((try cc.compileObject(a, io, reopened)).hit);
    const before = try tmp.dir.readFileAlloc(io, same.path, a, .limited(1024 * 1024));
    try testing.expect(before.len > 0);
    try tmp.dir.writeFile(io, .{ .sub_path = "value.h", .data = "#define VALUE 42\n" });
    const changed = try cc.compileObject(a, io, args);
    try testing.expect(!changed.hit);
    try testing.expect(!std.meta.eql(first.key, changed.key));
    const after = try tmp.dir.readFileAlloc(io, changed.path, a, .limited(1024 * 1024));
    try testing.expect(!std.mem.eql(u8, before, after));
    after[after.len / 2] ^= 1;
    try tmp.dir.writeFile(io, .{ .sub_path = changed.path, .data = after });
    try testing.expectError(error.CorruptObject, cc.compileObject(a, io, args));
}

test "cc cache compiles C++ and normalizes independent flags" {
    const cc = @import("front/cc_cache.zig");
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.writeFile(io, .{ .sub_path = "sum.cpp", .data = "constexpr int sum = A + B; static_assert(sum == 42, \"wrong flags\"); int answer(){return sum;}\n" });
    const source = try tmp.dir.realPathFileAlloc(io, "sum.cpp", a);
    var request: cc.Request = .{ .source = source, .store = std.fs.path.dirname(source).?, .compiler_id = "zig-0.17.1", .flags = &.{ "-DB=2", "-DA=40" } };
    const first = try cc.compileObject(a, io, request);
    request.flags = &.{ "-DA=40", "-DB=2" };
    const same = try cc.compileObject(a, io, request);
    try testing.expect(!first.hit and same.hit);
    try testing.expectEqual(first.key, same.key);
}

const sysroot = @import("front/c_sysroot.zig");
const cc_targets = [_][]const u8{ "aarch64-macos", "x86_64-linux-gnu", "x86_64-windows-gnu" };

test "C sysroot ABI and cached fallback agree on all targets" {
    const cc = @import("front/cc_cache.zig");
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const checks =
        \\#include <stdint.h>
        \\#include <stddef.h>
        \\#include <stdbool.h>
        \\#include <limits.h>
        \\#include <errno.h>
        \\#include <sys/types.h>
        \\_Static_assert(sizeof(void*) == 8 && _Alignof(void*) == 8, "pointer");
        \\_Static_assert(sizeof(size_t) == 8 && sizeof(ssize_t) == 8, "sizes");
        \\_Static_assert(sizeof(int64_t) == 8 && sizeof(bool) == 1, "types");
        \\_Static_assert(EINVAL == 22 && CHAR_BIT == 8, "constants");
        \\_Static_assert(sizeof(long) == WIDTH && _Alignof(long) == WIDTH, "long");
        \\int answer(void) { return true; }
    ;
    inline for (cc_targets, .{ "__APPLE__ && __aarch64__", "__linux__ && __x86_64__", "_WIN32 && __x86_64__" }, .{ 8, 8, 4 }) |target, macros, width| {
        const abi = sysroot.abi(target) orelse return error.NoAbi;
        try testing.expectEqual(width, abi.long_size);
        try testing.expectEqual(width, abi.long_align);
        try testing.expectEqual(8, abi.ptr_size);
        try testing.expectEqual(8, abi.ptr_align);
        try sysroot.materializeSysroot(io, target, tmp.dir);
        for ([_][]const u8{ "stdint.h", "stddef.h", "stdbool.h", "limits.h", "errno.h", "sys/types.h" }) |header| {
            const bytes = try tmp.dir.readFileAlloc(io, header, a, .limited(65536));
            try testing.expect(bytes.len != 0);
        }
        const prefix = "#define WIDTH " ++ std.fmt.comptimePrint("{d}", .{width}) ++ "\n#if !(" ++ macros ++ ")\n#error target\n#endif\n";
        try tmp.dir.writeFile(io, .{ .sub_path = "abi.c", .data = prefix ++ checks });
        const source = try tmp.dir.realPathFileAlloc(io, "abi.c", a);
        const req: cc.Request = .{ .source = source, .store = std.fs.path.dirname(source).?, .flags = &.{"-nostdinc"}, .target = target, .compiler_id = "zig-0.17.1" };
        const first_result = try cc.compile(a, io, req);
        try testing.expect(first_result == .object);
        const first = first_result.object;
        const second_result = try cc.compile(a, io, req);
        try testing.expect(second_result == .object);
        const second = second_result.object;
        try testing.expect(!first.hit and second.hit);
        try testing.expectEqual(first.key, second.key);
    }
}

const mix_c = "#include <stdint.h>\nuint32_t mix(uint32_t x, uint32_t y) { return (x ^ y) + 7; }";
const table_c = "#include <stdint.h>\nstatic const uint32_t tab[] = {3,7,11}; uint32_t total(void) { uint32_t s=0; for(uint32_t i=0;i<3;++i) s+=tab[i]; return s; }";
const sum_c = "#include <stdint.h>\nuint32_t sum(uint32_t n) { uint32_t s = 0; while (n > 0) { s = s + n; n = n - 1; } if (s > 10) return s; return 0; }";

test "C shim validates SSA and declines unsupported translation units" {
    const a = testing.allocator;
    for (cc_targets) |target| {
        for ([_][]const u8{
            mix_c,                                                                                                      sum_c,
            "#include <stddef.h>\nsize_t width(void) { return sizeof(long); }",                                         "#include <stdint.h>\nuint32_t read_at(const uint32_t *p, uint32_t i) { return p[i]; }",
            "#include <stdint.h>\nstatic const uint32_t tab[] = {1,2}; uint32_t lookup(uint32_t i) { return tab[i]; }",
        }) |src| {
            var m = try sysroot.tryCompileCShimToSsa(a, src, target) orelse return error.UnexpectedFallback;
            defer m.deinit(a);
            try testing.expectEqual(1, m.functions.items.len);
            try @import("ir/opt.zig").validateModule(a, &m);
        }
    }
    for ([_][]const u8{
        "#define N 3\nint f(void){ return N; }",
        "struct Bits { unsigned x:1; };",
        "int f(void){ asm(\"nop\"); return 1; }",
        "int f(int n, ...){ return n; }",
        "int f(int x){ return x + ; }",
        "int f(int x){ return x; } #error trailing",
    }) |src| try testing.expect(try sysroot.tryCompileCShimToSsa(a, src, cc_targets[0]) == null);
}

test "C shim cc cache selects SSA and executes on Apple Silicon" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    const cc = @import("front/cc_cache.zig");
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_][]const u8{ mix_c, sum_c, table_c }, 0..) |src, i| {
        try tmp.dir.writeFile(io, .{ .sub_path = "shim.c", .data = src });
        const source = try tmp.dir.realPathFileAlloc(io, "shim.c", a);
        const req: cc.Request = .{ .source = source, .store = source, .target = cc_targets[0], .compiler_id = "unused" };
        const start = std.Io.Clock.Timestamp.now(io, .boot);
        const result = try cc.compile(a, io, req);
        try testing.expect(result == .ssa);
        var m = result.ssa;
        const ns = start.durationTo(.now(io, .boot)).raw.nanoseconds;
        std.debug.print("\n[cc] C shim including file read {d}us\n", .{@divTrunc(ns, 1000)});
        var code = try @import("codegen/aarch64.zig").compileModule(a, &m, .native);
        defer code.deinit(a);
        var jit = try @import("codegen/jit.zig").JitArena.load(a, &code);
        defer jit.deinit();
        if (i == 0) {
            const mix = try jit.getFn(*const fn (u32, u32) callconv(.c) u32, 0);
            try testing.expectEqual(12, mix(3, 6));
            try testing.expectEqual(6, mix(0xffffffff, 0));
        } else if (i == 2) {
            const total = try jit.getFn(*const fn () callconv(.c) u32, 0);
            try testing.expectEqual(21, total());
        } else {
            const sum = try jit.getFn(*const fn (u32) callconv(.c) u32, 0);
            try testing.expectEqual(0, sum(0));
            try testing.expectEqual(0, sum(4));
            try testing.expectEqual(15, sum(5));
            try testing.expectEqual(5050, sum(100));
        }
    }
}

test "parser: const predicates preserve where clause and item boundaries" {
    const src =
        \\unsafe impl<T: ?Sized> Flat for T where const { is_flat::<T>() } {}
        \\fn split<T, const N: usize>() where T: Copy, const { N >= 1 }, const { N < 8 }, {}
        \\struct S<T> where const { check::<T>() }, T: Copy { value: T }
        \\enum E<T> where T: Copy, const { check::<T>() } { Value(T) }
        \\trait A<T> where const { { true } }, T: Copy { fn f(); }
        \\type Alias<T> where T: Copy, const { check::<T>() } = S<T>;
    ;
    const gpa = testing.allocator;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    try testing.expectEqual(6, ast.rootItems().len);
    try testing.expectEqual(2, ast.summary.fn_count);
}

test "parser: struct field defaults with nested literals" {
    const src =
        \\struct Options {
        \\    size: Size = Size { x: 1, y: 2 },
        \\    weights: Weights = Weights { .. },
        \\    enabled: bool = true,
        \\}
    ;
    const gpa = testing.allocator;
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    try testing.expectEqual(1, ast.rootItems().len);
}

test "front: literal rows preserve node order, spans and expression tails" {
    const gpa = testing.allocator;
    const rows: [32][18]u8 = @splat("[0x12, 0xAB],\n    ".*);
    const src = "const X: T = [" ++ @as([32 * 18]u8, @bitCast(rows)) ++ "[1, 2][0], [3, 4,], [5; 2]];";
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    const tags = ast.nodes.items(.tag);
    const first = std.mem.findScalar(parser.NodeTag, tags, .expr_array) orelse return error.MissingArray;
    for (0..32) |i| {
        const row = first + i * 3;
        try testing.expectEqual(parser.NodeTag.expr_array, tags[row]);
        const start = ast.nodes.items(.lhs)[row];
        const end = ast.nodes.items(.rhs)[row];
        try testing.expectEqualSlices(u32, &.{ @intCast(row - 2), @intCast(row - 1) }, ast.extra_data.items[start..end]);
        const tok = ast.nodes.items(.main_tok)[row];
        try testing.expectEqual(tok + 1, ast.nodes.items(.main_tok)[row - 2]);
        try testing.expectEqual(tok + 3, ast.nodes.items(.main_tok)[row - 1]);
    }
    try testing.expectEqual(1, std.mem.countScalar(parser.NodeTag, tags, .expr_index));
    try testing.expectEqual(1, std.mem.countScalar(parser.NodeTag, tags, .expr_array_repeat));
}

test "front: macro hints in comments and strings need no expansion allocation" {
    const src =
        \\// macro_rules! example
        \\fn example() { trace!("include!"); }
    ;
    var lexed = try lexer.lex(testing.allocator, src);
    defer lexed.deinit(testing.allocator);
    var empty = std.heap.FixedBufferAllocator.init(&.{});
    try testing.expectEqual(null, try macro.MacroEngine.expandLexed(empty.allocator(), src, &lexed.tokens, &.{}, .{}));
}

test "front: recursive macro carries nested token trees across buffer reuse" {
    const gpa = testing.allocator;
    var engine = macro.MacroEngine.init(gpa);
    defer engine.deinit();
    _ = try engine.registerFromSource(
        \\macro_rules! collect {
        \\    ([$($out:tt)*]) => { [$($out)*] };
        \\    ([$($out:tt)*] $item:tt $($rest:tt)*) => {
        \\        collect!([$($out)* $item,] $($rest)*)
        \\    };
        \\}
    );
    const out = try engine.expandInvocation(gpa, "collect", "[] a (b,c) [d] e f g", &.{}, .{});
    defer gpa.free(out);
    try testing.expectEqualStrings("[a, (b, c), [d], e, f, g,]", out);
}

test "front: dense table and expression tail stay in the initial node allocation" {
    const gpa = testing.allocator;
    const rows: [2048][6]u8 = @splat("[1,2],".*);
    const terms: [64][2]u8 = @splat("x+".*);
    const src = "const DATA: T = [" ++ @as([2048 * 6]u8, @bitCast(rows)) ++
        "]; fn tail() { " ++ @as([128]u8, @bitCast(terms)) ++ "x }";
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    try testing.expectEqual(0, ast.summary.error_count);
    try testing.expectEqual(2, ast.rootItems().len);
    try testing.expectEqual(64, std.mem.countScalar(parser.NodeTag, ast.nodes.items(.tag), .expr_binary));
    try testing.expect(ast.nodes.len > lexed.tokens.len / 2 + 16);
    try testing.expect(ast.nodes.capacity < lexed.tokens.len * 3 / 5);
}

test "front: module discovery priority preserves declaration order and cfg edges" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "nested");
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data = "mod small; mod nested; #[cfg(test)] mod absent; mod large;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "small.rs", .data = "struct S;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "nested/mod.rs", .data = "mod child;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "nested/child.rs", .data = "struct C;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "large.rs", .data = "fn big() { let x = [1,2,3,4,5,6,7,8]; }" });
    const path = try tmp.dir.realPathFileAlloc(io, "lib.rs", gpa);
    defer gpa.free(path);
    for ([_]u32{ 1, 4 }) |jobs| {
        var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .jobs = jobs });
        defer ws.deinit(gpa);
        const expected = [_][]const u8{ "lib.rs", "small.rs", "mod.rs", "child.rs", "large.rs" };
        try testing.expectEqual(expected.len, ws.files.len);
        for (expected, ws.files.items(.path)) |name, sym| try testing.expectEqualStrings(name, std.fs.path.basename(ws.interner.get(sym)));
        const roots = ws.files.items(.ast)[0].rootItems();
        try testing.expectEqual(@as(?u32, null), ws.lookupModFile(0, roots[2]));
        try testing.expectEqual(@as(?u32, 4), ws.lookupModFile(0, roots[3]));
    }
}

test "front: balanced macro spans stop at the matching close or EOF" {
    const gpa = testing.allocator;
    const src = "outer!{ { a } { b } } fn next() {} tail![[x]";
    var lexed = try lexer.lex(gpa, src);
    defer lexed.deinit(gpa);
    var ast = try parser.parse(gpa, src, &lexed.tokens);
    defer ast.deinit(gpa);
    const items = ast.rootItems();
    try testing.expectEqual(3, items.len);
    try testing.expectEqual(1, ast.summary.fn_count);
    try testing.expectEqual(ast.nodes.items(.main_tok)[items[1]], ast.nodes.items(.rhs)[items[0]]);
    try testing.expectEqual(lexed.tokens.len - 1, ast.nodes.items(.rhs)[items[2]]);
}

test "front: worker scratch reuse keeps earlier expanded modules alive" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data = "mod one; mod two;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "one.rs", .data = "macro_rules! make { () => { struct First; } } make!();" });
    try tmp.dir.writeFile(io, .{ .sub_path = "two.rs", .data = "macro_rules! make { () => { struct Other; } } make!();" });
    const path = try tmp.dir.realPathFileAlloc(io, "lib.rs", gpa);
    defer gpa.free(path);
    var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .jobs = 1 });
    defer ws.deinit(gpa);
    try testing.expectEqual(3, ws.files.len);
    for ([_][]const u8{ "First", "Other" }, 1..) |name, i| {
        const row = ws.files.get(i);
        const node = std.mem.findScalar(parser.NodeTag, row.ast.nodes.items(.tag), .item_struct) orelse return error.MissingExpansion;
        try testing.expectEqualStrings(name, row.lexed.slice(row.src, row.ast.nodes.items(.main_tok)[node] + 1));
    }
}

test "workspace: inherited cfg_if keeps declaration order and macro_use scope across workers" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data = "[package]\nname = \"scope_probe\"\nversion = \"1.0.0\"\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "src/lib.rs", .data =
        \\#[macro_use] mod defs;
        \\mod z;
        \\mod private;
        \\mod y;
        \\#[macro_use] mod change;
        \\mod b;
        \\mod a;
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "src/defs.rs", .data =
        \\macro_rules! cfg_if { ($($t:tt)*) => {}; }
        \\macro_rules! emit { () => { struct Early; } }
    });
    // The child can be scheduled before its parent produces a shadowing declaration.
    try tmp.dir.createDirPath(io, "src/private");
    try tmp.dir.writeFile(io, .{ .sub_path = "src/private.rs", .data =
        \\cfg_if! { if #[cfg(all())] { macro_rules! emit { () => { struct Hidden; } } } }
        \\mod h;
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "src/change.rs", .data = "macro_rules! emit { () => { struct Late; } }" });
    inline for (.{ "z", "y", "b", "a", "private/h" }) |name| {
        try tmp.dir.writeFile(io, .{ .sub_path = "src/" ++ name ++ ".rs", .data =
            \\cfg_if! { if #[cfg(any())] { struct Disabled; } else { emit!{} } }
            \\struct Tail;
        });
    }
    const path = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(path);
    var serial = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .jobs = 1 });
    defer serial.deinit(gpa);
    var parallel = try Workspace.loadFromPathWithOptions(gpa, io, path, .{ .jobs = 4 });
    defer parallel.deinit(gpa);
    try testing.expectEqual(9, serial.files.len);
    try testing.expectEqual(serial.files.len, parallel.files.len);
    try testing.expectEqual(0, serial.totalParseErrors());
    try testing.expectEqual(0, parallel.totalParseErrors());
    var checked: usize = 0;
    for (0..serial.files.len) |i| {
        const row = serial.files.get(i);
        const other = parallel.files.get(i);
        const file = serial.interner.get(row.path);
        try testing.expectEqualStrings(file, parallel.interner.get(other.path));
        try testing.expectEqualStrings(row.src, other.src);
        try testing.expectEqualSlices(u32, row.ast.rootItems(), other.ast.rootItems());
        const name = std.fs.path.basename(file);
        if (name.len != "a.rs".len) continue;
        const expected: []const u8 = switch (name[0]) {
            'z', 'y' => "Early",
            'b', 'a' => "Late",
            'h' => "Hidden",
            else => return error.UnexpectedFile,
        };
        const roots = row.ast.rootItems();
        try testing.expectEqual(2, roots.len);
        for (roots, [_][]const u8{ expected, "Tail" }) |node, ident| {
            try testing.expectEqual(parser.NodeTag.item_struct, row.ast.nodes.items(.tag)[node]);
            try testing.expectEqualStrings(ident, row.lexed.slice(row.src, row.ast.nodes.items(.main_tok)[node] + 1));
        }
        checked += 1;
    }
    try testing.expectEqual(5, checked);
}

test "front: CPU feature macros use target baselines and allow trailing commas" {
    const gpa = testing.allocator;
    inline for (.{
        .{ "aarch64", "is_aarch64_feature_detected!(\"neon\",)", "true" },
        .{ "aarch64", "std::is_aarch64_feature_detected!(\"sve\")", "false" },
        .{ "arm", "is_arm_feature_detected!(\"neon\")", "false" },
        .{ "x86_64", "is_x86_feature_detected!(\"sse2\")", "true" },
    }) |case| {
        const result = try macro.MacroEngine.expandSource(gpa, case[1], &.{ .target_arch = case[0] }, .{}) orelse return error.ExpectedExpansion;
        defer gpa.free(result);
        try testing.expectEqualStrings(case[2], result);
    }
}

test "front: cfg_select expands only the first matching arm and diagnoses no match" {
    const gpa = testing.allocator;
    const expand = macro.MacroEngine.expandSource;
    const output = try expand(gpa,
        \\core::cfg_select! {
        \\    windows => call(1, 2),
        \\    all(unix, target_arch = "aarch64") => { is_aarch64_feature_detected!("neon") }
        \\    unix => { compile_error!("later match") }
        \\    _ => false,
        \\}
    , &.{}, .{}) orelse return error.ExpectedExpansion;
    defer gpa.free(output);
    try testing.expectEqualStrings("true", output);
    const fallback = try expand(gpa, "cfg_select! { any() => { compile_error!(\"off\") } _ => chosen }", &.{}, .{}) orelse return error.ExpectedExpansion;
    defer gpa.free(fallback);
    try testing.expectEqualStrings("chosen", fallback);
    try testing.expectError(error.CompileError, expand(gpa, "cfg_select! { any() => {} }", &.{}, .{}));
}

test "macro: empty item expansion consumes only its own outer attributes" {
    const gpa = testing.allocator;
    const expanded = try macro.MacroEngine.expandSource(gpa,
        \\macro_rules! gone { () => { #[cfg(any())] struct Hidden; } }
        \\#[allow(dead_code)] struct Kept;
        \\#[cfg(all())] #[allow(unused)] gone! {}
        \\#[cfg(all())] gone! {}
    , &.{}, .{}) orelse return error.ExpectedExpansion;
    defer gpa.free(expanded);
    try testing.expect(std.mem.endsWith(u8, expanded, "struct Kept;"));
    try testing.expect(std.mem.indexOf(u8, expanded, "dead_code") != null);
}

test "workspace: published path dependency uses registry lock instead of publisher sibling" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, ".cargo");
    try tmp.dir.writeFile(io, .{ .sub_path = ".cargo/config.toml", .data =
        \\[source.crates-io]
        \\replace-with = "local"
        \\[source.local]
        \\directory = "vendor"
    });
    const edge = "[dependencies]\nserial-unix = { version = \"=0.4.0\", path = \"../serial-unix\" }\n";
    inline for (.{ "app", "vendor/serial-0.4.0", "vendor/serial-unix-0.4.0", "vendor/serial-unix" }, .{ "app", "serial", "serial-unix", "decoy" }, .{ "[dependencies]\nserial = \"0.4.0\"\n", edge, "", "" }) |dir, name, deps| {
        try tmp.dir.createDirPath(io, dir ++ "/src");
        try tmp.dir.writeFile(io, .{ .sub_path = dir ++ "/Cargo.toml", .data = "[package]\nname = \"" ++ name ++ "\"\nversion = \"0.4.0\"\n" ++ deps });
        try tmp.dir.writeFile(io, .{ .sub_path = dir ++ "/src/lib.rs", .data = "pub struct Item;" });
    }
    const path = try tmp.dir.realPathFileAlloc(io, "app/src/lib.rs", gpa);
    defer gpa.free(path);
    const lock = "[[package]]\nname = \"serial\"\nversion = \"0.4.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\n";
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.lock", .data = lock });
    const opts = @import("sema/workspace.zig").LoadOptions{ .resolve_cargo_lock = true };
    try testing.expectError(error.MissingLockedPackage, Workspace.loadFromPathWithOptions(gpa, io, path, opts));
    const local = lock ++ "[[package]]\nname = \"serial-unix\"\nversion = \"0.4.0\"\n";
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.lock", .data = local });
    try testing.expectError(error.InvalidLockedPackage, Workspace.loadFromPathWithOptions(gpa, io, path, opts));
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.lock", .data = local ++ "source = \"registry+https://github.com/rust-lang/crates.io-index\"\n" });
    var ws = try Workspace.loadFromPathWithOptions(gpa, io, path, opts);
    defer ws.deinit(gpa);
    for (ws.files.items(.path)) |sym| {
        if (std.mem.endsWith(u8, ws.interner.get(sym), "vendor/serial-unix-0.4.0/src/lib.rs")) break;
    } else return error.MissingDependencySource;

    // The same path on a local package must still diagnose a missing sibling.
    try tmp.dir.writeFile(io, .{ .sub_path = "app/Cargo.toml", .data = "[package]\nname = \"app\"\nversion = \"0.4.0\"\n" ++ edge });
    try testing.expectError(error.FileNotFound, Workspace.loadFromPathWithOptions(gpa, io, path, opts));
}
