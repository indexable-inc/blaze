const std = @import("std");
const testing = std.testing;
const lexer = @import("../lexer.zig");
const parser = @import("../parser/mod.zig");
const macro = @import("../macro/mod.zig");

pub fn macroExpansion() !void {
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

    const facts = try @import("../package_env.zig").values(testing.allocator, "/w/app/Cargo.toml", @import("../manifest.zig").PackageInfo{ .version = "1.2.3" });
    defer testing.allocator.free(facts);
    const package_cfg = macro.CfgEnv{ .package = facts };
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

pub fn includeItems() !void {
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

pub fn nestedIncludes() !void {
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

pub fn includeErrors() !void {
    const src = "include!(\"self.rs\");";
    try testing.expectError(error.MissingVirtualFile, macro.MacroEngine.expandSource(testing.allocator, src, &.{}, .{}));
    try testing.expectError(error.MaxExpansionDepth, macro.MacroEngine.expandSource(testing.allocator, src, &.{}, .{
        .virtual_files = &.{.{ .path = "self.rs", .content = src }},
        .max_depth = 4,
    }));
}

pub fn concatEscapes() !void {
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

pub fn featureDetection() !void {
    const gpa = testing.allocator;
    inline for (.{ "linux", "windows" }) |os| {
        const expanded = try macro.MacroEngine.expandSource(gpa,
            \\is_x86_feature_detected!("avx2")
        , &.{ .target_arch = "x86_64", .target_os = os, .target_env = "gnu" }, .{}) orelse return error.ExpectedExpansion;
        defer gpa.free(expanded);
        try testing.expectEqualStrings("false", expanded);
    }
}

pub fn macroLocations() !void {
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

pub fn declarativeForms() !void {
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

pub fn tupleMetavariables() !void {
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

pub fn gatedFragments() !void {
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

pub fn armSelection() !void {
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

pub fn commentHints() !void {
    const src =
        \\// macro_rules! example
        \\fn example() { trace!("include!"); }
    ;
    var lexed = try lexer.lex(testing.allocator, src);
    defer lexed.deinit(testing.allocator);
    var empty = std.heap.FixedBufferAllocator.init(&.{});
    try testing.expectEqual(null, try macro.MacroEngine.expandLexed(empty.allocator(), src, &lexed.tokens, &.{}, .{}));
}

pub fn recursiveTrees() !void {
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

pub fn cpuBaselines() !void {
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

pub fn cfgSelect() !void {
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

pub fn emptyExpansion() !void {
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
