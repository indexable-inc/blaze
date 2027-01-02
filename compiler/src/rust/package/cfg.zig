//! Cargo's target grammar is independent of build-script output and crate
//! features. Preserve parse errors even when the answer is already known.
const std = @import("std");
const S = @import("model.zig").S;
const mem = std.mem;
const testing = std.testing;

const reliable_f16 = "target_has_reliable_f16";
const reliable_f16_math = "target_has_reliable_f16_math";

/// Build scripts, macro crates and what they use run while a crate is built.
pub const Side = enum { host, target };

pub fn flags(triple: S, side: Side) ![]const S {
    inline for (platforms) |platform| {
        if (mem.eql(u8, triple, platform.triple)) return switch (side) {
            .target => platform.cfg,
            .host => if (comptime mem.indexOf(u8, platform.triple, "-windows-") != null)
                platform.cfg
            else
                comptime unwinding(platform.cfg),
        };
    }
    return error.UnsupportedPackageTarget;
}

pub const Profile = enum {
    dev,
    /// A program built for speed or size. It stops where arithmetic does not fit, for that is what the program means.
    /// What its writer asserts beside it for a test is gone.
    optimized,
    /// The standard library.
    release,

    pub fn has(self: Profile, flag: S) bool {
        const Checks = @import("profile.zig").Checks;
        return switch (self) {
            .dev => true,
            .optimized => Checks.arithmetic.has(flag),
            .release => Checks.none.has(flag),
        };
    }
};

/// Host programs catch panics whatever the target does, as cargo builds them. So a
/// target's choice is an input of a build script when it runs, not when it compiles.
fn unwinding(comptime cfg: []const S) []const S {
    @setEvalBranchQuota(100_000);
    var out: [cfg.len]S = undefined;
    for (&out, cfg) |*flag, x| flag.* = if (mem.startsWith(u8, x, "panic=")) "panic=\"unwind\"" else x;
    const fixed = out;
    return &fixed;
}

pub fn matches(expr: S, triple: S, side: Side) !bool {
    const cfg = try flags(triple, side);
    const input = mem.trim(u8, expr, " \t\n\r");
    if (!mem.startsWith(u8, input, "cfg(")) {
        if (input.len == 0) return error.InvalidTargetSelector;
        for (input) |c| switch (c) {
            'a'...'z', 'A'...'Z', '0'...'9', '_', '-', '.' => {},
            else => return error.InvalidTargetSelector,
        };
        return mem.eql(u8, input, triple);
    }
    var p: Parser = .{ .rest = input[4..], .cfg = cfg };
    const yes = try p.predicate(0);
    if (!p.eat(')') or p.rest.len != 0) return error.InvalidTargetSelector;
    return yes;
}

/// Whether the condition that `text` starts with holds under `on`. A comma or the end of the attribute follows it.
pub fn holds(text: S, on: []const S) !bool {
    var p: Parser = .{ .rest = text, .cfg = on };
    const yes = try p.predicate(0);
    if (!p.eat(')') and !p.eat(',')) return error.InvalidTargetSelector;
    return yes;
}

const Parser = struct {
    rest: S,
    cfg: []const S,

    fn eat(self: *Parser, c: u8) bool {
        self.rest = mem.trimStart(u8, self.rest, " \t\r\n");
        if (self.rest.len == 0 or self.rest[0] != c) return false;
        self.rest = self.rest[1..];
        return true;
    }

    fn predicate(self: *Parser, depth: u32) !bool {
        if (depth == 128) return error.TargetSelectorDepth;
        self.rest = mem.trimStart(u8, self.rest, " \t\r\n");
        const raw = mem.startsWith(u8, self.rest, "r#");
        if (raw) self.rest = self.rest[2..];
        const input = self.rest;
        if (input.len == 0 or std.ascii.isDigit(input[0])) return error.InvalidTargetSelector;
        var i: usize = 0;
        while (i < input.len and (std.ascii.isAlphanumeric(input[i]) or input[i] == '_')) i += 1;
        if (i == 0) return error.InvalidTargetSelector;
        const key = input[0..i];
        self.rest = input[i..];
        if (!raw and self.eat('(')) {
            if (mem.eql(u8, key, "not")) {
                const value = try self.predicate(depth + 1);
                if (!self.eat(')')) return error.InvalidTargetSelector;
                return !value;
            }
            const all = mem.eql(u8, key, "all");
            if (!all and !mem.eql(u8, key, "any")) return error.UnsupportedTargetPredicate;
            var result = all;
            while (!self.eat(')')) {
                const value = try self.predicate(depth + 1);
                if (value != all) result = value;
                if (!self.eat(',')) {
                    if (!self.eat(')')) return error.InvalidTargetSelector;
                    break;
                }
            }
            return result;
        }
        if (self.eat('=')) {
            if (!self.eat('"')) return error.InvalidTargetSelector;
            const end = mem.indexOfScalar(u8, self.rest, '"') orelse return error.InvalidTargetSelector;
            const value = self.rest[0..end];
            self.rest = self.rest[end + 1 ..];
            for (self.cfg) |flag| {
                if (flag.len < key.len + 3 or flag[key.len] != '=' or !mem.startsWith(u8, flag, key)) continue;
                if (mem.eql(u8, flag[key.len + 2 .. flag.len - 1], value)) return true;
            }
            return false;
        }
        for (self.cfg) |flag| {
            if (mem.eql(u8, flag, key)) return true;
        }
        return !raw and mem.eql(u8, key, "true");
    }
};

/// Bits of an address, as the configuration has them.
pub fn pointerWidth(triple: S) !S {
    const key = "target_pointer_width=\"";
    for (try flags(triple, .target)) |flag| {
        if (mem.startsWith(u8, flag, key)) return flag[key.len .. flag.len - 1];
    }
    unreachable; // A test reads it for every target.
}

pub const Panic = enum { abort, unwind };

/// What a panic does in the code of one side: for `cfg(panic)`, for the graph of an instance and for the rustc it is
/// compared with. It unwinds where the image writer makes unwind tables. Elsewhere a program must be able to see
/// that no panic is caught.
pub fn panic(triple: S, side: Side) !Panic {
    for (try flags(triple, side)) |flag| {
        if (mem.startsWith(u8, flag, "panic=\"")) {
            return std.meta.stringToEnum(Panic, flag["panic=\"".len .. flag.len - 1]).?;
        }
    }
    unreachable; // A test reads it for every target.
}

// Default development profile. Oracle: rustc nightly-2026-11-15 --print cfg --target <triple>, with
// -Cpanic= as the target's list says.
const common = [_]S{
    "debug_assertions",
    "fmt_debug=\"full\"",
    "overflow_checks",
    "target_abi=\"\"",
    "target_endian=\"little\"",
    "target_has_atomic",
    "target_has_atomic=\"16\"",
    "target_has_atomic=\"32\"",
    "target_has_atomic=\"64\"",
    "target_has_atomic=\"8\"",
    "target_has_atomic=\"ptr\"",
    "target_has_atomic_load_store",
    "target_has_atomic_load_store=\"16\"",
    "target_has_atomic_load_store=\"32\"",
    "target_has_atomic_load_store=\"64\"",
    "target_has_atomic_load_store=\"8\"",
    "target_has_atomic_load_store=\"ptr\"",
    "target_has_atomic_primitive_alignment=\"16\"",
    "target_has_atomic_primitive_alignment=\"32\"",
    "target_has_atomic_primitive_alignment=\"64\"",
    "target_has_atomic_primitive_alignment=\"8\"",
    "target_has_atomic_primitive_alignment=\"ptr\"",
    "target_has_reliable_f128",
    "target_thread_local",
    "ub_checks",
};
const native = [_]S{
    "relocation_model=\"pic\"",
    "target_has_threads",
    "target_pointer_width=\"64\"",
};
// A stored build-script output is keyed by the flags in their order, so a flag that moves costs every output.
const unwinds = [_]S{"panic=\"unwind\""};
const aborts = [_]S{"panic=\"abort\""};
const apple = [_]S{
    "target_env=\"\"",
    "target_family=\"unix\"",
    "target_has_atomic=\"128\"",
    "target_has_atomic_load_store=\"128\"",
    "target_has_atomic_primitive_alignment=\"128\"",
    reliable_f16,
    reliable_f16_math,
    "target_object_format=\"mach-o\"",
    "target_os=\"macos\"",
    "target_vendor=\"apple\"",
    "unix",
};
const intel = [_]S{
    "target_arch=\"x86_64\"",
    "target_feature=\"fxsr\"",
    "target_feature=\"sse\"",
    "target_feature=\"sse2\"",
    "target_feature=\"x87\"",
};
const windows = [_]S{
    "target_family=\"windows\"",
    "target_feature=\"cmpxchg16b\"",
    "target_feature=\"lahfsahf\"",
    "target_feature=\"sse3\"",
    "target_has_atomic=\"128\"",
    "target_has_atomic_load_store=\"128\"",
    "target_has_atomic_primitive_alignment=\"128\"",
    "target_object_format=\"coff\"",
    "target_os=\"windows\"",
    "target_vendor=\"pc\"",
    "windows",
};
const linux = [_]S{
    "target_family=\"unix\"",
    reliable_f16,
    reliable_f16_math,
    "target_object_format=\"elf\"",
    "target_os=\"linux\"",
    "target_vendor=\"unknown\"",
    "unix",
};
const wasm = [_]S{
    "panic=\"abort\"",
    "relocation_model=\"static\"",
    "target_arch=\"wasm32\"",
    "target_family=\"wasm\"",
    "target_feature=\"bulk-memory\"",
    "target_feature=\"multivalue\"",
    "target_feature=\"mutable-globals\"",
    "target_feature=\"nontrapping-fptoint\"",
    "target_feature=\"reference-types\"",
    "target_feature=\"sign-ext\"",
    reliable_f16,
    reliable_f16_math,
    "target_object_format=\"wasm\"",
    "target_pointer_width=\"32\"",
    "target_vendor=\"unknown\"",
};
const platforms = [_]struct { triple: S, cfg: []const S }{
    .{ .triple = "aarch64-apple-darwin", .cfg = &(common ++ unwinds ++ native ++ apple ++ [_]S{
        "target_arch=\"aarch64\"",
        "target_feature=\"aes\"",
        "target_feature=\"crc\"",
        "target_feature=\"dit\"",
        "target_feature=\"dotprod\"",
        "target_feature=\"dpb\"",
        "target_feature=\"dpb2\"",
        "target_feature=\"fcma\"",
        "target_feature=\"fhm\"",
        "target_feature=\"flagm\"",
        "target_feature=\"flagm2\"",
        "target_feature=\"fp16\"",
        "target_feature=\"frintts\"",
        "target_feature=\"jsconv\"",
        "target_feature=\"lor\"",
        "target_feature=\"lse\"",
        "target_feature=\"lse2\"",
        "target_feature=\"neon\"",
        "target_feature=\"paca\"",
        "target_feature=\"pacg\"",
        "target_feature=\"pan\"",
        "target_feature=\"pmuv3\"",
        "target_feature=\"ras\"",
        "target_feature=\"rcpc\"",
        "target_feature=\"rcpc2\"",
        "target_feature=\"rdm\"",
        "target_feature=\"sb\"",
        "target_feature=\"sha2\"",
        "target_feature=\"sha3\"",
        "target_feature=\"ssbs\"",
        "target_feature=\"v8.1a\"",
        "target_feature=\"v8.2a\"",
        "target_feature=\"v8.3a\"",
        "target_feature=\"v8.4a\"",
        "target_feature=\"vh\"",
        "target_has_reliable_f16b",
    }) },
    .{ .triple = "x86_64-apple-darwin", .cfg = &(common ++ aborts ++ native ++ apple ++ intel ++ [_]S{
        "target_feature=\"cmpxchg16b\"",
        "target_feature=\"lahfsahf\"",
        "target_feature=\"sse3\"",
        "target_feature=\"sse4.1\"",
        "target_feature=\"ssse3\"",
    }) },
    .{ .triple = "aarch64-unknown-linux-gnu", .cfg = &(common ++ unwinds ++ native ++ linux ++ [_]S{
        "target_arch=\"aarch64\"",
        "target_env=\"gnu\"",
        "target_feature=\"neon\"",
        "target_feature=\"outline-atomics\"",
        "target_has_atomic=\"128\"",
        "target_has_atomic_load_store=\"128\"",
        "target_has_atomic_primitive_alignment=\"128\"",
        "target_has_reliable_f128_math",
        "target_has_reliable_f16b",
    }) },
    .{ .triple = "x86_64-unknown-linux-gnu", .cfg = &(common ++ unwinds ++ native ++ intel ++ linux ++ [_]S{
        "target_env=\"gnu\"",
        "target_has_reliable_f128_math",
    }) },
    .{ .triple = "x86_64-unknown-linux-musl", .cfg = &(common ++ aborts ++ native ++ intel ++ linux ++ [_]S{
        "target_env=\"musl\"",
        "target_feature=\"crt-static\"",
    }) },
    .{ .triple = "x86_64-pc-windows-msvc", .cfg = &(common ++ aborts ++ native ++ intel ++ windows ++ [_]S{
        "target_env=\"msvc\"",
        reliable_f16,
        reliable_f16_math,
    }) },
    .{ .triple = "x86_64-pc-windows-gnu", .cfg = &(common ++ aborts ++ native ++ intel ++ windows ++ [_]S{
        "target_env=\"gnu\"",
    }) },
    .{ .triple = "wasm32-unknown-unknown", .cfg = &(common ++ wasm ++ [_]S{
        "target_env=\"\"",
        "target_os=\"unknown\"",
    }) },
    .{ .triple = "wasm32-wasip1", .cfg = &(common ++ wasm ++ [_]S{
        "target_env=\"p1\"",
        "target_feature=\"crt-static\"",
        "target_os=\"wasi\"",
    }) },
};

test "rust.package target tables use target facts only" {
    const mac = "aarch64-apple-darwin";
    const win = "x86_64-pc-windows-msvc";
    const wasm_target = "wasm32-wasip1";
    const cases = [_]struct { S, S, bool }{
        .{ mac, mac, true },
        .{ win, mac, false },
        .{ mac, "cfg(all(unix, any(windows, target_os = \"macos\"), not(target_env=\"gnu\"),))", true },
        .{ mac, "cfg(all(target_feature=\"neon\",target_has_atomic=\"128\", target_env=\"\"))", true },
        .{ win, "cfg(all(windows,not(unix),target_env=\"msvc\"))", true },
        .{ wasm_target, "cfg(all(target_family=\"wasm\", target_os=\"wasi\", target_env=\"p1\"))", true },
        .{ mac, "cfg(any(test, feature=\"default\",target_os,any()))", false },
        .{ mac, "cfg(all())", true },
        .{ mac, "cfg(any())", false },
    };
    for (cases) |case| try testing.expectEqual(case[2], try matches(case[1], case[0], .target));
    for ([_]S{
        "cfg(not())",      "cfg(any(unix,))x", "cfg(any(unix, =))", "cfg(not(unix, windows))",
        "cfg(target_os=)",
    }) |bad| {
        try testing.expectError(error.InvalidTargetSelector, matches(bad, mac, .target));
    }
    try testing.expectError(error.UnsupportedTargetPredicate, matches("cfg(all(windows, unknown()))", mac, .target));
    try testing.expectError(error.UnsupportedPackageTarget, flags("unlisted", .target));
}

test "rust.package every unit cfg round trips through target selection" {
    var buf: [160]u8 = undefined;
    for (platforms) |platform| {
        const cfg = try flags(platform.triple, .target);
        const tables = for ([_]S{
            "aarch64-apple-darwin",
            "aarch64-unknown-linux-gnu",
            "x86_64-unknown-linux-gnu",
        }) |x| {
            if (mem.eql(u8, platform.triple, x)) break true;
        } else false;
        const win = mem.indexOf(u8, platform.triple, "-windows-") != null;
        try testing.expectEqual(if (tables) Panic.unwind else .abort, try panic(platform.triple, .target));
        try testing.expectEqual(if (win) Panic.abort else .unwind, try panic(platform.triple, .host));
        try testing.expectEqualStrings(
            if (mem.startsWith(u8, platform.triple, "wasm32")) "32" else "64",
            try pointerWidth(platform.triple),
        );
        // Only the panic strategy tells the sides apart.
        for (cfg, try flags(platform.triple, .host)) |x, y| {
            if (mem.startsWith(u8, x, "panic=")) {
                try testing.expectEqualStrings(if (win) "panic=\"abort\"" else "panic=\"unwind\"", y);
            } else {
                try testing.expectEqualStrings(x, y);
            }
        }
        for (cfg, 0..) |flag, i| {
            for (cfg[0..i]) |prior| try testing.expect(!mem.eql(u8, flag, prior));
            const expr = try std.fmt.bufPrint(&buf, "cfg({s})", .{flag});
            try testing.expect(try matches(expr, platform.triple, .target));
        }
    }
}

test "rust.package a program built for speed stops at an overflow and drops what a test asserts" {
    const t = testing;
    for ([_]Profile{ .dev, .optimized, .release }, [_][3]bool{
        .{ true, true, true },
        .{ true, false, false },
        .{ false, false, false },
    }) |p, want| {
        for ([_]S{ "overflow_checks", "debug_assertions", "ub_checks" }, want) |flag, on| {
            try t.expectEqual(on, p.has(flag));
        }
        try t.expect(p.has("unix"));
    }
}
