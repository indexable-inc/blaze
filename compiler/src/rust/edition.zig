//! Source language at a token. Expansion only stores changes from the file's edition.
const std = @import("std");
const Allocator = std.mem.Allocator;

pub const cell: Edition = .blaze2027;
const mem = std.mem;

pub const Edition = enum(u8) {
    rust2015,
    rust2018,
    rust2021,
    rust2024,
    /// `blaze-2026.11`: Rust's ownership rules, which the older compiler reads too.
    blaze,
    /// `blaze-2027`: a parameter says whether it looks, changes or keeps.
    blaze2027,

    /// The module of the library's `prelude` that every module of a crate starts with.
    pub fn prelude(self: Edition) []const u8 {
        return switch (self) {
            .rust2015 => "rust_2015",
            .rust2018 => "rust_2018",
            .rust2021 => "rust_2021",
            .rust2024, .blaze, .blaze2027 => "rust_2024",
        };
    }

    pub fn isBlaze(self: Edition) bool {
        return switch (self) {
            .blaze, .blaze2027 => true,
            .rust2015, .rust2018, .rust2021, .rust2024 => false,
        };
    }

    pub fn fromString(s: []const u8) Edition {
        if (mem.eql(u8, s, "2015")) return .rust2015;
        if (mem.eql(u8, s, "2018")) return .rust2018;
        if (mem.eql(u8, s, "2021")) return .rust2021;
        if (mem.startsWith(u8, s, "blaze-2027")) return .blaze2027;
        if (mem.eql(u8, s, "blaze") or mem.startsWith(u8, s, "blaze-")) return .blaze;
        return .rust2024;
    }

    pub fn name(self: Edition) []const u8 {
        return switch (self) {
            .rust2015 => "2015",
            .rust2018 => "2018",
            .rust2021 => "2021",
            .rust2024 => "2024",
            .blaze => "blaze",
            .blaze2027 => "blaze-2027",
        };
    }
};

pub const Origins = struct {
    const Run = struct { start: usize, edition: Edition };
    runs: std.ArrayList(Run) = .empty,

    pub fn deinit(self: *Origins, a: Allocator) void {
        self.runs.deinit(a);
    }

    pub fn record(self: *Origins, a: Allocator, offset: usize, edition: Edition) !void {
        if (self.runs.getLastOrNull()) |last| {
            std.debug.assert(last.start <= offset);
            if (last.edition == edition) return;
            if (last.start == offset) _ = self.runs.pop();
        }
        try self.runs.append(a, .{ .start = offset, .edition = edition });
    }

    pub fn at(self: Origins, offset: usize, default: Edition) Edition {
        var lo: usize = 0;
        var hi = self.runs.items.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (self.runs.items[mid].start <= offset) lo = mid + 1 else hi = mid;
        }
        return if (lo == 0) default else self.runs.items[lo - 1].edition;
    }
};

pub fn manifest(value: []const u8) ?Edition {
    if (mem.eql(u8, value, "blaze-2026.11")) return .blaze;
    const ed = Edition.fromString(value);
    return if (ed != .blaze and mem.eql(u8, value, ed.name())) ed else null;
}

pub const Feature = enum {
    unions,
    pattern_types,
    arbitrary_ints,
    using_params,
    with_bindings,
    records,
    named_args,
    views,
    uniq,
    const_predicates,
    const_exprs,
    sealed,
    postfix_match,
    effects,
    reflection,
    contracts,
    linear,
    macro_extensions,
    /// The 2026.11 workspace still calls macros from Rust dependencies.
    no_user_macros,
    implied_bounds,
    anonymous_params,
    early_drop,
    method_shadowing,
    checked_overflow,
    const_closures,
    gen_keyword,
    /// `mut x: T`, `move x: T`, `f(mut x)`, `f(move x)`, `from`, `is`, `??`, `f"{x}"` and a struct's unwritten
    /// lifetime.
    modes,
    /// `T ! E`, `fail e`, the clauses `never`, `may`, `requires` and `ensures`, and the type `Never`.
    signature,
};

pub fn enabled(feature: Feature, ed: Edition) bool {
    return switch (feature) {
        .unions,
        .pattern_types,
        .arbitrary_ints,
        .using_params,
        .with_bindings,
        .records,
        .named_args,
        .views,
        .uniq,
        .const_predicates,
        .const_exprs,
        .sealed,
        .postfix_match,
        .effects,
        .reflection,
        .contracts,
        .linear,
        => true,
        .macro_extensions,
        .implied_bounds,
        .anonymous_params,
        .early_drop,
        .method_shadowing,
        .checked_overflow,
        .const_closures,
        => ed.isBlaze(),
        .gen_keyword => ed == .rust2024 or ed.isBlaze(),
        .modes, .no_user_macros, .signature => ed == .blaze2027,
    };
}

test "rust.ext_types edition" {
    const t = std.testing;
    for ([_]Edition{ .rust2015, .rust2018, .rust2021, .rust2024, .blaze, .blaze2027 }) |ed| {
        try t.expectEqual(ed, manifest(if (ed == .blaze) "blaze-2026.11" else ed.name()).?);
        try t.expectEqual(ed == .blaze2027, enabled(.no_user_macros, ed));
    }
    for ([_][]const u8{ "blaze", "blaze-2026.12", "blaze-2027.1", "2025", "" }) |bad| {
        try t.expect(manifest(bad) == null);
    }
}
