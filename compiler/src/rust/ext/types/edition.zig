const std = @import("std");
const Edition = @import("../../ids.zig").Edition;

pub fn manifest(value: []const u8) ?Edition {
    if (std.mem.eql(u8, value, "blaze-2026.11")) return .blaze;
    const ed = Edition.fromString(value);
    return if (ed != .blaze and std.mem.eql(u8, value, ed.name())) ed else null;
}

pub const Feature = enum {
    unions,
    pattern_types,
    arbitrary_ints,
    using_params,
    with_bindings,
    named_impls,
    via,
    records,
    named_args,
    views,
    uniq,
    const_predicates,
    const_exprs,
    sealed,
    specialization,
    pipes,
    postfix_match,
    effects,
    reflection,
    contracts,
    differentiation,
    linear,
    macro_extensions,
    scoped_impls,
    handles,
    implied_bounds,
    anonymous_params,
    early_drop,
    method_shadowing,
    checked_overflow,
    gen_keyword,
};

pub fn enabled(feature: Feature, ed: Edition) bool {
    return switch (feature) {
        .unions, .pattern_types, .arbitrary_ints, .using_params, .with_bindings, .named_impls, .via, .records, .named_args, .views, .uniq, .const_predicates, .const_exprs, .sealed, .specialization, .pipes, .postfix_match, .effects, .reflection, .contracts, .differentiation, .linear => true,
        .macro_extensions, .scoped_impls, .handles, .implied_bounds, .anonymous_params, .early_drop, .method_shadowing, .checked_overflow => ed == .blaze,
        .gen_keyword => ed == .rust2024 or ed == .blaze,
    };
}

test "rust.ext_types edition" {
    const t = std.testing;
    for ([_]Edition{ .rust2015, .rust2018, .rust2021, .rust2024, .blaze }) |ed| {
        try t.expect(enabled(.via, ed));
        try t.expectEqual(ed == .blaze, enabled(.scoped_impls, ed));
        try t.expectEqual(ed, manifest(if (ed == .blaze) "blaze-2026.11" else ed.name()).?);
    }
    for ([_][]const u8{ "blaze", "blaze-2026.12", "2025", "" }) |bad| try t.expect(manifest(bad) == null);
}

test "rust.ext_types inherited edition and invalid versions" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const parse = @import("../../package/build_inputs.zig").parse;
    const pkg = "[package]\nname='sample'\n";
    const p = try parse(arena.allocator(), pkg ++ "edition.workspace=true", ".", "[workspace.package]\nedition='blaze-2026.11'");
    try std.testing.expectEqual(.blaze, p.edition);
    try std.testing.expectEqual(3, p.resolver);
    try std.testing.expectError(error.ManifestEdition, parse(arena.allocator(), pkg ++ "edition='blaze-2026.12'", ".", null));
}
