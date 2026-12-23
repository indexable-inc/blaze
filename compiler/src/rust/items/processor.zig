//! What a function may ask of the processor that runs it.
const std = @import("std");
const Def = @import("../ids.zig").Def;

/// The x86 features that mean another one is there too, with those they name. Rustc's table, without the rows below AVX.
const brings = std.StaticStringMap([]const []const u8).initComptime(.{
    .{ "avx2", &.{"avx"} },
    .{ "avx512bf16", &.{"avx512bw"} },
    .{ "avx512bitalg", &.{"avx512bw"} },
    .{ "avx512bw", &.{"avx512f"} },
    .{ "avx512cd", &.{"avx512f"} },
    .{ "avx512dq", &.{"avx512f"} },
    .{ "avx512f", &.{ "avx2", "fma", "f16c" } },
    .{ "avx512fp16", &.{"avx512bw"} },
    .{ "avx512ifma", &.{"avx512f"} },
    .{ "avx512vbmi", &.{"avx512bw"} },
    .{ "avx512vbmi2", &.{"avx512bw"} },
    .{ "avx512vl", &.{"avx512f"} },
    .{ "avx512vnni", &.{"avx512f"} },
    .{ "avx512vp2intersect", &.{"avx512f"} },
    .{ "avx512vpopcntdq", &.{"avx512f"} },
    .{ "avxifma", &.{"avx2"} },
    .{ "avxneconvert", &.{"avx2"} },
    .{ "avxvnni", &.{"avx2"} },
    .{ "avxvnniint8", &.{"avx2"} },
    .{ "avxvnniint16", &.{"avx2"} },
    .{ "f16c", &.{"avx"} },
    .{ "fma", &.{"avx"} },
    .{ "fma4", &.{"avx"} },
    .{ "sha512", &.{"avx2"} },
    .{ "sm3", &.{"avx"} },
    .{ "sm4", &.{"avx2"} },
    .{ "vaes", &.{"avx2"} },
    .{ "vpclmulqdq", &.{"avx"} },
    .{ "xop", &.{"fma4"} },
});

/// Whether the body of `d` may use `feature`: the crate is made for processors with it, or
/// `#[target_feature(enable = "a,b")]` says so on the function, or on the one around a closure.
pub fn has(q: anytype, d: Def, feature: []const u8) bool {
    for (q.db.crates.inReuseKey()[d.crate].options.cfg.values) |v| {
        if (std.mem.eql(u8, v.key, "target_feature") and gives(v.value, feature)) return true;
    }
    var at = d;
    while (q.kind(at) == .closure) at = q.parent(at) orelse return false;
    return @import("data.zig").targetFeature(q, at, feature, &gives);
}

fn gives(named: []const u8, feature: []const u8) bool {
    if (std.mem.eql(u8, named, feature)) return true;
    for (brings.get(named) orelse return false) |x| if (gives(x, feature)) return true;
    return false;
}

test "rust.items a feature of the processor brings others" {
    const t = std.testing;
    try t.expect(gives("avx512vbmi", "fma"));
    try t.expect(gives("avx512vbmi", "avx"));
    try t.expect(gives("xop", "avx"));
    try t.expect(gives("neon", "neon"));
    try t.expect(!gives("avx2", "fma"));
    try t.expect(!gives("avx", "avx512f"));
}
