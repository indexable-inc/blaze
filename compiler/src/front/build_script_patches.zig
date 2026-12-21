//! Active rustc-cfg values for audited releases, assuming modern stable Rust
//! (1.99+) and default features. Empty slices mean the script emits no cfg.
//! This catalog does not supply OUT_DIR files or authenticate package bytes.
const std = @import("std");
const Str = []const u8;

fn sameName(a: Str, b: Str) bool {
    if (a.len != b.len) return false;
    for (a, b) |x, y| {
        if (x != y and !(x == '-' and y == '_') and !(x == '_' and y == '-')) return false;
    }
    return true;
}

pub const PatchPolicy = struct {
    disable_all: bool = false,
    disabled_crates: []const Str = &.{},

    pub fn disabled(self: PatchPolicy, name: Str) bool {
        if (self.disable_all) return true;
        for (self.disabled_crates) |crate| if (sameName(crate, name)) return true;
        return false;
    }
};

const Entry = struct {
    name: Str,
    versions: []const Str,
    cfgs: []const Str = &.{},
    libc: bool = false,
};

pub const entries = [_]Entry{
    .{ .name = "anyhow", .versions = &.{ "1.0.104", "1.0.105" } },
    .{ .name = "crossbeam-deque", .versions = &.{"0.8.8"} },
    .{ .name = "crossbeam-epoch", .versions = &.{"0.9.21"} },
    .{ .name = "zmij", .versions = &.{"1.0.23"} },
    .{ .name = "encoding_rs", .versions = &.{"0.8.44"} },
    .{ .name = "crossbeam-utils", .versions = &.{ "0.8.21", "0.8.23" } },
    .{ .name = "libc", .versions = &.{ "0.2.177", "0.2.189", "0.2.190", "0.2.191" }, .libc = true },
    .{ .name = "parking_lot_core", .versions = &.{ "0.9.11", "0.9.12" } },
    .{ .name = "proc-macro2", .versions = &.{ "1.0.101", "1.0.102", "1.0.103", "1.0.104", "1.0.105", "1.0.106", "1.0.107" }, .cfgs = &.{ "wrap_proc_macro", "proc_macro_span_location", "proc_macro_span_file" } },
    .{ .name = "quote", .versions = &.{ "1.0.41", "1.0.42", "1.0.43", "1.0.44", "1.0.45", "1.0.46", "1.0.47" } },
    .{ .name = "semver", .versions = &.{ "1.0.20", "1.0.21", "1.0.22", "1.0.23", "1.0.24", "1.0.25", "1.0.26" } },
    .{ .name = "serde", .versions = &.{ "1.0.228", "1.0.229" }, .cfgs = &.{"if_docsrs_then_no_serde_core"} },
    .{ .name = "serde_core", .versions = &.{ "1.0.228", "1.0.229" } },
    .{ .name = "serde_json", .versions = &.{ "1.0.140", "1.0.141", "1.0.142", "1.0.143", "1.0.144", "1.0.145", "1.0.146", "1.0.147", "1.0.148", "1.0.149", "1.0.150", "1.0.151", "1.0.152", "1.0.153", "1.0.154" }, .cfgs = &.{"fast_arithmetic=\"64\""} },
    .{ .name = "thiserror", .versions = &.{ "1.0.69", "2.0.18", "2.0.19", "2.0.20", "2.0.21" } },
};

const catalog = blk: {
    var pairs: [entries.len]struct { Str, usize } = undefined;
    for (entries, 0..) |entry, i| pairs[i] = .{ entry.name, i };
    break :blk std.StaticStringMapWithEql(usize, sameName).initComptime(pairs);
};

// The old script audit covered these exact triples only. wasm32 also
// selects 64-bit fast_arithmetic in serde_json.
const targets = std.StaticStringMap(enum { linux, other }).initComptime(.{
    .{ "aarch64-apple-darwin", .other },
    .{ "aarch64-unknown-linux-gnu", .linux },
    .{ "aarch64-unknown-linux-musl", .linux },
    .{ "aarch64-pc-windows-msvc", .other },
    .{ "x86_64-apple-darwin", .other },
    .{ "x86_64-unknown-linux-gnu", .linux },
    .{ "x86_64-unknown-linux-musl", .linux },
    .{ "x86_64-pc-windows-msvc", .other },
    .{ "x86_64-pc-windows-gnu", .other },
    .{ "wasm32-unknown-unknown", .other },
    .{ "wasm32-wasip1", .other },
    .{ "wasm32-wasip2", .other },
});

pub fn lookupBuildScriptCfgs(crate_name: Str, version: Str, target: Str, opt_out_cfg: PatchPolicy) ?[]const Str {
    const entry = entries[catalog.get(crate_name) orelse return null];
    if (opt_out_cfg.disabled(entry.name)) return null;
    const platform = targets.get(target) orelse return null;
    for (entry.versions) |release| {
        if (!std.mem.eql(u8, version, release)) continue;
        if (!entry.libc) return entry.cfgs;
        // Earlier libc scripts always set the default FreeBSD ABI marker.
        if (std.mem.eql(u8, version, "0.2.177") or std.mem.eql(u8, version, "0.2.189")) return &.{"freebsd12"};
        return if (platform == .linux) &.{"linux_time_bits64"} else &.{};
    }
    return null;
}
