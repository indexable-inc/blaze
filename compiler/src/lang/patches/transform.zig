const std = @import("std");
const lang = @import("../mod.zig");
const registry = @import("registry.zig");
const shape = @import("shape.zig");
const attrs = @import("attributes.zig");
const A = std.mem.Allocator;
const S = []const u8;
const eq = std.mem.eql;
const Options = lang.TransformOptions;
const Plan = struct {
    count: usize = 0,
    reason: ?registry.Declined = .shape,
};

fn derive(a: A, item: shape.Item, opts: Options, plan: *Plan) !?S {
    var markers: std.ArrayList(u8) = .empty;
    var impls: std.ArrayList(u8) = .empty;
    for (item.derives) |name| {
        const crate = registry.crateForDerive(name) orelse {
            plan.reason = .not_patched;
            return null;
        };
        const enabled = registry.enabledFor(opts.patches, crate, name);
        if (!enabled) {
            if (opts.stats) |stats| stats.decline(if (registry.enabled(.{ .disabled_crates = opts.patches.disabled_crates }, crate)) .version else .disabled);
        }
        const builtin = eq(u8, crate, "std");
        // Newtype comparisons lower through the wrapped scalar. Inserting a
        // cmp method changes resolution inside inferred index closures.
        const native_order = item.kind == .tuple and item.fields.len == 1;
        const ordering = eq(u8, name, "Ord") or eq(u8, name, "PartialOrd");
        if (!enabled or (opts.native_markers and builtin and (!ordering or native_order))) {
            if (markers.items.len > 0) try markers.append(a, ',');
            try markers.appendSlice(a, name);
            continue;
        }
        const code = if (builtin) try @import("std_derives.zig").expand(a, item, name) else if (eq(u8, crate, "serde_derive")) try @import("serde.zig").expand(a, item, name) else if (eq(u8, crate, "clap_derive")) try @import("clap.zig").expand(a, item, name) else try @import("ecosystem.zig").expand(a, item, name);
        try impls.append(a, '\n');
        try impls.appendSlice(a, code orelse return null);
        plan.count += 1;
    }
    if (impls.items.len == 0) {
        plan.reason = null;
        return null;
    }
    if (markers.items.len != 0) return try std.fmt.allocPrint(a, "#[derive({s})] {s}{s}", .{ markers.items, item.clean, impls.items });
    return try std.mem.concat(a, u8, &.{ item.clean, impls.items });
}
pub fn run(gpa: A, s: S, opts: Options) lang.Error!?[]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const ts = try lang.tokenize(a, s);
    var out: std.ArrayList(u8) = .empty;
    defer out.deinit(gpa);
    var cursor: usize = 0;
    var i: usize = 0;
    while (i < ts.len) {
        var first = i;
        var replacement: ?S = null;
        var plan: Plan = .{ .count = 1 };
        if (ts[i].is("macro_rules") and i + 3 < ts.len and ts[i + 1].is("!")) {
            i = 1 + (lang.match(ts, i + 3) catch return null);
            continue;
        }
        if (ts[i].is("#") and i + 1 < ts.len and ts[i + 1].is("[")) {
            if (try attrs.expand(a, s, ts, i, opts.patches)) |edit| {
                replacement = edit.text;
                i = edit.end;
            } else if (try shape.parse(a, s, ts, i, opts)) |item| {
                plan.count = 0;
                replacement = try derive(a, item, opts, &plan);
                i = item.end;
            } else {
                var found = false;
                while (i + 1 < ts.len and ts[i].is("#") and ts[i + 1].is("[")) {
                    const end = lang.match(ts, i + 1) catch return null;
                    if (i + 2 < end and ts[i + 2].is("derive")) found = true;
                    i = end + 1;
                }
                if (!found) continue;
                plan.reason = .unparsed;
            }
        } else if (ts[i].is("!") and i > 0 and i + 1 < ts.len and (ts[i + 1].is("{") or ts[i + 1].is("(") or ts[i + 1].is("["))) {
            const end = lang.match(ts, i + 1) catch return null;
            i = end + 1;
            if (!ts[first - 1].is("paste")) continue;
            if (registry.enabled(opts.patches, "paste")) replacement = try @import("paste.zig").expand(a, s[ts[first + 1].end..ts[end].start]);
            first -= 1;
            if (first > 0 and ts[first - 1].is("::")) {
                if (first < 2 or !ts[first - 2].is("paste")) continue;
                first -= 2;
                if (first > 0 and ts[first - 1].is("::")) first -= 1;
            }
        } else {
            i += 1;
            continue;
        }
        const text = replacement orelse {
            if (opts.stats) |stats| {
                if (plan.reason) |reason| stats.decline(reason);
            }
            continue;
        };
        try out.appendSlice(gpa, s[cursor..ts[first].start]);
        try out.appendSlice(gpa, text);
        cursor = ts[i - 1].end;
        if (opts.stats) |stats| stats.hits += plan.count;
    }
    if (cursor == 0) return null;
    try out.appendSlice(gpa, s[cursor..]);
    return try out.toOwnedSlice(gpa);
}
