//! A package ceiling rejects code. It never grants runtime access.
const std = @import("std");
const session = @import("../rust/session.zig");
const Product = @import("../rust/mono/mod.zig").Product;
const symbols = @import("../rust/mono/effects/symbols.zig");
const S = []const u8;
const mask: u16 = symbols.Set.initMany(&symbols.capabilities).bits.mask;

pub const Limit = struct { package: S, allowed: u16 };

fn bit(effect: symbols.Effect) u16 {
    return symbols.Set.initOne(effect).bits.mask;
}

pub fn parse(text: S) ?Limit {
    const cut = std.mem.indexOfScalar(u8, text, '=') orelse return null;
    const name = text[0..cut];
    if (name.len == 0 or name[0] == '-') return null;
    for (name) |c| if (!std.ascii.isAlphanumeric(c) and c != '-' and c != '_') return null;
    const list = text[cut + 1 ..];
    var out = Limit{ .package = name, .allowed = 0 };
    if (std.mem.eql(u8, list, "none")) return out;
    var parts = std.mem.splitScalar(u8, list, ',');
    while (parts.next()) |word| {
        const effect = std.meta.stringToEnum(symbols.Effect, word) orelse return null;
        const flag = bit(effect);
        if (mask & flag == 0 or out.allowed & flag != 0) return null;
        out.allowed |= flag;
    }
    return out;
}

pub const Policy = struct {
    limits: []const Limit,
    plan: *const session.Plan,

    pub fn check(policy: Policy, a: std.mem.Allocator, product: *const Product, w: *std.Io.Writer) !bool {
        if (policy.limits.len == 0) return true;
        if (product.owners.len != product.capabilities.len or product.owners.len == 0) {
            try w.writeAll("missing package capability evidence, refusing to run\n");
            return false;
        }
        // A unit can have many instances. Group once before matching every version of a package.
        const used = try a.alloc(?u16, session.most_crates + 1);
        defer a.free(used);
        @memset(used, null);
        for (product.owners, product.capabilities) |owner, caps| used[owner.crate] = (used[owner.crate] orelse 0) | caps;
        for (policy.limits) |limit| {
            var found = false;
            for (policy.plan.built, policy.plan.units) |maybe, unit| {
                const crate = maybe orelse continue;
                if (!std.mem.eql(u8, unit.package.name, limit.package)) continue;
                const id = @backingInt(crate.options.id);
                if (id >= session.most_crates) return error.InvalidCrateOrder;
                const actual = used[id] orelse continue;
                found = true;
                const denied = actual & ~(limit.allowed & mask);
                if (denied == 0) continue;
                try w.print("package {s}@{s} exceeds its capability limit:", .{ limit.package, unit.package.version });
                for (symbols.capabilities) |effect| if (denied & bit(effect) != 0) try w.print(" {s}", .{@tagName(effect)});
                if (denied & ~mask != 0) try w.writeAll(" unknown");
                for (product.owners, product.capabilities, 0..) |owner, caps, i| {
                    if (owner.crate != id or caps & denied == 0) continue;
                    if (i < product.module.functions.items.len and product.module.functions.items[i].name.len != 0) try w.print(" (reachable from {s})", .{product.module.functions.items[i].name});
                    break;
                }
                try w.writeByte('\n');
                return false;
            }
            if (!found) {
                try w.print("no linked functions for package '{s}', check its Cargo package name\n", .{limit.package});
                return false;
            }
        }
        return true;
    }
};

test "pkgs: package capability ceilings accept only distinct named host effects or none" {
    const t = std.testing;
    try t.expectEqual(0, parse("a-b_2=none").?.allowed);
    try t.expectEqual(mask, parse("a=files,network,clock,environment,process,random").?.allowed);
    for ([_]S{ "", "=files", "a=", "a=none,clock", "a=random,", "a=unknown", "a=allocates", "a=files,files", "a=all", "a/b=clock" }) |bad| try t.expect(parse(bad) == null);
}

test "pkgs: package limits cover every linked version and reject unknown or missing evidence" {
    const t = std.testing;
    const Crate = @import("../rust/names/crate.zig").Crate;
    var first: Crate = undefined;
    var second: Crate = undefined;
    first.options.id = @fromBackingInt(5);
    second.options.id = @fromBackingInt(8);
    var units: [2]@import("../rust/package/mod.zig").Unit = undefined;
    units[0].package = .{ .name = "demo", .version = "1" };
    units[1].package = .{ .name = "demo", .version = "2" };
    var built = [_]?*const Crate{ &first, &second };
    const plan = session.Plan{ .units = &units, .built = &built, .needed = &.{}, .ns = &.{}, .instructions = &.{} };
    const policy = Policy{ .limits = &.{parse("demo=files").?}, .plan = &plan };
    var out: std.Io.Writer.Allocating = .init(t.allocator);
    defer out.deinit();
    var product = Product{ .owners = &.{ .{ .index = 0, .crate = 5 }, .{ .index = 0, .crate = 8 }, .{ .index = 1, .crate = 8 } } };
    try t.expect(!try policy.check(t.allocator, &product, &out.writer));
    product.capabilities = &.{ 0, bit(.files), 0 };
    try t.expect(try policy.check(t.allocator, &product, &out.writer));
    product.capabilities = &.{ 0, bit(.files), bit(.network) };
    try t.expect(!try policy.check(t.allocator, &product, &out.writer));
    try t.expect(std.mem.indexOf(u8, out.written(), "demo@2") != null);
    try t.expect(std.mem.indexOf(u8, out.written(), "network") != null);
    product.capabilities = &.{ 0, 0, 1 << 15 };
    try t.expect(!try policy.check(t.allocator, &product, &out.writer));
    try t.expect(std.mem.indexOf(u8, out.written(), "unknown") != null);
    const unmatched = Policy{ .limits = &.{parse("other=none").?}, .plan = &plan };
    try t.expect(!try unmatched.check(t.allocator, &product, &out.writer));
}
