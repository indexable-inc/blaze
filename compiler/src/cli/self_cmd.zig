//! `blaze self update` runs the installer that a new user runs, so there is one way to put a release on a machine.
const std = @import("std");
const common = @import("../fast/command.zig");
const S = common.Bytes;
const eq = common.eq;

/// `zig build -Dversion=V`. A checkout has `unreleased`.
const version = @import("sources").version;
const fs = std.fs;
const unreleased = "0.0.0-dev";
const releases = "https://blaze-releases.ix.dev";
const usage = "usage: blaze self update [--check]";

pub fn command(init: std.process.Init, args: []const S, out: *std.Io.Writer) !u8 {
    const check = args.len == 2 and eq(args[1], "--check");
    if (args.len == 0 or !eq(args[0], "update") or !(args.len == 1 or check)) return common.diagnose("{s}", .{usage});
    const a = init.arena.allocator();
    if (eq(version, unreleased)) {
        return common.diagnose("this blaze was built from a checkout, so no release replaces it", .{});
    }
    var client: @import("../rust/package/fetch.zig").Client = .init(a, init.io);
    defer client.deinit();
    const latest = try named(client.get(a, releases ++ "/channels/stable") catch |err| return unreachable_(err));
    if (!newer(latest, version)) {
        try out.print("blaze {s} is the latest\n", .{version});
        return 0;
    }
    if (check) {
        try out.print("blaze {s} is out, and this is {s}: blaze self update\n", .{ latest, version });
        return 0;
    }
    const program = try std.process.executablePathAlloc(init.io, a);
    const home = homeOf(program) orelse
        return common.diagnose("the installer did not put {s} there, so it cannot replace it", .{program});
    const windows = @import("builtin").os.tag == .windows;
    const script = client.get(a, releases ++ if (windows) "/install.ps1" else "/install.sh") catch |err|
        return unreachable_(err);
    var env = try init.environ_map.clone(a);
    try env.put("BLAZE_HOME", home);
    if (windows) {
        for ([_][2]S{ .{ "BLAZE_VERSION", latest }, .{ "BLAZE_MINIMAL", "1" }, .{ "BLAZE_INSTALLER", script } }) |v| {
            try env.put(v[0], v[1]);
        }
    }
    const argv: []const S = if (windows)
        &.{ "powershell", "-NoProfile", "-Command", "Invoke-Expression $env:BLAZE_INSTALLER" }
    else
        &.{ "sh", "-c", script, "install.sh", "--version", latest, "--minimal" };
    var child = try std.process.spawn(init.io, .{ .argv = argv, .environ_map = &env });
    const ended = try child.wait(init.io);
    return if (ended == .exited) ended.exited else 1;
}

fn unreachable_(err: anyerror) error{Diagnosed} {
    return common.diagnose("could not ask " ++ releases ++ " for the latest release: {t}", .{err});
}

/// The version in the file `latest`: digits and dots, for it goes to the installer.
fn named(file: S) !S {
    const text = std.mem.trim(u8, file, " \r\n");
    if (std.mem.findNone(u8, text, "0123456789.") != null) return error.InvalidVersion;
    _ = std.SemanticVersion.parse(text) catch return error.InvalidVersion;
    return text;
}

fn newer(latest: S, than: S) bool {
    const l = std.SemanticVersion.parse(latest) catch return false;
    return l.order(std.SemanticVersion.parse(than) catch return false) == .gt;
}

/// The folder that holds `bin/blaze` or, behind that link, `bin/blaze-VERSION`.
fn homeOf(program: S) ?S {
    const bin = fs.path.dirname(program) orelse return null;
    if (!eq(fs.path.basename(bin), "bin") or !std.mem.startsWith(u8, fs.path.basename(program), "blaze")) return null;
    return fs.path.dirname(bin);
}

test "self: an update goes to a later version only, into the folder that this blaze runs from" {
    const t = std.testing;
    try t.expectEqualStrings("0.20261222.1", try named("0.20261222.1\n"));
    for ([_]S{ "", "stable", "0.1", "0.1.0; rm", "<!doctype html>", "0.1.0-dev" }) |bad| {
        try t.expectError(error.InvalidVersion, named(bad));
    }
    try t.expect(newer("0.20261222.1", "0.20261222.0") and newer("0.20270101.0", "0.20261222.9"));
    try t.expect(!newer("0.20261222.0", "0.20261222.0") and !newer("0.20261202.0", "0.20261222.0"));
    if (fs.path.sep != '/') return;
    try t.expectEqualStrings("/u/.blaze", homeOf("/u/.blaze/bin/blaze-0.20261222.0").?);
    try t.expectEqualStrings("/u/.blaze", homeOf("/u/.blaze/bin/blaze").?);
    for ([_]S{ "/w/zig-out/blaze", "/usr/bin/other", "blaze" }) |elsewhere| try t.expectEqual(null, homeOf(elsewhere));
}
