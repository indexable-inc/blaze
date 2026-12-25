//! What a refused script asked for, as far as its words say it. For a person to group by; nothing is decided by it.
const std = @import("std");
const S = []const u8;
const A = std.mem.Allocator;
const mem = std.mem;

/// Words of C compilers, shells and Rust's std, never of one crate. The first pair that a line holds names it.
const words = [_][2]S{
    .{ "compile_error: ", "a feature or setting (its own compile_error)" },
    .{ "libclang", "libclang" },
    .{ "protoc", "protoc" },
    .{ "cmake", "cmake" },
    .{ "Python", "python" },
    .{ "python", "python" },
    .{ "\"perl\"", "perl" },
    .{ "`make`", "make" },
    .{ "\"make\"", "make" },
    .{ "wrapper for pkg-config", "a system library" },
    .{ "pkg-config search path", "a system library" },
    .{ "dnf install", "a system library" },
    .{ "failed to lookup address", "the network" },
    .{ "ailed to download", "the network" },
    .{ "nsupported platform", "another system" },
    .{ "is not supported by", "another system" },
    .{ "Operation not permitted", "a file that it may not use" },
    .{ "ermission denied", "a file that it may not use" },
    .{ "feature", "a feature that the crate leaves to its user" },
};

/// Keep advice out of cached refusals. A guest's words can suggest a cause, never grant access.
pub fn describe(a: A, script: S, err: S, detail: S) !S {
    const hint = if (mem.eql(u8, err, "HostGuestFailed") and
        mem.find(u8, detail, "kind: PermissionDenied") != null and
        (mem.find(u8, detail, "manifest") != null or mem.find(u8, detail, "Cargo.toml") != null))
        "\nhelp: If build.rs reads a sibling package's manifest, declare its path under [build-dependencies]. Workspace membership and [dependencies] alone do not grant that read."
    else
        "";
    return mem.concat(a, u8, &.{ script, ": ", err, if (detail.len == 0) "" else ": ", detail, hint });
}

test "rust.host denied manifest reads explain the build dependency scope" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]S{
        "read the path dependency's manifest: Os { code: 13, kind: PermissionDenied, message: \"Permission denied\" }",
        "../b/Cargo.toml: Os { code: 1, kind: PermissionDenied, message: \"Operation not permitted\" }",
    }) |detail| {
        const said = try describe(a, "a", "HostGuestFailed", detail);
        try t.expect(mem.find(u8, said, detail) != null);
        try t.expect(mem.find(u8, said, "[build-dependencies]") != null);
    }
    for ([_]S{ "Cargo.toml: Os { kind: NotFound }", "writing output: Os { kind: PermissionDenied }", "" }) |detail| {
        const said = try describe(a, "a", "HostGuestFailed", detail);
        try t.expect(mem.find(u8, said, "[build-dependencies]") == null);
    }
}

/// The end of what a script said, where its reason is. A line from before it that says more comes first.
pub fn gist(a: A, said: S) !S {
    var kept: [3]S = @splat("");
    var reason: S = "";
    var lines = mem.tokenizeAny(u8, said, "\r\n");
    while (lines.next()) |line| {
        if (mem.startsWith(u8, line, "note: run with ")) continue;
        // It leaves the end here.
        if (reason.len == 0 and
            (kept[0].len != 0 and try precise(a, kept[0]) != null or mem.startsWith(u8, kept[0], configure)))
        {
            reason = kept[0];
        }
        kept = .{ kept[1], kept[2], line[0..@min(line.len, 400)] };
    }
    return mem.trim(u8, try mem.join(a, " | ", &.{ reason, kept[0], kept[1], kept[2] }), " |");
}

const configure = "configure: error: ";

/// `err` is how its run ended, and `detail` its `gist`.
pub fn named(a: A, err: S, detail: S) !S {
    var lines = mem.splitSequence(u8, detail, " | ");
    while (lines.next()) |line| {
        // The headers that it names after this are those that it looked for.
        if (mem.startsWith(u8, line, configure)) return a.dupe(u8, line);
        if (try precise(a, line)) |text| return text;
    }
    if (mem.eql(u8, err, "MissingAppleSdk")) return mem.concat(a, u8, &.{ "needs the Apple SDK for ", detail });
    if (mem.eql(u8, err, "UnsupportedBaseProgram")) return mem.concat(a, u8, &.{ "our base programs lack ", detail });
    if (mem.eql(u8, err, "MissingSystemLibrary")) return "needs a system library";
    if (mem.eql(u8, err, "HostProgramDoesNotCompile") and !mem.startsWith(u8, detail, "compile_error: ")) {
        const end = mem.find(u8, detail, " at ") orelse detail.len;
        return mem.concat(a, u8, &.{ "our compiler: ", detail[0..end] });
    }
    for (words) |w| if (mem.find(u8, detail, w[0]) != null) return mem.concat(a, u8, &.{ "needs ", w[1] });
    const last = if (mem.findLast(u8, detail, " | ")) |at| detail[at + 3 ..] else detail;
    return if (last.len == 0) a.dupe(u8, err) else mem.concat(a, u8, &.{ err, ": ", last[0..@min(last.len, 120)] });
}

/// A header or a program that the line itself names as missing.
fn precise(a: A, line: S) !?S {
    // Clang shows the line of the source under its error.
    for ([_]S{ "#include <", "#import <" }) |start| {
        if (after(line, start)) |rest| if (upTo(rest, ">")) |name| return try header(a, name);
    }
    if (mem.endsWith(u8, line, "' file not found")) {
        if (between(line, "'", "' file not found")) |name| return try header(a, name);
    }
    if (mem.startsWith(u8, line, "Could not find ")) {
        return try mem.concat(
            a,
            u8,
            &.{ "needs ", upTo(line["Could not find ".len..], ",") orelse line["Could not find ".len..] },
        );
    }
    const program = between(line, programs_start, "\"") orelse
        between(line, "can't run ", ":") orelse
        between(line, "Running command: \"", " ") orelse
        between(line, "&& \"", "\"") orelse
        between(line, "`", "` command not found") orelse
        between(line, "failed to parse `", " ") orelse
        between(line, "Failed to run '", "'") orelse
        before(line, " not found: No such file") orelse
        before(line, " is required to compile") orelse return null;
    // A file of the package, which needs whatever its first line names.
    if (mem.startsWith(u8, program, "./")) return try mem.concat(a, u8, &.{ "needs a shell for ", program });
    return try mem.concat(a, u8, &.{ "needs ", std.fs.path.basename(program) });
}

/// We have no headers of the system's libraries, also of those that a program may load.
fn header(a: A, name: S) !S {
    const l = @import("../../fast/system_libraries.zig").ofHeader(name) orelse
        return mem.concat(a, u8, &.{ "needs the header ", name });
    return mem.concat(a, u8, &.{ "needs the header ", name, " of the library ", l.name });
}

/// `Runner` writes this for each program that a script could not start.
pub const programs_start = "no program \"";

fn after(line: S, start: S) ?S {
    return if (mem.find(u8, line, start)) |at| line[at + start.len ..] else null;
}

fn upTo(text: S, end: S) ?S {
    const at = mem.find(u8, text, end) orelse return null;
    return if (at == 0) null else text[0..at];
}

fn between(line: S, start: S, end: S) ?S {
    const text = upTo(after(line, start) orelse return null, end) orelse return null;
    return if (mem.findScalar(u8, text, ' ') == null) text else null;
}

/// One word at the start.
fn before(line: S, end: S) ?S {
    const text = upTo(line, end) orelse return null;
    return if (mem.findScalar(u8, text, ' ') == null) text else null;
}

test "rust.host a refusal is named by the first real cause in what the script said" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const guest = "HostGuestFailed";
    const compile = "HostProgramDoesNotCompile";
    for ([_][3]S{
        .{ guest, "is `cmake` not installed?\nbuild script failed, must exit now", "needs cmake" },
        .{ guest, "please make sure that python3 is in PATH", "needs python" },
        .{ "MissingSystemLibrary", "The file alsa.pc needs to be installed", "needs a system library" },
        .{ "MissingAppleSdk", "Cocoa/Cocoa.h", "needs the Apple SDK for Cocoa/Cocoa.h" },
        .{ "UnsupportedBaseProgram", "ls: the option -l", "our base programs lack ls: the option -l" },
        .{
            guest,
            "a.m:1:9: fatal error: 'Cocoa/Cocoa.h' file not found\n    1 | #import <Cocoa/Cocoa.h>\n      |         ^~~~\n1 error generated.\nmore\nmore\nmore",
            "needs the header Cocoa/Cocoa.h",
        },
        .{
            guest,
            "w.c:2:10: fatal error: 'alsa/asoundlib.h' file not found\n    2 | #include <alsa/asoundlib.h>\n1 error generated.",
            "needs the header alsa/asoundlib.h of the library alsa",
        },
        .{
            guest,
            "   30 | #include <IOKit/hid/IOHIDManager.h>\n | ^~~\n1 error generated.",
            "needs the header IOKit/hid/IOHIDManager.h",
        },
        .{
            guest,
            "boring-sys failed: can't run patch: No such file or directory (os error 2)\ncd \"/o\" && \"patch\" \"-p1\" failed",
            "needs patch",
        },
        .{ guest, "Unable to execute: cd \"/o\" && \"sh\" \"-c\" \"../configure\"", "needs sh" },
        .{
            guest,
            "Running command: \"cp -a a/. /o\" in dir: .\nCommand failed with error: No such file or directory (os error 2)",
            "needs cp",
        },
        .{
            guest,
            "failed to download X: Custom { kind: NotFound, error: \"`curl` command not found\" }",
            "needs curl",
        },
        .{ guest, "failed to parse `cargo metadata`: Io(Os { code: 2 })", "needs cargo" },
        .{ guest, "Failed to run './configure': Permission denied (os error 13)", "needs a shell for ./configure" },
        .{ guest, "ruby not found: No such file or directory (os error 2)", "needs ruby" },
        .{
            guest,
            "autoreconf is required to compile libbpf-sys with the selected set of features",
            "needs autoreconf",
        },
        .{
            guest,
            "no program \"sh\"\nthread 'main' panicked at build.rs:528:19:\nfailed to execute command: No such file or directory (os error 2)\nnote: run with `RUST_BACKTRACE=1`",
            "needs sh",
        },
        .{
            guest,
            "openssl: \n\nCould not find directory of OpenSSL installation, and this `-sys` crate cannot\nproceed\n$HOST = a\n$TARGET = b\nopenssl-sys = 0.9.119",
            "needs directory of OpenSSL installation",
        },
        .{ guest, "failed to lookup address information: nodename nor servname provided", "needs the network" },
        .{
            guest,
            "Couldn't open lockfile.: Os { code: 1, kind: PermissionDenied, message: \"Operation not permitted\" }",
            "needs a file that it may not use",
        },
        .{
            guest,
            "configure: error: C preprocessor \"cc -E\" fails sanity check\nSee `config.log'\nx.c:1:10: fatal error: 'ac_nonexistent.h' file not found\n1\n2\n3",
            "configure: error: C preprocessor \"cc -E\" fails sanity check",
        },
        .{ guest, "Error: \"Unsupported platform.\"", "needs another system" },
        .{ guest, "could not determine cache directory", "HostGuestFailed: could not determine cache directory" },
        .{ "HostTimeExceeded", "", "HostTimeExceeded" },
        .{
            compile,
            "compile_error: enable one of: a, b at /x/build.rs:2",
            "needs a feature or setting (its own compile_error)",
        },
        .{
            compile,
            "blocked by bodies: no_method Result<String, Error> at m::f  /x/mod.rs:56",
            "our compiler: blocked by bodies: no_method Result<String, Error>",
        },
    }) |c| try t.expectEqualStrings(c[2], try named(a, c[0], try gist(a, c[1])));
}
