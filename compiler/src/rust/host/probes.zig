//! What a build script learns by running `rustc` on a small source. The shim
//! hands the driver its arguments and the source; the driver answers with the
//! library that it already holds. Most scripts ask the same few dozen
//! questions, so an answer is stored for all of them.
//!   DIR/<question>.json              the question
//!   DIR/<question>-<by>              the answer of the sources and the library that `Records.by` names
//! A script's output is used again only while every question it asked has the
//! same answer. So the compiler is no input of the script, but its answers are.
const std = @import("std");
const cache = @import("cache.zig");
const apple_sdk = @import("apple_sdk.zig");
const Io = std.Io;
const S = []const u8;
const A = std.mem.Allocator;
const fmt = std.fmt;
const json = std.json;
const mem = std.mem;
const Digest = [32]u8;

/// A file named by the arguments, or `-` for standard input.
pub const File = struct { name: S, text: S };

/// Places of one script are written as `/out` and `/source`, so that two crates ask the same.
pub const Question = struct {
    host: S,
    target: S,
    args: []const S,
    files: []const File,

    pub const out = "/out";

    /// `args` and `files` as one script gave them.
    pub fn placed(a: A, host: S, target: S, args: []const S, files: []const File, source: S, out_dir: S) !Question {
        const list = try a.alloc(S, args.len);
        for (list, args) |*to, arg| to.* = try place(a, arg, source, out_dir);
        const named = try a.alloc(File, files.len);
        for (named, files) |*to, f| to.* = .{ .name = try place(a, f.name, source, out_dir), .text = f.text };
        return .{ .host = host, .target = target, .args = list, .files = named };
    }

    fn place(a: A, text: S, source: S, out_dir: S) !S {
        const replaced = try mem.replaceOwned(
            u8,
            a,
            try mem.replaceOwned(u8, a, text, out_dir, out),
            source,
            "/source",
        );
        if (@import("builtin").os.tag == .windows and
            (mem.find(u8, replaced, "/out\\") != null or mem.find(u8, replaced, "/source\\") != null))
        {
            const normalized = try a.dupe(u8, replaced);
            inline for (.{ "/out\\", "/source\\" }) |prefix| {
                var pos: usize = 0;
                while (mem.findPos(u8, normalized, pos, prefix)) |at| {
                    var i = at + prefix.len - 1;
                    while (i < normalized.len and normalized[i] != ' ' and normalized[i] != '\t' and
                        normalized[i] != '"' and normalized[i] != '\'') : (i += 1)
                    {
                        if (normalized[i] == '\\') normalized[i] = '/';
                    }
                    pos = i;
                }
            }
            return normalized;
        }
        return replaced;
    }
};

/// A rejection is an error of the source, which the script may take for a missing feature. A gap is a question that
/// this compiler cannot answer. It names why, and no script may see it.
pub const Answer = union(enum) {
    stdout: S,
    rejected: S,
    gap: S,

    /// Of what the script can act on. The words of an error may change.
    fn digest(self: Answer) Digest {
        var h = std.crypto.hash.Blake3.init(.{});
        cache.add(&h, @tagName(self));
        cache.add(&h, switch (self) {
            .stdout => |text| text,
            .rejected, .gap => "",
        });
        return cache.finish(&h);
    }
};

/// Answers with the library of the driver, on the thread that asks.
pub const Compiler = struct {
    context: *anyopaque,
    answer: *const fn (context: *anyopaque, a: A, q: Question) anyerror!Answer,
};

pub const Asked = extern struct { question: Digest, answer: Digest };

pub const Records = struct {
    io: Io,
    dir: Io.Dir,
    compiler: Compiler,
    /// Names all that decides an answer: the sources of `compiler`, and its library.
    by: Digest,

    pub fn answer(r: Records, a: A, q: Question, asked: *Asked) !Answer {
        const text = try fmt.allocPrint(a, "{f}", .{json.fmt(q, .{})});
        std.crypto.hash.Blake3.hash(text, &asked.question, .{});
        const name = fmt.bytesToHex(asked.question, .lower);
        const given = r.stored(a, &name) catch |err| switch (err) {
            error.FileNotFound => blk: {
                const given = try r.compiler.answer(r.compiler.context, a, q);
                try r.write(try mem.concat(a, u8, &.{ &name, ".json" }), text);
                try r.write(try r.file(a, &name), try fmt.allocPrint(a, "{f}", .{json.fmt(given, .{})}));
                break :blk given;
            },
            else => return err,
        };
        asked.answer = given.digest();
        return given;
    }

    /// For a person who wants to know which SDK stands behind a record.
    pub fn named(r: Records, a: A, asked: Asked, version: S, build: S) !void {
        try r.write(
            try mem.concat(a, u8, &.{ "apple-sdk-", fmt.bytesToHex(asked.answer, .lower)[0..16] }),
            try fmt.allocPrint(a, "{s} {s}\n", .{ version, build }),
        );
    }

    /// Which library of this machine a question names, so that `current` can read it again.
    pub fn library(r: Records, a: A, asked: Asked, name: S) !void {
        try r.write(try mem.concat(a, u8, &.{ &fmt.bytesToHex(asked.question, .lower), ".library" }), name);
    }

    /// Whether the questions would be answered now as they were.
    pub fn same(r: Records, a: A, list: []const Asked) !bool {
        for (list) |old| if (!mem.eql(u8, &try r.current(a, old.question), &old.answer)) return false;
        return true;
    }

    /// What a stored question is answered now.
    fn current(r: Records, a: A, question: Digest) !Digest {
        if (mem.eql(u8, &question, &apple_sdk.question)) {
            return apple_sdk.asked(try apple_sdk.installed(a, r.io)).answer;
        }
        const name = fmt.bytesToHex(question, .lower);
        if (r.dir.readFileAlloc(r.io, try mem.concat(a, u8, &.{ &name, ".library" }), a, .limited(4096))) |pc| {
            const libraries = @import("libraries.zig");
            return (try libraries.machine(a, r.io, &libraries.places, pc)).digest;
        } else |err| if (err != error.FileNotFound) return err;
        if (r.stored(a, &name)) |given| return given.digest() else |err| if (err != error.FileNotFound) return err;
        const text = try r.dir.readFileAlloc(r.io, try mem.concat(a, u8, &.{ &name, ".json" }), a, .unlimited);
        const q = json.parseFromSliceLeaky(Question, a, text, .{}) catch return error.CorruptProbeRecord;
        var now: Asked = undefined;
        _ = try r.answer(a, q, &now);
        if (!mem.eql(u8, &now.question, &question)) return error.CorruptProbeRecord;
        return now.answer;
    }

    fn file(r: Records, a: A, name: S) !S {
        return mem.concat(a, u8, &.{ name, "-", fmt.bytesToHex(r.by, .lower)[0..16] });
    }

    fn stored(r: Records, a: A, name: S) !Answer {
        const text = try r.dir.readFileAlloc(r.io, try r.file(a, name), a, .unlimited);
        return json.parseFromSliceLeaky(Answer, a, text, .{}) catch error.CorruptProbeRecord;
    }

    /// Two drivers may write the same answer at once.
    fn write(r: Records, name: S, text: S) !void {
        var tmp = try r.dir.createFileAtomic(r.io, name, .{ .replace = true });
        defer tmp.deinit(r.io);
        try tmp.file.writeStreamingAll(r.io, text);
        try tmp.replace(r.io);
    }
};

test "rust.host a probe is compiled once for every crate, and again by another compiler" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var temp = t.tmpDir(.{});
    defer temp.cleanup();
    const Fake = struct {
        calls: usize = 0,
        accepts: bool = true,

        fn answer(context: *anyopaque, _: A, q: Question) !Answer {
            const f: *@This() = @ptrCast(@alignCast(context));
            f.calls += 1;
            std.debug.assert(mem.eql(u8, q.args[0], "/out/x"));
            return if (f.accepts) .{ .stdout = "" } else .{ .rejected = "E0658" };
        }
    };
    var fake: Fake = .{};
    var records: Records = .{
        .io = t.io,
        .dir = temp.dir,
        .compiler = .{ .context = &fake, .answer = Fake.answer },
        .by = @splat(1),
    };
    var asked: [2]Asked = undefined;
    for (&asked, [_]S{ "one", "two" }) |*to, crate| {
        const q: Question = try .placed(
            a,
            "h",
            "t",
            &.{ try fmt.allocPrint(a, "/o/{s}/x", .{crate}), "-" },
            &.{.{ .name = "-", .text = "fn f() {}" }},
            "/s",
            try fmt.allocPrint(a, "/o/{s}", .{crate}),
        );
        try t.expect((try records.answer(a, q, to)) == .stdout);
    }
    try t.expectEqual(1, fake.calls);
    try t.expectEqualDeep(asked[0], asked[1]);
    records.by = @splat(2);
    try t.expect(try records.same(a, &asked));
    records.by = @splat(3);
    fake.accepts = false;
    try t.expect(!try records.same(a, &asked));
    try t.expectEqual(3, fake.calls);
    // An SDK that this machine does not have made the output.
    try t.expect(!try records.same(a, &.{.{ .question = apple_sdk.question, .answer = @splat(7) }}));
    try t.expect(try records.same(a, &.{apple_sdk.asked(try apple_sdk.installed(a, t.io))}));
}

test "rust.host probes normalize embedded Windows separators under /out and /source" {
    if (@import("builtin").os.tag != .windows) return error.SkipZigTest;
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const q: Question = try .placed(
        a,
        "h",
        "t",
        &.{ "C:\\o\\sub\\file.rs", "--out-dir=C:\\o\\nested\\dir", "--cfg=foo", "C:\\s\\src\\lib.rs" },
        &.{.{ .name = "C:\\s\\src\\lib.rs", .text = "" }},
        "C:\\s",
        "C:\\o",
    );
    try t.expectEqualStrings("/out/sub/file.rs", q.args[0]);
    try t.expectEqualStrings("--out-dir=/out/nested/dir", q.args[1]);
    try t.expectEqualStrings("--cfg=foo", q.args[2]);
    try t.expectEqualStrings("/source/src/lib.rs", q.args[3]);
    try t.expectEqualStrings("/source/src/lib.rs", q.files[0].name);
}
