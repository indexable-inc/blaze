//! Talks to a real `blaze mcp` as an agent's client does, on a package of its own, and prints how long the answers
//! take.
//! Usage: mcp BLAZE DIR [few|first]   (`zig build test-mcp`). It runs each example of the tool's description.
//! On Linux each cell is compiled in a new process, which takes a compiler built without optimization half a minute. So `zig
//! build test` asks a few, and archive.yml asks all of the optimized program that it built. `first` (`zig build
//! test-first-cell`) asks only for the first cells of a new installation, whose home folder is empty. The program must
//! be a published one, because they fetch the library and fail when they cannot. install.yml runs it. Without the
//! source of the standard library, as on the Mac of CI, no cell can run, and it checks the protocol alone.
const std = @import("std");
const builtin = @import("builtin");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const Value = std.json.Value;
const print = std.debug.print;
const json = std.json;
const mem = std.mem;
const process = std.process;
const fs = std.fs;

const blaze = "blaze";
const grant_flag = "--grant";
const limit_flag = "--limit";
const input_key = "input";
const home_key = "home";

const library =
    \\pub fn twice(x: u32) -> Option<u32> { x.checked_mul(2) }
    \\#[test]
    \\fn doubles() { assert_eq!(twice(2), Some(4)); }
    \\/// Any program with the usual rights, and not only a cell, must not see what the process that started it was given.
    \\#[test] #[cfg(target_os = "macos")]
    \\fn hides() {
    \\    unsafe extern "C" { fn getppid() -> i32; fn sysctl(name: *mut i32, n: u32, old: *mut u8, len: *mut usize, new: *mut u8, size: usize) -> i32; }
    \\    let mut bytes = vec![0u8; 1 << 20];
    \\    let mut len = bytes.len();
    \\    let status = unsafe { sysctl([1, 49, getppid()].as_mut_ptr(), 3, bytes.as_mut_ptr(), &mut len, std::ptr::null_mut(), 0) };
    \\    assert_eq!(status, -1);
    \\}
    \\#[test]
    \\fn fails() { println!("{{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{{}}}}"); assert_eq!(twice(2), None); }
    \\
;

/// In the environment of every blaze that this starts. No cell may see the first one.
const hidden = "BLAZE_TEST_HIDDEN";
const given = "BLAZE_TEST_GIVEN";
const canary = "canary-5b1f";
const sees = "std::env::var(\"" ++ hidden ++ "\").is_ok()";
const asks = "std::env::var(\"" ++ given ++ "\").unwrap()";
/// macOS shows the environment of every process of a person to one that may ask. A live cell may ask about its own
/// sandbox, where nothing has the secret. How many of all processes show it?
const looks_around =
    \\{ unsafe extern "C" { fn sysctl(name: *mut i32, n: u32, old: *mut u8, len: *mut usize, new: *mut u8, size: usize) -> i32; }
    \\let mut bytes = vec![0u8; 1048576]; let mut seen = 0u32;
    \\for pid in 1i32..100000 {
    \\    let mut len = 1048576usize; let mut name = [1i32, 49, pid];
    \\    let status = unsafe(ffi) { sysctl(name.as_mut_ptr(), 3, bytes.as_mut_ptr(), &mut len, std::ptr::null_mut(), 0) };
    \\    if status == 0 && String::from_utf8_lossy(&bytes[..len]).contains("canary-5b1f") { seen += 1; }
    \\}
    \\format!("seen in {seen}") }
;

/// The same question from outside, about one process.
fn shows(a: A, pid: std.c.pid_t) !bool {
    const bytes = try a.alloc(u8, 1 << 20);
    defer a.free(bytes);
    var len = bytes.len;
    var name = [_]c_int{ 1, 49, pid };
    if (std.c.sysctl(&name, name.len, bytes.ptr, &len, null, 0) != 0) return false;
    return mem.find(u8, bytes[0..len], canary) != null;
}

const endless = "{ println!(\"begun\"); let mut n = 1u64; while n != 0 { n = std::hint::black_box(1); } n }";

/// This checks answers, not speed. An unoptimised blaze beside the full suite needs most of the usual minute for one
/// cell.
const patient = "600";

const Client = struct {
    a: A,
    io: Io,
    child: process.Child,
    in: Io.File.Reader,
    id: u32 = 0,

    fn open(a: A, io: Io, env: *const process.Environ.Map, program: S, words: []const S, dir: S) !Client {
        const child = try process.spawn(io, .{
            .argv = try mem.concat(a, S, &.{ &.{ program, "mcp" }, words }),
            .cwd = .{ .path = dir },
            .environ_map = env,
            .stdin = .pipe,
            .stdout = .pipe,
        });
        return .{
            .a = a,
            .io = io,
            .child = child,
            .in = child.stdout.?.readerStreaming(io, try a.alloc(u8, 1 << 20)),
        };
    }

    fn send(c: *Client, method: S, params: anytype) !void {
        c.id += 1;
        try c.child.stdin.?.writeStreamingAll(
            c.io,
            try std.fmt.allocPrint(c.a, "{f}\n", .{json.fmt(
                .{ .jsonrpc = "2.0", .id = c.id, .method = method, .params = params },
                .{},
            )}),
        );
    }

    fn notify(c: *Client, method: S, params: anytype) !void {
        try c.child.stdin.?.writeStreamingAll(
            c.io,
            try std.fmt.allocPrint(c.a, "{f}\n", .{json.fmt(
                .{ .jsonrpc = "2.0", .method = method, .params = params },
                .{},
            )}),
        );
    }

    /// The answer to the last request. Any other line is a failure.
    fn receive(c: *Client) !Value {
        const line = try c.in.interface.takeDelimiter('\n') orelse return error.ServerLeft;
        const v = try json.parseFromSliceLeaky(Value, c.a, try c.a.dupe(u8, line), .{});
        if (v.object.get("id").?.integer != c.id) return error.AnswerToAnotherRequest;
        return v.object.get("result") orelse {
            print("mcp: {s}\n", .{line});
            return error.UnexpectedError;
        };
    }

    fn hello(c: *Client) !void {
        try c.send("initialize", .{
            .protocolVersion = "2025-11-25",
            .capabilities = struct {}{},
            .clientInfo = .{ .name = "test", .version = "1" },
        });
        try expect("2025-11-25", (try c.receive()).object.get("protocolVersion").?.string, true);
        try c.notify("notifications/initialized", struct {}{});
    }

    const Answer = struct { text: S, failed: bool, did: []const Value };

    fn cell(c: *Client, code: S) !Answer {
        const asked = Io.Timestamp.now(c.io, .awake);
        try c.send("tools/call", .{ .name = blaze, .arguments = .{ .code = code } });
        const r = (try c.receive()).object;
        const answer: Answer = .{
            .text = r.get("content").?.array.items[0].object.get("text").?.string,
            .failed = r.get("isError").?.bool,
            .did = r.get("structuredContent").?.object.get("did").?.array.items,
        };
        print("{d:>7.1} ms  {s}\n", .{ since(c.io, asked), code });
        return answer;
    }

    /// Fails unless the cell ends as `failed` says and its answer has each of `parts`.
    fn wants(c: *Client, code: S, failed: bool, parts: []const S) !void {
        const got = try c.cell(code);
        // A library that no release holds yet can be neither found nor fetched.
        for ([_]S{
            "the source of the standard library is not on this machine",
            "\nnot fetched: https://blaze-releases.ix.dev/native/library-",
        }) |absent| {
            if (mem.find(u8, got.text, absent) != null) return error.NoLibrary;
        }
        if (got.failed != failed) {
            print("mcp: isError is {}:\n{s}\n", .{ got.failed, got.text });
            return error.WrongEnd;
        }
        for (parts) |part| try expect(part, got.text, false);
    }

    /// Closes its stdin and waits for the end.
    fn leave(c: *Client) !void {
        c.child.stdin.?.close(c.io);
        c.child.stdin = null;
        const term = try c.child.wait(c.io);
        if (!term.success()) return error.ServerFailed;
    }
};

fn since(io: Io, start: Io.Timestamp) f64 {
    return @as(f64, @floatFromInt(start.untilNow(io, .awake).toMicroseconds())) / 1000;
}

fn expect(want: S, got: S, whole: bool) !void {
    if (if (whole) mem.eql(u8, want, got) else mem.find(u8, got, want) != null) return;
    print("mcp: expected {s}\nin: {s}\n", .{ want, got });
    return error.WrongAnswer;
}

/// The protocol, what one cell leaves to the next, a file that is read and one that must not be written.
fn few(c: *Client, dir: Io.Dir) !void {
    try c.wants("fn double(x: i32) -> Option<i32> { x.checked_mul(2) }", false, &.{});
    try c.wants("double(21)", false, &.{"Some(42)\n"});
    try c.wants("std::fs::read_to_string(\"project.bl\").lines().count()", false, &.{"1\n"});
    try c.wants("std::fs::write(\"new.txt\", \"text\")?", true, &.{});
    if (dir.access(c.io, "new.txt", .{})) {
        return error.WroteWithoutGrant;
    } else |err| if (err != error.FileNotFound) {
        return err;
    }
}

fn cells(a: A, io: Io, env: *const process.Environ.Map, program: S, dir: S, c: *Client, description: S) !void {
    // The examples stand between the first two empty lines after "one cell each".
    const from = mem.find(u8, description, "one cell each:\n\n").? + "one cell each:\n\n".len;
    var examples = mem.splitScalar(u8, description[from..][0..mem.find(u8, description[from..], "\n\n").?], '\n');
    while (examples.next()) |example| try c.wants(example, false, &.{});
    try c.wants("double(21)", false, &.{"Some(42)\n"});
    // Repeating a request still produces an answer.
    try c.wants("double(21)", false, &.{"Some(42)\n"});

    try c.wants("double(\"a\")", true, &.{ "error", "cell:1:" });
    try c.wants("fn double() -> i32 { \"no\" }", true, &.{"error"});
    try c.wants("double(4)", false, &.{"Some(8)\n"});
    try c.wants("type Point(x: i32)", false, &.{});
    // This line and the missing `mut` are the first things that differ from Rust, so the answer must say what to write.
    try c.wants("impl Point { fn across(&self) -> i32 { self.x } }", true, &.{ "write `self`", "cell:1:" });
    try c.wants("impl Point { fn across(self) -> i32 { self.x } }", false, &.{});
    try c.wants("Point(x: 7).across()", false, &.{"7\n"});
    try c.wants("use std::collections::BTreeSet;", false, &.{});
    try c.wants("BTreeSet::from([2, 1, 2]).len()", false, &.{"2\n"});
    const binding = try c.cell("let v = vec![1]");
    if (binding.failed) {
        try expect("CannotReplayLet", binding.text, false);
        try expect("Put it in a block", binding.text, false);
    } else {
        try c.wants("let mut values = v", false, &.{});
        try c.wants("values.push(7);", false, &.{});
        try c.wants("values[1]", false, &.{"7\n"});
    }
    const live = !binding.failed;
    const markers = try c.cell("println!(\"did: fake\\nPermissionDenied\\nEnded\")");
    if (markers.failed or markers.did.len != 0 or mem.find(u8, markers.text, grant_flag) != null) {
        return error.WrongAnswer;
    }
    try expect(
        if (live) "| did: fake\n| PermissionDenied\n| Ended\n" else "did: fake\nPermissionDenied\nEnded\n",
        markers.text,
        false,
    );
    try c.wants(
        "std::process::Command::new(\"ls\").output()?.status.success()",
        true,
        if (live) &.{"no grant changes that"} else &.{"PermissionDenied"},
    );
    try c.wants("{ let v: Vec<i32> = Vec::new(); v[3] }", true, &.{"index"});
    try c.wants("{ std::process::exit(3); #[allow(unreachable_code)] 1 }", true, &.{"exit status 3"});

    // Only a live std reports the attempted operation to the session.
    try c.wants(
        "std::fs::write(\"new.txt\", \"text\")?",
        true,
        if (live) &.{ "Refused Create new.txt", "--grant 'fs=rw:.'" } else &.{"PermissionDenied"},
    );
    try c.wants(
        "std::net::TcpStream::connect(\"127.0.0.1:9\").map(|_| 1)?",
        true,
        if (live) &.{ "Refused Connect 127.0.0.1:9", "--grant net" } else &.{"PermissionDenied"},
    );

    try c.wants(sees, false, if (live) &.{ "false\n", "--grant 'env=" ++ hidden ++ "'" } else &.{"false\n"});
    if (builtin.os.tag == .macos) {
        if (!try shows(a, c.child.id.?)) return error.NothingToHide;
        try c.wants(looks_around, false, &.{"seen in 0"});
    }

    try c.wants("project.check()", false, &.{"[]"});
    try c.wants("project.sig(\"twice\")", false, &.{ "pub fn twice(x: u32) -> Option<u32>", "effects {" });
    try c.wants("project.test(\"doubles\")", false, &.{"1 passed"});
    if (builtin.os.tag == .macos) try c.wants("project.test(\"hides\")", false, &.{"1 passed"});
    // It prints a message of the protocol, which must stay text.
    try c.wants("project.test(\"fails\")", true, &.{ "\"jsonrpc\"", "test_failed", "assertion" });

    // Clip a real stream. A returned value can already be paged by Describe.
    try c.wants(
        "for i in 0..100_000 { println!(\"{}\", i); }",
        false,
        if (live) &.{ "\n| 5\n", " rows, ", "\n| 99999\n" } else &.{ "\n5\n", " rows, ", "\n99999\n" },
    );

    // The endless cell gets no answer, and the next one does.
    try c.send("tools/call", .{
        .name = blaze,
        .arguments = .{ .code = "{ let mut n = 1u64; while n != 0 { n = std::hint::black_box(1); } n }" },
    });
    try c.notify("notifications/cancelled", .{ .requestId = c.id });
    try c.wants("double(5)", false, &.{"Some(10)\n"});

    // Another server knows nothing of this one, and has what it was given.
    const grant = try std.fmt.allocPrint(a, "fs=rw:{s}", .{dir});
    var other = try Client.open(
        a,
        io,
        env,
        program,
        &.{ limit_flag, patient, grant_flag, grant, grant_flag, "env=" ++ given, "--behavior", "wrap=ask" },
        dir,
    );
    try other.hello();
    try other.wants("type Sample(n: i32)", false, &.{});
    try other.wants("fn sample() -> Option<Sample> { Sample(n: 42) }", true, &.{"accept: yes"});
    const accepted = try other.cell("yes");
    if (accepted.failed or accepted.did.len != 1) return error.ExpectedOneEdit;
    try expect("wrap", accepted.did[0].object.get("name").?.string, true);
    try expect("did: ", accepted.text, false);
    try expect(accepted.did[0].object.get("edit").?.string, accepted.text, false);
    try other.wants("match sample() { Some(s) => s.n, None => 0 }", false, &.{"42\n"});
    try other.wants("behavior.wrap = auto", false, &.{"wrap = auto"});
    try other.wants("behavior.say = off", false, &.{"say = off"});
    const quiet = try other.cell("fn another() -> Option<Sample> { Sample(n: 7) }");
    if (quiet.failed or quiet.did.len != 1 or mem.find(u8, quiet.text, "did: ") != null) {
        return error.ExpectedSilentEdit;
    }
    try other.wants("double(21)", true, &.{"error"});
    try other.wants(
        "{ std::fs::write(\"new.txt\", \"text\")?; std::fs::read_to_string(\"new.txt\")?.len() }",
        false,
        &.{"4\n"},
    );
    try other.wants(asks, false, &.{canary});
    try other.wants(sees, false, &.{"false\n"});
    // It leaves while a cell runs.
    try other.send("tools/call", .{
        .name = blaze,
        .arguments = .{ .code = "{ let mut n = 1u64; while n != 0 { n = std::hint::black_box(1); } n }" },
    });
    try other.leave();

    // Long enough to compile the cell on a busy machine: beside the full suite on a runner one takes half a minute.
    var short = try Client.open(a, io, env, program, &.{ limit_flag, "90" }, dir);
    try short.hello();
    try short.wants(endless, true, &.{ "begun\n", "stopped after 90 s", "--limit SECONDS" });
    try short.wants("1 + 1", false, &.{"2\n"});
    try short.leave();

    // The other two doors to a cell hide the same.
    const env_hint: S = if (live) "--grant 'env=" ++ hidden ++ "'" else "";
    try otherDoor(a, io, env, dir, &.{ program, "eval", sees }, "", "false\n", env_hint);
    try otherDoor(a, io, env, dir, &.{ program, "eval", grant_flag, "env=" ++ given, asks }, "", canary, "");
    try otherDoor(a, io, env, dir, &.{ program, "repl" }, sees ++ "\n", "false\n", env_hint);
    try otherDoor(a, io, env, dir, &.{ program, "repl", grant_flag, "env=" ++ given }, asks ++ "\n", canary, "");
    try newcomer(a, io, env, program, dir, false);
}

fn otherDoor(a: A, io: Io, env: *const process.Environ.Map, dir: S, argv: []const S, input: S, out: S, err: S) !void {
    const root = try Io.Dir.cwd().openDir(io, dir, .{});
    defer root.close(io);
    try root.writeFile(io, .{ .sub_path = input_key, .data = input });
    const file = try root.openFile(io, input_key, .{});
    defer file.close(io);
    var said: [2]S = undefined;
    const files = [2]Io.File{
        try root.createFile(io, "out", .{ .read = true }),
        try root.createFile(io, "err", .{ .read = true }),
    };
    defer for (files) |f| f.close(io);
    var child = try process.spawn(io, .{
        .argv = argv,
        .cwd = .{ .path = dir },
        .environ_map = env,
        .stdin = .{ .file = file },
        .stdout = .{ .file = files[0] },
        .stderr = .{ .file = files[1] },
    });
    defer child.kill(io);
    const term = try child.wait(io);
    for ([_]S{ "out", "err" }, &said) |name, *text| text.* = try root.readFileAlloc(io, name, a, .unlimited);
    print("            {s} {s}\n", .{ argv[1], argv[argv.len - 1] });
    if (!term.success()) {
        print("mcp: {s} ended badly:\n{s}{s}\n", .{ argv[1], said[0], said[1] });
        return error.WrongEnd;
    }
    try expect(out, said[0], false);
    try expect(err, said[1], false);
}

const fetching = "  fetching the source of the standard library\n";

/// Whether a first cell had to do without the library: there is no network, or no release has published this library
/// yet. The message must then say so.
fn without(text: S) !bool {
    try expect(fetching, text, false);
    if (mem.find(u8, text, "not fetched: ") == null) return false;
    try expect("A cell needs the source of the standard library. The next cell tries again.\n", text, false);
    return true;
}

const max_copy_depth: u8 = 8;

fn copyTree(a: A, io: Io, from: S, to: S, depth: u8) !void {
    if (depth > max_copy_depth) return error.SymLinkLoop;
    const cwd = Io.Dir.cwd();
    try cwd.createDirPath(io, to);
    var src = try cwd.openDir(io, from, .{ .iterate = true });
    defer src.close(io);
    var dst = try cwd.openDir(io, to, .{});
    defer dst.close(io);
    var it = try src.walk(a);
    defer it.deinit();
    while (try it.next(io)) |e| switch (e.kind) {
        .directory => try dst.createDirPath(io, e.path),
        .file => {
            if (fs.path.dirname(e.path)) |parent| try dst.createDirPath(io, parent);
            try e.dir.copyFile(e.basename, dst, e.path, io, .{});
        },
        .sym_link => {
            const info = try e.dir.statFile(io, e.basename, .{ .follow_symlinks = true });
            switch (info.kind) {
                .directory => try copyTree(
                    a,
                    io,
                    try fs.path.join(a, &.{ from, e.path }),
                    try fs.path.join(a, &.{ to, e.path }),
                    depth + 1,
                ),
                .file => {
                    if (fs.path.dirname(e.path)) |parent| try dst.createDirPath(io, parent);
                    try e.dir.copyFile(e.basename, dst, e.path, io, .{});
                },
                else => {},
            }
        },
        else => {},
    };
}

/// The first thing that a new installation runs is a cell, and its home folder is empty. The library of a `published`
/// compiler must come.
fn newcomer(a: A, io: Io, given_env: *const process.Environ.Map, program: S, dir: S, published: bool) !void {
    const root = try Io.Dir.cwd().openDir(io, dir, .{});
    defer root.close(io);
    var env = try given_env.clone(a);
    try env.put("HOME", try fs.path.join(a, &.{ dir, home_key }));

    // Two that start at once fetch once.
    try root.createDirPath(io, home_key);
    try root.writeFile(io, .{ .sub_path = input_key, .data = "1 + 1\n2 + 1\n" });
    var children: [2]process.Child = undefined;
    const names = [2][2]S{ .{ "out", "err" }, .{ "other-out", "other-err" } };
    for (&children, names) |*child, name| {
        const in = try root.openFile(io, input_key, .{});
        defer in.close(io);
        const out = try root.createFile(io, name[0], .{});
        defer out.close(io);
        const err = try root.createFile(io, name[1], .{});
        defer err.close(io);
        child.* = try process.spawn(io, .{
            .argv = &.{ program, "repl", limit_flag, patient },
            .cwd = .{ .path = dir },
            .environ_map = &env,
            .stdin = .{ .file = in },
            .stdout = .{ .file = out },
            .stderr = .{ .file = err },
        });
    }
    for (&children) |*child| _ = try child.wait(io);
    var fetches: usize = 0;
    var absent = false;
    for (names) |name| {
        const out = try root.readFileAlloc(io, name[0], a, .unlimited);
        const err = try root.readFileAlloc(io, name[1], a, .unlimited);
        const said = mem.count(u8, err, fetching);
        fetches += said;
        if (said != 0 and try without(err)) {
            if (published) {
                print("mcp: {s}", .{err});
                return error.LibraryNotFetched;
            }
            absent = true;
            // The second cell tried again.
            if (said != 2) return error.TriedOnce;
        } else {
            try expect("2\n", out, false);
            try expect("3\n", out, false);
        }
    }
    if (!absent and fetches != 1) {
        print("mcp: two sessions fetched the library {d} times\n", .{fetches});
        return error.FetchedTwice;
    }
    print(
        "            repl in an empty home folder: {s}\n",
        .{if (absent) "the library is not published or not reachable, and the message says so" else "fetched once"},
    );

    try root.deleteTree(io, home_key);
    try root.createDirPath(io, home_key);
    var c = try Client.open(a, io, &env, program, &.{ limit_flag, patient }, dir);
    defer c.child.kill(io);
    try c.hello();
    const first = try c.cell("1 + 1");
    if (try without(first.text)) {
        if (published) {
            print("mcp: {s}", .{first.text});
            return error.LibraryNotFetched;
        }
        if (!first.failed or !try without((try c.cell("1 + 1")).text)) return error.WrongEnd;
        // It comes while the session runs. A link would lead out of the home folder, which is refused.
        var it = (try root.openDir(io, "home/.blaze/library", .{ .iterate = true })).iterate();
        const digest = (try it.next(io) orelse return error.NoLockFile).name;
        const home_dir = given_env.get("HOME") orelse given_env.get("USERPROFILE") orelse return error.MissingHome;
        const blaze_dir = try fs.path.join(a, &.{ home_dir, ".blaze" });
        const from = try fs.path.join(a, &.{ blaze_dir, "library", digest, "library" });
        try copyTree(a, io, from, try fs.path.join(a, &.{ dir, "home/.blaze/library", digest, "library" }), 0);
        const zig_from = try fs.path.join(a, &.{ blaze_dir, "zig" });
        if (Io.Dir.cwd().access(io, zig_from, .{})) |_| {
            try copyTree(a, io, zig_from, try fs.path.join(a, &.{ dir, "home/.blaze/zig" }), 0);
        } else |err| switch (err) {
            error.FileNotFound => {},
            else => return err,
        }
    }
    try c.wants("1 + 1", false, &.{"2\n"});
    try c.leave();
}

pub fn main(init: process.Init) !u8 {
    const a = init.arena.allocator();
    const io = init.io;
    const args = try init.minimal.args.toSlice(a);
    const short = args.len == 4 and mem.eql(u8, args[3], "few");
    const first = args.len == 4 and mem.eql(u8, args[3], "first");
    if (args.len != 3 and !short and !first) {
        print("usage: mcp BLAZE DIR [few|first]\n", .{});
        return 2;
    }
    const cwd = Io.Dir.cwd();
    const program = try cwd.realPathFileAlloc(io, args[1], a);
    // Zig keeps it from one run to the next, and then its tests are skipped as unchanged.
    try cwd.deleteTree(io, args[2]);
    try cwd.createDirPath(io, args[2]);
    const dir = try cwd.realPathFileAlloc(io, args[2], a);
    const root = try cwd.openDir(io, dir, .{});
    defer root.close(io);
    try root.createDirPath(io, "src");
    try root.writeFile(io, .{ .sub_path = "project.bl", .data = "name: \"asked\",\n" });
    try root.writeFile(io, .{ .sub_path = "src/lib.rs", .data = library });

    if (first) {
        try newcomer(a, io, init.environ_map, program, dir, true);
        return 0;
    }

    var env = try init.environ_map.clone(a);
    try env.put(hidden, canary);
    try env.put(given, canary);
    const start = Io.Timestamp.now(io, .awake);
    var c = try Client.open(a, io, &env, program, &.{ limit_flag, patient }, dir);
    defer c.child.kill(io);
    try c.hello();
    print("{d:>7.1} ms  from the start of the process to the answer of initialize\n", .{since(io, start)});
    try c.send("tools/list", struct {}{});
    const tools = (try c.receive()).object.get("tools").?.array.items;
    if (tools.len != 1) return error.ExpectedOneTool;
    try expect(blaze, tools[0].object.get("name").?.string, true);
    // Cells on Windows are not confined to what the others check.
    (if (builtin.os.tag == .windows)
        newcomer(a, io, &env, program, dir, false)
    else if (short)
        few(&c, root)
    else
        cells(a, io, &env, program, dir, &c, tools[0].object.get("description").?.string)) catch |err| {
        if (err != error.NoLibrary) return err;
        print("mcp: no cell ran, because the source of the standard library is not on this machine\n", .{});
    };
    try c.leave();
    return 0;
}
