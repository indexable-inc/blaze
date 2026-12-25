//! Does main work? It asks a real blaze for what everyone needs first: three cells, one program, one package of each
//! kind.
//! Usage: works BLAZE DIR COMPILER   (`zig build works`). It goes on after a failure and names each one at the end.
const std = @import("std");
const builtin = @import("builtin");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const print = std.debug.print;
const fs = std.fs;
const mem = std.mem;
const process = std.process;

const manifest = "name: \"works\",\n";
const source = "fn main() {\n    println!(\"answer {}\", 40 + 1);\n}\n";
const edited = "fn main() {\n    println!(\"answer {}\", 40 + 2);\n}\n";
const run_word = "run";

/// A workspace of Cargo's whose build script reads what its package declares, and nothing else of the workspace.
const workspace = [_][2]S{
    .{ "Cargo.toml", "[workspace]\nmembers = [\"crates/*\"]\n" },
    .{ "docs/note.txt", "first" },
    .{ "private/note.txt", "" },
    .{
        "crates/a/Cargo.toml",
        "[package]\nname = \"a\"\nversion = \"1.0.0\"\nedition = \"2021\"\n[package.metadata.blaze]\nbuild-reads = [\"docs\"]\n",
    },
    .{ "crates/a/src/main.rs", "fn main() { println!(\"{}\", env!(\"NOTE\")); }\n" },
    .{
        "crates/a/build.rs",
        \\use std::fs;
        \\fn main() {
        \\    let note = fs::read_to_string("../../docs/note.txt").unwrap();
        \\    let others = [fs::read("../../private/note.txt").is_ok(), fs::read_dir("../..").is_ok(), fs::write("../../docs/new", "").is_ok()];
        \\    println!("cargo:rustc-env=NOTE={note} {others:?}");
        \\}
        \\
    },
};

/// Makes a script and marks it executable, as many tests do. It may change its file, and still starts nothing.
const script =
    \\use std::os::unix::fs::PermissionsExt;
    \\fn script() -> (bool, bool) {
    \\    let path = std::env::temp_dir().join("script");
    \\    std::fs::write(&path, "#!/bin/sh\nexit 0\n").unwrap();
    \\    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
    \\    let mode = std::fs::metadata(&path).unwrap().permissions().mode() & 0o7777;
    \\    (mode == 0o755, std::process::Command::new(&path).status().is_ok())
    \\}
    \\fn main() { println!("script {:?}", script()); }
    \\#[test] fn marks_a_script() { assert_eq!(script(), (true, false)); }
    \\
;

const Ask = struct {
    words: []const S,
    /// What its answer holds.
    says: S = "",
    /// What src/main.rs holds afterwards.
    leaves: S = source,
    /// Why it is not asked here. The report says so, and does not count it as working.
    skipped: ?S = null,
};

const asks = [_]Ask{
    .{ .words = &.{ "eval", "1 + 1" }, .says = "2\n" },
    // The rows, and not only the query.
    // Remove the skip when codex/cellrows is on main: until then a live cell shows the query, and only macOS has those.
    .{
        .words = &.{ "eval", "ls(\".\")" },
        .says = "project.bl",
        .skipped = if (builtin.os.tag == .macos) "shows no rows until codex/cellrows lands" else null,
    },
    .{
        .words = &.{ "eval", "--grant", "fs=rw:.", "edit(\"src/main.rs\").replace(\"40 + 1\", \"40 + 2\").write()" },
        .leaves = edited,
    },
    .{ .words = &.{run_word}, .says = "answer 42\n", .leaves = edited },
    .{ .words = &.{ run_word, "script.rs" }, .says = "script (true, false)\n", .leaves = edited },
    .{ .words = &.{ "test", "script.rs" }, .leaves = edited },
};

/// One package of each kind: Rust, both editions of Blaze, macros. A `package.bl` has no source to check.
const packages = [_]S{ "base64", "edition", "rows", "gpu-macros" };

fn seconds(io: Io, start: Io.Timestamp) f64 {
    return @as(f64, @floatFromInt(start.untilNow(io, .awake).toMilliseconds())) / 1000;
}

pub fn main(init: process.Init) !u8 {
    const a = init.arena.allocator();
    const io = init.io;
    const args = try init.minimal.args.toSlice(a);
    if (args.len != 4) {
        print("usage: works BLAZE DIR COMPILER\n", .{});
        return 2;
    }
    const cwd = Io.Dir.cwd();
    const program = try cwd.realPathFileAlloc(io, args[1], a);
    try cwd.createDirPath(io, args[2]);
    const dir = try cwd.realPathFileAlloc(io, args[2], a);
    // The packages lie beside the compiler.
    const all = try fs.path.join(a, &.{ fs.path.dirname(try cwd.realPathFileAlloc(io, args[3], a)).?, "packages" });
    const root = try cwd.openDir(io, dir, .{});
    defer root.close(io);
    try root.createDirPath(io, "src");
    try root.writeFile(io, .{ .sub_path = "project.bl", .data = manifest });
    try root.writeFile(io, .{ .sub_path = "src/main.rs", .data = source });
    try root.writeFile(io, .{ .sub_path = "script.rs", .data = script });

    var failed: usize = 0;
    var skipped: usize = 0;
    for (asks) |ask| {
        if (ask.skipped) |why| {
            print("SKIPPED         blaze {s}: {s}\n", .{ try mem.join(a, " ", ask.words), why });
            skipped += 1;
            continue;
        }
        const start: Io.Timestamp = .now(io, .awake);
        const ran = try process.run(a, io, .{
            .argv = try mem.concat(a, S, &.{ &.{program}, ask.words }),
            .cwd = .{ .path = dir },
        });
        const left = try root.readFileAlloc(io, "src/main.rs", a, .unlimited);
        const good = ran.term.success() and
            mem.find(u8, ran.stdout, ask.says) != null and
            mem.eql(u8, left, ask.leaves);
        try tell(a, io, start, ask.words, good, ran);
        failed += @intFromBool(!good);
    }
    for (packages) |name| {
        const start: Io.Timestamp = .now(io, .awake);
        const words = [_]S{ "check", name };
        const ran = try process.run(a, io, .{ .argv = &.{ program, "check", name }, .cwd = .{ .path = all } });
        try tell(a, io, start, &words, ran.term.success(), ran);
        failed += @intFromBool(!ran.term.success());
    }
    // An edit of what the script reads runs it again.
    const beside = try mem.concat(a, u8, &.{ dir, "-cargo" });
    for (workspace) |file| {
        const path = try fs.path.join(a, &.{ beside, file[0] });
        try cwd.createDirPath(io, fs.path.dirname(path).?);
        try cwd.writeFile(io, .{ .sub_path = path, .data = file[1] });
    }
    const notes = [_]S{ "first", "second" };
    for (notes) |note| {
        try cwd.writeFile(io, .{ .sub_path = try fs.path.join(a, &.{ beside, "docs/note.txt" }), .data = note });
        const start: Io.Timestamp = .now(io, .awake);
        const ran = try process.run(a, io, .{
            .argv = &.{ program, run_word },
            .cwd = .{ .path = try fs.path.join(a, &.{ beside, "crates/a" }) },
        });
        const good = ran.term.success() and
            mem.eql(u8, ran.stdout, try mem.concat(a, u8, &.{ note, " [false, false, false]\n" }));
        try tell(a, io, start, &.{ run_word, "(a build script that reads docs)" }, good, ran);
        failed += @intFromBool(!good);
    }
    const asked = asks.len + packages.len + notes.len - skipped;
    print("{d} of {d} work, {d} skipped\n", .{ asked - failed, asked, skipped });
    return @intFromBool(failed != 0);
}

fn tell(a: A, io: Io, start: Io.Timestamp, words: []const S, good: bool, ran: process.RunResult) !void {
    print("{s}  {d:>5.1} s  blaze {s}\n", .{
        if (good) "works" else "FAILS",
        seconds(io, start),
        try mem.join(a, " ", words),
    });
    if (!good) print("{any}\n{s}{s}\n", .{ ran.term, end(ran.stdout), end(ran.stderr) });
}

fn end(text: S) S {
    return text[text.len -| 3000..];
}
