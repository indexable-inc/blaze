//! What is wrong with code, a program finds. What would be right often takes a reader, so for that one step it asks a
//! model, with a question as small as it can be. It never lets the model write code: it puts the answer in place
//! itself, and keeps only what compiles.
const std = @import("std");
const r = @import("run.zig");
const edits = @import("tidy_edits.zig");
const names = @import("ask_names.zig");
const rust = @import("ask_rust.zig");
const tidy = @import("tidy.zig");
const model_of = @import("model.zig");
const Dev = r.Dev;
const Io = std.Io;
const mem = std.mem;
const S = []const u8;
const ArrayList = std.ArrayList;
const array_hash_map = std.array_hash_map;
const fs = std.fs;

pub const usage =
    \\dev ask names [FILE|DIR...]   (.zig, .rs, .bl) ask a model for better names of locals that say too little, and print them
    \\  --apply          put them in place, tidy, and take back each file that then does not compile
    \\  --small          a cheap model. Names take judgment, so the default is a big one.
    \\  --with codex     the account of `codex` in place of that of `claude`. Both use the one that is signed in.
    \\  --limit N        ask about the N functions that need it most (default 20)
    \\  An answer is kept in compiler/.zig-cache/ask, so `--apply` after a look costs nothing.
    \\
;

const asking_max = 6;
const limit_default = 20;
/// Each round takes back at least one file.
const compile_rounds = 5;

/// What an extension says about a file.
const Language = enum { zig, rs, bl };

const File = union(enum) {
    zig: *const edits.File,
    /// Rust and Blaze.
    rust: *const rust.File,

    fn functions(f: File, d: *Dev) ![]const names.Function {
        return switch (f) {
            .zig => |file| names.functions(d.a, file),
            .rust => |file| rust.functions(d.a, file),
        };
    }

    fn question(f: File, d: *Dev, x: names.Function) !S {
        return switch (f) {
            .zig => |file| names.question(x, d.a, file),
            .rust => |file| rust.question(x, d.a, file),
        };
    }

    fn rename(f: File, e: *edits.Edits, x: names.Function, change: names.Rename) !void {
        return switch (f) {
            .zig => |file| names.rename(e, file, x, change),
            .rust => |file| rust.rename(e, file, x, change),
        };
    }

    fn source(f: File) S {
        return switch (f) {
            inline else => |file| file.source,
        };
    }
};

const Place = struct { path: S, file: File, function: names.Function };

const Work = struct {
    d: *Dev,
    desk: *model_of.Desk,
    model: model_of.Model,
    places: []const Place,
    answers: []model_of.Answered(names.Answer),
    next: std.atomic.Value(usize) = .init(0),

    fn drain(w: *Work) void {
        // Ends: each turn takes one place.
        while (true) {
            const i = w.next.fetchAdd(1, .monotonic);
            if (i >= w.places.len) return;
            w.answers[i] = w.one(w.places[i]) catch |err| .{ .refused = @errorName(err) };
        }
    }

    fn one(w: *Work, place: Place) !model_of.Answered(names.Answer) {
        const text = try place.file.question(w.d, place.function);
        return w.desk.ask(w.d, names.Answer, w.model, .{ .rules = names.rules, .text = text });
    }
};

pub fn run(d: *Dev, args: []const S) !r.Exit {
    if (args.len == 0 or !r.eql(args[0], "names")) return error.Usage;
    var apply = false;
    var model: model_of.Model = .{ .size = .big };
    var limit: usize = limit_default;
    var paths: ArrayList(S) = .empty;
    var i: usize = 1;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (r.eql(arg, "--apply")) {
            apply = true;
        } else if (r.eql(arg, "--small")) {
            model.size = .small;
        } else if (r.eql(arg, "--with") or r.eql(arg, "--limit")) {
            i += 1;
            if (i == args.len) return error.Usage;
            if (r.eql(arg, "--limit")) {
                limit = std.fmt.parseInt(usize, args[i], 10) catch return error.Usage;
            } else {
                model.account = std.meta.stringToEnum(model_of.Account, args[i]) orelse return error.Usage;
            }
        } else if (r.starts(arg, "--")) {
            return error.Usage;
        } else {
            try collect(d, &paths, arg);
        }
    }
    if (paths.items.len == 0) try collect(d, &paths, d.compiler);

    const all = try placesIn(d, paths.items);
    const places = all[0..@min(all.len, limit)];
    var desk: model_of.Desk = try .init(d);
    defer d.discard(desk.empty);
    var work: Work = .{
        .d = d,
        .desk = &desk,
        .model = model,
        .places = places,
        .answers = try d.a.alloc(model_of.Answered(names.Answer), places.len),
    };
    var threads: [asking_max]std.Thread = undefined;
    for (&threads) |*thread| thread.* = try .spawn(.{}, Work.drain, .{&work});
    for (threads) |thread| thread.join();

    var changes: array_hash_map.String(Change) = .empty;
    var failed: usize = 0;
    for (places, work.answers) |place, answered| switch (answered) {
        .refused => |why| {
            failed += 1;
            try d.say("{s}:{d} {s}: no answer: {s}\n", .{ place.path, place.function.line, place.function.name, why });
        },
        .answer => |answer| {
            const slot = try changes.getOrPutValue(d.a, place.path, .{
                .before = place.file.source(),
                .e = .{ .a = d.a },
            });
            for (answer.renames) |change| {
                place.file.rename(&slot.value_ptr.e, place.function, change) catch |err| {
                    try d.say("{s}:{d} {s}: {s} -> {s}: {t}\n", .{
                        place.path, place.function.line, place.function.name, change.old, change.new, err,
                    });
                    continue;
                };
                slot.value_ptr.count += 1;
                try d.say("{s}:{d} {s}: {s} -> {s}\n", .{
                    place.path, place.function.line, place.function.name, change.old, change.new,
                });
            }
        },
    };
    try d.say("{d} of {d} functions, {d} asked now of {s}, {d} without an answer\n", .{
        places.len, all.len, desk.asked.raw, model.name(), failed,
    });
    if (apply and !try put(d, changes)) return .fail;
    return if (failed == 0) .ok else .fail;
}

/// Every function with an unclear name, the worst first.
fn placesIn(d: *Dev, paths: []const S) ![]const Place {
    var out: ArrayList(Place) = .empty;
    for (paths) |path| {
        const source = try Io.Dir.cwd().readFileAllocOptions(d.io, path, d.a, .unlimited, .of(u8), 0);
        const file = fileOf(d, path, source) catch |err| switch (err) {
            error.DoesNotParse => {
                try d.note("{s}: does not parse, left out\n", .{path});
                continue;
            },
            else => return err,
        };
        for (try file.functions(d)) |function| {
            try out.append(d.a, .{ .path = path, .file = file, .function = function });
        }
    }
    mem.sort(Place, out.items, {}, struct {
        fn before(_: void, x: Place, y: Place) bool {
            if (x.function.weight != y.function.weight) return x.function.weight > y.function.weight;
            return if (r.eql(x.path, y.path)) x.function.line < y.function.line else mem.lessThan(u8, x.path, y.path);
        }
    }.before);
    return out.items;
}

fn languageOf(path: S) ?Language {
    const extension = fs.path.extension(path);
    return if (extension.len == 0) null else std.meta.stringToEnum(Language, extension[1..]);
}

fn fileOf(d: *Dev, path: S, source: [:0]const u8) !File {
    const language = languageOf(path) orelse return error.Usage;
    if (language == .zig) {
        const file = try d.a.create(edits.File);
        file.* = try .parse(d.a, source);
        return .{ .zig = file };
    }
    const file = try d.a.create(rust.File);
    file.* = try .parse(d.a, source, language == .bl);
    return .{ .rust = file };
}

/// The files of a directory that somebody wrote: not those of tests, which a check does not read, and not generated.
fn collect(d: *Dev, paths: *ArrayList(S), name: S) !void {
    if (languageOf(name) != null) return paths.append(d.a, name);
    var dir = try Io.Dir.cwd().openDir(d.io, name, .{ .iterate = true });
    defer dir.close(d.io);
    var walk = try dir.walkSelectively(d.a);
    while (try walk.next(d.io)) |entry| switch (entry.kind) {
        .directory => {
            const skipped = for ([_]S{ "tests", "test_data", "generated", "target", "vendor", "zig-out" }) |word| {
                if (r.eql(entry.basename, word)) break true;
            } else entry.basename[0] == '.';
            if (!skipped) try walk.enter(d.io, entry);
        },
        .file => {
            const language = languageOf(entry.basename) orelse continue;
            if (language != .zig and r.has(entry.basename, "test")) continue;
            try paths.append(d.a, try fs.path.join(d.a, &.{ name, entry.path }));
        },
        else => {},
    };
}

const Change = struct { before: S, e: edits.Edits, count: usize = 0, kept: bool = true };

/// What compiles a changed file: the compiler's own build, or `blaze check` of a package.
const Check = struct {
    dir: S,
    argv: []const S,

    fn of(d: *Dev, path: S) !Check {
        if (languageOf(path) == .zig) {
            return .{ .dir = d.compiler, .argv = &.{ "zig", "build", "check-native", "dev" } };
        }
        var dir = fs.path.dirname(try d.real(path)).?;
        // Ends at the root of the file system.
        while (true) {
            // A package needs no manifest, only its source folder.
            for ([_]S{ "package.bl", "Cargo.toml", "src/lib.bl", "src/main.bl" }) |sign| {
                if (try d.exists(try d.path(&.{ dir, sign }))) {
                    return .{ .dir = dir, .argv = try d.a.dupe(S, &.{ try blazeOf(d), "check", "." }) };
                }
            }
            dir = fs.path.dirname(dir) orelse return error.NoPackage;
        }
    }
};

fn blazeOf(d: *Dev) !S {
    if (d.env.get("BLAZE")) |exe| return exe;
    const own = try d.path(&.{ d.compiler, "zig-out", "bin", "blaze-user" });
    if (try d.exists(own)) return own;
    try d.note("dev ask: `zig build user` in compiler/ first, or name a compiler in BLAZE\n", .{});
    return error.Refused;
}

/// Writes the files, and takes back those that the compiler names in an error. Whether what is left compiles.
fn put(d: *Dev, changes: array_hash_map.String(Change)) !bool {
    var checks: array_hash_map.String(struct { check: Check, paths: ArrayList(S) }) = .empty;
    for (changes.keys(), changes.values()) |path, change| {
        if (change.count == 0) continue;
        const check: Check = try .of(d, path);
        const slot = try checks.getOrPutValue(d.a, check.dir, .{ .check = check, .paths = .empty });
        try slot.value_ptr.paths.append(d.a, path);
    }
    var good = true;
    for (checks.values()) |group| {
        if (!try putGroup(d, changes, group.check, group.paths.items)) good = false;
    }
    return good;
}

fn putGroup(d: *Dev, changes: array_hash_map.String(Change), check: Check, paths: []const S) !bool {
    const cwd = Io.Dir.cwd();
    for (paths) |path| {
        const change = changes.getPtr(path).?;
        try cwd.writeFile(d.io, .{ .sub_path = path, .data = try change.e.apply(change.before) });
    }
    if (languageOf(paths[0]) == .zig and try tidy.run(d, paths) != .ok) return error.TidyFailed;
    for (0..compile_rounds) |_| {
        const said = try d.ask(.{ .cwd = check.dir, .argv = check.argv });
        const log = switch (said) {
            .ok => {
                var kept: usize = 0;
                for (paths) |path| kept += @intFromBool(changes.get(path).?.kept);
                try d.say("{s}: {d} files changed, and it compiles\n", .{ check.dir, kept });
                return true;
            },
            .refused => |log| log,
        };
        var back: usize = 0;
        for (paths) |path| {
            const change = changes.getPtr(path).?;
            if (!change.kept) continue;
            const real = try d.real(path);
            if (!r.has(log, try d.fmt("{s}:", .{real[check.dir.len + 1 ..]}))) continue;
            try cwd.writeFile(d.io, .{ .sub_path = path, .data = change.before });
            change.kept = false;
            back += 1;
            try d.say("{s}: does not compile, taken back\n", .{path});
        }
        if (back == 0) break;
    }
    try d.say("{s}: does not compile, and not because of one of these files: all are taken back\n", .{check.dir});
    for (paths) |path| try cwd.writeFile(d.io, .{ .sub_path = path, .data = changes.get(path).?.before });
    return false;
}
