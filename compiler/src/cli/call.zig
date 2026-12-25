//! Reflect a library signature into an ordinary confined start.
const Rows = @import("../project/rows.zig").Rows;
const sources = @import("sources");
const modes = @import("../rust/names/modes.zig");
const generated = @import("../rust/live_source.zig");
const std = @import("std");
const commands = @import("../project/commands.zig");
const cell = @import("cell.zig");
const graph = @import("../rust/package/mod.zig");
const Crate = @import("../rust/names/crate.zig").Crate;
const Worker = @import("../rust/session.zig").Database.Worker;
const Def = @import("../rust/ids.zig").Def;
const ty = @import("../rust/types/ty.zig");
const types = @import("../rust/types/mod.zig");
const S = []const u8;
const A = std.mem.Allocator;
const Io = std.Io;
const W = Io.Writer;
const ArrayList = std.ArrayList;
const ascii = std.ascii;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;

pub const Target = struct {
    package: S,
    function: S,

    pub fn parse(word: S) ?Target {
        const at = mem.lastIndexOfScalar(u8, word, '.') orelse return null;
        const name = word[at + 1 ..];
        if (at == 0 or name.len == 0 or mem.eql(u8, name, "rs") or ascii.isDigit(name[0])) return null;
        for (name) |c| if (!ascii.isAlphanumeric(c) and c != '_') return null;
        return .{ .package = word[0..at], .function = name };
    }
};

fn about(a: A, io: Io, dir: S) !graph.About {
    var cache = try @import("../project/package.zig").registry(a, io, null);
    return graph.about(a, &cache, dir);
}

/// A line of `uses` for the package in `dir`, which the code then calls `alias`.
pub fn dependency(a: A, w: *W, alias: S, dir: S) !void {
    const text = try mem.concat(a, u8, &.{ "path:", dir });
    try w.print("    {s}: {s},\n", .{ alias, try std.json.Stringify.valueAlloc(a, text, .{}) });
}

const Runtime = struct {
    grant: Def,
    context: ?Def,
    crate: *const Crate,
    dir: S,
    name: S,

    fn discover(a: A, io: Io, q: *Worker, c: *const Crate) !?Runtime {
        for (c.options.deps) |dep| {
            const src = fs.path.dirname(dep.crate.options.file) orelse continue;
            const dir = fs.path.dirname(src) orelse continue;
            const m = about(a, io, dir) catch |e| if (e == error.FileNotFound) continue else return e;
            const path = m.call_grant orelse continue;
            const grant = try resolve(q, dep.crate, path) orelse return error.InvalidCallRuntime;
            if (q.kind(grant) != .trait or (try q.generics(grant)).count() != 1) return error.InvalidCallRuntime;
            return .{
                .grant = grant,
                .context = if (m.call_context) |ctx| try resolve(q, dep.crate, ctx) else null,
                .crate = dep.crate,
                .dir = dir,
                .name = m.name,
            };
        }
        return null;
    }

    fn resolve(q: *Worker, c: *const Crate, path: S) !?Def {
        var parts = mem.splitSequence(u8, path, "::");
        var at = c.rootModule() orelse return null;
        while (parts.next()) |part| {
            const binding = c.table.resolve(at, .types, &.{try q.symbol(part)}, .scope) orelse return null;
            if (binding.res != .def or binding.unresolved != 0) return null;
            at = binding.res.def;
        }
        return at;
    }

    fn accepts(r: Runtime, a: A, q: *Worker, d: Def, t: ty.Term) !bool {
        var local: ty.Types.Local = undefined;
        try local.init(a);
        const ts: ty.Types = .{ .global = q.types.global, .local = &local };
        var cache: types.solve.Cache = .{};
        var table: types.infer.Table = .init(a, ts, d.owner());
        table.erased = true;
        var solver = types.solve.Solver(*Worker).init(q, &table, &cache, try ts.list(&.{}));
        const args = try ts.list(&.{.of(.ty, try types.fold.eraseFree(ts, t))});
        const goal = try solver.traitGoal(r.grant, args);
        return switch ((try solver.prove(goal)).status) {
            .yes => table.owed.items.len == 0,
            .no => false,
            .ambiguous, .overflow => error.UnresolvedCallGrant,
        };
    }
};

fn spelling(a: A, q: *Worker, d: Def, t: ty.Term) !S {
    var buf: W.Allocating = .init(a);
    const k = q.types.get(t);
    if (k == .adt and k.adt.def.owner() == d.owner()) {
        var path: W.Allocating = .init(a);
        try types.show.path(&path.writer, q, k.adt.def);
        const full = path.written();
        if (mem.find(u8, full, "::")) |first| {
            const last = full.len - q.text(q.name(k.adt.def)).len;
            try buf.writer.writeAll("target");
            try buf.writer.writeAll(full[first..last]);
        }
    }
    try types.show.write(&buf.writer, q.types, q, t);
    return buf.written();
}

const Field = struct { name: S, text: S, default: bool };
const Param = struct {
    name: S,
    text: S,
    kind: enum { data, context, grant } = .data,
    fields: []const Field = &.{},
    mode: enum { look, change, keep } = .look,

    fn reflect(a: A, q: *Worker, d: Def, name: S, t: ty.Term, runtime: ?Runtime) !Param {
        var p: Param = .{ .name = name, .text = try spelling(a, q, d, t) };
        const k = q.types.get(t);
        if (runtime) |r| {
            if (r.context) |ctx| {
                if (k == .ref and k.ref.mutability != .mut) {
                    const inner = q.types.get(k.ref.ty);
                    if (inner == .adt and inner.adt.def == ctx) {
                        p.kind = .context;
                        return p;
                    }
                }
            }
            if (try r.accepts(a, q, d, t)) {
                p.kind = .grant;
                if (k == .adt and (k.adt.def.owner() == r.crate.options.id or k.adt.def.owner() == r.grant.owner())) {
                    var path: W.Allocating = .init(a);
                    try types.show.writePaths(&path.writer, q.types, q, t);
                    const full = path.written();
                    const first = mem.find(u8, full, "::") orelse return error.InvalidCallRuntime;
                    const alias: S = if (k.adt.def.owner() == r.grant.owner())
                        "runtime::expansion::blaze_grant"
                    else
                        "runtime";
                    p.text = try mem.concat(a, u8, &.{ alias, full[first..] });
                }
                return p;
            }
        }
        if (k != .adt or k.adt.def.owner() != d.owner() or q.kind(k.adt.def) != .struct_) return p;
        const info = try q.adt(k.adt.def);
        const v = info.variants[0];
        if (info.sealed or v.shape != .record or v.fields.len == 0) return p;
        const fields = try a.alloc(Field, v.fields.len);
        for (v.fields, fields) |f, *field| {
            const node = q.node(f).field;
            if (q.db.crates.unkept[f.crate].options.edition != .blaze2027 and
                (node.vis == .none or q.source(f).tree.as(.visibility, node.vis).kind != .public))
            {
                return p;
            }
            const ft = try types.fold.subst(q.types, try q.typeOf(f), k.adt.args);
            field.* = .{
                .name = q.text(q.name(f)),
                .text = try spelling(a, q, d, ft),
                .default = node.default != .none,
            };
        }
        p.fields = fields;
        return p;
    }
};

pub const Problem = union(enum) {
    unknown_function: struct { name: S, near: []const S },
    no_text: struct { name: S, parameter: ?usize = null },

    fn report(problem: Problem, a: A, err: *W) !u8 {
        switch (problem) {
            .unknown_function => |f| {
                try err.print("UnknownFunction: {s}", .{f.name});
                if (f.near.len != 0) try err.print(". Try {s}", .{try mem.join(a, ", ", f.near)});
                try err.writeByte('\n');
            },
            .no_text => |f| {
                if (f.parameter) |i| {
                    try err.print("NoText: parameter {d} has no name. Call {s} from code.\n", .{ i, f.name });
                } else try err.print("NoText: {s} needs a concrete safe signature. Call it from code.\n", .{f.name});
            },
        }
        return 2;
    }
};

const Request = struct {
    io: Io,
    function: S,
    uses: *W,
    source: *W,
    grant_count: usize,
    report: bool,

    pub fn write(r: Request, a: A, _: S, roots: []const *const Crate, q: *Worker, err: *W) !u8 {
        const sym = try q.symbol(r.function);
        var score: usize = 0;
        var near: ArrayList(S) = .empty;
        for (roots) |c| {
            if (c.options.program) continue;
            q.current = c.options.id;
            const root = c.rootModule() orelse continue;
            if (c.table.resolve(root, .values, &.{sym}, .scope)) |b| {
                if (b.res == .def and b.unresolved == 0 and q.kind(b.res.def) == .fn_) {
                    return r.start(a, q, c, b.res.def, err);
                }
            }
            for (c.rows.items(.name), c.rows.items(.kind)) |name, kind| {
                if (kind != .fn_) continue;
                const word = q.text(name);
                var n: usize = 0;
                while (n < @min(word.len, r.function.len) and word[n] == r.function[n]) n += 1;
                if (n < score) continue;
                if (n > score) near.clearRetainingCapacity();
                score = n;
                if (near.items.len < 5) try near.append(a, word);
            }
        }
        return Problem.report(.{ .unknown_function = .{ .name = r.function, .near = near.items } }, a, err);
    }

    fn start(r: Request, a: A, q: *Worker, c: *const Crate, d: Def, err: *W) !u8 {
        q.current = d.owner();
        const sig = try q.signature(d);
        const shape = q.types.get(sig.sig).sig;
        const tr = &q.source(d).tree;
        const nodes = try q.active(d, q.node(d).item_fn.params);
        const parts = q.types.items(shape.tys);
        if (sig.is_async or shape.flags.is_unsafe or parts.len != nodes.len + 1 or (try q.generics(d)).count() != 0) {
            return Problem.report(.{ .no_text = .{ .name = r.function } }, a, err);
        }
        const runtime = try Runtime.discover(a, r.io, q, c);
        const params = try a.alloc(Param, nodes.len);
        const v = q.fact(d, .shell).view(q.bufferOf(d));
        var grants = false;
        for (nodes, params, 0..) |node, *p, i| {
            const arg = tr.as(.param, node);
            if (arg.pat == .none or tr.tag(arg.pat) != .pat_bind) {
                return Problem.report(.{ .no_text = .{ .name = r.function, .parameter = i + 1 } }, a, err);
            }
            const name = v.word(@backingInt(tr.as(.pat_bind, arg.pat).name));
            // A look or change parameter travels by reference. Read an owned
            // value of its written type, then let the call borrow that value.
            const input = parts[i].term();
            const through = shape.abi == .empty and
                modes.through(arg.mode, tr, arg.ty, modes.at(q.fact(d, .shell), q.bufferOf(d)));
            const t = if (through) q.types.get(input).ref.ty else input;
            p.* = try Param.reflect(a, q, d, name, input, runtime);
            if (through and p.kind == .data) p.* = try Param.reflect(a, q, d, name, t, runtime);
            p.mode = switch (arg.mode) {
                .keep, .rust => .keep,
                .change => if (through) .change else .keep,
                .look => .look,
            };
            if (p.kind != .data) grants = true;
            // Preserve a root re-export's spelling even when its definition has another name.
            if (p.kind == .data and q.types.tag(t) == .adt and q.types.items(q.types.get(t).adt.args).len == 0) {
                const word = v.word(@backingInt(tr.token(arg.ty)));
                if (c.table.resolve(c.table.root, .types, &.{try q.symbol(word)}, .scope)) |b| {
                    if (b.res == .def and b.res.def == q.types.get(t).adt.def) p.text = word;
                }
            }
        }
        if (grants) {
            const rt = runtime.?;
            try dependency(a, r.uses, "runtime", rt.dir);
            try r.source.print("extern crate runtime as {s};\n", .{rt.crate.options.name});
        }
        try generate(r.source, r.function, params, grants, r.grant_count, r.report);
        return 0;
    }
};

fn generate(w: *W, name: S, params: []const Param, grants: bool, count: usize, report: bool) !void {
    try w.writeAll(generated.Start.call);
    for (params, 0..) |p, i| {
        if (p.kind != .data) continue;
        if (p.fields.len == 0) {
            try w.print("(&&&arguments::probe::<{s}>()).check_text(\"{s}\")?;\n", .{ p.text, p.name });
        } else {
            try w.print(
                "let scalar{d} = (&&&arguments::probe::<{s}>()).check_text(\"{s}\").is_ok(); if !scalar{d} {{\n",
                .{ i, p.text, p.name, i },
            );
            for (p.fields) |f| {
                try w.print("(&&&arguments::probe::<{s}>()).check_text(\"{s}.{s}\")?;\n", .{ f.text, p.name, f.name });
            }
            try w.writeAll("}\n");
        }
    }
    try w.writeAll("let args = arguments::Arguments::parse(&[");
    for (params, 0..) |p, i| {
        if (p.kind != .data) continue;
        try w.print("(\"{s}\",", .{p.name});
        if (p.fields.len != 0) try w.print("if scalar{d} {{ &[] }} else ", .{i});
        try w.writeAll("{ &[");
        for (p.fields) |f| try w.print("\"{s}\",", .{f.name});
        try w.writeAll("] }),");
    }
    try w.print("], arguments::words({d}))?;\n", .{count});
    for (params, 0..) |p, i| {
        if (p.kind != .data) continue;
        try w.print("let {s}p{d} = ", .{ if (p.mode == .change) "mut " else "", i });
        if (p.fields.len != 0) try w.print("if scalar{d} {{ ", .{i});
        try w.print("(&&&arguments::probe::<{s}>()).read_text(\"{s}\", args.get(\"{s}\")?)?", .{
            p.text,
            p.name,
            p.name,
        });
        if (p.fields.len != 0) {
            try w.print(" }} else {{ let mut record: {s} = {s} {{\n", .{
                p.text,
                p.text[0 .. mem.findScalar(u8, p.text, '<') orelse p.text.len],
            });
            var defaults = false;
            for (p.fields) |f| {
                if (f.default) {
                    defaults = true;
                    continue;
                }
                try w.print(
                    "{s}: (&&&arguments::probe::<{s}>()).read_text(\"{s}\", args.field(\"{s}\", \"{s}\").ok_or(arguments::Error::Missing(\"{s}\"))?)?,\n",
                    .{ f.name, f.text, f.name, p.name, f.name, f.name },
                );
            }
            if (defaults) try w.writeAll("..");
            try w.writeAll("};\n");
            for (p.fields) |f| {
                if (f.default) {
                    try w.print(
                        "if let Some(s) = args.field(\"{s}\", \"{s}\") {{ record.{s} = (&&&arguments::probe::<{s}>()).read_text(\"{s}\", s)?; }}\n",
                        .{ p.name, f.name, f.name, f.text, f.name },
                    );
                }
            }
            try w.writeAll("record }");
        }
        try w.writeAll(";\n");
    }
    if (grants) {
        try w.writeAll(
            "static MANIFEST: runtime::expansion::blaze_grant::grant::Manifest = runtime::expansion::blaze_grant::grant::Manifest::new(&[",
        );
        for (params) |p| {
            if (p.kind == .grant) {
                try w.print("runtime::expansion::blaze_grant::grant::Param::of::<{s}>(\"{s}\"),", .{ p.text, p.name });
            }
        }
        try w.print("]);\nlet grants: Vec<_> = std::env::args().skip(1).take({d}).collect();\n", .{count});
        try w.writeAll(
            "let exit = runtime::entry::launch_call(runtime::entry::Os::process(), &MANIFEST, &grants, |given| { let checking = given.checking();\n",
        );
        for (params) |p| {
            if (p.kind == .grant) try w.print("let checking = checking.check::<{s}>(\"{s}\");\n", .{ p.text, p.name });
        }
        try w.writeAll("let filled = checking.filled()?; let cx = filled.cx(); let values = filled.hand_out();\n");
        var i = params.len;
        while (i != 0) {
            i -= 1;
            if (params[i].kind == .grant) {
                try w.print("let (values, {s}p{d}) = values;\n", .{ if (params[i].mode == .change) "mut " else "", i });
            }
        }
    }
    try w.print("let answer = target::{s}(", .{name});
    for (params, 0..) |p, i| {
        if (p.kind == .context) try w.writeAll("cx,") else try w.print("{s}p{d},", .{ switch (p.mode) {
            .look => "",
            .change => "mut ",
            .keep => "move ",
        }, i });
    }
    try w.print("); let code = view::finish(answer, arguments::{s});\n", .{if (report) "reply" else "send"});
    if (grants) {
        try w.writeAll("Ok(runtime::entry::Status(code)) }); Ok(exit.0.0) }\n");
    } else {
        try w.writeAll("Ok(code) }\n");
    }
}

fn directory(a: A, io: Io, target: Target) !S {
    const here = Io.Dir.cwd();
    return here.realPathFileAlloc(io, target.package, a) catch |e| blk: {
        if (e != error.FileNotFound or mem.findScalar(u8, target.package, '/') != null) return e;
        break :blk try here.realPathFileAlloc(io, try fs.path.join(a, &.{ "packages", target.package }), a);
    };
}

/// Resolve a qualified function in this project. Only the project chooses directories.
pub fn entry(a: A, io: Io, base: S, function: commands.FunctionRef) !S {
    const end = mem.find(u8, function.path, "::") orelse return error.InvalidTarget;
    if (end == 0 or function.digest.len != 64) return error.InvalidTarget;
    var cache = try @import("../project/package.zig").registry(a, io, null);
    const location = try graph.locateProject(a, &cache, base) orelse return error.InvalidTarget;
    const project = try graph.Project.open(a, &cache, location.root);
    const member = try @import("command_index.zig").find(a, project.members, function.path[0..end]) orelse
        return error.InvalidTarget;
    if (member.lib == null) return error.InvalidTarget;
    return member.dir;
}

fn prepare(a: A, io: Io, target: Target, count: usize, report: bool, rows: *Rows, err: *W) !?S {
    const dir = try directory(a, io, target);
    var uses: W.Allocating = .init(a);
    var source: W.Allocating = .init(a);
    try dependency(a, &uses.writer, "target", dir);
    try source.writer.writeAll(features);
    const request: Request = .{
        .io = io,
        .function = target.function,
        .uses = &uses.writer,
        .source = &source.writer,
        .grant_count = count,
        .report = report,
    };
    if (try commands.inspect(a, io, dir, null, err, request) != 0) return null;
    const files = try package(a, uses.written(), source.written());
    rows.replay = .{ .expr = "", .earlier = 0, .generated = try cell.generatedFiles(a, &files) };
    var parts: [files.len * 2]S = undefined;
    for (files, 0..) |file, i| {
        parts[2 * i] = file.path;
        parts[2 * i + 1] = file.text;
    }
    return try cell.publish(a, io, &files, @import("../store/bundle.zig").keyedDomainHash("package function", &parts));
}

const features = "#![feature(default_field_values, specialization)]\n#![allow(unused, incomplete_features)]\n";

fn package(a: A, uses: S, source: S) ![4 + sources.session.len]cell.File {
    const text = try mem.concat(a, u8, &.{ generated.project, "uses: (\n", uses, "),\n" });
    var files: [4 + sources.session.len]cell.File = undefined;
    files[0] = .{ .path = "project.bl", .text = text };
    files[1] = .{ .path = generated.main_file, .text = source };
    files[2] = .{ .path = "src/arguments.bl", .text = @embedFile("arguments.bl") };
    files[3] = .{ .path = "src/view.bl", .text = sources.view[0].text };
    for (sources.session, files[4..]) |file, *dest| {
        const name = if (mem.eql(u8, file.name, "live.bl")) "lib.bl" else file.name;
        dest.* = .{ .path = try mem.concat(a, u8, &.{ "blaze-session/src/", name }), .text = file.text };
    }
    return files;
}

fn refused(message: S) cell.Result {
    return .{ .diagnostics_text = message, .status = 2 };
}

pub fn invoke(a: A, io: Io, request: cell.Cell, target: Target, explicit: []const S, data: []const S) !cell.Result {
    var options = request.options;
    options.restricted = true;
    if (request.interactive) options.input = "";
    var words: ArrayList(S) = .empty;
    try words.appendSlice(a, explicit);
    for (options.read) |path| try words.append(a, try mem.concat(a, u8, &.{ "fs=ro:", path }));
    for (options.write) |path| try words.append(a, try mem.concat(a, u8, &.{ "fs=rw:", path }));
    for (options.env) |key| try words.append(a, try mem.concat(a, u8, &.{ "env=", key }));
    var err: W.Allocating = .init(a);
    var rows: Rows = .{ .a = a, .count_only = true };
    options.build.dir = prepare(a, io, target, words.items.len, request.batch != null, &rows, &err.writer) catch |e| {
        try err.writer.print("Cannot call {s}.{s} ({t}). Use a local library package.\n", .{
            target.package,
            target.function,
            e,
        });
        return refused(err.written());
    } orelse return refused(err.written());
    try words.appendSlice(a, data);
    options.build.rows = &rows;
    const report = if (request.batch != null) try cell.capture(a, io, options.build.dir) else null;
    defer if (report) |file| file.close(io);
    if (report) |file| {
        options.input = null;
        options.input_file = file;
    }
    var result = try cell.execute(a, io, request, options, 0, words.items);
    if (report) |file| {
        if (result.status <= 1) result.report = try cell.readOutput(a, io, file);
    }
    return result;
}

pub fn shell(a: A, io: Io, args: []const S, err: *W, capture: ?*W) !?u8 {
    if (args.len == 0 or
        args[0].len == 0 or
        args[0][0] == '-' or
        @import("../rust/package/gh_fetch.zig").isRemoteSpec(args[0]))
    {
        return null;
    }
    const target = Target.parse(args[0]) orelse return null;
    if (Io.Dir.cwd().access(io, args[0], .{})) |_| return null else |e| if (e != error.FileNotFound) return e;
    var flags: ArrayList(S) = .empty;
    var named: ArrayList(S) = .empty;
    var i: usize = 1;
    while (i < args.len and mem.eql(u8, args[i], "--grant")) : (i += 2) {
        if (i + 1 == args.len) {
            try err.writeAll("--grant needs a value\n");
            return 2;
        }
        if (@import("../project/grants.zig").parse(args[i + 1]) != null) {
            try flags.appendSlice(a, args[i..][0..2]);
        } else {
            try named.append(a, args[i + 1]);
        }
    }
    const options = try commands.RunOptions.parse(a, flags.items) orelse return 2;
    const result = try invoke(
        a,
        io,
        .{ .options = options, .text = args[0], .stream_stdout = capture == null },
        target,
        named.items,
        args[i..],
    );
    try err.writeAll(result.diagnostics_text);
    if (capture) |out| try out.writeAll(result.output);
    return result.status;
}

pub fn session(a: A, io: Io, request: cell.Cell, line: S) !cell.Result {
    var words: ArrayList(S) = .empty;
    var i: usize = 0;
    while (i < line.len) {
        if (ascii.isWhitespace(line[i])) {
            i += 1;
            continue;
        }
        const start = i;
        const quote = if (line[i] == '\'' or line[i] == '"') line[i] else @as(u8, 0);
        if (quote != 0) i += 1;
        while (i < line.len and (if (quote != 0) line[i] != quote else !ascii.isWhitespace(line[i]))) i += 1;
        if (quote != 0 and i == line.len) return refused("Unclosed argument quote\n");
        try words.append(a, line[start + @as(usize, @intFromBool(quote != 0)) .. i]);
        if (quote != 0) i += 1;
    }
    const usage = "call PACKAGE.FUNCTION [arguments]\n";
    if (words.items.len == 0) return refused(usage);
    const target = Target.parse(words.items[0]) orelse return refused(usage);
    var choices: ArrayList(S) = .empty;
    i = 1;
    while (i < words.items.len and mem.eql(u8, words.items[i], "--grant")) : (i += 2) {
        if (i + 1 == words.items.len) return refused("Choose an offered grant with --grant name=value\n");
        try choices.append(a, try mem.concat(a, u8, &.{ "?", words.items[i + 1] }));
    }
    return invoke(a, io, request, target, choices.items, words.items[i..]);
}

test "cell edition checks a call with embedded arguments, session and view" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var source: W.Allocating = .init(a);
    try source.writer.writeAll(features);
    try generate(&source.writer, "total", &.{
        .{ .name = "pair", .text = "Pair", .fields = &.{
            .{ .name = "x", .text = "u32", .default = false },
            .{ .name = "y", .text = "u32", .default = true },
        } },
        .{ .name = "scale", .text = "u32", .mode = .change },
    }, false, 0, false);
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(testing.io, ".", a);
    var uses: W.Allocating = .init(a);
    try dependency(a, &uses.writer, "target", try fs.path.join(a, &.{ root, "numbers" }));
    const files = try package(a, uses.written(), source.written());
    const target = [_]cell.File{
        .{ .path = "numbers/src/lib.bl", .text =
        \\#![feature(default_field_values)]
        \\pub type Pair(pub x: u32, pub y: u32 = 4)
        \\pub fn total(pair: Pair, mut scale: u32) -> u32 { (pair.x + pair.y) * scale }
        },
    };
    try cell.checkTemplateIn(a, tmp.dir, &(files ++ target));
}

test "cell edition parses the grant and session reply branches of a call" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var source: W.Allocating = .init(a);
    try source.writer.writeAll(features);
    try generate(&source.writer, "list", &.{
        .{ .name = "cx", .text = "&Context", .kind = .context },
        .{ .name = "source", .text = "Input", .kind = .grant },
    }, true, 1, true);
    try testing.expect(mem.find(
        u8,
        source.written(),
        "runtime::expansion::blaze_grant::grant::Param::of::<Input>",
    ) != null);
    try generated.expectTemplate(a, generated.main_file, source.written());
}

/// Read signatures through the same worker and Grant proof as invocation.
/// Each package's query arena dies before the next one opens.
pub fn collect(a: A, io: Io, err: *W, rows: *Rows, filter: S) !u8 {
    var status: u8 = 0;
    for (try @import("command_index.zig").members(a, io)) |m| {
        const prefix = try @import("../rust/package/units.zig").normalized(a, m.short);
        if (!mem.startsWith(u8, prefix, filter) and
            !(mem.startsWith(u8, filter, prefix) and mem.startsWith(u8, filter[prefix.len..], "::")))
        {
            continue;
        }
        if (m.main != null) try rows.add(.{ .crate = prefix, .message = "Run the package program", .code = "?" });
        if (m.lib == null) continue;
        var arena = heap.ArenaAllocator.init(heap.page_allocator);
        defer arena.deinit();
        const list: Listing = .{ .io = io, .prefix = prefix, .rows = rows };
        const code = try commands.inspect(arena.allocator(), io, m.dir, null, err, list);
        status = @max(status, code);
    }
    return status;
}

const Listing = struct {
    io: Io,
    prefix: S,
    rows: *Rows,

    pub fn write(self: Listing, a: A, _: S, roots: []const *const Crate, q: *Worker, _: *W) !u8 {
        for (roots) |c| {
            if (c.options.program) continue;
            q.current = c.options.id;
            const root = c.rootModule() orelse continue;
            const rt = try Runtime.discover(a, self.io, q, c);
            for (c.rows.items(.kind), 0..) |kind, i| {
                if (kind != .fn_) continue;
                const d = try Def.init(c.options.id, @intCast(i));
                if (!visible(q, d, root)) continue;
                var scratch = heap.ArenaAllocator.init(heap.page_allocator);
                defer scratch.deinit();
                try self.add(scratch.allocator(), q, c, d, rt);
            }
        }
        return 0;
    }

    fn visible(q: *Worker, d: Def, root: Def) bool {
        var at = d;
        while (at != root) {
            if (q.column(at, .vis) != .public) return false;
            at = q.parent(at) orelse return false;
            if (at != root and (q.kind(at) != .module or q.text(q.name(at)).len == 0)) return false;
        }
        return true;
    }

    fn add(self: Listing, a: A, q: *Worker, c: *const Crate, d: Def, rt: ?Runtime) !void {
        var path: W.Allocating = .init(a);
        try types.show.path(&path.writer, q, d);
        const full = path.written();
        const suffix = mem.find(u8, full, "::") orelse return error.MissingSourceLocation;
        const name = try mem.concat(a, u8, &.{ self.prefix, full[suffix..] });
        const sig = try q.signature(d);
        const parts = q.types.items(q.types.get(sig.sig).sig.tys);
        const nodes = try q.active(d, q.node(d).item_fn.params);
        const tr = &q.source(d).tree;
        const view = c.view(q.bufferOf(d));
        var params: W.Allocating = .init(a);
        var caps: W.Allocating = .init(a);
        for (parts[0 .. parts.len - 1], 0..) |part, i| {
            const t = part.term();
            var word: S = "_";
            if (i < nodes.len) {
                const pat = tr.as(.param, nodes[i]).pat;
                if (pat != .none and tr.tag(pat) == .pat_bind) {
                    word = view.word(@backingInt(tr.as(.pat_bind, pat).name));
                }
            }
            const grant = if (rt) |runtime| runtime.accepts(a, q, d, t) catch |e| {
                if (e != error.UnresolvedCallGrant) return e;
                try caps.writer.writeAll("? ");
                continue;
            } else false;
            const out = if (grant) &caps else &params;
            if (out.written().len != 0) try out.writer.writeAll(", ");
            try out.writer.print("{s}: ", .{word});
            try types.show.write(&out.writer, q.types, q, t);
        }
        const spot = try c.find(q.column(d, .place), null);
        const help = if (spot) |s| doc(try s.text.read(a, c.options.read), s.offset) else "";
        try self.rows.add(.{ .crate = name, .file = params.written(), .code = caps.written(), .message = help });
    }
};

fn doc(source: S, offset: usize) S {
    var lines = mem.splitBackwardsScalar(u8, source[0..offset], '\n');
    _ = lines.next();
    var first: S = "";
    while (lines.next()) |line| {
        const text = mem.trim(u8, line, " \t\r");
        if (mem.startsWith(u8, text, "#[")) continue;
        const content = mem.cutPrefix(u8, text, "///") orelse break;
        const trimmed = mem.trim(u8, content, " \t");
        if (trimmed.len != 0) first = trimmed;
    }
    return first;
}

test "command help takes the first line above attributes" {
    const src = "/// Read a page.\n/// Details\n#[inline]\npub fn page() {}";
    try testing.expectEqualStrings("Read a page.", doc(src, mem.find(u8, src, "fn page").?));
}
