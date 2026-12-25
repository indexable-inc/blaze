//! Runs shell scripts. The programs of the base set run inside this process, a script file inside a fork of it, so
//! that a confined script starts no file that the sandbox does not already let it start.
const std = @import("std");
const tool = @import("tool.zig");
const glob = @import("glob.zig");
const text = @import("text.zig");
const ast = @import("sh_parse.zig");
const math = @import("sh_math.zig");
const Parser = ast.Parser;
const c = std.c;
const S = tool.S;
const eql = tool.eql;
const programs = @import("programs.zig");
const ArrayList = std.ArrayList;
const ascii = std.ascii;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;

const option_index = "OPTIND";
const working_folder = "PWD";
const exit_trap = "EXIT";
const option_argument = "OPTARG";
const separators_name = "IFS";

pub const Stop = tool.Error || error{ Break, Continue, Return, Exit };

const Var = struct { value: ?S, exported: bool = false, fixed: bool = false };
/// `by` is the command whose assignment it was, and 0 for `local`.
const Kept = struct { name: S, old: ?Var, by: usize = 0 };
const Saved = struct { fd: i32, copy: ?c.fd_t, writer: ?c.pid_t = null };

/// What outlives a command. A script such as libtool's runs tens of thousands, and each fork copies what the shell
/// holds.
const keep = std.heap.c_allocator;

pub const Shell = struct {
    /// Ends with the command that runs, or with the script outside of one.
    a: tool.A,
    /// Of `keep`. A slice of one may still be read by the command that replaced it, so it goes with that command.
    dead: ArrayList(S) = .empty,
    /// The names of variables, once each and for ever.
    names: std.StringHashMapUnmanaged(void) = .empty,
    /// How many functions were defined. One points into its script.
    defined: usize = 0,
    vars: std.StringArrayHashMapUnmanaged(Var) = .empty,
    functions: std.StringHashMapUnmanaged(@FieldType(@FieldType(ast.Command, "kind"), "function")) = .empty,
    /// Started as `bash`. Then `echo` keeps escapes, and what is set for one builtin does not stay.
    bash: bool = false,
    args: []const S = &.{},
    /// What `set` gave `args`, if it did.
    given: []const S = &.{},
    name: S = "sh",
    status: u8 = 0,
    substituted: bool = false,
    line: usize = 1,
    pid: c.pid_t = 0,
    last_background: c.pid_t = 0,
    background: ArrayList(c.pid_t) = .empty,
    options: struct {
        exit: bool = false,
        unset: bool = false,
        trace: bool = false,
        no_files: bool = false,
        no_run: bool = false,
        all: bool = false,
    } = .{},
    /// Above 0 where a failure is asked for, so that `set -e` does not end the shell.
    asked: usize = 0,
    loops: usize = 0,
    leave: usize = 0,
    calls: usize = 0,
    /// Set right before what this process ends with. A program then takes its place, as in the system's shell: each
    /// level of `make` would hold one more process otherwise.
    last: bool = false,
    /// What `local`, or an assignment before a call of a function, hides.
    locals: ArrayList(Kept) = .empty,
    /// Where those of the function that runs start.
    frame: usize = 0,
    assigners: usize = 0,
    traps: std.StringArrayHashMapUnmanaged(S) = .empty,
    why: S = "",
    /// Called where the script asks for what is not built. It does not return.
    refuse: *const fn (why: S) noreturn = refused,

    fn refused(why: S) noreturn {
        const all = fmt.allocPrint(keep, "blaze: this shell cannot do {s}\n", .{why}) catch "blaze: out of memory\n";
        tool.put(2, all) catch {};
        c._exit(125);
    }

    pub fn init(a: tool.A, env: *const tool.Env) error{OutOfMemory}!Shell {
        var sh: Shell = .{ .a = a, .pid = c.getpid() };
        for (env.keys(), env.values()) |k, v| if (k.len != 0 and ast.isName(k[0])) try sh.put(k, v, true);
        for ([_][2]S{ .{ separators_name, " \t\n" }, .{ "PS4", "+ " }, .{ option_index, "1" } }) |v| {
            try sh.put(v[0], v[1], false);
        }
        // A name for this directory is kept, though it goes through a link.
        const named = sh.get(working_folder) orelse "";
        const now = tool.stat(a, ".");
        const stays = named.len != 0 and
            named[0] == '/' and
            if (tool.stat(a, named)) |s| now != null and s.same(now.?) else false;
        if (!stays) {
            try sh.put(working_folder, try directory(a), if (sh.vars.get(working_folder)) |v| v.exported else false);
        }
        return sh;
    }

    // -- variables

    pub fn get(sh: *Shell, name: S) ?S {
        if (name.len == 1 and !ast.isName(name[0])) {
            const n: i64 = switch (name[0]) {
                '#' => @intCast(sh.args.len),
                '?' => sh.status,
                '$' => sh.pid,
                '!' => if (sh.last_background == 0) return null else sh.last_background,
                '0' => return sh.name,
                '-' => return if (sh.options.exit) "e" else "",
                else => return if (name[0] - '0' <= sh.args.len) sh.args[name[0] - '1'] else null,
            };
            return fmt.allocPrint(sh.a, "{d}", .{n}) catch @panic("out of memory");
        }
        if (ascii.isDigit(name[0])) {
            const n = fmt.parseInt(usize, name, 10) catch return null;
            return if (n == 0) sh.name else if (n <= sh.args.len) sh.args[n - 1] else null;
        }
        if (mem.startsWith(u8, name, "BASH_VERSINFO[")) {
            if (!sh.bash) return null;
            if (eql(name, "BASH_VERSINFO[0]")) return "3";
            if (eql(name, "BASH_VERSINFO[1]")) return "2";
            sh.refuse(name);
        }
        if (eql(name, "BASH_REMATCH")) sh.refuse(name);
        if (eql(name, "LINENO")) return fmt.allocPrint(sh.a, "{d}", .{sh.line}) catch @panic("out of memory");
        return if (sh.vars.get(name)) |v| v.value else null;
    }

    fn known(sh: *Shell, name: S) error{OutOfMemory}!S {
        const all = try sh.names.getOrPut(keep, name);
        if (!all.found_existing) all.key_ptr.* = try keep.dupe(u8, name);
        return all.key_ptr.*;
    }

    fn slot(sh: *Shell, name: S) error{OutOfMemory}!*Var {
        if (sh.vars.getPtr(name)) |v| return v;
        try sh.vars.put(keep, try sh.known(name), .{ .value = null });
        return sh.vars.getPtr(name).?;
    }

    fn bury(sh: *Shell, value: ?S) error{OutOfMemory}!void {
        if (value) |bytes| try sh.dead.append(keep, bytes);
    }

    fn put(sh: *Shell, name: S, value: ?S, exported: bool) error{OutOfMemory}!void {
        const v = try sh.slot(name);
        const copy = if (value) |bytes| try keep.dupe(u8, bytes) else null;
        try sh.bury(v.value);
        v.* = .{ .value = copy, .exported = exported };
    }

    fn forget(sh: *Shell, name: S) error{OutOfMemory}!void {
        if (sh.vars.fetchOrderedRemove(name)) |v| try sh.bury(v.value.value);
    }

    /// The variable as it is, for `back`. Its value belongs to the answer from now on.
    fn take(sh: *Shell, name: S) error{OutOfMemory}!Kept {
        const own = try sh.known(name);
        const v = sh.vars.getPtr(name) orelse return .{ .name = own, .old = null };
        defer v.value = null;
        return .{ .name = own, .old = v.* };
    }

    fn setArgs(sh: *Shell, words: []const S) error{OutOfMemory}!void {
        const all = try keep.alloc(S, words.len);
        for (all, words) |*to, w| to.* = try keep.dupe(u8, w);
        try sh.dropArgs();
        sh.given = all;
        sh.args = all;
    }

    fn dropArgs(sh: *Shell) error{OutOfMemory}!void {
        for (sh.given) |w| try sh.bury(w);
        try sh.bury(mem.sliceAsBytes(sh.given));
        sh.given = &.{};
    }

    pub fn set(sh: *Shell, name: S, value: S) Stop!void {
        const v = try sh.slot(name);
        if (v.fixed) {
            sh.say("{s}: readonly variable", .{name});
            sh.status = 1;
            return error.Exit;
        }
        const copy = try keep.dupe(u8, value);
        try sh.bury(v.value);
        v.value = copy;
        v.exported = v.exported or sh.options.all;
    }

    fn say(sh: *Shell, comptime how: S, args: anytype) void {
        const all = fmt.allocPrint(sh.a, "{s}: line {d}: " ++ how ++ "\n", .{ sh.name, sh.line } ++ args) catch return;
        tool.put(2, all) catch {};
    }

    pub fn environment(sh: *Shell, a: tool.A) error{OutOfMemory}!tool.Env {
        var env: tool.Env = .empty;
        for (sh.vars.keys(), sh.vars.values()) |k, v| if (v.exported) if (v.value) |value| try env.put(a, k, value);
        return env;
    }

    // -- scripts

    pub fn source(sh: *Shell, script: S) Stop!void {
        return sh.lines(script, false);
    }

    fn lines(sh: *Shell, script: S, last: bool) Stop!void {
        const own = try keep.dupe(u8, script);
        var stays = false;
        defer if (!stays) keep.free(own);
        var p: Parser = .{ .a = undefined, .text = own };
        while (true) {
            var arena = heap.ArenaAllocator.init(keep);
            const defined = sh.defined;
            defer if (sh.defined == defined) arena.deinit() else {
                stays = true;
            };
            p.a = arena.allocator();
            const all = p.next() catch |err| switch (err) {
                error.Unsupported => sh.refuse(p.why),
                error.Syntax => {
                    tool.put(2, try fmt.allocPrint(sh.a, "{s}: {s}\n", .{ sh.name, p.why })) catch {};
                    sh.status = 2;
                    return error.Exit;
                },
                error.OutOfMemory => return error.OutOfMemory,
            } orelse return;
            if (sh.options.no_run) continue;
            sh.last = last and mem.trim(u8, own[p.i..], " \t\n").len == 0;
            try sh.list(all);
        }
    }

    /// Runs `script` and what it left for its end. The status is the program's.
    pub fn whole(sh: *Shell, script: S) u8 {
        sh.finish(sh.lines(script, true));
        if (sh.traps.fetchSwapRemove(exit_trap)) |t| {
            const code = sh.status;
            sh.finish(sh.source(t.value));
            if (sh.status == 0) sh.status = code;
        }
        return sh.status;
    }

    fn finish(sh: *Shell, result: Stop!void) void {
        result catch |err| switch (err) {
            error.Exit, error.Return, error.Break, error.Continue => {},
            error.OutOfMemory => sh.refuse("so much in memory"),
            error.Unsupported => sh.refuse(sh.why),
            else => |e| {
                sh.say("{s}", .{@errorName(e)});
                sh.status = 2;
            },
        };
    }

    fn list(sh: *Shell, all: ast.List) Stop!void {
        const ends = sh.last;
        sh.last = false;
        for (all, 1..) |one, nth| {
            const last = ends and nth == all.len;
            const a = sh.a;
            const dead = sh.dead.items.len;
            var arena = heap.ArenaAllocator.init(keep);
            sh.a = arena.allocator();
            defer {
                sh.a = a;
                for (sh.dead.items[dead..]) |bytes| keep.free(bytes);
                sh.dead.shrinkRetainingCapacity(dead);
                arena.deinit();
            }
            if (one.background) {
                const pid = try sh.fork();
                if (pid == 0) {
                    var copy = one;
                    copy.background = false;
                    sh.last = true;
                    sh.leaveChild(sh.list(&.{copy}));
                }
                sh.last_background = pid;
                try sh.background.append(keep, pid);
                sh.status = 0;
                continue;
            }
            if (one.rest.len != 0) sh.asked += 1 else sh.last = last;
            sh.pipeline(one.first) catch |err| {
                if (one.rest.len != 0) sh.asked -= 1;
                return err;
            };
            for (one.rest, 1..) |next, n| {
                if (n == one.rest.len) sh.asked -= 1;
                sh.last = last and n == one.rest.len;
                if (next.both == (sh.status == 0)) sh.pipeline(next.pipeline) catch |err| {
                    if (n != one.rest.len) sh.asked -= 1;
                    return err;
                };
            }
        }
    }

    fn pipeline(sh: *Shell, p: ast.Pipeline) Stop!void {
        if (p.not or p.commands.len != 1) sh.last = false;
        if (p.not) sh.asked += 1;
        defer if (p.not) {
            sh.asked -= 1;
        };
        if (p.commands.len == 1) {
            try sh.command(&p.commands[0]);
        } else {
            var in: ?c.fd_t = null;
            const pids = try sh.a.alloc(c.pid_t, p.commands.len);
            for (p.commands, pids, 1..) |*one, *pid, n| {
                const ends: ?[2]c.fd_t = if (n == p.commands.len) null else sh.pipe();
                pid.* = try sh.fork();
                if (pid.* == 0) {
                    if (in) |fd| move(fd, 0);
                    if (ends) |e| {
                        _ = c.close(e[0]);
                        move(e[1], 1);
                    }
                    sh.last = true;
                    sh.leaveChild(sh.command(one));
                }
                if (in) |fd| _ = c.close(fd);
                if (ends) |e| {
                    _ = c.close(e[1]);
                    in = e[0];
                }
            }
            for (pids) |pid| sh.status = wait(pid);
        }
        if (p.not) sh.status = @intFromBool(sh.status == 0) else if (p.commands.len > 1) try sh.failed();
    }

    /// The end of `set -e`.
    fn failed(sh: *Shell) Stop!void {
        if (sh.status != 0 and sh.options.exit and sh.asked == 0) return error.Exit;
    }

    // -- processes

    fn pipe(sh: *Shell) [2]c.fd_t {
        var ends: [2]c.fd_t = undefined;
        if (c.pipe(&ends) != 0) sh.refuse("so many open files");
        for (ends) |fd| _ = c.fcntl(fd, c.F.SETFD, @as(c_int, c.FD_CLOEXEC));
        return ends;
    }

    /// A fork that is refused must not look like a failed command.
    fn fork(sh: *Shell) Stop!c.pid_t {
        const pid = c.fork();
        if (pid < 0) sh.refuse("so many processes at once");
        if (pid == 0) {
            sh.last = false;
            sh.traps = .empty;
            sh.background = .empty;
        }
        return pid;
    }

    fn leaveChild(sh: *Shell, result: Stop!void) noreturn {
        sh.finish(result);
        if (sh.traps.fetchSwapRemove(exit_trap)) |t| sh.finish(sh.source(t.value));
        c._exit(sh.status);
    }

    // -- commands

    fn command(sh: *Shell, one: *const ast.Command) Stop!void {
        sh.line = one.line;
        const last = sh.last;
        sh.last = false;
        if (one.kind == .simple) return sh.simple(one, last);
        if (one.kind == .function) {
            const f = one.kind.function;
            try sh.functions.put(keep, f.name, f);
            sh.defined += 1;
            sh.status = 0;
            return;
        }
        var saved: ArrayList(Saved) = .empty;
        defer sh.restore(&saved);
        if (!try sh.redirect(one.redirects, &saved)) {
            sh.status = 1;
            return sh.failed();
        }
        switch (one.kind) {
            .simple, .function => unreachable,
            .judge => |x| {
                sh.status = @intFromBool(!try sh.judge(x));
                try sh.failed();
            },
            .group => |all| {
                sh.last = last;
                try sh.list(all);
            },
            .subshell => |all| {
                const pid = try sh.fork();
                if (pid == 0) {
                    sh.last = true;
                    sh.leaveChild(sh.list(all));
                }
                sh.status = wait(pid);
                try sh.failed();
            },
            .cond => |x| {
                for (x.branches) |b| {
                    if (!try sh.question(b.cond)) continue;
                    sh.last = last;
                    return sh.list(b.body);
                }
                sh.status = 0;
                sh.last = last;
                try sh.list(x.last);
            },
            .loop => |x| {
                var status: u8 = 0;
                sh.loops += 1;
                defer sh.loops -= 1;
                while (try sh.turn(x.cond, true) == .go and (sh.status == 0) != x.until) {
                    const how = try sh.turn(x.body, false);
                    status = sh.status;
                    if (how == .stop) break;
                }
                sh.status = status;
            },
            .each => |x| {
                const words = if (x.words) |w| try sh.fields(w) else blk: {
                    // The body may replace them.
                    const copy = try sh.a.dupe(S, sh.args);
                    for (copy) |*w| w.* = try sh.a.dupe(u8, w.*);
                    break :blk copy;
                };
                sh.status = 0;
                sh.loops += 1;
                defer sh.loops -= 1;
                for (words) |w| {
                    try sh.set(x.name, w);
                    if (try sh.turn(x.body, false) == .stop) break;
                }
            },
            .pick => |x| {
                const word = try sh.single(x.word);
                sh.status = 0;
                for (x.items) |item| {
                    for (item.patterns) |one_of| {
                        if (glob.match(try sh.pattern(one_of), word)) return sh.list(item.body);
                    }
                }
            },
        }
    }

    /// `[[ ]]`. Its words are not split, and what `test` does with one or two of them is the same.
    fn judge(sh: *Shell, x: *const ast.Judge) Stop!bool {
        switch (x.*) {
            .not => |inner| return !try sh.judge(inner),
            .both => |two| return try sh.judge(two[0]) and try sh.judge(two[1]),
            .either => |two| return try sh.judge(two[0]) or try sh.judge(two[1]),
            .one => |one| {
                const word = try sh.single(one.word);
                if (eql(one.op, "-n")) return word.len != 0;
                if (eql(one.op, "-z")) return word.len == 0;
                return sh.tested(&.{ "test", one.op, word });
            },
            .two => |two| {
                const left = try sh.single(two.left);
                if (eql(two.op, "=~")) {
                    var e: Expansion = .{ .sh = sh, .split = false, .pattern = true, .regex = true };
                    try e.word(two.right);
                    const re = @import("regex.zig").compile(sh.a, e.now.items, .{
                        .extended = true,
                    }) catch |err| switch (err) {
                        error.OutOfMemory => return error.OutOfMemory,
                        else => return unsupported(sh, "the expression {s}", .{e.now.items}),
                    };
                    var caps: [32]?@import("regex.zig").Span = @splat(null);
                    return re.search(sh.a, left, 0, true, &caps) catch |err|
                        if (err == error.OutOfMemory)
                            error.OutOfMemory
                        else
                            unsupported(sh, "the expression {s}", .{e.now.items});
                }
                if (two.op[0] == '=' or two.op[0] == '!') {
                    return glob.match(try sh.pattern(two.right), left) == (two.op[0] == '=');
                }
                const right = try sh.single(two.right);
                if (two.op[0] == '<') return mem.lessThan(u8, left, right);
                if (two.op[0] == '>') return mem.lessThan(u8, right, left);
                if (eql(two.op, "-nt") or eql(two.op, "-ot") or eql(two.op, "-ef")) {
                    return sh.tested(&.{ "test", left, two.op, right });
                }
                const l = try math.value(sh, left);
                const r = try math.value(sh, right);
                return switch (std.meta.stringToEnum(enum { eq, ne, lt, le, gt, ge }, two.op[1..]).?) {
                    .eq => l == r,
                    .ne => l != r,
                    .lt => l < r,
                    .le => l <= r,
                    .gt => l > r,
                    .ge => l >= r,
                };
            },
        }
    }

    fn tested(sh: *Shell, words: []const S) Stop!bool {
        return try sh.applet(sh.programOf("test").?, words) == 0;
    }

    fn question(sh: *Shell, all: ast.List) Stop!bool {
        sh.asked += 1;
        defer sh.asked -= 1;
        try sh.list(all);
        return sh.status == 0;
    }

    /// One part of a loop's turn: `break` and `continue` end here, or go on to the loop around it.
    fn turn(sh: *Shell, all: ast.List, asks: bool) Stop!enum { go, stop } {
        if (asks) sh.asked += 1;
        defer if (asks) {
            sh.asked -= 1;
        };
        sh.list(all) catch |err| {
            if (err != error.Break and err != error.Continue) return err;
            sh.leave -= 1;
            if (sh.leave != 0 and sh.loops > 1) return err;
            sh.leave = 0;
            return if (err == error.Break) .stop else .go;
        };
        return .go;
    }

    fn move(from: c.fd_t, to: c.fd_t) void {
        if (from == to) {
            _ = c.fcntl(from, c.F.SETFD, @as(c_int, 0));
            return;
        }
        _ = c.dup2(from, to);
        _ = c.close(from);
    }

    /// False after a message, when a file cannot be opened.
    fn redirect(sh: *Shell, all: []const ast.Redirect, saved: ?*ArrayList(Saved)) Stop!bool {
        for (all) |r| {
            if (saved) |list_| {
                // Above what scripts name themselves.
                const copy = c.fcntl(r.fd, c.F.DUPFD_CLOEXEC, @as(c_int, 20));
                try list_.append(sh.a, .{ .fd = r.fd, .copy = if (copy < 0) null else copy });
            }
            if (r.kind == .here) {
                const body = try sh.single(Parser.here(r));
                const ends = sh.pipe();
                // A pipe holds this much for certain. More needs a process that writes it.
                if (body.len <= 4096) tool.put(ends[1], body) catch {} else {
                    const pid = try sh.fork();
                    if (pid == 0) {
                        _ = c.close(ends[0]);
                        tool.put(ends[1], body) catch {};
                        c._exit(0);
                    }
                    if (saved) |list_| {
                        list_.items[list_.items.len - 1].writer = pid;
                    } else {
                        try sh.background.append(keep, pid);
                    }
                }
                _ = c.close(ends[1]);
                move(ends[0], r.fd);
                continue;
            }
            const word = try sh.single(r.word);
            if (r.kind == .dup) {
                if (eql(word, "-")) {
                    _ = c.close(r.fd);
                    continue;
                }
                const from = fmt.parseInt(c.fd_t, word, 10) catch {
                    sh.say("{s}: bad file descriptor", .{word});
                    return false;
                };
                if (from != r.fd and c.dup2(from, r.fd) < 0) {
                    sh.say("{s}: bad file descriptor", .{word});
                    return false;
                }
                continue;
            }
            const flags: c.O = switch (r.kind) {
                .in => .{},
                .out => .{ .ACCMODE = .WRONLY, .CREAT = true, .TRUNC = true },
                .more => .{ .ACCMODE = .WRONLY, .CREAT = true, .APPEND = true },
                .both => .{ .ACCMODE = .RDWR, .CREAT = true },
                .dup, .here => unreachable,
            };
            // The sandbox lets nothing create there, and `O_CREAT` on it is asked for as such.
            const nowhere = eql(word, "/dev/null");
            const fd = tool.open(sh.a, word, if (nowhere) .{ .ACCMODE = flags.ACCMODE } else flags) orelse {
                sh.say("{s}: {s}", .{ word, tool.reason() });
                return false;
            };
            move(fd, r.fd);
        }
        return true;
    }

    fn restore(sh: *Shell, saved: *ArrayList(Saved)) void {
        _ = sh;
        while (saved.pop()) |s| {
            if (s.copy) |fd| {
                _ = c.dup2(fd, s.fd);
                _ = c.close(fd);
            } else _ = c.close(s.fd);
            if (s.writer) |pid| _ = wait(pid);
        }
    }

    fn simple(sh: *Shell, one: *const ast.Command, last: bool) Stop!void {
        const x = one.kind.simple;
        sh.substituted = false;
        const words = blk: {
            if (x.words.len != 0) {
                if (plain(x.words[0])) |first| {
                    if (eql(first, "export") or eql(first, "readonly") or eql(first, "local")) {
                        break :blk try sh.declared(x.words);
                    }
                }
            }
            break :blk try sh.fields(x.words);
        };
        if (words.len == 0) {
            var saved: ArrayList(Saved) = .empty;
            defer sh.restore(&saved);
            // `$?` still is the last command's here. Afterwards the status is that of the last substitution.
            for (x.assigns) |v| try sh.set(v.name, try sh.assigned(v));
            if (!sh.substituted) sh.status = 0;
            if (!try sh.redirect(one.redirects, &saved)) sh.status = 1;
            return sh.failed();
        }
        if (sh.options.trace) {
            var all: ArrayList(u8) = .empty;
            for (words, 0..) |w, i| {
                try all.appendSlice(sh.a, if (i == 0) "+ " else " ");
                try all.appendSlice(sh.a, w);
            }
            try all.append(sh.a, '\n');
            tool.put(2, all.items) catch {};
        }
        const name = words[0];
        if (eql(name, "exec")) {
            for (x.assigns) |v| try sh.set(v.name, try sh.assigned(v));
            if (!try sh.redirect(one.redirects, null)) {
                sh.status = 1;
                return error.Exit;
            }
            if (words.len == 1) {
                sh.status = 0;
                return;
            }
            sh.start(words[1..]);
        }
        var saved: ArrayList(Saved) = .empty;
        defer sh.restore(&saved);
        if (!try sh.redirect(one.redirects, &saved)) {
            sh.status = 1;
            return sh.failed();
        }
        if (x.assigns.len != 0) sh.assigners += 1;
        const by = sh.assigners;
        for (x.assigns) |v| {
            const value = try sh.assigned(v);
            var old = try sh.take(v.name);
            old.by = by;
            try sh.locals.append(keep, old);
            try sh.set(v.name, value);
            sh.vars.getPtr(v.name).?.exported = true;
        }
        const special = for ([_]S{
            ":",     ".",        "eval", "export", "readonly", "set", "shift", "unset", "return",
            "break", "continue", "exit", "trap",
        }) |w| {
            if (eql(w, name)) break true;
        } else sh.functions.contains(name) and (sh.calls == 0 or sh.hasLocals());
        defer if (x.assigns.len != 0) {
            var i = sh.locals.items.len;
            while (i > 0) {
                i -= 1;
                if (sh.locals.items[i].by == by) sh.shown(sh.locals.orderedRemove(i), !special or sh.bash);
            }
        };
        if (last and sh.traps.count() == 0 and !sh.functions.contains(name)) {
            for (builtins) |b| {
                if (eql(b[0], name)) break;
            } else sh.start(words);
        }
        try sh.call(words, false);
        // What the last command in a group or function said already went through here.
        return sh.failed();
    }

    fn assigned(sh: *Shell, v: ast.Assign) Stop!S {
        const value = try sh.single(v.value);
        return if (v.more) mem.concat(sh.a, u8, &.{ sh.get(v.name) orelse "", value }) else value;
    }

    /// The `sh` of macOS keeps an assignment before a function also in a function that has a `local`.
    fn hasLocals(sh: *Shell) bool {
        for (sh.locals.items[sh.frame..]) |k| if (k.by == 0) return true;
        return false;
    }

    fn shown(sh: *Shell, k: Kept, again: bool) void {
        if (again) return sh.back(k);
        if (k.old) |v| sh.bury(v.value) catch sh.finish(error.OutOfMemory);
    }

    fn back(sh: *Shell, k: Kept) void {
        if (k.old) |old| {
            const v = sh.slot(k.name) catch return sh.finish(error.OutOfMemory);
            sh.bury(v.value) catch return sh.finish(error.OutOfMemory);
            v.* = old;
        } else sh.forget(k.name) catch sh.finish(error.OutOfMemory);
    }

    fn plain(w: ast.Word) ?S {
        return if (w.len == 1 and w[0].kind == .text) w[0].kind.text else null;
    }

    fn call(sh: *Shell, words: []const S, no_function: bool) Stop!void {
        const name = words[0];
        if (!no_function) {
            if (sh.functions.get(name)) |f| {
                const args = sh.args;
                const given = sh.given;
                const frame = sh.frame;
                sh.frame = sh.locals.items.len;
                const loops = sh.loops;
                sh.args = words[1..];
                sh.given = &.{};
                sh.calls += 1;
                sh.loops = 0;
                defer {
                    sh.dropArgs() catch sh.finish(error.OutOfMemory);
                    sh.given = given;
                    sh.args = args;
                    sh.calls -= 1;
                    sh.loops = loops;
                    while (sh.locals.items.len > sh.frame) sh.back(sh.locals.pop().?);
                    sh.frame = frame;
                }
                sh.command(f.body) catch |err| if (err != error.Return) return err;
                return;
            }
        }
        for (builtins) |b| {
            if (eql(b[0], name)) {
                sh.status = try b[1](sh, words[1..]);
                return;
            }
        }
        if (sh.programOf(name)) |p| {
            sh.status = try sh.applet(p, words);
            return;
        }
        const pid = try sh.fork();
        if (pid == 0) sh.start(words);
        sh.status = wait(pid);
    }

    /// A program of the base set by its name, also where the system keeps it.
    fn programOf(_: *Shell, name: S) ?programs.Program {
        const last = ours(name) orelse return null;
        for (programs.all) |p| if (eql(p.name, last)) return p;
        return null;
    }

    fn ours(name: S) ?S {
        for ([_]S{ "/bin/", "/usr/bin/" }) |dir| if (mem.startsWith(u8, name, dir)) return name[dir.len..];
        return if (mem.findScalar(u8, name, '/') == null) name else null;
    }

    fn applet(sh: *Shell, p: programs.Program, words: []const S) Stop!u8 {
        var arena = heap.ArenaAllocator.init(keep);
        defer arena.deinit();
        const env = try sh.environment(arena.allocator());
        var t: tool.Tool = .{
            .a = arena.allocator(),
            .name = p.name,
            .args = words[1..],
            .env = &env,
            .shell = nested,
        };
        // A script asks for it to learn whether it has GNU's program. As with the others of macOS it has not.
        const options = for ([_]S{ "[", "echo", "expr", "false", "make", "printf", "test", "true" }) |name| {
            if (eql(p.name, name)) break false;
        } else true;
        if (options and t.args.len == 1 and (eql(t.args[0], "--version") or eql(t.args[0], "--help"))) {
            t.say("illegal option -- -", .{});
            return 1;
        }
        const code = p.run(&t) catch |err| switch (err) {
            error.Unsupported => sh.refuse(t.why),
            error.OutOfMemory => return error.OutOfMemory,
            error.Usage => blk: {
                t.say("wrong usage", .{});
                break :blk 2;
            },
            error.WriteFailed => 1,
            else => blk: {
                t.say("{s}", .{@errorName(err)});
                break :blk 2;
            },
        };
        t.out.flush() catch return if (code == 0) 1 else code;
        return code;
    }

    fn find(sh: *Shell, name: S) ?S {
        if (mem.findScalar(u8, name, '/') != null) {
            return if (ours(name) != null and sh.programOf(name) != null)
                name
            else if (runs(sh.a, name))
                name
            else
                null;
        }
        var dirs = mem.splitScalar(u8, sh.get("PATH") orelse "", ':');
        while (dirs.next()) |dir| {
            const file = tool.join(sh.a, if (dir.len == 0) "." else dir, name) catch return null;
            if (runs(sh.a, file)) return file;
        }
        return null;
    }

    fn runs(a: tool.A, file: S) bool {
        const s = tool.stat(a, file) orelse return false;
        return s.kind == .file and s.mode & 0o111 != 0;
    }

    /// Becomes the program. Only a fork of the shell calls it, or `exec`.
    fn start(sh: *Shell, words: []const S) noreturn {
        sh.finish(sh.become(words));
        c._exit(sh.status);
    }

    fn become(sh: *Shell, words: []const S) Stop!void {
        const name = words[0];
        if (sh.programOf(name)) |p| {
            sh.status = try sh.applet(p, words);
            return;
        }
        if (ours(name)) |n| {
            if (eql(n, "sh")) {
                sh.status = run(sh.a, words, &try sh.environment(sh.a), sh.refuse);
                return;
            }
        }
        if (ours(name)) |n| if (eql(n, "env")) return sh.withEnv(words[1..]);
        const file = sh.find(name) orelse {
            const there = mem.findScalar(u8, name, '/') != null and tool.stat(sh.a, name) != null;
            sh.say("{s}: {s}", .{
                name,
                if (there)
                    "Permission denied"
                else if (mem.findScalar(u8, name, '/') != null)
                    "No such file or directory"
                else
                    "command not found",
            });
            sh.status = if (there) 126 else 127;
            return;
        };
        var first: [256]u8 = undefined;
        var n: usize = 0;
        if (tool.open(sh.a, file, .{})) |fd| {
            n = @intCast(@max(0, c.read(fd, &first, first.len)));
            _ = c.close(fd);
        }
        const env = try sh.environment(sh.a);
        const line = mem.sliceTo(first[0..n], '\n');
        if (mem.startsWith(u8, line, "#!")) {
            var it = mem.tokenizeAny(u8, line[2..], " \t\r");
            var with = std.fs.path.basenamePosix(it.next() orelse "sh");
            if (eql(with, "env")) with = it.next() orelse "sh";
            if (!eql(with, "sh") and !eql(with, "dash") and !eql(with, "bash")) {
                sh.say("{s}: {s}: command not found", .{ name, with });
                sh.status = 127;
                return;
            }
            var all: ArrayList(S) = .empty;
            try all.append(sh.a, "sh");
            while (it.next()) |w| try all.append(sh.a, w);
            try all.append(sh.a, file);
            try all.appendSlice(sh.a, words[1..]);
            sh.status = run(sh.a, all.items, &env, sh.refuse);
            return;
        }
        const argv = try sh.a.allocSentinel(?[*:0]const u8, words.len, null);
        for (argv, words) |*to, w| to.* = tool.z(sh.a, w);
        const envp = try sh.a.allocSentinel(?[*:0]const u8, env.count(), null);
        for (envp, env.keys(), env.values()) |*to, k, v| {
            to.* = tool.z(sh.a, try fmt.allocPrint(sh.a, "{s}={s}", .{ k, v }));
        }
        _ = c.execve(tool.z(sh.a, file), argv, envp);
        // A text file without `#!` is a script of the shell.
        if (tool.errno() == .NOEXEC) {
            sh.status = run(sh.a, try mem.concat(sh.a, S, &.{ &.{ "sh", file }, words[1..] }), &env, sh.refuse);
            return;
        }
        sh.say("{s}: {s}", .{ name, tool.reason() });
        sh.status = 126;
    }

    fn withEnv(sh: *Shell, words: []const S) Stop!void {
        var i: usize = 0;
        while (i < words.len) : (i += 1) {
            const w = words[i];
            if (eql(w, "-i") or eql(w, "-")) {
                for (sh.vars.values()) |*v| v.exported = false;
            } else if (eql(w, "-u") and i + 1 < words.len) {
                i += 1;
                try sh.forget(words[i]);
            } else if (mem.findScalar(u8, w, '=')) |at| {
                try sh.put(w[0..at], w[at + 1 ..], true);
            } else break;
        }
        if (i < words.len) {
            if (words[i].len != 0 and words[i][0] == '-') {
                sh.why = try fmt.allocPrint(keep, "env {s}", .{words[i]});
                return error.Unsupported;
            }
            return sh.become(words[i..]);
        }
        const env = try sh.environment(sh.a);
        for (env.keys(), env.values()) |k, v| try tool.put(1, try fmt.allocPrint(sh.a, "{s}={s}\n", .{ k, v }));
        sh.status = 0;
    }

    // -- expansion

    const Expansion = struct {
        sh: *Shell,
        /// Whether an unquoted result makes several words.
        split: bool,
        /// Whether a backslash that a variable holds takes the meaning of the byte after it.
        pattern: bool = false,
        /// The pattern is one of `=~`, so quoted text hides other bytes.
        regex: bool = false,
        done: ArrayList(S) = .empty,
        now: ArrayList(u8) = .empty,
        open: bool = false,
        /// A blank ended the last word, and a delimiter after it belongs to the same end.
        blank: bool = false,

        fn end(x: *Expansion) Stop!void {
            try x.done.append(x.sh.a, x.now.items);
            x.now = .empty;
            x.open = false;
        }

        fn quoted(x: *Expansion, bytes: S) Stop!void {
            for (bytes) |b| {
                if (mem.findScalar(u8, if (x.regex) "*?[]\\^$.(){}+|" else "*?[]\\-!^", b) != null) {
                    try x.now.append(x.sh.a, '\\');
                }
                try x.now.append(x.sh.a, b);
            }
            x.open = true;
            x.blank = false;
        }

        fn result(x: *Expansion, bytes: S) Stop!void {
            if (x.pattern) {
                try x.now.appendSlice(x.sh.a, bytes);
                x.open = true;
                return;
            }
            if (!x.split) return x.quoted(bytes);
            const ifs = x.sh.get(separators_name) orelse " \t\n";
            for (bytes) |b| {
                if (mem.findScalar(u8, ifs, b) == null) {
                    if (b == '\\') try x.now.append(x.sh.a, '\\');
                    try x.now.append(x.sh.a, b);
                    x.open = true;
                    x.blank = false;
                } else if (b == ' ' or b == '\t' or b == '\n') {
                    if (x.open) {
                        try x.end();
                        x.blank = true;
                    }
                } else if (x.blank and !x.open) x.blank = false else try x.end();
            }
        }

        fn word(x: *Expansion, w: ast.Word) Stop!void {
            for (w, 0..) |p, i| try x.part(p, i == 0);
        }

        fn part(x: *Expansion, p: ast.Part, first: bool) Stop!void {
            const sh = x.sh;
            switch (p.kind) {
                .text => |bytes| if (p.quoted) try x.quoted(bytes) else {
                    var rest = bytes;
                    if (first and x.now.items.len == 0 and bytes[0] == '~' and (bytes.len == 1 or bytes[1] == '/')) {
                        if (sh.get("HOME")) |home| {
                            try x.quoted(home);
                            rest = rest[1..];
                        }
                    }
                    try x.now.appendSlice(sh.a, rest);
                    x.open = true;
                    x.blank = false;
                },
                .command => |all| try x.either(p.quoted, try sh.output(all)),
                .math => |w| {
                    const n = try math.value(sh, try sh.single(w));
                    try x.either(p.quoted, try fmt.allocPrint(sh.a, "{d}", .{n}));
                },
                .param => |q| try x.param(q, p.quoted),
            }
        }

        fn either(x: *Expansion, is: bool, bytes: S) Stop!void {
            if (is) try x.quoted(bytes) else try x.result(bytes);
        }

        fn param(x: *Expansion, given: ast.Param, is: bool) Stop!void {
            const sh = x.sh;
            var p = given;
            if (p.named) {
                p.name = sh.get(p.name) orelse "";
                if (p.name.len == 0) return x.either(is, "");
                for (p.name, 0..) |b, i| {
                    if (!ast.isName(b) and !ascii.isDigit(b) or i == 0 and ascii.isDigit(b)) {
                        return unsupported(sh, "`${{!name}}` for `{s}`", .{p.name});
                    }
                }
            }
            const all = p.name[0] == '@' or p.name[0] == '*';
            var value = if (all) (if (sh.args.len == 0) null else try sh.joined()) else sh.get(p.name);
            if (p.colon and value != null and value.?.len == 0) value = null;
            switch (p.op) {
                .none => {},
                .length => {
                    const n = if (all) sh.args.len else if (value) |v| v.len else 0;
                    return x.either(is, try fmt.allocPrint(sh.a, "{d}", .{n}));
                },
                .otherwise => if (value == null) return x.defaults(p.word, is),
                .instead => return if (value != null) x.defaults(p.word, is) else if (is) x.quoted(""),
                .assign => if (value == null) {
                    if (!ast.isName(p.name[0])) return error.Usage;
                    value = try sh.single(p.word);
                    try sh.set(p.name, value.?);
                },
                .demand => if (value == null) {
                    const why = try sh.single(p.word);
                    sh.say("{s}: {s}", .{ p.name, if (why.len == 0) "parameter null or not set" else why });
                    sh.status = 1;
                    return error.Exit;
                },
                .head, .heads, .tail, .tails => {
                    const from = value orelse "";
                    const cut = try sh.pattern(p.word);
                    return x.either(is, trimmed(from, cut, p.op));
                },
                .swap, .swap_all, .swap_start, .swap_end => {
                    if (all) return unsupported(sh, "`${{{s}/a/b}}`", .{p.name});
                    return x.either(
                        is,
                        try swapped(
                            sh.a,
                            value orelse "",
                            try sh.pattern(p.word),
                            if (p.second) |w| try sh.single(w) else "",
                            p.op,
                        ),
                    );
                },
                .slice => {
                    if (all) return unsupported(sh, "`${{{s}:1}}`", .{p.name});
                    const from = value orelse "";
                    const n: i64 = @intCast(from.len);
                    var at = try math.value(sh, try sh.single(p.word));
                    if (at < 0) at += n;
                    if (at < 0 or at > n) return x.either(is, "");
                    const count = if (p.second) |w| try math.value(sh, try sh.single(w)) else n;
                    if (count < 0) return unsupported(sh, "a length below 0 in `${{{s}:a:b}}`", .{p.name});
                    return x.either(is, from[@intCast(at)..][0..@intCast(@min(count, n - at))]);
                },
            }
            if (all) {
                if (x.split and (p.name[0] == '@' or !is)) {
                    for (sh.args, 0..) |arg, i| {
                        if (i != 0) if (x.open or is) try x.end();
                        try x.either(is, arg);
                    }
                    return;
                }
                return if (value) |v| x.either(is, v) else if (is and p.name[0] == '*') x.quoted("");
            }
            if (value == null and sh.options.unset) {
                sh.say("{s}: unbound variable", .{p.name});
                sh.status = 1;
                return error.Exit;
            }
            try x.either(is, value orelse "");
        }

        /// The word after `-` or `+`. What it holds unquoted is split as a result is.
        fn defaults(x: *Expansion, w: ast.Word, is: bool) Stop!void {
            if (w.len == 0 and is) return x.quoted("");
            for (w, 0..) |p, i| if (p.kind == .text and !p.quoted) try x.result(p.kind.text) else try x.part(p, i == 0);
        }

        /// The longest match from the left each time.
        fn swapped(a: tool.A, from: S, cut: S, to: S, op: ast.Op) Stop!S {
            var out: ArrayList(u8) = .empty;
            var i: usize = 0;
            while (i < from.len) {
                const stop: ?usize = blk: {
                    if (cut.len == 0) break :blk null;
                    if (op == .swap_end) break :blk if (glob.match(cut, from[i..])) from.len else null;
                    var stop = from.len;
                    while (stop > i) : (stop -= 1) if (glob.match(cut, from[i..stop])) break :blk stop;
                    break :blk null;
                };
                if (stop) |at| {
                    try out.appendSlice(a, to);
                    i = at;
                    if (op == .swap_all) continue;
                    break;
                }
                if (op == .swap_start) break;
                try out.append(a, from[i]);
                i += 1;
            }
            try out.appendSlice(a, from[i..]);
            return out.items;
        }

        fn trimmed(from: S, cut: S, op: ast.Op) S {
            const n = from.len;
            for (0..n + 1) |i| switch (op) {
                .head => if (glob.match(cut, from[0..i])) return from[i..],
                .heads => if (glob.match(cut, from[0 .. n - i])) return from[n - i ..],
                .tail => if (glob.match(cut, from[n - i ..])) return from[0 .. n - i],
                .tails => if (glob.match(cut, from[i..])) return from[0..i],
                else => unreachable,
            };
            return from;
        }
    };

    fn joined(sh: *Shell) Stop!S {
        const ifs = sh.get(separators_name) orelse " ";
        return mem.join(sh.a, if (ifs.len == 0) "" else ifs[0..1], sh.args);
    }

    fn fields(sh: *Shell, words: []const ast.Word) Stop![]const S {
        var out: ArrayList(S) = .empty;
        for (words) |w| {
            var x: Expansion = .{ .sh = sh, .split = true };
            try x.word(w);
            if (x.open) try x.end();
            for (x.done.items) |field| {
                if (!sh.options.no_files and glob.special(field)) {
                    const names = try glob.files(sh.a, field);
                    if (names.len != 0) {
                        try out.appendSlice(sh.a, names);
                        continue;
                    }
                }
                try out.append(sh.a, try glob.unquote(sh.a, field));
            }
        }
        return out.items;
    }

    /// The words of `export` and its like: `a=$b` is one word there.
    fn declared(sh: *Shell, words: []const ast.Word) Stop![]const S {
        var out: ArrayList(S) = .empty;
        for (words) |w| {
            const assigns = w.len != 0 and
                w[0].kind == .text and
                !w[0].quoted and
                mem.findScalar(u8, w[0].kind.text, '=') != null;
            if (assigns) try out.append(sh.a, try sh.single(w)) else try out.appendSlice(sh.a, try sh.fields(&.{w}));
        }
        return out.items;
    }

    fn single(sh: *Shell, w: ast.Word) Stop!S {
        var x: Expansion = .{ .sh = sh, .split = false };
        try x.word(w);
        return glob.unquote(sh.a, x.now.items);
    }

    fn pattern(sh: *Shell, w: ast.Word) Stop!S {
        var x: Expansion = .{ .sh = sh, .split = false, .pattern = true };
        try x.word(w);
        return x.now.items;
    }

    fn output(sh: *Shell, all: ast.List) Stop!S {
        if (all.len == 0) return "";
        // `$(<file)`
        if (all.len == 1 and all[0].rest.len == 0 and all[0].first.commands.len == 1) {
            const one = all[0].first.commands[0];
            if (one.kind == .simple and
                one.kind.simple.words.len + one.kind.simple.assigns.len == 0 and
                one.redirects.len == 1 and
                one.redirects[0].kind == .in and
                one.redirects[0].fd == 0)
            {
                sh.substituted = true;
                const file = try sh.single(one.redirects[0].word);
                const fd = tool.open(sh.a, file, .{}) orelse {
                    sh.say("{s}: {s}", .{ file, tool.reason() });
                    sh.status = 1;
                    return "";
                };
                defer _ = c.close(fd);
                sh.status = 0;
                return mem.trimEnd(
                    u8,
                    tool.slurp(sh.a, fd) catch |err| if (err == error.OutOfMemory) return error.OutOfMemory else "",
                    "\n",
                );
            }
        }
        const ends = sh.pipe();
        const pid = try sh.fork();
        if (pid == 0) {
            _ = c.close(ends[0]);
            move(ends[1], 1);
            sh.last = true;
            sh.leaveChild(sh.list(all));
        }
        _ = c.close(ends[1]);
        const got = tool.slurp(sh.a, ends[0]) catch |err|
            if (err == error.OutOfMemory) return error.OutOfMemory else "";
        _ = c.close(ends[0]);
        sh.status = wait(pid);
        sh.substituted = true;
        return mem.trimEnd(u8, got, "\n");
    }
};

pub fn wait(pid: c.pid_t) u8 {
    var status: c_int = 0;
    while (c.waitpid(pid, &status, 0) < 0) if (tool.errno() != .INTR) return 127;
    const s: u32 = @bitCast(status);
    return if (s & 0x7f == 0) @truncate(s >> 8) else @truncate(128 + (s & 0x7f));
}

/// `sh` itself: its options, then `-c text`, a file, or the standard input.
pub fn run(a: tool.A, words: []const S, env: *const tool.Env, refuse: *const fn (S) noreturn) u8 {
    var sh = Shell.init(a, env) catch refuse("so much in memory");
    sh.refuse = refuse;
    sh.bash = eql(std.fs.path.basenamePosix(words[0]), "bash");
    if (sh.bash) {
        sh.name = "bash";
        // The version that macOS has, and a user that is not root.
        for ([_][2]S{
            .{ "BASH_VERSION", "3.2.57(1)-release" }, .{ "BASH", "/bin/bash" },
            .{ "UID", "501" },                        .{ "EUID", "501" },
        }) |v| {
            sh.set(v[0], v[1]) catch refuse("so much in memory");
        }
    }
    var i: usize = 1;
    var line = false;
    while (i < words.len and words[i].len > 1 and (words[i][0] == '-' or words[i][0] == '+')) : (i += 1) {
        if (eql(words[i], "--")) {
            i += 1;
            break;
        }
        for (words[i][1..]) |x| {
            if (x == 'c') {
                line = true;
            } else if (x != 's' and x != 'i' and x != 'l' and !option(&sh, x, words[i][0] == '-')) {
                refuse(fmt.allocPrint(a, "sh {s}", .{words[i]}) catch "sh with that option");
            }
        }
    }
    var script: S = "";
    if (line) {
        if (i == words.len) return 2;
        script = words[i];
        i += 1;
        if (i < words.len) {
            sh.name = words[i];
            i += 1;
        }
    } else if (i < words.len) {
        sh.name = words[i];
        const fd = tool.open(a, words[i], .{}) orelse {
            tool.put(2, fmt.allocPrint(a, "sh: {s}: {s}\n", .{ words[i], tool.reason() }) catch return 127) catch {};
            return 127;
        };
        script = tool.slurp(a, fd) catch return 126;
        _ = c.close(fd);
        i += 1;
    } else script = tool.slurp(a, 0) catch return 126;
    sh.args = words[i..];
    return sh.whole(script);
}

/// What `system` of awk and the rules of make use.
pub fn nested(t: *tool.Tool, line: S, gives: ?S, wants: ?*S) tool.Error!u8 {
    var in: [2]c.fd_t = undefined;
    var out: [2]c.fd_t = undefined;
    t.out.flush() catch {};
    if (gives != null and c.pipe(&in) != 0 or wants != null and c.pipe(&out) != 0) {
        return t.unsupported("so many open files", .{});
    }
    const pid = c.fork();
    if (pid < 0) return t.unsupported("so many processes at once", .{});
    if (pid == 0) {
        if (gives != null) {
            _ = c.close(in[1]);
            Shell.move(in[0], 0);
        }
        if (wants != null) {
            _ = c.close(out[0]);
            Shell.move(out[1], 1);
        }
        c._exit(run(t.a, &.{ "sh", "-c", line }, t.env, @import("refuse.zig").now));
    }
    if (gives) |body| {
        _ = c.close(in[0]);
        tool.put(in[1], body) catch {};
        _ = c.close(in[1]);
    }
    if (wants) |to| {
        _ = c.close(out[1]);
        to.* = tool.slurp(t.a, out[0]) catch |err| if (err == error.OutOfMemory) return error.OutOfMemory else "";
        _ = c.close(out[0]);
    }
    return wait(pid);
}

fn option(sh: *Shell, x: u8, on: bool) bool {
    switch (x) {
        'e' => sh.options.exit = on,
        'u' => sh.options.unset = on,
        'x' => sh.options.trace = on,
        'f' => sh.options.no_files = on,
        'n' => sh.options.no_run = on,
        'a' => sh.options.all = on,
        'h', 'v', 'b', 'm', 'C' => {},
        else => return false,
    }
    return true;
}

// -- what the shell does itself

const builtins = [_]struct { S, *const fn (*Shell, []const S) Stop!u8 }{
    .{ ":", nothing },       .{ "declare", declare_ },  .{ "source", dot },      .{ ".", dot },
    .{ "break", leaveLoop }, .{ "continue", nextTurn }, .{ "cd", cd },           .{ "command", command_ },
    .{ "echo", echo },       .{ "eval", eval },         .{ "exit", exit },       .{ "export", export_ },
    .{ "getopts", getopts }, .{ "hash", hash },         .{ "kill", kill },       .{ "local", local },
    .{ "read", read },       .{ "readonly", fix },      .{ "return", return_ },  .{ "set", set_ },
    .{ "shift", shift },     .{ "times", nothing },     .{ "trap", trap },       .{ "type", type_ },
    .{ "ulimit", ulimit },   .{ "umask", umask },       .{ "unalias", nothing }, .{ "unset", unset },
    .{ "wait", wait_ },      .{ "alias", aliases },     .{ "pwd", pwd },
};

fn nothing(_: *Shell, _: []const S) Stop!u8 {
    return 0;
}

fn unsupported(sh: *Shell, comptime how: S, args: anytype) Stop {
    sh.why = fmt.allocPrint(keep, how, args) catch return error.OutOfMemory;
    return error.Unsupported;
}

fn aliases(sh: *Shell, args: []const S) Stop!u8 {
    return if (args.len == 0) 0 else unsupported(sh, "alias", .{});
}

fn dot(sh: *Shell, args: []const S) Stop!u8 {
    if (args.len == 0) return 2;
    const file = if (mem.findScalar(u8, args[0], '/') != null) args[0] else sh.find(args[0]) orelse args[0];
    const fd = tool.open(sh.a, file, .{}) orelse {
        sh.say("{s}: {s}", .{ args[0], tool.reason() });
        sh.status = 1;
        return error.Exit;
    };
    const script = tool.slurp(sh.a, fd) catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else 1;
    _ = c.close(fd);
    const line = sh.line;
    defer sh.line = line;
    sh.status = 0;
    sh.source(script) catch |err| if (err != error.Return) return err;
    return sh.status;
}

fn eval(sh: *Shell, args: []const S) Stop!u8 {
    sh.status = 0;
    const line = sh.line;
    defer sh.line = line;
    try sh.source(try mem.join(sh.a, " ", args));
    return sh.status;
}

fn amount(sh: *Shell, args: []const S, usual: usize) Stop!usize {
    if (args.len == 0) return usual;
    return fmt.parseInt(usize, args[0], 10) catch {
        sh.say("{s}: numeric argument required", .{args[0]});
        sh.status = 2;
        return error.Exit;
    };
}

fn leaveLoop(sh: *Shell, args: []const S) Stop!u8 {
    return loopControl(sh, args, error.Break);
}

fn nextTurn(sh: *Shell, args: []const S) Stop!u8 {
    return loopControl(sh, args, error.Continue);
}

fn loopControl(sh: *Shell, args: []const S, action: error{ Break, Continue }) Stop!u8 {
    if (sh.loops == 0) return 0;
    sh.leave = @min(try amount(sh, args, 1), sh.loops);
    sh.status = 0;
    return action;
}

fn exit(sh: *Shell, args: []const S) Stop!u8 {
    sh.status = @truncate(try amount(sh, args, sh.status));
    return error.Exit;
}

fn return_(sh: *Shell, args: []const S) Stop!u8 {
    sh.status = @truncate(try amount(sh, args, sh.status));
    return error.Return;
}

fn cd(sh: *Shell, args: []const S) Stop!u8 {
    var rest = args;
    while (rest.len != 0 and (eql(rest[0], "-P") or eql(rest[0], "-L") or eql(rest[0], "--"))) rest = rest[1..];
    var to = if (rest.len == 0) sh.get("HOME") orelse return 1 else rest[0];
    const shows = eql(to, "-");
    if (shows) to = sh.get("OLDPWD") orelse return 1;
    const old = try here(sh);
    if (to.len != 0 and c.chdir(tool.z(sh.a, to)) != 0) {
        sh.say("cd: {s}: {s}", .{ to, tool.reason() });
        return 1;
    }
    try sh.set("OLDPWD", old);
    const now = try here(sh);
    try sh.set(working_folder, now);
    if (shows) try tool.put(1, try fmt.allocPrint(sh.a, "{s}\n", .{now}));
    return 0;
}

fn here(sh: *Shell) Stop!S {
    return try directory(sh.a) orelse sh.get(working_folder) orelse "";
}

fn directory(a: tool.A) error{OutOfMemory}!?S {
    var buffer: [4096]u8 = undefined;
    const p = c.getcwd(&buffer, buffer.len) orelse return null;
    return try a.dupe(u8, mem.span(@as([*:0]u8, @ptrCast(p))));
}

/// Programs are looked up anew each time, so only the question whether there is one is left of it.
fn hash(sh: *Shell, args: []const S) Stop!u8 {
    var code: u8 = 0;
    for (args) |name| {
        if (!eql(name, "-r") and where(sh, name) == null) {
            sh.say("hash: {s}: not found", .{name});
            code = 1;
        }
    }
    return code;
}

fn pwd(sh: *Shell, _: []const S) Stop!u8 {
    try tool.put(1, try fmt.allocPrint(sh.a, "{s}\n", .{try here(sh)}));
    return 0;
}

fn where(sh: *Shell, name: S) ?S {
    if (sh.functions.contains(name)) return name;
    for (builtins) |b| if (eql(b[0], name)) return name;
    if (sh.find(name)) |file| return file;
    return if (sh.programOf(name) != null or eql(name, "sh")) name else null;
}

/// Only `-f`, which writes a function so that the shell can read it back.
fn declare_(sh: *Shell, args: []const S) Stop!u8 {
    if (args.len < 2 or !eql(args[0], "-f")) return unsupported(sh, "declare {s}", .{try mem.join(sh.a, " ", args)});
    var code: u8 = 0;
    for (args[1..]) |name| {
        if (sh.functions.get(name)) |f| {
            try tool.put(1, try fmt.allocPrint(sh.a, "{s} () \n{s}\n", .{ name, f.text }));
        } else {
            code = 1;
        }
    }
    return code;
}

fn command_(sh: *Shell, args: []const S) Stop!u8 {
    if (args.len == 0) return 0;
    if (eql(args[0], "-v") or eql(args[0], "-V")) {
        for (args[1..]) |name| try tool.put(1, try fmt.allocPrint(sh.a, "{s}\n", .{where(sh, name) orelse return 1}));
        return 0;
    }
    const rest = if (eql(args[0], "-p") or eql(args[0], "--")) args[1..] else args;
    if (rest.len != 0) try sh.call(rest, true);
    return sh.status;
}

fn type_(sh: *Shell, args: []const S) Stop!u8 {
    var code: u8 = 0;
    for (args) |name| {
        if (where(sh, name)) |file| {
            try tool.put(1, try fmt.allocPrint(sh.a, "{s} is {s}\n", .{ name, file }));
        } else {
            sh.say("type: {s}: not found", .{name});
            code = 1;
        }
    }
    return code;
}

/// As the `echo` of every `sh`: the escapes count. For bash only `-e` makes them.
fn echo(sh: *Shell, args: []const S) Stop!u8 {
    var arena = heap.ArenaAllocator.init(keep);
    defer arena.deinit();
    const a = arena.allocator();
    var end = true;
    var escapes = !sh.bash;
    var skip: usize = 0;
    while (skip < args.len) : (skip += 1) {
        const w = args[skip];
        if (!sh.bash) {
            if (skip != 0 or !eql(w, "-n")) break;
        } else if (w.len < 2 or w[0] != '-' or mem.findNone(u8, w[1..], "neE") != null) break;
        for (w[1..]) |x| switch (x) {
            'n' => end = false,
            else => escapes = x == 'e',
        };
    }
    var ended = false;
    var out: ArrayList(u8) = .empty;
    for (args[skip..], 0..) |arg, i| {
        if (i != 0) try out.append(a, ' ');
        try out.appendSlice(a, if (escapes) try text.escapes(a, arg, &ended) else arg);
        if (ended) break;
    }
    if (end and !ended) try out.append(a, '\n');
    tool.put(1, out.items) catch {
        sh.say("echo: write error", .{});
        return 1;
    };
    return 0;
}

fn declare(sh: *Shell, args: []const S, comptime field: S) Stop!u8 {
    var rest = args;
    if (rest.len == 0 or eql(rest[0], "-p")) {
        for (sh.vars.keys(), sh.vars.values()) |k, v| {
            if (@field(v, field)) {
                const line = if (v.value) |value|
                    try fmt.allocPrint(sh.a, "export {s}={s}\n", .{ k, try quoted(sh, value) })
                else
                    try fmt.allocPrint(sh.a, "export {s}\n", .{k});
                try tool.put(1, line);
            }
        }
        return 0;
    }
    if (eql(rest[0], "--")) rest = rest[1..];
    if (rest.len != 0 and rest[0].len != 0 and rest[0][0] == '-') return unsupported(sh, "export {s}", .{rest[0]});
    for (rest) |arg| {
        const at = mem.findScalar(u8, arg, '=');
        const name = arg[0 .. at orelse arg.len];
        if (name.len == 0 or !ast.isName(name[0])) {
            sh.say("{s}: not a valid identifier", .{arg});
            return 1;
        }
        if (at) |i| try sh.set(name, arg[i + 1 ..]);
        @field(try sh.slot(name), field) = true;
    }
    return 0;
}

fn export_(sh: *Shell, args: []const S) Stop!u8 {
    return declare(sh, args, "exported");
}

fn fix(sh: *Shell, args: []const S) Stop!u8 {
    return declare(sh, args, "fixed");
}

fn local(sh: *Shell, args: []const S) Stop!u8 {
    if (sh.calls == 0) {
        sh.say("local: can only be used in a function", .{});
        return 1;
    }
    for (args) |arg| {
        const at = mem.findScalar(u8, arg, '=');
        const name = arg[0 .. at orelse arg.len];
        if (name.len == 0 or name[0] == '-') return unsupported(sh, "local {s}", .{arg});
        const old = try sh.take(name);
        try sh.locals.append(keep, old);
        try sh.put(name, if (at) |i| arg[i + 1 ..] else null, if (old.old) |v| v.exported else false);
    }
    return 0;
}

/// In the words that a shell reads back.
fn quoted(sh: *Shell, value: S) Stop!S {
    return fmt.allocPrint(sh.a, "'{s}'", .{try mem.replaceOwned(u8, sh.a, value, "'", "'\\''")});
}

fn set_(sh: *Shell, args: []const S) Stop!u8 {
    if (args.len == 0) {
        // Sorted, as `sed` programs over it expect.
        const names = try sh.a.dupe(S, sh.vars.keys());
        mem.sortUnstable(S, names, {}, tool.less);
        for (names) |k| {
            if (sh.vars.get(k).?.value) |v| {
                try tool.put(1, try fmt.allocPrint(sh.a, "{s}={s}\n", .{ k, try quoted(sh, v) }));
            }
        }
        return 0;
    }
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const w = args[i];
        if (eql(w, "--")) {
            try sh.setArgs(args[i + 1 ..]);
            return 0;
        }
        if (w.len < 2 or (w[0] != '-' and w[0] != '+')) break;
        if (w[1] == 'o') {
            if (i + 1 == args.len) return 0;
            i += 1;
            const names = [_]struct { S, u8 }{
                .{ "errexit", 'e' }, .{ "nounset", 'u' },   .{ "xtrace", 'x' }, .{ "noglob", 'f' },
                .{ "noexec", 'n' },  .{ "allexport", 'a' }, .{ "posix", 'h' },
            };
            for (names) |n| {
                if (eql(n[0], args[i])) {
                    _ = option(sh, n[1], w[0] == '-');
                    break;
                }
            } else {
                // `pipefail` would change what a script finds.
                sh.say("set: {s}: invalid option name", .{args[i]});
                sh.status = 2;
                return error.Exit;
            }
            continue;
        }
        for (w[1..]) |x| if (!option(sh, x, w[0] == '-')) return unsupported(sh, "set {s}", .{w});
    }
    if (i < args.len) try sh.setArgs(args[i..]);
    return 0;
}

fn shift(sh: *Shell, args: []const S) Stop!u8 {
    const n = try amount(sh, args, 1);
    if (n > sh.args.len) return 1;
    sh.args = sh.args[n..];
    return 0;
}

fn trap(sh: *Shell, args: []const S) Stop!u8 {
    var rest = args;
    if (rest.len != 0 and eql(rest[0], "--")) rest = rest[1..];
    if (rest.len == 0) return 0;
    const drops = rest.len == 1 or eql(rest[0], "-") or rest[0].len != 0 and ascii.isDigit(rest[0][0]);
    for (if (drops and !eql(rest[0], "-")) rest else rest[1..]) |name| {
        // Nothing sends a script another signal.
        if (!eql(name, "0") and !eql(name, exit_trap)) continue;
        if (drops) {
            _ = sh.traps.swapRemove(exit_trap);
        } else {
            try sh.traps.put(keep, exit_trap, try keep.dupe(u8, rest[0]));
        }
    }
    return 0;
}

fn unset(sh: *Shell, args: []const S) Stop!u8 {
    var functions = false;
    for (args) |arg| {
        if (eql(arg, "-f")) {
            functions = true;
        } else if (eql(arg, "-v")) {
            functions = false;
        } else if (functions) {
            _ = sh.functions.remove(arg);
        } else {
            if (sh.vars.get(arg)) |v| if (v.fixed) return 1;
            // What a caller has hidden is seen again.
            var i = sh.frame;
            while (i > 0) {
                i -= 1;
                if (!eql(sh.locals.items[i].name, arg)) continue;
                sh.back(sh.locals.orderedRemove(i));
                sh.frame -= 1;
                break;
            } else try sh.forget(arg);
        }
    }
    return 0;
}

fn umask(sh: *Shell, args: []const S) Stop!u8 {
    if (args.len == 0) {
        const old = c.umask(0);
        _ = c.umask(old);
        try tool.put(1, try fmt.allocPrint(sh.a, "{o:0>4}\n", .{old}));
        return 0;
    }
    _ = c.umask(fmt.parseInt(c.mode_t, args[0], 8) catch return unsupported(sh, "umask {s}", .{args[0]}));
    return 0;
}

fn ulimit(sh: *Shell, _: []const S) Stop!u8 {
    // The script's own limits are the sandbox's.
    try tool.put(1, "unlimited\n");
    _ = sh;
    return 0;
}

fn kill(sh: *Shell, args: []const S) Stop!u8 {
    if (args.len == 2 and eql(args[0], "-0")) return 1;
    return unsupported(sh, "kill", .{});
}

fn wait_(sh: *Shell, args: []const S) Stop!u8 {
    if (args.len == 0) {
        for (sh.background.items) |pid| _ = wait(pid);
        sh.background.clearRetainingCapacity();
        return 0;
    }
    var code: u8 = 0;
    for (args) |arg| {
        const pid = fmt.parseInt(c.pid_t, arg, 10) catch return 2;
        code = wait(pid);
        for (sh.background.items, 0..) |p, i| {
            if (p == pid) {
                _ = sh.background.swapRemove(i);
                break;
            }
        }
    }
    return code;
}

/// A byte at a time, for the next command reads the same input from where this one stopped.
fn read(sh: *Shell, args: []const S) Stop!u8 {
    var names = args;
    var raw = false;
    while (names.len != 0 and names[0].len > 1 and names[0][0] == '-') : (names = names[1..]) {
        if (!eql(names[0], "-r")) return unsupported(sh, "read {s}", .{names[0]});
        raw = true;
    }
    var line: ArrayList(u8) = .empty;
    var kept: ArrayList(bool) = .empty;
    var code: u8 = 0;
    var after = false;
    while (true) {
        var b: [1]u8 = undefined;
        const n = c.read(0, &b, 1);
        if (n < 0 and tool.errno() == .INTR) continue;
        if (n <= 0) {
            code = 1;
            break;
        }
        if (after) {
            after = false;
            if (b[0] == '\n') continue;
            try line.append(sh.a, b[0]);
            try kept.append(sh.a, true);
        } else if (b[0] == '\n') break else if (b[0] == '\\' and !raw) after = true else {
            try line.append(sh.a, b[0]);
            try kept.append(sh.a, false);
        }
    }
    const ifs = sh.get(separators_name) orelse " \t\n";
    const Kind = enum { none, blank, mark };
    const kind = struct {
        fn of(sep: S, l: S, k: []const bool, i: usize) Kind {
            if (k[i] or mem.findScalar(u8, sep, l[i]) == null) return .none;
            return if (ascii.isWhitespace(l[i])) .blank else .mark;
        }
    }.of;
    var i: usize = 0;
    const l = line.items;
    const k = kept.items;
    if (names.len == 0) names = &.{"REPLY"};
    for (names, 1..) |name, n| {
        while (i < l.len and kind(ifs, l, k, i) == .blank) i += 1;
        const start = i;
        if (n == names.len) {
            var end = l.len;
            while (end > start and kind(ifs, l, k, end - 1) == .blank) end -= 1;
            // One delimiter at the end belongs to no word when nothing else is there.
            if (end > start and kind(ifs, l, k, end - 1) == .mark) {
                var j = start;
                while (j < end - 1 and kind(ifs, l, k, j) == .none) j += 1;
                if (j == end - 1) end -= 1;
            }
            try sh.set(name, l[start..end]);
            break;
        }
        while (i < l.len and kind(ifs, l, k, i) == .none) i += 1;
        try sh.set(name, l[start..i]);
        while (i < l.len and kind(ifs, l, k, i) == .blank) i += 1;
        if (i < l.len and kind(ifs, l, k, i) == .mark) i += 1;
    }
    return code;
}

fn getopts(sh: *Shell, args: []const S) Stop!u8 {
    if (args.len < 2) return 2;
    const words = if (args.len > 2) args[2..] else sh.args;
    const how = args[0];
    var n = fmt.parseInt(usize, sh.get(option_index) orelse "1", 10) catch 1;
    var at = fmt.parseInt(usize, sh.get(" at") orelse "1", 10) catch 1;
    if (n > words.len or words[n - 1].len < 2 or words[n - 1][0] != '-' or eql(words[n - 1], "--")) {
        if (n <= words.len and eql(words[n - 1], "--")) n += 1;
        try sh.set(option_index, try fmt.allocPrint(sh.a, "{d}", .{n}));
        try sh.set(args[1], "?");
        return 1;
    }
    const w = words[n - 1];
    const x = w[at];
    at += 1;
    const found = mem.findScalar(u8, how, x);
    var name: S = try sh.a.dupe(u8, &.{x});
    try sh.forget(option_argument);
    if (found == null or x == ':') {
        if (how[0] == ':') try sh.set(option_argument, name) else sh.say("illegal option -- {s}", .{name});
        name = "?";
    } else if (found.? + 1 < how.len and how[found.? + 1] == ':') {
        if (at < w.len) try sh.set(option_argument, w[at..]) else if (n < words.len) {
            n += 1;
            try sh.set(option_argument, words[n - 1]);
        } else {
            if (how[0] == ':') {
                try sh.set(option_argument, name);
            } else {
                sh.say("option requires an argument -- {s}", .{name});
            }
            name = if (how[0] == ':') ":" else "?";
        }
        at = w.len;
    }
    if (at >= w.len) {
        n += 1;
        at = 1;
    }
    try sh.set(option_index, try fmt.allocPrint(sh.a, "{d}", .{n}));
    try sh.set(" at", try fmt.allocPrint(sh.a, "{d}", .{at}));
    try sh.set(args[1], name);
    return 0;
}
