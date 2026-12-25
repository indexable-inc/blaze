//! What rustc says of the rows of a test: `BLAZE_ORACLE=1 zig build test -Dfilter=rust.flow` (or `rust.body`) asks it
//! about each row, and one that it answers in another way fails. `ours` says which rows it cannot judge.
const std = @import("std");
const builtin = @import("builtin");
const oracle = @import("../rustc.zig");
const A = std.mem.Allocator;
const S = []const u8;
const io = std.testing.io;

pub const Edition = @import("../ids.zig").Edition;
const debug = std.debug;
const mem = std.mem;
pub const Said = union(enum) {
    accepted,
    /// The text of `f()`, or what `main` printed.
    printed: S,
    /// The codes of its errors, `lifetime` for the one without.
    refused: []const u16,
    pub const lifetime = 1;

    pub fn format(s: Said, w: *std.Io.Writer) !void {
        switch (s) {
            .accepted => try w.writeAll("0"),
            .printed => |text| try w.print("\"{s}\"", .{text}),
            .refused => |codes| try w.print("{any}", .{codes}),
        }
    }
};

/// It has the lang items of the row in its own library, not our features, and types like `u32 is 1..=9` only from a
/// macro.
fn ours(text: S) bool {
    return mem.find(u8, text, " is 1") != null or
        mem.find(u8, text, "#[lang") != null or
        mem.find(u8, text, "#![blaze::") != null;
}

pub const Rustc = struct {
    a: A,
    dir: S,
    confined: oracle.Confined,
    asked: usize = 0,
    wrong: usize = 0,
    /// Refused by both, with a code that is not among rustc's.
    other_code: usize = 0,

    /// Null in a run that does not ask it.
    pub fn open(a: A) !?Rustc {
        if (builtin.os.tag != .macos or std.testing.environ.getPosix("BLAZE_ORACLE") == null) return null;
        const dir = try oracle.scratchDir(a, io);
        return .{ .a = a, .dir = dir, .confined = try .init(a, io, dir, &.{}) };
    }

    /// Fails when a row was wrong.
    pub fn close(r: *Rustc) !void {
        try std.Io.Dir.cwd().deleteTree(io, r.dir);
        debug.print("rustc: {d} rows, {d} wrong, {d} refused with another code\n", .{ r.asked, r.wrong, r.other_code });
        if (r.wrong != 0) return error.RustcDisagrees;
    }

    /// `text` has a `main` if `runs`.
    pub fn say(r: *Rustc, edition: Edition, text: S, runs: bool) !Said {
        const a = r.a;
        const source = try std.fs.path.join(a, &.{ r.dir, "row.rs" });
        const program = try std.fs.path.join(a, &.{ r.dir, "row" });
        try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = source, .data = text });
        const argv = try oracle.command(a, .unwind, &.{
            try std.fmt.allocPrint(a, "--edition={s}", .{switch (edition) {
                .rust2015 => "2015",
                .rust2018 => "2018",
                .rust2021 => "2021",
                .rust2024 => "2024",
                .blaze, .blaze2027 => return error.OursAlone,
            }}),
            "-Awarnings",
            "-Coverflow-checks=yes",
            if (runs) "--crate-type=bin" else "--crate-type=lib",
            if (runs) "--emit=link" else "--emit=metadata",
            "-o",
            program,
            source,
        }, &.{});
        const said = try r.confined.refusal(a, io, argv) orelse {
            if (!runs) return .accepted;
            const done = try std.process.run(a, io, .{
                .argv = &.{program},
                .stdout_limit = .limited(1 << 16),
                .stderr_limit = .limited(1 << 16),
            });
            if (!done.term.success()) return error.ProgramFailed;
            return .{ .printed = done.stdout };
        };
        const codes = try codesOf(a, said);
        // Without one it is no answer about the text.
        if (codes.len == 0) {
            debug.print("rustc: {s}\n{s}\n", .{ text, said });
            return error.NoAnswer;
        }
        return .{ .refused = codes };
    }

    /// `expected` is the code of an error, or 0. Our checker stops earlier than rustc and has one code for a lifetime
    /// that is too short, where rustc has several, so another code is printed and is no failure.
    pub fn check(r: *Rustc, text: S, expected: u16) !void {
        if (ours(text)) return;
        r.asked += 1;
        const said = try r.say(.rust2024, text, false);
        const words = switch (said) {
            .printed => unreachable,
            .accepted => if (expected == 0) return else words: {
                r.wrong += 1;
                break :words "WRONG, rustc says";
            },
            .refused => |codes| if (mem.findScalar(u16, codes, expected) != null)
                return
            else if (expected == 0) words: {
                r.wrong += 1;
                break :words "WRONG, rustc says";
            } else words: {
                r.other_code += 1;
                break :words "another code, rustc says";
            },
        };
        debug.print("{s} {f}, the row {d}: {s}\n", .{ words, said, expected, text });
    }

    /// `text` has an `f` without parameters.
    pub fn value(r: *Rustc, text: S, expected: anytype) !void {
        if (ours(text)) return;
        try r.prints(
            .rust2024,
            try mem.concat(r.a, u8, &.{ text, " fn main(){print!(\"{}\",f());}" }),
            try std.fmt.allocPrint(r.a, "{d}", .{expected}),
        );
    }

    pub fn prints(r: *Rustc, edition: Edition, text: S, expected: S) !void {
        r.asked += 1;
        const said = try r.say(edition, text, true);
        if (said == .printed and mem.eql(u8, said.printed, expected)) return;
        r.wrong += 1;
        debug.print("WRONG, rustc says {f}, the row {s}: {s}\n", .{ said, expected, text });
    }
};

/// A row about `flow.markers`, with the library's own traits for them.
pub fn real(a: A, row: S) !S {
    var out: std.ArrayList(u8) = .empty;
    try out.appendSlice(
        a,
        "#![feature(auto_traits,dropck_eyepatch,fn_traits,intrinsics,negative_impls,rustc_attrs,super_let,tuple_trait,type_alias_impl_trait,unboxed_closures,unsize,unsized_fn_params)] #![allow(internal_features)] ",
    );
    try out.appendSlice(a, try mem.replaceOwned(u8, a, row, "fn release(", "fn drop("));
    // What copies has to clone.
    var rest = row;
    while (mem.cut(u8, rest, " C for ")) |parts| {
        const before, rest = parts;
        const head = mem.findLast(u8, before, "impl") orelse continue;
        const of, _ = mem.cutScalar(u8, rest, '{') orelse continue;
        // The `for` of a bound is no impl.
        if (mem.findAny(u8, before[head..], "{;") != null) continue;
        try out.print(a, " {s} Clone for {s}{{fn clone(&self)->Self{{loop{{}}}}}}", .{ before[head..], of });
    }
    try out.appendSlice(
        a,
        " #[allow(unused_imports)] use std::{marker::{Copy as C,Sized as S,Tuple,Unsize},ops::{Drop as D,Add as A,Deref}};",
    );
    return out.items;
}

/// Errors that have no code there: of lifetimes, and of two bindings in one pattern.
const without = [_]struct { S, u16 }{
    .{ ": lifetime may not live long enough", Said.lifetime },
    .{ ": borrow of moved value", 382 },
    .{ ": cannot move out of value because it is borrowed", 505 },
    .{ ": cannot borrow value as mutable more than once at a time", 499 },
    .{ ": cannot borrow value as mutable because it is also borrowed as immutable", 502 },
    .{ ": cannot borrow value as immutable because it is also borrowed as mutable", 502 },
};

/// The codes in what rustc printed, once for each error.
fn codesOf(a: A, said: S) ![]const u16 {
    var codes: std.ArrayList(u16) = .empty;
    var lines = mem.splitScalar(u8, said, '\n');
    while (lines.next()) |line| {
        // The first line begins with how it ended.
        const at = mem.find(u8, line, "error") orelse continue;
        if (at != 0 and !mem.endsWith(u8, line[0..at], ": ")) continue;
        const rest = line[at + "error".len ..];
        for (without) |x| if (mem.startsWith(u8, rest, x[0])) try codes.append(a, x[1]);
        // It names a type parameter.
        if (mem.startsWith(u8, rest, ": `") and mem.endsWith(u8, rest, "` does not live long enough")) {
            try codes.append(a, Said.lifetime);
        }
        if (!mem.startsWith(u8, rest, "[E")) continue;
        const code, _ = mem.cutScalar(u8, rest["[E".len..], ']') orelse continue;
        try codes.append(a, try std.fmt.parseInt(u16, code, 10));
    }
    return codes.toOwnedSlice(a);
}

test "rust.oracle the codes in what rustc prints" {
    const t = std.testing;
    const codes = try codesOf(t.allocator,
        \\exited 1: error[E0382]: use of moved value: `x`
        \\ --> row.rs:1:1
        \\error: lifetime may not live long enough
        \\error: borrow of moved value
        \\error: aborting due to 2 previous errors
        \\For more information about this error, try `rustc --explain E0382`.
    );
    defer t.allocator.free(codes);
    try t.expectEqualSlices(u16, &.{ 382, Said.lifetime, 382 }, codes);
}

test "rust.oracle what our rows about drops take for granted" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var r = try Rustc.open(arena.allocator()) orelse return error.SkipZigTest;
    const marker = " struct M(u8); impl Drop for M{fn drop(&mut self){print!(\"{}\",self.0)}}";
    try r.prints(
        .rust2024,
        "fn f(_a:M,_b:M,x:i32)->i32{x+2} fn main(){assert_eq!(f(M(1),M(2),1),3);print!(\" \");std::panic::set_hook(Box::new(|_|{}));assert!(std::panic::catch_unwind(||f(M(1),M(2),i32::MAX)).is_err());}" ++ marker,
        "21 21",
    );
    const scope = "fn f(x:M)->i32{if let 1={x}.0 {1} else {print!(\"E\");2}} fn main(){assert_eq!(f(M(2)),2);}" ++
        marker;
    try r.prints(.rust2021, scope, "E2");
    try r.prints(.rust2024, scope, "2E");
    try r.check(
        "struct R(i32); struct Locked(R); impl Drop for Locked {fn drop(&mut self){}} fn invalid(x:Locked)->R{x.0}",
        509,
    );
    try r.check(
        "struct R(i32); struct Pair(R,R); impl Drop for R {fn drop(&mut self){}} fn f(x:Pair)->R {let take=move || x; let y=take(); y.0}",
        0,
    );
    try r.check(
        "trait Set {fn set(&mut self,y:i32)->i32;} impl Set for i32 {fn set(&mut self,y:i32)->i32{*self=y;y}} fn f(mut x:i32)->i32{x.set(x)}",
        0,
    );
    try r.check(
        "trait Set {fn set(&mut self,y:&i32)->i32;} impl Set for i32 {fn set(&mut self,y:&i32)->i32{*self=*y;*y}} fn f(mut x:i32)->i32{x.set(&x)}",
        502,
    );
    try r.close();
}
