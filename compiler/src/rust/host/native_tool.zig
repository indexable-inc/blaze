//! Which C toolchain commands a build script gets, and how each becomes a call
//! of the pinned Zig. The confinement bounds what a call can reach. This list
//! keeps out what would change the tool itself, and a flag that nobody looked
//! at is refused by name: a script takes a failed status for an answer.
const std = @import("std");
const S = []const u8;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const mem = std.mem;
const heap = std.heap;
const assert = std.debug.assert;
const ascii = std.ascii;
const fs = std.fs;

const apple = "-apple-";
const target_flag = "-target";
const version_flag = "--version";

const Tool = struct {
    name: S,
    mode: enum { cc, @"c++", ar, ranlib },
    /// What it compiles for when no flag says so. Null: this machine, as for any compiler without a prefix.
    target: ?S = null,
};

/// Clang is what answers to all of them. cc-rs starts the ones with a prefix for another system.
const installed = blk: {
    var all: []const Tool = &.{
        .{ .name = "cc", .mode = .cc },
        .{ .name = "c++", .mode = .@"c++" },
        .{ .name = "clang", .mode = .cc },
        .{ .name = "clang++", .mode = .@"c++" },
        .{ .name = "gcc", .mode = .cc },
        .{ .name = "g++", .mode = .@"c++" },
        .{ .name = "ar", .mode = .ar },
        .{ .name = "ranlib", .mode = .ranlib },
    };
    for ([_]S{ "x86_64-linux-gnu", "aarch64-linux-gnu", "x86_64-linux-musl", "aarch64-linux-musl" }) |target| {
        for ([_]Tool{
            .{ .name = "gcc", .mode = .cc }, .{ .name = "g++", .mode = .@"c++" },
            .{ .name = "ar", .mode = .ar },  .{ .name = "ranlib", .mode = .ranlib },
        }) |tool| {
            all = all ++ &[_]Tool{.{ .name = target ++ "-" ++ tool.name, .mode = tool.mode, .target = target }};
        }
    }
    break :blk all[0..all.len].*;
};

/// Names that the shim is installed under besides `rustc` and `pkg-config`.
pub const names = blk: {
    var list: [installed.len]S = undefined;
    for (&list, installed) |*to, tool| to.* = tool.name;
    break :blk list;
};

/// Maximum standard input bytes forwarded from the shim for a single C/C++ compiler invocation.
pub const stdin_limit_bytes: usize = 1 << 20;
/// Maximum bytes read from a single `@<file>` response file.
pub const response_file_limit_bytes: usize = 1 << 20;
/// Maximum total arguments produced after expanding `@<file>` response files.
pub const response_args_limit: u32 = 4096;
/// Maximum total argument bytes produced after expanding `@<file>` response files.
pub const response_total_bytes_limit: usize = 1 << 20;
/// Maximum nesting depth of `@<file>` response files.
pub const response_depth_limit: u32 = 4;
/// Maximum response files opened for a single tool command.
pub const response_files_limit: u32 = 64;

comptime {
    assert(response_file_limit_bytes > 0);
    assert(response_file_limit_bytes <= response_total_bytes_limit);
    assert(response_args_limit > 0);
    assert(response_depth_limit > 0);
    assert(response_files_limit > 0);
}

/// One command as the shim wrote it down. The script can write anything here.
/// `files` are those that a `rustc` command names; `stdin_b64` holds base64-encoded standard input
/// for a C/C++ compiler invocation with a standalone `-` operand.
pub const Request = struct {
    program: S,
    cwd: S,
    args: []const S,
    files: []const @import("probes.zig").File = &.{},
    stdin_b64: ?S = null,
    stdin_too_large: bool = false,
};

pub const Call = struct {
    /// `HOST` of the script.
    host: S,
    source: S,
    out: S,
    /// Stands for /dev/null, which Zig cannot replace by its output.
    nowhere: S,
};

pub const Refused = error{
    OutOfMemory,
    UnknownNativeTool,
    UnsupportedNativeFlag,
    UnsupportedNativeTarget,
    InvalidNativeArgument,
    NativeOutputOutsideOutDir,
};

const unknown_clang_options = &[_]S{
    "-V",               "-version", "-qversion", "-herror_on_warning", "-print-multi-os-directory", "-print-sysroot",
    "-dumpfullversion",
};

fn isToldFlag(arg: S) bool {
    return starts(arg, &.{"-print-prog-name="}) != null or mem.eql(u8, arg, "-print-search-dirs");
}

fn takesValue(arg: S) bool {
    return equals(arg, &.{ target_flag, "--target", "-arch", "-o", "--param", "-z", "-Wl,-z" }) or equals(arg, paired);
}

/// Whether `program` is a known C/C++ compiler command.
pub fn isCompiler(program: S) bool {
    for (installed) |tool| {
        if (mem.eql(u8, tool.name, program)) return tool.mode == .cc or tool.mode == .@"c++";
    }
    return false;
}

/// Whether `program` is a known C toolchain command whose `@<file>` arguments are expanded.
/// macOS `ar` treats `@<file>` as a literal filename (refused in `unknown()`).
pub fn expandsResponseFiles(call: Call, program: S) bool {
    if (mem.eql(u8, program, "ar") and mem.find(u8, call.host, apple) != null) return false;
    for (installed) |tool| {
        if (mem.eql(u8, tool.name, program)) return true;
    }
    return false;
}

fn isResponseSpace(c: u8) bool {
    return c == ' ' or c == '\t' or c == '\n' or c == '\r' or c == 0x0b or c == 0x0c;
}

fn isDoubleQuoteEscape(c: u8) bool {
    return c == '"' or c == '\\' or c == '$' or c == '`';
}

fn appendResponseByte(
    a: A,
    buf: *ArrayList(u8),
    total_bytes: *usize,
    max_bytes: usize,
    c: u8,
    why: *S,
) Refused!void {
    if (total_bytes.* >= max_bytes) {
        why.* = try std.fmt.allocPrint(a, "response file arguments exceed {d} bytes", .{max_bytes});
        return error.InvalidNativeArgument;
    }
    total_bytes.* += 1;
    try buf.append(a, c);
}

fn flushResponseToken(a: A, out: *ArrayList(S), buf: *ArrayList(u8), max_tokens: u32, why: *S) Refused!void {
    if (out.items.len >= max_tokens) {
        why.* = try std.fmt.allocPrint(a, "response file exceeds {d} arguments", .{max_tokens});
        return error.InvalidNativeArgument;
    }
    try out.append(a, try a.dupe(u8, buf.items));
    buf.clearRetainingCapacity();
}

const TokenState = struct {
    out: ArrayList(S) = .empty,
    buf: ArrayList(u8) = .empty,
    in_token: bool = false,
    quote: enum { none, single, double } = .none,
    total_bytes: usize = 0,
};

fn stepUnquoted(
    a: A,
    st: *TokenState,
    text: S,
    i: *usize,
    max_tokens: u32,
    max_bytes: usize,
    why: *S,
) Refused!void {
    const c = text[i.*];
    if (isResponseSpace(c)) {
        if (!st.in_token) return;
        try flushResponseToken(a, &st.out, &st.buf, max_tokens, why);
        st.in_token = false;
    } else if (c == '\'') {
        st.in_token = true;
        st.quote = .single;
    } else if (c == '"') {
        st.in_token = true;
        st.quote = .double;
    } else if (c == '\\') {
        i.* += 1;
        if (i.* == text.len) {
            why.* = "unterminated escape in response file";
            return error.InvalidNativeArgument;
        }
        if (text[i.*] == '\n') return;
        if (text[i.*] == 0) {
            why.* = "NUL byte in response file";
            return error.InvalidNativeArgument;
        }
        st.in_token = true;
        try appendResponseByte(a, &st.buf, &st.total_bytes, max_bytes, text[i.*], why);
    } else {
        st.in_token = true;
        try appendResponseByte(a, &st.buf, &st.total_bytes, max_bytes, c, why);
    }
}

/// Splits response-file text using GNU libiberty quoting rules: whitespace separates tokens,
/// `'...'` quotes literally, `"..."` quotes with `\"`, `\\`, `\$`, `` \` ``, and `\<LF>` line
/// continuation, and `\` outside quotes removes `\<LF>` or escapes the next byte.
/// Intentionally stricter than libiberty: rejects NUL bytes, unterminated quotes, trailing `\`,
/// and token/byte budgets (`max_tokens`, `max_bytes`).
pub fn tokenizeResponseFile(a: A, text: S, max_tokens: u32, max_bytes: usize, why: *S) Refused![]const S {
    assert(max_bytes <= response_total_bytes_limit);
    assert(max_tokens <= response_args_limit + response_files_limit);
    var st: TokenState = .{};
    var i: usize = 0;
    while (i < text.len) : (i += 1) {
        const c = text[i];
        if (c == 0) {
            why.* = "NUL byte in response file";
            return error.InvalidNativeArgument;
        }
        switch (st.quote) {
            .none => try stepUnquoted(a, &st, text, &i, max_tokens, max_bytes, why),
            .single => if (c == '\'') {
                st.quote = .none;
            } else try appendResponseByte(a, &st.buf, &st.total_bytes, max_bytes, c, why),
            .double => if (c == '"') {
                st.quote = .none;
            } else if (c == '\\' and i + 1 < text.len and text[i + 1] == '\n') {
                i += 1;
            } else if (c == '\\' and i + 1 < text.len and isDoubleQuoteEscape(text[i + 1])) {
                i += 1;
                try appendResponseByte(a, &st.buf, &st.total_bytes, max_bytes, text[i], why);
            } else try appendResponseByte(a, &st.buf, &st.total_bytes, max_bytes, c, why),
        }
    }
    if (st.quote != .none) {
        why.* = "unterminated quote in response file";
        return error.InvalidNativeArgument;
    }
    if (st.in_token) try flushResponseToken(a, &st.out, &st.buf, max_tokens, why);
    assert(st.out.items.len <= max_tokens);
    assert(st.total_bytes <= max_bytes);
    return st.out.items;
}

/// Whether a C/C++ compiler invocation reads standard input via a single standalone `-` input operand.
pub fn readsStdin(program: S, args: []const S) bool {
    const tool = for (installed) |tool| {
        if (mem.eql(u8, tool.name, program)) break tool;
    } else return false;
    if (tool.mode != .cc and tool.mode != .@"c++") return false;
    var count: u32 = 0;
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (mem.eql(u8, arg, version_flag) or equals(arg, unknown_clang_options) or isToldFlag(arg)) return false;
        if (takesValue(arg)) {
            i += 1;
            if (i == args.len) return false;
            continue;
        }
        if (mem.eql(u8, arg, "-")) count += 1;
    }
    return count == 1;
}

/// What follows `zig`. `why` names the argument of a refusal.
pub fn argv(a: A, call: Call, r: Request, why: *S) Refused![]const S {
    why.* = r.program;
    const tool = for (installed) |tool| {
        if (mem.eql(u8, tool.name, r.program)) break tool;
    } else return error.UnknownNativeTool;
    for (r.args) |arg| {
        why.* = arg;
        // The tool would read more arguments from a file that nobody checked.
        if (mem.findScalar(u8, arg, 0) != null or mem.startsWith(u8, arg, "@")) return error.InvalidNativeArgument;
    }
    return switch (tool.mode) {
        .cc, .@"c++" => compiler(a, tool, call, r, why),
        .ar, .ranlib => archiver(a, @tagName(tool.mode), call, r, why),
    };
}

/// What a configure script asks to see a compiler or linker refuse it, in the words of the one that does. Zig builds a
/// program for some.
pub fn unknown(call: Call, program: S, args: []const S) ?struct { S, S } {
    // The `ar` of macOS takes it for the name of a file. Libtool asks, and then does without.
    if (mem.eql(u8, program, "ar") and mem.find(u8, call.host, apple) != null) {
        for (args) |arg| if (mem.startsWith(u8, arg, "@")) return .{ "ar: No such file or directory", arg };
        return null;
    }
    var target = for (installed) |tool| {
        if (mem.eql(u8, tool.name, program)) break tool.target orelse call.host;
    } else call.host;
    var foreign: ?S = null;
    var compiles = false;
    // Blaze links a program at a fixed address, with no relative relocations to pack. A script that asks whether the
    // linker packs them, to pass the flag on to the link of its program, hears no, as from an older lld.
    var packs: ?S = null;
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (equals(arg, unknown_clang_options)) {
            return .{ "error: unknown clang option", arg };
        }
        if (equals(arg, &.{ "-c", "-S", "-E", "-M", "-MM" })) compiles = true;
        if (mem.eql(u8, arg, "-Wl,-z,pack-relative-relocs")) packs = packs orelse arg;
        // A command that names its target may be for another linker.
        if (equals(arg, &.{ target_flag, "--target" })) {
            if (i + 1 < args.len) {
                i += 1;
                target = args[i];
            }
            continue;
        }
        if (equals(arg, &.{ "-Wl,-z", "-z" })) {
            foreign = foreign orelse arg;
            if (i + 1 < args.len) i += 1;
            continue;
        }
        if (takesValue(arg)) {
            if (i + 1 < args.len) i += 1;
            continue;
        }
        if (starts(arg, &.{"--target="})) |prefix| target = arg[prefix.len..];
        // The words of GNU's linker and of Windows. Apple's own have one dash.
        if (starts(arg, &.{ "-Wl,-z,", "-Wl,-soname,", "-Wl,-M", "-Wl,--" }) != null) {
            foreign = foreign orelse arg;
        }
    }
    const links = !compiles and mem.find(u8, target, apple) != null;
    if (links and foreign != null) return .{ "ld: unknown options", foreign.? };
    return if (packs != null and !compiles) .{ "ld.lld: error: unknown -z value", packs.? } else null;
}

/// What the compiler says of itself instead of compiling. Zig would name directories of this machine, which a script
/// cannot read.
pub fn told(a: A, args: []const S) error{OutOfMemory}!?S {
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (takesValue(arg)) {
            if (i + 1 < args.len) i += 1;
            continue;
        }
        // The name alone is what clang says of a program that is not beside it.
        if (starts(arg, &.{"-print-prog-name="})) |prefix| return try mem.concat(a, u8, &.{ arg[prefix.len..], "\n" });
        if (mem.eql(u8, arg, "-print-search-dirs")) return "programs: =\nlibraries: =\n";
    }
    return null;
}

fn starts(arg: S, list: []const S) ?S {
    for (list) |prefix| if (mem.startsWith(u8, arg, prefix)) return prefix;
    return null;
}

fn equals(arg: S, list: []const S) bool {
    for (list) |item| if (mem.eql(u8, arg, item)) return true;
    return false;
}

const paired = &[_]S{
    "-I",  "-isystem", "-iquote", "-idirafter", "-include", "--include", "-imacros", "-x", "-MF",
    "-MT", "-MQ",      "-D",      "-U",         "-L",
};

const safe_z_keywords = &[_]S{ "relro", "now", "noexecstack" };

/// Whether `arg` is a `-Wl,` sequence of safe ELF `-z,<keyword>` hardening options
/// (for example `-Wl,-z,relro` or `-Wl,-z,relro,-z,now`).
fn isSafeWlZ(arg: S) bool {
    const prefix = "-Wl,";
    if (!mem.startsWith(u8, arg, prefix)) return false;
    const rest = arg[prefix.len..];
    if (rest.len == 0) return false;
    var it = mem.splitScalar(u8, rest, ',');
    while (it.next()) |flag| {
        if (!mem.eql(u8, flag, "-z")) return false;
        const keyword = it.next() orelse return false;
        if (!equals(keyword, safe_z_keywords)) return false;
    }
    return true;
}

fn compiler(a: A, tool: Tool, call: Call, r: Request, why: *S) Refused![]const S {
    const mode: S = @tagName(tool.mode);
    var target = tool.target orelse call.host;
    var version: S = "";
    // A later --target can change the architecture. Remember flags only, never operands like -I paths.
    var x86_baselines: ArrayList(usize) = .empty;
    var out: ArrayList(S) = .empty;
    var stdin_inputs: u32 = 0;
    var has_version = false;
    var has_preprocess = false;
    var has_compile_or_asm = false;
    var stdout_output = false;
    var i: usize = 0;
    while (i < r.args.len) : (i += 1) {
        const arg = r.args[i];
        why.* = arg;
        // A command line names the target in clang's words, and Zig has its own.
        if (equals(arg, &.{ target_flag, "--target", "-arch" })) {
            i += 1;
            if (i == r.args.len) return error.InvalidNativeArgument;
            why.* = r.args[i];
            if (mem.eql(u8, arg, "-arch")) {
                // Apple's word for the processor alone.
                if (mem.find(u8, target, apple) == null or !equals(r.args[i], &.{ "arm64", "x86_64" })) {
                    return error.UnsupportedNativeTarget;
                }
                target = try mem.concat(a, u8, &.{ r.args[i], target[mem.findScalar(u8, target, '-').?..] });
            } else target = r.args[i];
        } else if (starts(arg, &.{"--target="})) |prefix| {
            target = arg[prefix.len..];
        } else if (starts(arg, &.{ "-mmacosx-version-min=", "-mmacos-version-min=" })) |prefix| {
            version = arg[prefix.len..];
        } else if (starts(arg, &.{"-o"}) != null) {
            i += @intFromBool(arg.len == 2);
            if (i == r.args.len) return error.InvalidNativeArgument;
            why.* = r.args[i];
            const name = if (arg.len == 2) r.args[i] else arg[2..];
            if (mem.eql(u8, name, "-")) {
                stdout_output = true;
                try out.appendSlice(a, &.{ "-o", "-" });
            } else {
                const to = if (mem.eql(u8, name, "/dev/null") or ascii.eqlIgnoreCase(name, "NUL"))
                    call.nowhere
                else
                    name;
                if (to.ptr != call.nowhere.ptr and !try within(a, call.out, r.cwd, to)) {
                    return error.NativeOutputOutsideOutDir;
                }
                try out.appendSlice(a, &.{ "-o", to });
            }
        } else if (equals(arg, paired)) {
            i += 1;
            if (i == r.args.len) return error.InvalidNativeArgument;
            if (mem.eql(u8, arg, "--include") and r.args[i].len == 0) return error.UnsupportedNativeFlag;
            why.* = r.args[i];
            if (mem.eql(u8, r.args[i], "-")) return error.UnsupportedNativeFlag;
            const flag = if (mem.eql(u8, arg, "--include")) "-include" else arg;
            try out.appendSlice(a, &.{ flag, r.args[i] });
        } else if (starts(arg, &.{"--include="})) |prefix| {
            const file = arg[prefix.len..];
            if (file.len == 0 or mem.eql(u8, file, "-")) return error.UnsupportedNativeFlag;
            try out.appendSlice(a, &.{ "-include", file });
        } else if (mem.eql(u8, arg, "-")) {
            stdin_inputs += 1;
            if (stdin_inputs > 1) return error.InvalidNativeArgument;
            try out.append(a, arg);
        } else if (mem.eql(u8, arg, "--param")) {
            i += 1;
            if (i == r.args.len) return error.InvalidNativeArgument;
            why.* = r.args[i];
            // The one that clang reads. It drops the others with a warning, and gcc would obey them.
            if (starts(r.args[i], &.{"ssp-buffer-size="}) == null) return error.UnsupportedNativeFlag;
            try out.appendSlice(a, &.{ arg, r.args[i] });
        } else if (equals(
            arg,
            &.{
                "-c",                                   "-E",
                "-S",                                   "-w",
                "-pipe",                                "-pthread",
                "-nostdinc",                            "-nostdinc++",
                "-nostdlibinc",                         "-nostdlib",
                "-MMD",                                 "-MP",
                "-MG",                                  "-MM",
                "-v",                                   "-?",
                version_flag,                           "-dumpversion",
                "-dumpmachine",                         "-dM",
                "-P",                                   "-C",
                "-ansi",                                "-pedantic",
                "-pedantic-errors",                     "-Wa,--noexecstack",
                "-Wa,-mbranches-within-32B-boundaries", "-static",
                "-pie",                                 "-no-pie",
                "-shared",                              "-dynamiclib",
                "-r",                                   "-Wl,-dead_strip",
                "-xassembler-with-cpp",                 "-xc",
                "-xc++",                                "-xobjective-c",
                "-xobjective-c++",                      "-z relro",
                "-z now",                               "-z noexecstack",
            },
        ) or (arg.len != 0 and arg[0] != '-')) {
            if (mem.eql(u8, arg, version_flag)) has_version = true;
            if (mem.eql(u8, arg, "-E")) has_preprocess = true;
            if (equals(arg, &.{ "-c", "-S" })) has_compile_or_asm = true;
            try out.append(a, arg);
        } else if (equals(arg, &.{ "-MD", "-M" })) {
            // Without the headers of Zig's folder: the script cannot read them, so to its make they are missing, and it
            // would compile everything again. Their paths also name this machine.
            try out.append(a, if (arg.len == 2) "-MM" else "-MMD");
        } else if (starts(arg, &.{ "-Wp,-MD,", "-Wp,-MMD," })) |prefix| {
            // As clang itself reads it. Any other word after a comma would be one more flag.
            const file = arg[prefix.len..];
            if (file.len == 0 or mem.findScalar(u8, file, ',') != null) return error.UnsupportedNativeFlag;
            try out.appendSlice(a, &.{ "-MMD", "-MF", file });
        } else if (mem.eql(u8, arg, "-Wl,-r")) {
            try out.append(a, "-r");
        } else if (isSafeWlZ(arg)) {
            try out.append(a, arg);
        } else if (mem.eql(u8, arg, "-Wl,-z")) {
            i += 1;
            if (i == r.args.len) return error.InvalidNativeArgument;
            why.* = r.args[i];
            const prefix = starts(r.args[i], &.{"-Wl,"}) orelse return error.UnsupportedNativeFlag;
            const keyword = r.args[i][prefix.len..];
            if (!equals(keyword, safe_z_keywords)) return error.UnsupportedNativeFlag;
            try out.append(a, try mem.concat(a, u8, &.{ "-Wl,-z,", keyword }));
        } else if (mem.eql(u8, arg, "-z")) {
            i += 1;
            if (i == r.args.len) return error.InvalidNativeArgument;
            why.* = r.args[i];
            if (!equals(r.args[i], safe_z_keywords)) return error.UnsupportedNativeFlag;
            try out.append(a, try mem.concat(a, u8, &.{ "-Wl,-z,", r.args[i] }));
        } else if (mem.eql(u8, arg, "-Wl,-single_module")) {
            // Apple's linker does so always, and only still knows the word.
        } else if (mem.eql(u8, arg, "-Wl,-no_fixup_chains")) {
            // Zig's linker writes the older tables (LC_DYLD_INFO_ONLY) for every version of macOS.
        } else if (starts(
            arg,
            &.{ "-Wl,-force_load,", "-Wl,-install_name,", "-Wl,-exported_symbols_list," },
        )) |prefix| {
            if (arg.len == prefix.len or mem.findScalarPos(u8, arg, prefix.len, ',') != null) {
                return error.UnsupportedNativeFlag;
            }
            // Zig takes the list and exports the rest too. In a program nobody can tell, in a library it is another
            // library.
            if (mem.endsWith(u8, prefix, "_list,")) {
                for (r.args) |x| if (equals(x, &.{ "-shared", "-dynamiclib" })) return error.UnsupportedNativeFlag;
            }
            try out.append(a, arg);
        } else {
            // It only shortens the paths in what the sanitizer says.
            const shortens = starts(arg, &.{"-fsanitize-undefined-strip-path-components="}) != null;
            // Each names a program, a plugin, or a second set of flags.
            if (!shortens and
                starts(
                    arg,
                    &.{
                        "-Wl,",     "-Wa,",     "-Wp,",      "-fplugin",    "-fpass-plugin",
                        "-fuse-ld", "-fmodule", "-fprofile", "-fsanitize-", "-fcrash",
                        "-ftrain",  "-fembed",  "-mllvm",    "-mlinker",
                    },
                ) != null)
            {
                return error.UnsupportedNativeFlag;
            }
            // The outputs would belong to the machine that built them.
            if (equals(arg, &.{ "-march=native", "-mcpu=native", "-mtune=native" })) return error.UnsupportedNativeFlag;
            if (starts(
                arg,
                &.{
                    "-O", "-W", "-f",       "-m",       "-g", "-std=", "-stdlib=", "-D",
                    "-U", "-I", "-isystem", "-include", "-l", "-L",
                },
            ) == null) {
                return error.UnsupportedNativeFlag;
            }
            if (mem.eql(u8, arg, "-march=x86-64")) try x86_baselines.append(a, out.items.len);
            try out.append(
                a,
                if (starts(arg, &.{"-march=armv"})) |prefix| try processor(a, arg[prefix.len..]) else arg,
            );
        }
    }
    if (stdout_output and (!has_preprocess or has_compile_or_asm)) {
        why.* = "-";
        return error.UnsupportedNativeFlag;
    }
    why.* = target;
    const triple = try zigTarget(a, target, version);
    // Zig reads cc-rs's x86-64 as CPU x86 with feature 64 disabled.
    if (mem.startsWith(u8, triple, "x86_64-")) {
        for (x86_baselines.items) |index| out.items[index] = "-march=x86_64";
    }
    // With a target alone Zig prints it and then builds a program in the package.
    if (has_version) return a.dupe(S, &.{ mode, target_flag, triple, version_flag, "-E" });
    var args: ArrayList(S) = .empty;
    try args.appendSlice(a, &.{
        mode,
        target_flag,
        triple,
        // Zig turns it on, and clang does not.
        "-fno-sanitize=undefined",
        // Two runs in two directories give the same bytes.
        try mem.concat(a, u8, &.{ "-ffile-prefix-map=", call.out, "=out" }),
        try mem.concat(a, u8, &.{ "-ffile-prefix-map=", call.source, "=src" }),
    });
    try args.appendSlice(a, out.items);
    return args.items;
}

const Assembly = struct { preprocess: []const S, assemble: []const S };

/// A single input and object, after compiler() checked the command and normalized -o and dependency flags.
/// Clang spawns children for multiple jobs. Give the worker each job separately so both run in process.
pub fn assembly(a: A, command: []const S, temporary: S) Refused!?Assembly {
    if (command.len < 3 or !equals(command[0], &.{ "cc", "c++" })) return null;
    for (command) |arg| {
        if (mem.endsWith(u8, arg, ".S") or
            mem.endsWith(u8, arg, ".sx") or
            equals(arg, &.{ "assembler-with-cpp", "-xassembler-with-cpp" }))
        {
            break;
        }
    } else return null;
    var pre: ArrayList(S) = .empty;
    var obj: ArrayList(S) = .empty;
    try pre.appendSlice(a, command[0..3]);
    try obj.appendSlice(a, command[0..3]);
    var compile = false;
    var source = false;
    var output: ?S = null;
    var language: S = "none";
    var deps = false;
    var file = false;
    var target = false;
    var i: usize = 3;
    while (i < command.len) {
        const arg = command[i];
        const start = i;
        i += if (equals(arg, paired) or equals(arg, &.{ "-o", "--param" })) @as(usize, 2) else 1;
        if (i > command.len) return error.InvalidNativeArgument;
        const option = command[start..i];
        if (equals(arg, &.{ "-E", "-S", "-MM", version_flag, "-?", "-dumpversion", "-dumpmachine" })) return null;
        if (mem.eql(u8, arg, "-c")) {
            compile = true;
            try pre.append(a, "-E");
        } else if (mem.eql(u8, arg, "-o")) {
            if (output != null) return null;
            output = option[1];
            try pre.appendSlice(a, &.{ "-o", temporary });
        } else if (mem.eql(u8, arg, "-") or (arg.len > 0 and arg[0] != '-')) {
            if (source) return null;
            source = if (mem.eql(u8, language, "none"))
                mem.endsWith(u8, arg, ".S") or mem.endsWith(u8, arg, ".sx")
            else
                mem.eql(u8, language, "assembler-with-cpp");
            if (!source) return null;
            try pre.append(a, arg);
            try obj.append(a, temporary);
            continue;
        } else if (!mem.startsWith(u8, arg, "-Wa,")) {
            try pre.appendSlice(a, option);
            if (mem.startsWith(u8, arg, "-x")) {
                language = if (arg.len == 2) option[1] else arg[2..];
                continue;
            }
            deps = deps or mem.eql(u8, arg, "-MMD");
            file = file or mem.eql(u8, arg, "-MF");
            target = target or equals(arg, &.{ "-MT", "-MQ" });
            if (starts(arg, &.{ "-M", "-D", "-U", "-include", "--include", "-imacros" }) != null) continue;
        }
        try obj.appendSlice(a, option);
    }
    const path = output orelse return null;
    if (!compile or !source) return null;
    if (deps and !file) {
        try pre.appendSlice(
            a,
            &.{ "-MF", try mem.concat(a, u8, &.{ path[0 .. path.len - fs.path.extension(path).len], ".d" }) },
        );
    }
    if (deps and !target) try pre.appendSlice(a, &.{ "-MQ", path });
    // Each pass sees flags for the other, including target features Zig itself supplies.
    for ([_]*ArrayList(S){ &pre, &obj }) |list| try list.append(a, "-Wno-unused-command-line-argument");
    return .{ .preprocess = pre.items, .assemble = obj.items };
}

/// Zig wants the name of a processor where clang takes a version of the architecture, such as `8.2-a+crypto`.
fn processor(a: A, text: S) Refused!S {
    var parts = mem.splitScalar(u8, text, '+');
    const version = parts.first();
    if (!mem.endsWith(u8, version, "-a") or version[0] != '8' and version[0] != '9') return error.UnsupportedNativeFlag;
    const number = try a.dupe(u8, version[0 .. version.len - 2]);
    for (number) |*c| switch (c.*) {
        '0'...'9' => {},
        '.' => c.* = '_',
        else => return error.UnsupportedNativeFlag,
    };
    var out: ArrayList(u8) = .empty;
    try out.appendSlice(a, try mem.concat(a, u8, &.{ "-mcpu=generic+v", number, "a" }));
    while (parts.next()) |name| {
        const feature: S = if (mem.eql(u8, name, "simd"))
            "neon"
        else if (mem.eql(u8, name, "fp16"))
            "fullfp16"
        else if (equals(name, &.{ "crc", "crypto", "aes", "sha2", "sha3", "dotprod", "sve" }))
            name
        else
            return error.UnsupportedNativeFlag;
        try out.appendSlice(a, try mem.concat(a, u8, &.{ "+", feature }));
    }
    return out.items;
}

fn archiver(a: A, mode: S, call: Call, r: Request, why: *S) Refused![]const S {
    var args: ArrayList(S) = .empty;
    try args.append(a, mode);
    var files = r.args;
    if (files.len != 0 and mem.eql(u8, files[0], version_flag)) return a.dupe(S, &.{ mode, version_flag });
    if (mem.eql(u8, mode, "ar")) {
        if (files.len == 0) return error.InvalidNativeArgument;
        why.* = files[0];
        const how = mem.trimStart(u8, files[0], "-");
        if (how.len == 0) return error.UnsupportedNativeFlag;
        const reads = equals(how, &.{ "x", "t" });
        if (!reads) for (how) |c| if (mem.findScalar(u8, "rcqsuvDUS", c) == null) return error.UnsupportedNativeFlag;
        // It writes where it runs.
        if (mem.eql(u8, how, "x") and !try sameDir(a, r.cwd, call.out) and !try within(a, call.out, r.cwd, ".")) {
            return error.NativeOutputOutsideOutDir;
        }
        try args.append(a, files[0]);
        files = files[1..];
        if (reads) {
            if (files.len != 1) return error.InvalidNativeArgument;
            why.* = files[0];
            if (files[0].len == 0 or files[0][0] == '-') return error.UnsupportedNativeFlag;
            try args.append(a, files[0]);
            return args.items;
        }
    }
    for (files, 0..) |file, i| {
        why.* = file;
        if (file.len == 0 or file[0] == '-') return error.UnsupportedNativeFlag;
        if (i == 0 and !try within(a, call.out, r.cwd, file)) return error.NativeOutputOutsideOutDir;
        try args.append(a, file);
    }
    return args.items;
}

fn isWindowsRoot(root: S) bool {
    return root.len >= 3 and
        ascii.isAlphabetic(root[0]) and
        root[1] == ':' and
        (root[2] == '\\' or root[2] == '/');
}

fn sameDir(a: A, x: S, y: S) error{OutOfMemory}!bool {
    if (isWindowsRoot(y)) {
        const nx = try fs.path.resolveWindows(a, &.{x});
        const ny = try fs.path.resolveWindows(a, &.{y});
        return ascii.eqlIgnoreCase(nx, ny);
    }
    return mem.eql(u8, x, y);
}

fn within(a: A, root: S, cwd: S, path: S) error{OutOfMemory}!bool {
    if (isWindowsRoot(root)) {
        const norm_root = try fs.path.resolveWindows(a, &.{root});
        const full = try fs.path.resolveWindows(a, &.{ cwd, path });
        if (norm_root.len > 0 and (norm_root[norm_root.len - 1] == '\\' or norm_root[norm_root.len - 1] == '/')) {
            return ascii.startsWithIgnoreCase(full, norm_root) and full.len > norm_root.len;
        }
        return ascii.startsWithIgnoreCase(full, norm_root) and
            full.len > norm_root.len and
            (full[norm_root.len] == '\\' or full[norm_root.len] == '/');
    }
    const full = try fs.path.resolvePosix(a, &.{ cwd, path });
    return mem.startsWith(u8, full, root) and full.len > root.len and full[root.len] == '/';
}

/// Only targets whose headers the pinned Zig brings with it.
fn zigTarget(a: A, triple: S, version: S) Refused!S {
    var parts = mem.splitScalar(u8, triple, '-');
    const arch = parts.first();
    const cpu: S = if (equals(arch, &.{ "aarch64", "arm64" }))
        "aarch64"
    else if (mem.eql(u8, arch, "x86_64"))
        "x86_64"
    else
        return error.UnsupportedNativeTarget;
    const vendor = parts.next() orelse "";
    if (mem.eql(u8, vendor, "linux") or mem.eql(u8, vendor, "unknown")) {
        const os = if (vendor[0] == 'u') parts.next() orelse "" else "linux";
        if (mem.eql(u8, os, "windows")) {
            const abi = parts.next() orelse "";
            if (!equals(abi, &.{ "msvc", "gnu", "gnullvm" }) or parts.next() != null or version.len != 0) {
                return error.UnsupportedNativeTarget;
            }
            // Zig bundles MinGW headers without requiring the Visual Studio SDK.
            return mem.concat(a, u8, &.{ cpu, "-windows-gnu" });
        }
        if (!mem.eql(u8, os, "linux")) return error.UnsupportedNativeTarget;
        const libc = parts.next() orelse "";
        if (!equals(libc, &.{ "gnu", "musl" }) or parts.next() != null or version.len != 0) {
            return error.UnsupportedNativeTarget;
        }
        return mem.concat(a, u8, &.{ cpu, "-linux-", libc });
    }
    if (mem.eql(u8, vendor, "pc") or mem.eql(u8, vendor, "windows")) {
        if (mem.eql(u8, vendor, "pc") and !mem.eql(u8, parts.next() orelse "", "windows")) {
            return error.UnsupportedNativeTarget;
        }
        const abi = parts.next() orelse "";
        if (!equals(abi, &.{ "msvc", "gnu", "gnullvm" }) or parts.next() != null or version.len != 0) {
            return error.UnsupportedNativeTarget;
        }
        return mem.concat(a, u8, &.{ cpu, "-windows-gnu" });
    }
    if (!mem.eql(u8, vendor, "apple")) return error.UnsupportedNativeTarget;
    const os = parts.next() orelse "";
    const prefix = starts(os, &.{ "darwin", "macosx", "macos" }) orelse return error.UnsupportedNativeTarget;
    if (parts.next() != null) return error.UnsupportedNativeTarget;
    // A number after darwin counts kernels, not releases.
    const release = if (version.len != 0) version else if (mem.eql(u8, prefix, "darwin")) "" else os[prefix.len..];
    for (release) |c| if (!ascii.isDigit(c) and c != '.') return error.UnsupportedNativeTarget;
    return mem.concat(a, u8, &.{ cpu, "-macos", if (release.len == 0) "" else ".", release });
}

test "rust.host native tool lets a link fail for flags of another system's linker" {
    const t = std.testing;
    const mac: Call = .{ .host = "aarch64-apple-darwin", .source = "/s", .out = "/o", .nowhere = "/n" };
    var linux = mac;
    linux.host = "aarch64-unknown-linux-gnu";
    const Row = struct { Call, []const S, ?S };
    for ([_]Row{
        .{ mac, &.{ "-Wl,-z,relro", "a.c" }, "ld: unknown options" },
        .{ mac, &.{ "-Wl,-z,now", "a.c" }, "ld: unknown options" },
        .{ mac, &.{ "-Wl,-z,noexecstack", "a.c" }, "ld: unknown options" },
        .{ mac, &.{ "-Wl,-z,relro,-z,now", "a.c" }, "ld: unknown options" },
        .{ mac, &.{ "-Wl,-z", "-Wl,relro", "a.c" }, "ld: unknown options" },
        .{ mac, &.{ "-z", "relro", "a.c" }, "ld: unknown options" },
        .{ mac, &.{ "a.c", "-Wl,--as-needed" }, "ld: unknown options" },
        .{ mac, &.{ "-V", "a.c" }, "error: unknown clang option" },
        .{ linux, &.{"-dumpfullversion"}, "error: unknown clang option" },
        .{ linux, &.{"-dumpversion"}, null },
        .{ mac, &.{ "-I", "-V", "-E", "-" }, null },
        .{ mac, &.{ "--include", "-V", "-E", "-" }, null },
        .{ mac, &.{ "-I", "-Wl,-z,relro", "-c", "a.c" }, null },
        .{ mac, &.{ "--include", "-Wl,-z,relro", "-c", "a.c" }, null },
        .{ mac, &.{ "-Wl,-z,relro", "-c", "a.c" }, null },
        .{ mac, &.{ "-Wl,-dead_strip", "a.c" }, null },
        .{ mac, &.{ "--target=aarch64-linux-gnu", "-Wl,-z,relro", "a.c" }, null },
        .{ mac, &.{ "--target=arm64-apple-macosx", "-Wl,-z,relro", "a.c" }, "ld: unknown options" },
        .{ linux, &.{ "--target=arm64-apple-macosx", "-Wl,-z,relro", "a.c" }, "ld: unknown options" },
        .{ mac, &.{ "-shared", "-Wl,-soname,x", "a.c" }, "ld: unknown options" },
        .{ linux, &.{ "-Wl,-z,relro", "a.c" }, null },
        .{ linux, &.{ "-Wl,-z,now", "a.c" }, null },
        .{ linux, &.{ "-Wl,-z,noexecstack", "a.c" }, null },
        .{ linux, &.{ "-Wl,-z,relro,-z,now", "a.c" }, null },
        .{
            linux,
            &.{ "-fPIE", "-pie", "-Wl,-z,pack-relative-relocs", "-o", "x", "a.c" },
            "ld.lld: error: unknown -z value",
        },
        .{ linux, &.{ "-Wl,-z,pack-relative-relocs", "-c", "a.c" }, null },
        .{ mac, &.{ "-Wl,-z,pack-relative-relocs", "a.c" }, "ld: unknown options" },
    }) |row| {
        const got = unknown(row[0], "cc", row[1]);
        try t.expectEqualStrings(row[2] orelse "", if (got) |g| g[0] else "");
    }
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    try t.expectEqualStrings("ld\n", (try told(arena.allocator(), &.{"-print-prog-name=ld"})).?);
    try t.expectEqual(null, unknown(mac, "x86_64-linux-gnu-gcc", &.{ "-Wl,-z,relro", "a.c" }));
    try t.expectEqual(null, try told(arena.allocator(), &.{ "-I", "-print-search-dirs", "-E", "-" }));
    try t.expectEqual(null, try told(arena.allocator(), &.{ "--include", "-print-search-dirs", "-E", "-" }));
    try t.expectEqual(null, try told(arena.allocator(), &.{ "-z", "-print-search-dirs", "-E", "-" }));
    try t.expectEqual(null, try told(arena.allocator(), &.{ "-Wl,-z", "-print-search-dirs", "-E", "-" }));
    try t.expectEqual(null, try told(arena.allocator(), &.{ "-I", "-print-prog-name=ld", "-E", "-" }));
    try t.expectEqual(null, try told(arena.allocator(), &.{ "--include", "-print-prog-name=ld", "-E", "-" }));
    try t.expectEqual(null, try told(arena.allocator(), &.{ "-c", "a.c" }));
    try t.expectEqualStrings("@list", unknown(mac, "ar", &.{ "cr", "liba.a", "@list" }).?[1]);
    try t.expectEqual(null, unknown(linux, "ar", &.{ "cr", "liba.a", "@list" }));
}

test "rust.host native tool passes known flags in Zig's words and refuses the rest" {
    var arena = heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const t = std.testing;
    const call: Call = .{ .host = "aarch64-apple-darwin", .source = "/s", .out = "/o", .nowhere = "/n" };
    const head = "-fno-sanitize=undefined -ffile-prefix-map=/o=out -ffile-prefix-map=/s=src";
    const good = [_]struct { S, S, S }{
        // Feature probes link a program. Leave linker selection to the pinned compiler (#3378).
        .{
            "clang",
            "-O3 /s/probe.c -Wno-unused-parameter -o /o/probe",
            "cc -target aarch64-macos " ++ head ++ " -O3 /s/probe.c -Wno-unused-parameter -o /o/probe",
        },
        .{
            "cc",
            "-O3 -I include -include/s/x.h -DX=1 --target=arm64-apple-macosx -mmacosx-version-min=11.0 -c a.c -o /o/a.o",
            "cc -target aarch64-macos.11.0 " ++ head ++ " -O3 -I include -include/s/x.h -DX=1 -c a.c -o /o/a.o",
        },
        .{
            "cc",
            "--include=/s/prefix.h -c a.c -o /o/a.o",
            "cc -target aarch64-macos " ++ head ++ " -include /s/prefix.h -c a.c -o /o/a.o",
        },
        .{
            "cc",
            "--include /s/prefix.h -c a.c -o /o/a.o",
            "cc -target aarch64-macos " ++ head ++ " -include /s/prefix.h -c a.c -o /o/a.o",
        },
        .{ "clang++", "-arch arm64 -std=c++17 -E x.cc", "c++ -target aarch64-macos " ++ head ++ " -std=c++17 -E x.cc" },
        .{ "cc", "--target=x86_64-apple-macosx10.12 -c a.c", "cc -target x86_64-macos.10.12 " ++ head ++ " -c a.c" },
        .{ "cc", "-c a.c -o /dev/null", "cc -target aarch64-macos " ++ head ++ " -c a.c -o /n" },
        .{ "cc", "-c a.c -o NUL", "cc -target aarch64-macos " ++ head ++ " -c a.c -o /n" },
        .{
            "clang",
            "--target=x86_64-pc-windows-msvc -c a.c",
            "cc -target x86_64-windows-gnu " ++ head ++ " -c a.c",
        },
        .{
            "clang",
            "--target=x86_64-pc-windows-gnu -c a.c",
            "cc -target x86_64-windows-gnu " ++ head ++ " -c a.c",
        },
        .{
            "clang",
            "--target=aarch64-pc-windows-msvc -c a.c",
            "cc -target aarch64-windows-gnu " ++ head ++ " -c a.c",
        },
        .{ "cc", "-c a.c -o/o/a.o", "cc -target aarch64-macos " ++ head ++ " -c a.c -o /o/a.o" },
        .{
            "cc",
            "-static -xobjective-c -fobjc-exceptions -c a.m",
            "cc -target aarch64-macos " ++ head ++ " -static -xobjective-c -fobjc-exceptions -c a.m",
        },
        .{ "cc", "-arch x86_64 -c a.c", "cc -target x86_64-macos " ++ head ++ " -c a.c" },
        .{
            "cc",
            "-march=armv8.2-a+fp16+simd -c a.S",
            "cc -target aarch64-macos " ++ head ++ " -mcpu=generic+v8_2a+fullfp16+neon -c a.S",
        },
        .{
            "x86_64-linux-gnu-gcc",
            "-m64 -march=x86-64 -c a.c",
            "cc -target x86_64-linux-gnu " ++ head ++ " -m64 -march=x86_64 -c a.c",
        },
        .{
            "cc",
            "-march=x86-64 -I -march=x86-64 --target=x86_64-unknown-linux-gnu -c a.c",
            "cc -target x86_64-linux-gnu " ++ head ++ " -march=x86_64 -I -march=x86-64 -c a.c",
        },
        .{
            "x86_64-linux-gnu-gcc",
            "-march=x86-64 --target=aarch64-linux-gnu -c a.c",
            "cc -target aarch64-linux-gnu " ++ head ++ " -march=x86-64 -c a.c",
        },
        .{ "x86_64-linux-gnu-gcc", "-c a.c", "cc -target x86_64-linux-gnu " ++ head ++ " -c a.c" },
        .{ "aarch64-linux-musl-g++", "-c a.cc", "c++ -target aarch64-linux-musl " ++ head ++ " -c a.cc" },
        .{
            "x86_64-linux-gnu-gcc",
            "--target=x86_64-unknown-linux-gnu -c a.c",
            "cc -target x86_64-linux-gnu " ++ head ++ " -c a.c",
        },
        .{ "x86_64-linux-gnu-ar", "cq /o/liba.a /o/a.o", "ar cq /o/liba.a /o/a.o" },
        .{ "x86_64-linux-gnu-ranlib", "--version", "ranlib --version" },
        .{
            "x86_64-linux-gnu-gcc",
            "-fsanitize-undefined-strip-path-components=-1 -c a.c",
            "cc -target x86_64-linux-gnu " ++ head ++ " -fsanitize-undefined-strip-path-components=-1 -c a.c",
        },
        .{
            "cc",
            "--param ssp-buffer-size=4 -c a.c",
            "cc -target aarch64-macos " ++ head ++ " --param ssp-buffer-size=4 -c a.c",
        },
        .{ "cc", "-Wp,-MD,sub/a.d -c a.c", "cc -target aarch64-macos " ++ head ++ " -MMD -MF sub/a.d -c a.c" },
        .{ "cc", "-MD -MP -MF a.d -c a.c", "cc -target aarch64-macos " ++ head ++ " -MMD -MP -MF a.d -c a.c" },
        .{ "cc", "-M a.c", "cc -target aarch64-macos " ++ head ++ " -MM a.c" },
        .{
            "cc",
            "-dynamiclib -Wl,-single_module -Wl,-no_fixup_chains -Wl,-install_name,/x a.c",
            "cc -target aarch64-macos " ++ head ++ " -dynamiclib -Wl,-install_name,/x a.c",
        },
        .{
            "cc",
            "-nostdlib -Wl,-r -o /o/a.o b.o",
            "cc -target aarch64-macos " ++ head ++ " -nostdlib -r -o /o/a.o b.o",
        },
        .{
            "cc",
            "-Wl,-exported_symbols_list,l a.c",
            "cc -target aarch64-macos " ++ head ++ " -Wl,-exported_symbols_list,l a.c",
        },
        .{
            "x86_64-linux-gnu-gcc",
            "-Wl,-z,relro -Wl,-z,now -Wl,-z,noexecstack a.c -o /o/a",
            "cc -target x86_64-linux-gnu " ++ head ++ " -Wl,-z,relro -Wl,-z,now -Wl,-z,noexecstack a.c -o /o/a",
        },
        .{
            "x86_64-linux-gnu-gcc",
            "-Wl,-z,relro,-z,now a.c -o /o/a",
            "cc -target x86_64-linux-gnu " ++ head ++ " -Wl,-z,relro,-z,now a.c -o /o/a",
        },
        .{
            "x86_64-linux-gnu-gcc",
            "-Wl,-z -Wl,relro -z now -z noexecstack a.c -o /o/a",
            "cc -target x86_64-linux-gnu " ++ head ++ " -Wl,-z,relro -Wl,-z,now -Wl,-z,noexecstack a.c -o /o/a",
        },
        .{ "cc", "--version", "cc -target aarch64-macos --version -E" },
        .{ "cc", "-E -", "cc -target aarch64-macos " ++ head ++ " -E -" },
        .{ "cc", "-x c -E -", "cc -target aarch64-macos " ++ head ++ " -x c -E -" },
        .{ "cc", "-x c -c - -o /o/a.o", "cc -target aarch64-macos " ++ head ++ " -x c -c - -o /o/a.o" },
        .{ "cc", "-xc -c - -o /o/a.o", "cc -target aarch64-macos " ++ head ++ " -xc -c - -o /o/a.o" },
        .{ "cc", "-x c -o /o/probe -", "cc -target aarch64-macos " ++ head ++ " -x c -o /o/probe -" },
        .{ "cc", "-E -o - -", "cc -target aarch64-macos " ++ head ++ " -E -o - -" },
        .{ "cc", "-E -o- -", "cc -target aarch64-macos " ++ head ++ " -E -o - -" },
        .{ "cc", "-o - -E -", "cc -target aarch64-macos " ++ head ++ " -o - -E -" },
        .{ "c++", "-x c++ -E -", "c++ -target aarch64-macos " ++ head ++ " -x c++ -E -" },
        .{ "cc", "-c -", "cc -target aarch64-macos " ++ head ++ " -c -" },
        .{ "ar", "cqD /o/liba.a /o/a.o", "ar cqD /o/liba.a /o/a.o" },
        .{ "ar", "t /s/liba.a", "ar t /s/liba.a" },
        .{ "ranlib", "/o/liba.a", "ranlib /o/liba.a" },
    };
    var why: S = "";
    for (good) |case| {
        const args = try argv(a, call, .{ .program = case[0], .cwd = "/s", .args = try words(a, case[1]) }, &why);
        try t.expectEqualStrings(case[2], try mem.join(a, " ", args));
    }
    try t.expectEqual(
        3,
        (try argv(a, call, .{ .program = "ar", .cwd = "/o/sub", .args = &.{ "x", "/o/liba.a" } }, &why)).len,
    );
    const win: Call = .{ .host = "x86_64-pc-windows-msvc", .source = "C:\\s", .out = "C:\\o", .nowhere = "C:\\n" };
    _ = try argv(a, win, .{ .program = "cc", .cwd = "C:\\s", .args = &.{ "-c", "a.c", "-o", "C:\\o\\a.o" } }, &why);
    try t.expectError(
        error.NativeOutputOutsideOutDir,
        argv(a, win, .{ .program = "cc", .cwd = "C:\\s", .args = &.{ "-c", "a.c", "-o", "C:\\s\\a.o" } }, &why),
    );
    try t.expectError(
        error.NativeOutputOutsideOutDir,
        argv(a, win, .{ .program = "cc", .cwd = "C:\\s", .args = &.{ "-c", "a.c", "-o", "C:\\o\\..\\s\\a.o" } }, &why),
    );
    const win_drive: Call = .{ .host = "x86_64-pc-windows-msvc", .source = "C:\\s", .out = "C:\\", .nowhere = "C:\\n" };
    _ = try argv(a, win_drive, .{ .program = "cc", .cwd = "C:\\s", .args = &.{ "-c", "a.c", "-o", "C:\\a.o" } }, &why);
    const bad = [_]struct { S, S, anyerror }{
        .{ "ld", "", error.UnknownNativeTool },
        .{ "cc", "@flags", error.InvalidNativeArgument },
        .{ "cc", "-c a.c -o ../o/../s/a.o", error.NativeOutputOutsideOutDir },
        .{ "cc", "-c a.c -o/s/a.o", error.NativeOutputOutsideOutDir },
        .{ "cc", "-c a.c -o /out/a.o", error.NativeOutputOutsideOutDir },
        .{ "ar", "cq liba.a a.o", error.NativeOutputOutsideOutDir },
        .{ "ar", "x /o/liba.a", error.NativeOutputOutsideOutDir },
        .{ "ar", "xo /o/liba.a", error.UnsupportedNativeFlag },
        .{ "ar", "t -M", error.UnsupportedNativeFlag },
        .{ "cc", "--target=wasm32-unknown-unknown -c a.c", error.UnsupportedNativeTarget },
        .{ "cc", "-arch i386 -c a.c", error.UnsupportedNativeTarget },
        .{ "x86_64-linux-gnu-gcc", "-arch x86_64 -c a.c", error.UnsupportedNativeTarget },
        .{ "cc", "--target=x86_64-unknown-linux-gnux32 -c a.c", error.UnsupportedNativeTarget },
        .{ "cc", "--param inline-unit-growth=9 -c a.c", error.UnsupportedNativeFlag },
        .{ "cc", "-c a.c --param", error.InvalidNativeArgument },
        .{ "cc", "-shared -Wl,-exported_symbols_list,l a.c", error.UnsupportedNativeFlag },
        .{ "cc", "-Wl,-force_load,a,-x a.c", error.UnsupportedNativeFlag },
        .{ "cc", "-Wl,-z", error.InvalidNativeArgument },
        .{ "cc", "-Wl,-z relro a.c", error.UnsupportedNativeFlag },
        .{ "cc", "-Wl,-z -Wl,origin a.c", error.UnsupportedNativeFlag },
        .{ "cc", "-z", error.InvalidNativeArgument },
        .{ "cc", "-z origin a.c", error.UnsupportedNativeFlag },
        .{ "cc", "-E - -", error.InvalidNativeArgument },
        .{ "cc", "-x c -c - - -o /o/a.o", error.InvalidNativeArgument },
        .{ "cc", "-E - -o", error.InvalidNativeArgument },
        .{ "cc", "-I - -c a.c", error.UnsupportedNativeFlag },
        .{ "cc", "-D - -c a.c", error.UnsupportedNativeFlag },
        .{ "cc", "-include - -c a.c", error.UnsupportedNativeFlag },
        .{ "cc", "--include - -c a.c", error.UnsupportedNativeFlag },
        .{ "cc", "--include=- -c a.c", error.UnsupportedNativeFlag },
        .{ "cc", "--include= -c a.c", error.UnsupportedNativeFlag },
        .{ "cc", "-c a.c --include", error.InvalidNativeArgument },
        .{ "cc", "--include/s/x.h -c a.c", error.UnsupportedNativeFlag },
        .{ "cc", "-MF - -c a.c", error.UnsupportedNativeFlag },
        .{ "cc", "-c a.c -o -", error.UnsupportedNativeFlag },
        .{ "cc", "-E -c -x c - -o -", error.UnsupportedNativeFlag },
        .{ "cc", "-S a.c -o -", error.UnsupportedNativeFlag },
        .{ "cc", "-S a.c -o-", error.UnsupportedNativeFlag },
        .{ "cc", "a.c -o -", error.UnsupportedNativeFlag },
        .{ "ar", "-", error.UnsupportedNativeFlag },
        .{ "ar", "- /o/liba.a", error.UnsupportedNativeFlag },
        .{ "ar", "cq /o/liba.a -", error.UnsupportedNativeFlag },
        .{ "ar", "t -", error.UnsupportedNativeFlag },
        .{ "ranlib", "-", error.UnsupportedNativeFlag },
    };
    for (bad) |case| {
        try t.expectError(
            case[2],
            argv(a, call, .{ .program = case[0], .cwd = "/s", .args = try words(a, case[1]) }, &why),
        );
    }
    // `-o -` / `-o-` without preprocessing is rejected even when cwd is inside OUT_DIR.
    for ([_]S{ "-c a.c -o -", "-x c -c - -o -", "-S a.c -o-", "-E -c -x c - -o -", "a.c -o -" }) |case| {
        try t.expectError(
            error.UnsupportedNativeFlag,
            argv(a, call, .{ .program = "cc", .cwd = "/o", .args = try words(a, case) }, &why),
        );
    }
    for ([_]S{
        "-fplugin=x.so",    "-Xclang",
        "-B/bin",           "--sysroot=/",
        "-Wl,-x",           "-Wl,-z,origin",
        "-Wl,-z,execstack", "-Wl,-z,relro,-z,origin",
        "-Wl,-z,relro,now", "-Wl,-z,relro,",
        "-Wl,-z,",          "-Wl,-z,relro,-rpath,/tmp",
        "-Wl,-rpath,/tmp",  "-Wl,--script=foo.ld",
        "-Wp,-MD,a,-DX",    "-mllvm",
        "-fuse-ld=/bin/sh", "-specs=x",
        "--config=x",       "-march=native",
        "-march=armv7-a",   "-march=armv8-a+new",
        "--include=",       "--include=-",
    }) |flag| {
        try t.expectError(
            error.UnsupportedNativeFlag,
            argv(a, call, .{ .program = "cc", .cwd = "/s", .args = &.{ flag, "-c", "a.c" } }, &why),
        );
        try t.expectEqualStrings(flag, why);
    }
    try t.expectError(
        error.UnsupportedNativeFlag,
        argv(a, call, .{ .program = "cc", .cwd = "/s", .args = &.{ "--include", "", "-c", "a.c" } }, &why),
    );
    try t.expectEqualStrings("--include", why);
}

test "rust.host preprocessed assembly gives dependencies to the preprocessor and the object to the assembler" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const call = Call{ .host = "x86_64-unknown-linux-gnu", .source = "/s", .out = "/o", .nowhere = "/n" };
    var why: S = "";
    const raw = try words(a, "-I include.S -D VALUE=7 -MD -MF /o/file.d -c -o/o/file.o file.S");
    const cmd = try argv(a, call, .{ .program = "cc", .cwd = "/s", .args = raw }, &why);
    const plan = (try assembly(a, cmd, "/cache/one.s")).?;
    const base =
        "cc -target x86_64-linux-gnu -fno-sanitize=undefined -ffile-prefix-map=/o=out -ffile-prefix-map=/s=src -I include.S";
    try t.expectEqualStrings(
        base ++
            " -D VALUE=7 -MMD -MF /o/file.d -E -o /cache/one.s file.S -MQ /o/file.o -Wno-unused-command-line-argument",
        try mem.join(a, " ", plan.preprocess),
    );
    try t.expectEqualStrings(
        base ++ " -c -o /o/file.o /cache/one.s -Wno-unused-command-line-argument",
        try mem.join(a, " ", plan.assemble),
    );
    const inc_raw = try words(a, "--include=/s/prefix.h --include /s/extra.h -c -o /o/file.o file.S");
    const inc_cmd = try argv(a, call, .{ .program = "cc", .cwd = "/s", .args = inc_raw }, &why);
    const inc_plan = (try assembly(a, inc_cmd, "/cache/inc.s")).?;
    const inc_base =
        "cc -target x86_64-linux-gnu -fno-sanitize=undefined -ffile-prefix-map=/o=out -ffile-prefix-map=/s=src";
    try t.expectEqualStrings(
        inc_base ++
            " -include /s/prefix.h -include /s/extra.h -E -o /cache/inc.s file.S -Wno-unused-command-line-argument",
        try mem.join(a, " ", inc_plan.preprocess),
    );
    try t.expectEqualStrings(
        inc_base ++ " -c -o /o/file.o /cache/inc.s -Wno-unused-command-line-argument",
        try mem.join(a, " ", inc_plan.assemble),
    );
    const explicit = (try assembly(
        a,
        try words(a, "cc -target x86_64-linux-gnu -x assembler-with-cpp -c code -o /o/code.o -MMD -MT named"),
        "/cache/two.s",
    )).?;
    try t.expectEqualStrings(
        "cc -target x86_64-linux-gnu -x assembler-with-cpp -E code -o /cache/two.s -MMD -MT named -MF /o/code.d -Wno-unused-command-line-argument",
        try mem.join(a, " ", explicit.preprocess),
    );
    const stdin_asm = (try assembly(
        a,
        try words(a, "cc -target x86_64-linux-gnu -x assembler-with-cpp -c - -o /o/code.o"),
        "/cache/three.s",
    )).?;
    try t.expectEqualStrings(
        "cc -target x86_64-linux-gnu -x assembler-with-cpp -E - -o /cache/three.s -Wno-unused-command-line-argument",
        try mem.join(a, " ", stdin_asm.preprocess),
    );
    try t.expectEqualStrings(
        "cc -target x86_64-linux-gnu -c /cache/three.s -o /o/code.o -Wno-unused-command-line-argument",
        try mem.join(a, " ", stdin_asm.assemble),
    );
    for ([_]S{
        "-c file.s",                    "-c -I file.S other.c", "-x c -c file.S",
        "-E file.S",                    "-MM file.S",           "-c one.S two.S",
        "-c file.S -include prefix -E",
    }) |args| {
        const command = try argv(
            a,
            call,
            .{ .program = "cc", .cwd = "/s", .args = try words(a, try mem.concat(a, u8, &.{ args, " -o /o/file.o" })) },
            &why,
        );
        try t.expect(try assembly(a, command, "/cache/one.s") == null);
    }
}

fn words(a: A, text: S) ![]const S {
    var out: ArrayList(S) = .empty;
    var it = mem.tokenizeScalar(u8, text, ' ');
    while (it.next()) |word| try out.append(a, word);
    return out.items;
}

test "rust.host native tool detects standalone dash standard input only for C and C++ compilers" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]struct { S, S, bool }{
        .{ "cc", "-E -", true },
        .{ "cc", "-x c -c - -o /o/a.o", true },
        .{ "cc", "-E -o - -", true },
        .{ "cc", "-E -o- -", true },
        .{ "c++", "-x c++ -E -", true },
        .{ "x86_64-linux-gnu-gcc", "-dM -E -", true },
        .{ "cc", "-I --version -E -", true },
        .{ "cc", "--include --version -E -", true },
        .{ "cc", "-z relro -E -", true },
        .{ "cc", "-Wl,-z -Wl,relro -E -", true },
        .{ "cc", "-E -o - a.c", false },
        .{ "cc", "-I - -c a.c", false },
        .{ "cc", "--include - -c a.c", false },
        .{ "cc", "-E - --include", false },
        .{ "cc", "-z - -c a.c", false },
        .{ "cc", "-Wl,-z - -c a.c", false },
        .{ "cc", "-D - -c a.c", false },
        .{ "cc", "-E - -", false },
        .{ "cc", "--version -", false },
        .{ "cc", "-V -", false },
        .{ "cc", "-version -", false },
        .{ "cc", "-print-search-dirs -", false },
        .{ "cc", "-print-prog-name=ld -", false },
        .{ "cc", "-E - -o", false },
        .{ "ar", "cq /o/liba.a -", false },
        .{ "ranlib", "-", false },
        .{ "rustc", "-", false },
    }) |case| {
        try t.expectEqual(case[2], readsStdin(case[0], try words(a, case[1])));
    }
}

test "rust.host native tool response file eligibility preserves macOS ar refusal" {
    const t = std.testing;
    const mac: Call = .{ .host = "aarch64-apple-darwin", .source = "/s", .out = "/o", .nowhere = "/n" };
    var linux = mac;
    linux.host = "x86_64-unknown-linux-gnu";
    for ([_]struct { Call, S, bool }{
        .{ mac, "cc", true },
        .{ mac, "c++", true },
        .{ mac, "clang", true },
        .{ mac, "gcc", true },
        .{ mac, "x86_64-linux-gnu-ar", true },
        .{ mac, "ranlib", true },
        .{ mac, "ar", false },
        .{ linux, "ar", true },
        .{ linux, "cc", true },
        .{ linux, "x86_64-linux-gnu-gcc", true },
        .{ linux, "ld", false },
        .{ linux, "rustc", false },
    }) |case| {
        try t.expectEqual(case[2], expandsResponseFiles(case[0], case[1]));
    }
}

test "rust.host native tool tokenizes response files with GNU quoting and bounds" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var why: S = "";

    try t.expectEqualDeep(
        @as([]const S, &.{}),
        try tokenizeResponseFile(a, " \t\r\n\x0b\x0c ", response_args_limit, response_total_bytes_limit, &why),
    );
    try t.expectEqualDeep(
        @as([]const S, &.{ "-DFOO=1", "-I", "my dir", "a.c", "-o", "/o/a.o" }),
        try tokenizeResponseFile(
            a,
            " -DFOO=1\t-I\r\nmy\\ dir\x0ba.c\x0c-o /o/a.o\r\n",
            response_args_limit,
            response_total_bytes_limit,
            &why,
        ),
    );
    try t.expectEqualDeep(
        @as([]const S, &.{
            "-DA=a\"b\\c\\nd",
            "-DB=a\\b \"c\"",
            "-DC=x yz",
            "",
            "",
            "a\\b",
            "a\"b",
            "axb",
        }),
        try tokenizeResponseFile(
            a,
            "-DA=\"a\\\"b\\\\c\\nd\" '-DB=a\\b \"c\"' -D\"C=x y\"'z' \"\" '' a\\\\b a\\\"b a\\xb",
            response_args_limit,
            response_total_bytes_limit,
            &why,
        ),
    );
    try t.expectEqualDeep(
        @as([]const S, &.{"abc\\"}),
        try tokenizeResponseFile(a, "\"abc\\\\\"", response_args_limit, response_total_bytes_limit, &why),
    );
    // GNU libiberty line continuation (`\<LF>`) and double-quoted `\$` / `` \` `` escapes.
    try t.expectEqualDeep(
        @as([]const S, &.{ "-DFOO=ab", "-DBAR=xy", "-DDOLLAR=a$b", "-DTICK=a`b", "-DLONE=1" }),
        try tokenizeResponseFile(
            a,
            "-DFOO=a\\\nb -DBAR=\"x\\\ny\" -DDOLLAR=\"a\\$b\" -DTICK=\"a\\`b\" \\\n-DLONE=1",
            response_args_limit,
            response_total_bytes_limit,
            &why,
        ),
    );

    for ([_]S{
        "\"unterminated",
        "'unterminated",
        "\"trailing\\\"",
        "trailing\\",
        "bad\x00byte",
        "bad\\\x00byte",
        "'bad\x00byte'",
        "\"bad\x00byte\"",
    }) |bad| {
        try t.expectError(
            error.InvalidNativeArgument,
            tokenizeResponseFile(a, bad, response_args_limit, response_total_bytes_limit, &why),
        );
    }

    try t.expectError(
        error.InvalidNativeArgument,
        tokenizeResponseFile(a, "a b c", 2, response_total_bytes_limit, &why),
    );
    try t.expect(mem.find(u8, why, "2") != null);

    try t.expectError(
        error.InvalidNativeArgument,
        tokenizeResponseFile(a, "abcd", response_args_limit, 3, &why),
    );
    try t.expect(mem.find(u8, why, "3") != null);
}
