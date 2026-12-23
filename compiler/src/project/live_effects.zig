//! In-memory additions to the pinned std, only in an uncached live library.
//! Preserve the original function as a private helper. Require exactly one
//! definition so a changed pin cannot silently turn observation off.
const std = @import("std");
const A = std.mem.Allocator;
const S = []const u8;

fn wrap(a: A, src: *S, comptime signature: S, comptime body: S) !void {
    const head = signature ++ " {";
    if (std.mem.count(u8, src.*, head) != 1) return error.LiveLibraryMismatch;
    const at = comptime (std.mem.find(u8, signature, "fn ") orelse unreachable) + 3;
    src.* = try std.mem.replaceOwned(u8, a, src.*, head, head ++ "\nuse crate::__blaze_effects::{self as log, Act};\n" ++ body ++ "\n}\nfn observed_" ++ head[at..]);
}

pub fn source(a: A, path: S, input: S) !S {
    const file = try @import("../rust/paths.zig").slashed(a, path);
    var src = input;
    if (std.mem.endsWith(u8, file, "/std/src/lib.rs")) {
        return std.mem.concat(a, u8, &.{ input, "\n", @embedFile("live_effects.bl") });
    } else if (std.mem.endsWith(u8, file, "/std/src/sys/fs/unix.rs")) {
        try wrap(a, &src, "pub fn open(path: &Path, opts: &OpenOptions) -> io::Result<File>",
            \\let act = if opts.create || opts.create_new { Act::Create }
            \\    else if opts.write || opts.append || opts.truncate { Act::Write }
            \\    else { Act::Read };
            \\log::observe(act, path.to_string_lossy().into_owned(), Self::observed_open(path, opts))
        );
        try wrap(a, &src, "pub fn mkdir(&self, p: &Path) -> io::Result<()>", "log::observe(Act::Create, p.to_string_lossy().into_owned(), self.observed_mkdir(p))");
    } else if (std.mem.endsWith(u8, file, "/std/src/sys/fs/mod.rs")) {
        inline for (.{
            .{ "read_dir", "ReadDir", "Read" },
            .{ "remove_file", "()", "Remove" },
            .{ "remove_dir", "()", "Remove" },
            .{ "remove_dir_all", "()", "Remove" },
            .{ "read_link", "PathBuf", "Read" },
            .{ "metadata", "FileAttr", "Read" },
            .{ "symlink_metadata", "FileAttr", "Read" },
            .{ "exists", "bool", "Read" },
            .{ "canonicalize", "PathBuf", "Read" },
        }) |op| {
            try wrap(a, &src, "pub fn " ++ op[0] ++ "(path: &Path) -> io::Result<" ++ op[1] ++ ">", "log::observe(Act::" ++ op[2] ++ ", path.to_string_lossy().into_owned(), observed_" ++ op[0] ++ "(path))");
        }
        inline for (.{ "rename", "rename_noreplace" }) |name| {
            try wrap(a, &src, "pub fn " ++ name ++ "(old: &Path, new: &Path) -> io::Result<()>", "let r = observed_" ++ name ++ "(old, new); log::observe(Act::Create, new.to_string_lossy().into_owned(), log::observe(Act::Remove, old.to_string_lossy().into_owned(), r))");
        }
    } else if (std.mem.endsWith(u8, file, "/std/src/sys/process/unix/unix.rs")) {
        try wrap(a, &src, "pub fn spawn(\n        &mut self,\n        default: Stdio,\n        needs_stdin: bool,\n    ) -> io::Result<(Process, StdioPipes)>", "Err(log::denied_program(self.get_program()))");
        try wrap(a, &src, "pub fn exec(&mut self, default: Stdio) -> io::Error", "log::denied_program(self.get_program())");
    } else if (std.mem.endsWith(u8, file, "/std/src/sys/env/unix.rs")) {
        try wrap(a, &src, "pub fn getenv(k: &OsStr) -> Option<OsString>", "let value = observed_getenv(k); log::env(k, value.is_none()); value");
    } else if (std.mem.endsWith(u8, file, "/std/src/sys/net/connection/socket/mod.rs")) {
        inline for (.{ "TcpStream", "TcpListener", "UdpSocket" }) |ty| {
            const act = if (comptime std.mem.eql(u8, ty, "TcpStream")) "Connect" else "Listen";
            try wrap(a, &src, "fn inner(addr: &SocketAddr) -> io::Result<" ++ ty ++ ">", "log::observe(Act::" ++ act ++ ", crate::string::ToString::to_string(addr), observed_inner(addr))");
        }
        try wrap(a, &src, "pub fn connect_timeout(addr: &SocketAddr, timeout: Duration) -> io::Result<TcpStream>", "log::observe(Act::Connect, crate::string::ToString::to_string(addr), Self::observed_connect_timeout(addr, timeout))");
        try wrap(a, &src, "pub fn lookup_host(host: &str, port: u16) -> io::Result<LookupHost>", "log::observe(Act::Connect, log::endpoint(host, port), observed_lookup_host(host, port))");
    }
    return src;
}

test "live library rejects changed or ambiguous hook signatures" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const path = "/library/std/src/sys/env/unix.rs";
    const src = "pub fn getenv(k: &OsStr) -> Option<OsString> { None }";
    const result = try source(a, path, src);
    try t.expectEqual(1, std.mem.count(u8, result, "fn observed_getenv"));
    try t.expectError(error.LiveLibraryMismatch, source(a, path, ""));
    try t.expectError(error.LiveLibraryMismatch, source(a, path, src ++ src));
}

test "the hooks parse as the Rust of the library that they are added to" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try @import("../rust/live_source.zig").expectParses(arena.allocator(), "live_effects.bl", @embedFile("live_effects.bl"), .rust2024);
}
