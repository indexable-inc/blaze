//! Modules on disk and `packages/live`, which loads them: packages/live/live-code.md.
const std = @import("std");
const commands = @import("commands.zig");
const confined = @import("confined.zig");
const Library = @import("library.zig").Library;
const Target = @import("../codegen/executable.zig").Target;
const pool = @import("../fast/work_pool.zig");
const general = @import("../fast/general.zig").general;
const S = []const u8;
const mem = std.mem;
const testing = std.testing;

const rules =
    \\pub struct World { pub ticks: u64, pub names: Vec<String>, pub kind: Kind }
    \\pub enum Kind { Still, Moving(u32) }
    \\const BY: u64 = 1;
    \\#[blaze::module]
    \\pub fn step(world: &mut World, at: usize) -> Result<usize, String> {
    \\    world.ticks += BY;
    \\    world.names.push(format!("tick {}", world.ticks));
    \\    if at == 100 { return Err(String::from("no such name")); }
    \\    Ok(world.names[at].len())
    \\}
;

const host =
    \\use blaze_live::{Code, LoadError};
    \\use rules::{Kind, World};
    \\use std::ffi::{CString, c_char, c_int, c_void};
    \\type Step = fn(&mut World, usize) -> Result<usize, String>;
    \\unsafe extern "C" {
    \\    fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
    \\    fn dlclose(handle: *mut c_void) -> c_int;
    \\}
    \\fn loaded(file: &str) -> bool {
    \\    let name = CString::new(file).unwrap();
    \\    // Even an RTLD_NOLOAD probe must release its handle before we test unloading.
    \\    let handle = unsafe { dlopen(name.as_ptr(), 0x10 | 2) };
    \\    if handle.is_null() { return false; }
    \\    assert_eq!(unsafe { dlclose(handle) }, 0);
    \\    true
    \\}
    \\fn main() {
    \\    let files: Vec<String> = std::env::args().skip(1).collect();
    \\    let open = |i: usize| unsafe { Code::<Step>::open(files[i].as_ref()) };
    \\    let mut world = World { ticks: 0, names: vec!["first".into()], kind: Kind::Moving(7) };
    \\    let mut code = open(0).unwrap();
    \\    assert_eq!(code.call((&mut world, 1)), Ok(Ok(6)));
    \\    assert_eq!(code.call((&mut world, 100)), Ok(Err("no such name".to_string())));
    \\    let panic = code.call((&mut world, 9)).unwrap_err();
    \\    assert_eq!(panic.message, "index out of bounds: the len is 4 but the index is 9");
    \\    assert!(panic.place.contains("lib.rs:9:"), "{}", panic.place);
    \\    assert_eq!(code.call((&mut world, 0)), Ok(Ok(5)));
    \\    assert_eq!(world.ticks, 4);
    \\    code = open(1).unwrap();
    \\    assert!(!loaded(&files[0]));
    \\    assert_eq!(code.call((&mut world, 0)), Ok(Ok(5)));
    \\    assert_eq!(world.ticks, 1004);
    \\    assert_eq!(world.names, ["first", "tick 1", "tick 2", "tick 3", "tick 4", "tick 1004"]);
    \\    assert!(matches!(world.kind, Kind::Moving(7)));
    \\    match open(2) {
    \\        Err(LoadError::Type(x)) => assert_eq!((&*x.name, x.module.as_deref(), x.program.as_deref()), ("rules::World.ticks", Some("u32 at 32"), Some("u64 at 32"))),
    \\        Err(other) => panic!("{other}"),
    \\        Ok(_) => panic!("loaded"),
    \\    }
    \\    assert!(!loaded(&files[2]) && loaded(&files[1]));
    \\    std::thread::scope(|s| { s.spawn(|| code.call((&mut world, 9)).unwrap_err()); });
    \\    drop(code);
    \\    assert!(!loaded(&files[1]));
    \\    std::process::exit(37);
    \\}
;

const Trial = struct {
    a: mem.Allocator,
    tmp: testing.TmpDir,
    dir: S,
    lease: pool.SharedPoolLease,
    lib: Library,

    fn open(t: *Trial, a: mem.Allocator) !void {
        const io = testing.io;
        if (Target.host != .aarch64_macos) return error.SkipZigTest;
        const source = try @import("../rust/session.zig").pinned(a);
        std.Io.Dir.cwd().access(io, source, .{}) catch return error.SkipZigTest;
        t.* = .{ .a = a, .tmp = testing.tmpDir(.{}), .dir = undefined, .lease = undefined, .lib = undefined };
        errdefer t.tmp.cleanup();
        for ([_]S{ "rules/src", "host/src" }) |dir| try t.tmp.dir.createDirPath(io, dir);
        const live = try std.Io.Dir.cwd().realPathFileAlloc(io, "../packages/live", a);
        try t.tmp.dir.writeFile(io, .{
            .sub_path = "rules/Cargo.toml",
            .data = "[package]\nname='rules'\nversion='1.0.0'\nedition='2024'\n[workspace]\n",
        });
        try t.tmp.dir.writeFile(io, .{
            .sub_path = "host/Cargo.toml",
            .data = try std.fmt.allocPrint(
                a,
                "[package]\nname='host'\nversion='1.0.0'\nedition='2024'\n[workspace]\n[dependencies]\nrules={{path='../rules'}}\nblaze-live={{path='{s}'}}\n",
                .{live},
            ),
        });
        t.dir = try t.tmp.dir.realPathFileAlloc(io, ".", a);
        t.lease = try pool.acquirePool(io, 4);
        errdefer t.lease.release();
        t.lib = try Library.open(a, general, io, source, .to(Target.aarch64_macos.triple()), null, t.lease.pool);
        _ = try t.lib.index(a, general, @intCast(t.lease.pool.threadCount()));
    }

    fn close(t: *Trial) void {
        // Large functions of the library are not walked to the end.
        @import("../rust/flow/drops/audit.zig").allow(.states);
        t.lib.close();
        t.lease.release();
        t.tmp.cleanup();
    }

    /// What was built from `text` as the source of `package`, or what the compiler said.
    fn build(t: *Trial, package: S, text: S, output: ?S) !Got {
        return t.buildFor(.aarch64_macos, package, text, output);
    }

    fn buildFor(t: *Trial, target: Target, package: S, text: S, output: ?S) !Got {
        const io = testing.io;
        try t.tmp.dir.writeFile(io, .{
            .sub_path = try std.fmt.allocPrint(t.a, "{s}/src/{s}.rs", .{
                package,
                if (mem.eql(u8, package, "host")) "main" else "lib",
            }),
            .data = text,
        });
        var said: std.Io.Writer.Allocating = .init(t.a);
        const dir = try std.fs.path.join(t.a, &.{ t.dir, package });
        const made = try commands.make(
            t.a,
            io,
            dir,
            &t.lib,
            .{ .dir = dir, .output = output, .target = target },
            t.lease.pool,
            &said.writer,
        );
        return if (made.status == 0) .{ .made = made } else .{ .refused = said.written() };
    }
};

const Got = union(enum) { made: commands.Made, refused: S };

fn expectBuilt(x: Got) !commands.Made {
    if (x == .refused) std.debug.print("{s}", .{x.refused});
    try testing.expect(x == .made);
    return x.made;
}

test "rust.live a program replaces its code, catches its panics, and refuses another layout" {
    const t = testing;
    confined.supported() catch return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var trial: Trial = undefined;
    try trial.open(a);
    defer trial.close();

    var files: [3]S = undefined;
    for ([_]S{
        try mem.replaceOwned(u8, a, rules, "BY: u64 = 1", "BY: u64 = 1000"),
        try mem.replaceOwned(
            u8,
            a,
            try mem.replaceOwned(u8, a, rules, "ticks: u64", "ticks: u32"),
            "BY: u64",
            "BY: u32",
        ),
        rules,
    }, [_]usize{ 1, 2, 0 }) |text, i| {
        files[i] = try std.fmt.allocPrint(a, "{s}/host/{d}.dylib", .{ trial.dir, i });
        const made = try expectBuilt(try trial.build("rules", text, files[i]));
        try t.expectEqual(0, made.programs.len);
        try t.expectEqualStrings(files[i], made.modules[0]);
    }
    const made = try expectBuilt(try trial.build("host", host, null));
    // A package that only uses `rules` does not build its module.
    try t.expectEqual(0, made.modules.len);
    try t.expectEqual(37, try confined.run(a, t.io, .{ .package = made.dir }, made.programs[0], &files));

    // The borrow checker keeps the code that somebody uses.
    const borrowed = try trial.build("host",
        \\use blaze_live::Live;
        \\fn both(live: &mut Live<fn(u32) -> u32>) { let old = &*live; live.refresh(); let _ = old.call((1,)); }
        \\fn main() {}
    , null);
    try t.expect(borrowed == .refused);
    try t.expect(mem.find(u8, borrowed.refused, "borrow") != null);
    // The program is held to the same types as the module.
    const typed = try trial.build("host",
        \\use blaze_live::Live;
        \\pub struct Held { names: Vec<&'static str> }
        \\fn main() { let _ = Live::<fn(&mut Held)>::open("rules", "step"); }
    , null);
    try t.expect(typed == .refused);
    errdefer std.debug.print("{s}", .{typed.refused});
    try t.expect(mem.find(
        u8,
        typed.refused,
        "the entry's argument 1.names[..] is `&str`, and a module cannot share that",
    ) != null);
}

test "rust.live what std does behind a module's back is refused with the call that starts it" {
    const t = testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var trial: Trial = undefined;
    try trial.open(arena.allocator());
    defer trial.close();
    for ([_]struct { S, S }{
        .{
            "fn log(n: &u32) { println!(\"{n}\"); } #[blaze::module] pub fn step(n: &mut u32) { log(n); }",
            "step -> log -> _print -> .. -> ",
        },
        .{
            "#[blaze::module] pub fn step(n: &mut u32) { std::thread::spawn(|| 1).join().unwrap(); }",
            "step -> spawn -> .. -> pthread_create: ",
        },
        .{
            "#[blaze::module] pub fn step(n: &mut u32) { let _ = std::time::Instant::now(); }",
            "step -> now -> .. -> clock_gettime: ",
        },
        .{
            "use std::collections::HashMap; pub struct World { map: HashMap<u8, u8> } #[blaze::module] pub fn step(world: &mut World) {}",
            "step's argument 1.map.",
        },
        .{
            "pub struct World { hooks: Vec<Box<dyn Fn(u8) -> u8>> } #[blaze::module] pub fn step(world: &mut World) {}",
            "step's argument 1.hooks[..][..] is `dyn ",
        },
        .{
            "use std::sync::atomic::{AtomicU32, Ordering}; static N: AtomicU32 = AtomicU32::new(0); #[blaze::module] pub fn step(n: &mut u32) { *n = N.fetch_add(1, Ordering::Relaxed); }",
            "`rules::N`, a static that can change",
        },
    }) |case| {
        const got = try trial.build("rules", case[0], null);
        errdefer std.debug.print("{s}\n{s}\n", .{ case[0], if (got == .refused) got.refused else "built" });
        try t.expect(got == .refused);
        try t.expect(mem.find(u8, got.refused, case[1]) != null);
    }
}
