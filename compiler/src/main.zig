//! `blaze` — Sub-20ms Cold Rust-to-Apple-Silicon Native Compiler CLI.

const wire = @import("cli/accel_wire.zig");
const builtin = @import("builtin");
const std = @import("std");
const Io = std.Io;

pub const verify_bundle = @import("ir/verify_bundle.zig");
pub const verify_packet = @import("ir/verify_packet.zig");
pub const valid_store = @import("valid_store.zig");
pub const store_slice = @import("store/item_slice.zig");
pub const store_cache = @import("store/item_store.zig");
pub const store_daemon = @import("store/daemon.zig");
pub const tier0_aarch64 = @import("tier0/tier0_aarch64.zig");
pub const fast_simd_lex = @import("fast/simd_lex.zig");
pub const fast_work_pool = @import("fast/work_pool.zig");
pub const fast_parallel_macho = @import("fast/parallel_macho.zig");
pub const accel_binary_ast = @import("accel/binary_ast.zig");
pub const accel_pgo_tier_up = @import("accel/pgo_tier_up.zig");
pub const cas = @import("cas.zig");
pub const lexer = @import("front/lexer.zig");
pub const parser = @import("front/parser/mod.zig");
pub const manifest = @import("front/manifest.zig");
pub const macro = @import("front/macro/mod.zig");
pub const workspace = @import("sema/workspace/mod.zig");
pub const resolve = @import("sema/resolve/mod.zig");
pub const typeck = @import("sema/typeck.zig");
pub const lower = @import("sema/lower.zig");
pub const ssa = @import("ir/ssa/mod.zig");
pub const l1_frontier = @import("l1_frontier.zig");
pub const opt = @import("ir/opt.zig");
pub const aarch64 = @import("codegen/aarch64.zig");
pub const gh_fetch = @import("store/gh_fetch.zig");
pub const climb = @import("climb/mod.zig");
pub const jit = @import("codegen/jit.zig");
pub const macho = @import("codegen/macho.zig");
pub const x86_64 = @import("codegen/x86_64.zig");
pub const elf64 = @import("codegen/elf64.zig");

pub const report = @import("report/mod.zig");
const OutputConfig = @import("cli/common.zig").OutputConfig;
const common = @import("cli/common.zig");
const emitReport = @import("cli/common.zig").emitReport;
const printError = @import("cli/common.zig").printError;
const diagnose = @import("cli/common.zig").diagnose;
const Bytes = @import("cli/common.zig").Bytes;
const eq = @import("cli/common.zig").eq;
const refreshFlag = @import("cli/target.zig").refreshFlag;
const remoteInput = @import("cli/target.zig").remoteInput;
const cmdCheck = @import("cli/check_cmd.zig").cmdCheck;
const cmdRun = @import("cli/run_cmd.zig").cmdRun;
const cmdBuild = @import("cli/build_cmd.zig").cmdBuild;
const cmdImport = @import("cli/store_cmd.zig").cmdImport;
const cmdPatch = @import("cli/store_cmd.zig").cmdPatch;
pub const cmdExport = @import("cli/store_cmd.zig").cmdExport;
const cmdDaemon = @import("cli/store_cmd.zig").cmdDaemon;

// The POSIX fork reporter reads sigaction, which Windows does not provide.
pub const std_options: std.Options = if (builtin.os.tag == .windows) .{ .enable_segfault_handler = false } else .{};

pub fn main(init: std.process.Init) u8 {
    common.cfg = OutputConfig.init(null, null);
    return dispatch(init) catch |err| {
        if (err != error.Diagnosed) {
            const message = switch (err) {
                error.FileNotFound => blk: {
                    const path = std.process.currentPathAlloc(init.io, init.arena.allocator()) catch break :blk "missing file in current working directory (path unavailable)";
                    break :blk std.fmt.allocPrint(init.arena.allocator(), "file not found while running {s} in '{s}'", .{ common.command, path }) catch "out of memory";
                },
                error.AccessDenied => "permission denied while accessing project files",
                error.OutOfMemory => "out of memory",
                else => @errorName(err),
            };
            printError(message);
        }
        return 1;
    };
}

fn dispatch(init: std.process.Init) !u8 {
    const io = init.io;
    const args = try init.minimal.args.toSlice(init.arena.allocator());

    // Both streams may be one redirected file (`blaze check > log 2>&1`), so they append in
    // order. A positional writer starts at byte 0 and overwrites what was written before it.
    var stdout_buf: [4096]u8 = undefined;
    var stdout_fw: Io.File.Writer = .initStreaming(.stdout(), io, &stdout_buf);
    const stdout = &stdout_fw.interface;

    const filtered = try init.arena.allocator().alloc(Bytes, args.len);
    var n: usize = 0;
    var json_errors = false;
    var i: usize = 1;
    while (i < args.len) : (i += 1) {
        if (eq(args[i], "--")) {
            @memcpy(filtered[n..][0 .. args.len - i], args[i..]);
            n += args.len - i;
            break;
        }
        if (common.cfg.consume(args, &i) catch |err| return diagnose("{s}", .{if (err == error.InvalidFormat) "invalid --format, expected tty, plain, json, agent or html" else "missing --report-html path"})) continue;
        if (eq(args[i], "--json-errors")) json_errors = true;
        if (n == 0) common.command = args[i];
        filtered[n] = args[i];
        n += 1;
    }
    if (n == 0) return diagnose("missing command, see blaze --help", .{});
    if (json_errors and common.cfg.explicit_format == null) common.cfg.format = .plain;
    var err_buf: [4096]u8 = undefined;
    var err_fw: Io.File.Writer = .initStreaming(.stderr(), io, &err_buf);
    const rc = try execute(init, common.command, filtered[1..n], stdout, &err_fw.interface);
    try err_fw.interface.flush();
    try stdout.flush();
    return rc;
}

const bridge = @import("ir/shallow_bridge.zig");
const cert = @import("store/cert_store.zig");
const verify_usage = "usage: blaze verify --shallow <file.rs> [--emit-cert=<dir> [--target=<target>] [--store-cert]]";

fn verifyShallow(init: std.process.Init, args: []const Bytes, stdout: *Io.Writer) !u8 {
    if (args.len < 2 or !eq(args[0], "--shallow")) return diagnose(verify_usage, .{});
    const a = init.arena.allocator();
    const io = init.io;
    var output: ?Bytes = null;
    var target: ?Bytes = null;
    var store = false;
    for (args[2..]) |arg| {
        if (std.mem.startsWith(u8, arg, "--emit-cert=") and output == null) {
            output = arg["--emit-cert=".len..];
            if (output.?.len == 0) return diagnose(verify_usage, .{});
        } else if (std.mem.startsWith(u8, arg, "--target=") and target == null) {
            target = arg["--target=".len..];
        } else if (eq(arg, "--store-cert") and !store) {
            store = true;
        } else return diagnose(verify_usage, .{});
    }
    if (output == null and (store or target != null)) return diagnose(verify_usage, .{});
    const source = workspace.readSource(.cwd(), io, a, args[1]) catch |err|
        return diagnose("cannot read '{s}' ({t})", .{ args[1], err });
    if (output) |path| {
        const model = try bridge.translate(a, source);
        const dir = try Io.Dir.cwd().createDirPathOpen(io, path, .{});
        defer dir.close(io);
        const bundle = try std.fs.path.join(a, &.{ path, "bundle.ixtb1" });
        const guest = if (model.has_main) try std.fs.path.join(a, &.{ path, "guest_bin" }) else null;
        const rc = try @import("cli/build_cmd.zig").emitCertificate(init, stdout, args[1], source, model.fn_name, target, bundle, guest);
        if (rc != 0) return rc;
        try publishCertificate(init, dir, args[1], model, store);
        return 0;
    }
    var ws = try workspace.Workspace.loadFromSource(a, "shallow", source);
    defer ws.deinit(a);
    var res = try resolve.resolveWorkspace(a, &ws);
    defer res.deinit(a);
    var ctx = try typeck.checkWorkspace(a, &ws, &res);
    defer ctx.deinit(a);
    if (try @import("cli/check_cmd.zig").frontendFailed(a, io, args[1], &ws, &res, &ctx, false, false, false)) return 1;
    const model = try bridge.translate(a, source);
    try stdout.print("{s}\n", .{model.text});
    return 0;
}

fn publishCertificate(init: std.process.Init, dir: Io.Dir, source: Bytes, model: bridge.Model, store: bool) !void {
    const a = init.arena.allocator();
    const io = init.io;
    const bytes = try dir.readFileAlloc(io, "bundle.ixtb1", a, .unlimited);
    const summary = try verify_bundle.verifyBundle(a, bytes);
    var digest: [32]u8 = undefined;
    std.crypto.hash.Blake3.hash(bytes, &digest, .{});
    const rec = cert.CertRecord{
        .spec_valid = bridge.specValId(model),
        .model_valid = bridge.modelValId(model),
        .bundle_valid = digest,
        // A structurally valid translation packet is not a proof of the contract.
        .proof_valid = @splat(0),
        .isa = summary.isa,
        .code_bytes = std.math.cast(u32, summary.total_code_len) orelse return error.Overflow,
        .fn_count = summary.fn_count,
    };
    const spec_hex = std.fmt.bytesToHex(rec.spec_valid, .lower);
    const model_hex = std.fmt.bytesToHex(rec.model_valid, .lower);
    const bundle_hex = std.fmt.bytesToHex(digest, .lower);
    const shallow = try model.toCertJson(a, model.fn_name, &spec_hex, &model_hex);
    const metadata = try std.json.Stringify.valueAlloc(a, .{
        .format = "BZVC1",
        .version = 1,
        .source = source,
        .isa = @as(Bytes, if (summary.isa == verify_bundle.ISA_AARCH64) "aarch64" else "x86_64"),
        .isa_id = summary.isa,
        .fn_name = model.fn_name,
        .spec_valid = @as(Bytes, &spec_hex),
        .model_valid = @as(Bytes, &model_hex),
        .bundle_valid = @as(Bytes, &bundle_hex),
        .fn_count = rec.fn_count,
        .total_code_len = rec.code_bytes,
        .shallow_file = "shallow.json",
        .bundle_file = "bundle.ixtb1",
    }, .{});
    try dir.writeFile(io, .{ .sub_path = "shallow.json", .data = shallow });
    if (store) {
        const env = init.minimal.environ;
        const root = workspace.lookupEnv(env, "BLAZE_STORE_DIR") orelse try std.fs.path.join(a, &.{
            workspace.lookupEnv(env, "HOME") orelse return error.MissingHome, ".blaze", "store",
        });
        if (root.len == 0) return error.EmptyStorePath;
        const certs = try Io.Dir.cwd().createDirPathOpen(io, try std.fs.path.join(a, &.{ root, "certs" }), .{});
        defer certs.close(io);
        try cert.put(.{ .io = io, .dir = certs }, rec);
    }
    try dir.writeFile(io, .{ .sub_path = "manifest.json", .data = metadata });
}

fn execute(init: std.process.Init, cmd: Bytes, args: []const Bytes, stdout: anytype, stderr: *Io.Writer) !u8 {
    const gpa = init.gpa;
    const io = init.io;
    if (eq(cmd, "mono")) return @import("ladder/code.zig").native(init.arena.allocator(), io, args, stdout, workspace.lookupEnv(init.minimal.environ, "HOME") orelse return error.MissingHome);
    if (eq(cmd, "--version") or eq(cmd, "-V") or eq(cmd, "version")) {
        try stdout.print("blaze {s}\n", .{@import("store/toolchain.zig").current_version});
        return 0;
    }
    if (eq(cmd, "--help") or eq(cmd, "-h") or eq(cmd, "help")) {
        try stdout.writeAll(usage);
        return 0;
    }
    if (asksForHelp(args) and try printCommandUsage(stdout, cmd)) return 0;
    if (eq(cmd, "ood-info") or eq(cmd, "bench-ood")) {
        if (args.len != 0) return diagnose("{s} takes no arguments", .{cmd});
        if (eq(cmd, "ood-info") and common.cfg.unified()) try emitReport(io, try wire.buildAccelInfoReport(init.arena.allocator())) else if (eq(cmd, "ood-info")) try wire.cmdAccelInfo(stdout) else try wire.cmdBenchAccel(gpa, io, stdout);
        return 0;
    }
    if (eq(cmd, "explain")) return cmdExplain(io, args, stdout);
    if (eq(cmd, "know")) return @import("know/mod.zig").command(init.arena.allocator(), io, .cwd(), args, stdout);
    if (eq(cmd, "repl") or eq(cmd, "eval") or eq(cmd, "mcp")) return @import("cli/repl_cmd.zig").run(init, cmd, args, stdout);
    if (eq(cmd, "toolchain") or eq(cmd, "self")) return @import("cli/toolchain_cmd.zig").command(init, cmd, args, stdout);
    if (eq(cmd, "check") or eq(cmd, "build") or eq(cmd, "run")) {
        const t = @import("store/toolchain.zig");
        var machine = common.cfg.format == .json or common.cfg.format == .agent;
        for (args) |arg| {
            if (eq(arg, "--")) break;
            if (eq(arg, "--json") or eq(arg, "--json-errors")) machine = true;
        }
        t.checkUpdateHint(gpa, io, init.minimal.environ, t.current_version, machine);
    }
    if (eq(cmd, "env")) return @import("cli/env_cmd.zig").command(init, args, stdout);
    if (eq(cmd, "store")) return @import("cli/store_cmd.zig").cmdStore(init, args, stdout);
    if (eq(cmd, "import")) return cmdImport(init, args, stdout);
    if (eq(cmd, "patches")) return @import("cli/build_cmd.zig").cmdPatches(init, args, stdout);
    if (eq(cmd, "patch") or eq(cmd, "export")) {
        const cache_root = try valid_store.resolveCacheDir(init.arena.allocator(), init.minimal.environ);
        if (eq(cmd, "patch")) return cmdPatch(gpa, io, cache_root, args, stdout);
        return cmdExport(gpa, io, cache_root, args, stdout);
    }
    if (eq(cmd, "daemon")) return cmdDaemon(init, args, stdout);
    if (eq(cmd, "climb")) {
        if (builtin.os.tag == .windows) return error.UnsupportedPlatform;
        const tmp = init.arena.allocator();
        const filtered = try tmp.alloc(Bytes, args.len);
        var count: usize = 0;
        var refresh = false;
        var root: ?usize = null;
        var value = false;
        for (args) |arg| {
            if (value) {
                value = false;
            } else if (refreshFlag(arg)) {
                refresh = true;
                continue;
            } else if (std.mem.startsWith(u8, arg, "-")) {
                value = !eq(arg, "--json") and !eq(arg, "--diff-rustc") and !eq(arg, "--failed-only") and std.mem.findScalar(u8, arg, '=') == null;
            } else if (root == null) root = count else return error.MultipleRoots;
            filtered[count] = arg;
            count += 1;
        }
        if (root) |index| {
            if (try remoteInput(tmp, io, init.minimal.environ, filtered[index], refresh)) |remote| filtered[index] = remote.path;
        }
        return climb.runCliWithOutput(gpa, io, filtered[0..count], stdout, stderr, common.cfg.explicit_format, common.cfg.report_html);
    }
    if (eq(cmd, "gpu")) return @import("cli/gpu_cmd.zig").command(gpa, io, args, stdout);
    if (eq(cmd, "verify")) return verifyShallow(init, args, stdout);
    if (eq(cmd, "check")) return cmdCheck(init, args, stdout);
    if (eq(cmd, "deploy")) return @import("cli/deploy_cmd.zig").run(init, args, stdout);
    if (eq(cmd, "build")) return cmdBuild(init, args, stdout);
    if (eq(cmd, "debug-info")) return @import("cli/build_cmd.zig").cmdDebugInfo(init, args, stdout);
    if (eq(cmd, "run") or eq(cmd, "test")) return cmdRun(init, args, if (eq(cmd, "run")) stderr else stdout, eq(cmd, "test"));
    return diagnose("unknown command '{s}', see blaze --help", .{cmd});
}

/// Arguments after `--` belong to the program being run.
fn asksForHelp(args: []const Bytes) bool {
    for (args) |arg| {
        if (eq(arg, "--")) return false;
        if (eq(arg, "--help") or eq(arg, "-h")) return true;
    }
    return false;
}

/// Prints the usage lines of one command. False when the command documents itself.
fn printCommandUsage(w: *Io.Writer, cmd: Bytes) !bool {
    var found = false;
    var lines = std.mem.splitScalar(u8, usage, '\n');
    while (lines.next()) |line| {
        const rest = std.mem.trimStart(u8, line, " ");
        if (!std.mem.startsWith(u8, rest, "blaze ")) continue;
        const name = rest["blaze ".len..][0 .. std.mem.findScalar(u8, rest["blaze ".len..], ' ') orelse rest.len - "blaze ".len];
        if (!eq(name, cmd)) continue;
        if (!found) try w.writeAll("Usage:\n");
        found = true;
        try w.print("  {s}\n", .{rest});
    }
    return found;
}

const usage =
    \\blaze — native Rust-to-Apple-Silicon compiler (zero C / zero LLVM / zero ld64)
    \\
    \\Remote paths: gh:owner/repo[@ref][/sub]  --refresh (fetch again)
    \\Global options: --format=tty|plain|json|agent|html  --report-html <path>
    \\Usage:
    \\  blaze repl [--session=<id>] [--json]             Evaluate one line at a time
    \\  blaze eval [--session=<id>] [--reset] [--json] <code>
    \\  blaze mcp                                       Serve blaze_eval and blaze_rpc over stdio
    \\  blaze ood-info                    Probe host acceleration and sandbox support
    \\  blaze bench-ood                   Run synthetic acceleration microbenchmarks
    \\  blaze explain [fast-run|inc-test|superopt|all]  Show quantified speedup workflows
    \\  blaze know [--check] [path or word]...         Facts about this repository, checked against the tree
    \\  blaze import <dir|file> [--dep name=path]... [--test] [--jobs <N> | -j <N>] [--stats]
    \\  blaze patches [--no-patches] [--disable-patch <crate>]...  List recipes and versions
    \\  BLAZE_DISABLE_PATCHES=serde_json,libc disables named recipes for build and patches.
    \\  blaze patch <b3:val_id> <delta_file> [--stats]
    \\  blaze export <b3:val_id> [--bl <out_dir> | --rs <out_dir>] [--macho <out_bin>] [--stats]
    \\  blaze daemon [start|status|stop] [--dir <path>] [--socket <path>] [--foreground]
    \\
    \\  ValIds use b3: followed by 64 hex digits. Export requires --bl, --rs or --macho. Both source flags preserve filenames.
    \\  blaze climb <workspace> [--json] [--timeout-ms <N>] [--emit-repros <dir>] [--failed-only] [--state=<path>] [--top=<N>]
    \\  check, run, test and build accept --collect-errors=<N> and --json-errors (JSONL on stderr).
    \\  Build requires --verify, -o, --emit-bundle, --emit-ixtv, or --emit-ixtb unless N > 1 or --json-errors is set. Use distinct output paths. AArch64 --emit-ixtb with -o requires --sfi.
    \\  test accepts --timeout-ms <N> per JIT test (default 5000).
    \\  blaze verify --shallow <file.rs> [--emit-cert=<dir> [--target=<target>] [--store-cert]]
    \\  blaze mono [--test] <source.rs> -o <executable>
    \\  blaze check [--verify [--ix-bin <path>]] [path|target|b3:<val_id>] [-q | --quiet] [-p <pkg> | --package <pkg>] [--bin <name>] [--dep name=path]... [--test] [--cargo-lock | --resolve-deps] [--jobs <N> | -j <N>] [--stats]
    \\  blaze test [--inc | --inc-cache <path> | --no-cache] [path|target|b3:<val_id>] [-q | --quiet] [-p <pkg> | --package <pkg>] [--bin <name>] [--dep name=path]... [--filter <pat>]... [--exact] [--ignored | --include-ignored] [--list] [--nocapture | --show-output] [--jobs <N> | -j <N>] [--release] [--stats]
    \\  blaze gpu emit --target=metal|ptx|spirv|wgsl FILE
    \\  blaze gpu run FILE | blaze run --gpu=metal FILE
    \\    Map fn kernel(tid: u32) -> u32 over 1048576 lanes (straight-line +, -, *, &, |, ^).
    \\  blaze run [--sfi-fast] [path|target|b3:<val_id>] [-q | --quiet] [-p <pkg> | --package <pkg>] [--bin <name>] [--dep name=path]... [--test] [--jobs <N> | -j <N>] [--release] [--stats] [-- <args>...]
    \\  blaze deploy [PATH] [--app NAME] [--endpoint HOST:PORT|URL] [--transport ixtp01|http] [--protocols ixtp01,http,ws,webtransport] [--fuel N] [--memory-mb N] [--cap-net PEER_HEX] [--irreversible] [--key SEED] [--out PATH] [--dry-run] [--json]
    \\  blaze build [--no-patches] [--disable-patch=<crate>]... [--verify [--ix-bin <path>]] [path|target|b3:<val_id>] [-q | --quiet] [-p <pkg> | --package <pkg>] [--bin <name>] [--target aarch64-macos|x86_64-sfi|x86_64-linux|x86_64-windows|x86_64-linux-gnu|x86_64-windows-gnu] [--dsym | --debug-info] [--superopt] [--superopt-cache <path>] [--cargo-lock | --resolve-deps] [-o <out>] [--emit-ixtv <path.ixtv1>] [--emit-ixtb <path.ixtb1> | --emit-ixtb=<path.ixtb1> | --emit-bundle=<path>] [--dep name=path]... [--sfi | --sfi=bti] [--test] [--jobs <N> | -j <N>] [--release] [--function-map] [--stats]
    \\  blaze debug-info <bin> (--pc <hex> | --emit-dsym)
    \\  blaze store status|gc [--dry-run] [--json]        Show or trim the artifact store
    \\  blaze --version                                 Print the version
    \\
;

fn cmdExplain(io: Io, args: []const Bytes, stdout: *Io.Writer) !u8 {
    if (args.len > 1) return diagnose("explain takes at most one topic (fast-run, inc-test, superopt, or all)", .{});
    const topic = if (args.len == 0) "all" else args[0];
    const rep = report.explainReport(topic) orelse return diagnose("unknown explain topic '{s}' (expected fast-run, inc-test, superopt, or all)", .{topic});
    if (common.cfg.report_html) |path| try report.writeHtmlReport(io, path, rep);
    try report.render(rep, common.cfg.format, stdout);
    return 0;
}

test {
    _ = verify_bundle;
}
