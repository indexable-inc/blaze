//! What `dev versus` compares: one row for each workload, with the arguments that both programs get.
//! Every workload of the rival is here. One without a program of ours says `missing` in the table until somebody writes it.
const std = @import("std");
const S = []const u8;

pub const Program = union(enum) {
    /// packages/NAME, a program of ours.
    package: S,
    /// bench/NAME-job/src/main.bl: a package's public function over one whole file.
    job: S,
    /// A program of Blood's repository, by its entry.
    blood_app: S,
    /// bench/NAME-job/main.blood: the same over Blood's package.
    blood_job: S,

    pub fn key(program: Program, a: std.mem.Allocator) !S {
        return switch (program) {
            inline else => |name, tag| std.fmt.allocPrint(a, "{t}-{s}", .{ tag, name }),
        };
    }
};

pub const Row = struct {
    suite: S,
    name: S,
    ours: ?Program = null,
    rival: ?Program = null,
    who: S = "Blood",
    /// Relative to the directory of the inputs.
    args: []const S = &.{"input"},
    /// Ours, where the two programs spell an option differently.
    our_args: ?[]const S = null,
    /// What bench-inputs writes for it.
    inputs: []const S = &.{},
    /// Of the measured input. Large enough that both do twenty times the work of starting.
    scale: u64 = 1,
    exit: u8 = 0,
    /// `LC_ALL` of both.
    locale: S = "C",
    /// Lines of the output may come in any order, as they do from a walk by several threads.
    any_order: bool = false,
    note: S = "",
};

fn cli(comptime suite: S, comptime name: S, comptime ours: S, comptime app: S, comptime args: []const S, comptime inputs: []const S, comptime scale: u64) Row {
    return .{ .suite = suite, .name = name, .ours = .{ .package = ours }, .rival = .{ .blood_app = app ++ ".main" }, .args = args, .inputs = inputs, .scale = scale };
}

fn with(comptime row: Row, comptime change: anytype) Row {
    var changed = row;
    for (@typeInfo(@TypeOf(change)).@"struct".field_names) |field| @field(changed, field) = @field(change, field);
    return changed;
}

/// A package of ours against the one of the same kind of Blood's.
fn pair(comptime name: S, comptime scale: u64) Row {
    return .{ .suite = "packages", .name = name, .ours = .{ .job = name }, .rival = .{ .blood_job = name }, .args = &.{name}, .inputs = &.{name}, .scale = scale };
}

/// A job that languages are compared by: many words at once, a hash over many keys, an ordered map. Blood's side is
/// written with its own library where that has the thing, and with the same algorithm where it has not.
fn substrate(comptime name: S, comptime job: S, comptime args: []const S, comptime input: S, comptime scale: u64) Row {
    return .{ .suite = "substrate", .name = name, .ours = .{ .job = job }, .rival = .{ .blood_job = job }, .args = args, .inputs = &.{input}, .scale = scale };
}

/// One row for each workload that a suite of Blood's names, while we have no program for it.
fn missing(comptime suite: S, comptime names: []const S, comptime note: S) [names.len]Row {
    var all: [names.len]Row = undefined;
    for (&all, names) |*row, name| row.* = .{ .suite = suite, .name = name, .note = note };
    return all;
}

const log = "log50m.txt";
const nums = "nums500k.txt";

pub const rows = [_]Row{
    // Blood's own command line suites, with its files and its arguments (bench/README.md there, "Workloads").
    cli("cli-bgrep", "count lines", "grep", "bgrep", &.{ "-c", "ERROR", log }, &.{log}, 8),
    cli("cli-bgrep", "count in a tree", "grep", "bgrep", &.{ "-c", "--sort", "path", "NEEDLE_A", "tree" }, &.{"tree"}, 1),
    with(cli("cli-bfd", "by extension", "find", "bfd", &.{ "-t", "f", "-e", "log", ".", "tree" }, &.{"tree"}, 1), .{ .any_order = true }),
    with(cli("cli-bfd", "by name", "find", "bfd", &.{ "-t", "f", "file_07", "tree" }, &.{"tree"}, 1), .{ .any_order = true }),
    cli("cli-bjq", "one field", "jq", "bjq", &.{ "-r", ".level", "events.ndjson" }, &.{"events.ndjson"}, 4),
    cli("cli-bjq", "select and build", "jq", "bjq", &.{ "-c", "select(.status >= 400) | {id, level, ms}", "events.ndjson" }, &.{"events.ndjson"}, 4),
    cli("cli-bjq", "filter an array", "jq", "bjq", &.{ "-r", ".[] | select(.status >= 500) | .id", "array15m.json" }, &.{"array15m.json"}, 4),
    cli("cli-bawk", "sum a column", "awk", "bawk2", &.{ "-F", "\\t", "{s+=$3} END{printf \"%.0f\\n\", s}", "rows500k.tsv" }, &.{"rows500k.tsv"}, 8),
    cli("cli-bawk", "count rows", "awk", "bawk2", &.{ "-F,", "NR>1 && $5==500 {n++} END{print n}", "rows500k.csv" }, &.{"rows500k.csv"}, 8),
    with(cli("cli-bdiff", "unified", "diff", "bdiff", &.{ "-u", "--label", "old", "--label", "new", "old50k.txt", "new50k.txt" }, &.{ "old50k.txt", "new50k.txt" }, 16), .{ .exit = 1 }),
    cli("cli-bwc", "lines", "wc", "bwc", &.{ "-l", log }, &.{log}, 16),
    // With one byte for each character, the size of the file is the answer.
    with(cli("cli-bwc", "characters", "wc", "bwc", &.{ "-m", log }, &.{log}, 16), .{ .locale = "en_US.UTF-8" }),
    cli("cli-bwc", "words", "wc", "bwc", &.{ "-w", "rows500k.tsv" }, &.{"rows500k.tsv"}, 48),
    cli("bsed", "replace", "sed", "bsed", &.{ "s/ERROR/FATAL/g", log }, &.{log}, 8),
    cli("bsed", "delete", "sed", "bsed", &.{ "/DEBUG/d", log }, &.{log}, 8),
    cli("bsed", "print", "sed", "bsed", &.{ "-n", "/ERROR/p", log }, &.{log}, 8),
    cli("bsed", "several expressions", "sed", "bsed", &.{ "-E", "-e", "s/svc-([0-9]+)/S\\1/", "-e", "1,250000s/INFO/OK/", "-e", "/DEBUG/d", log }, &.{log}, 4),
    cli("bsort", "by bytes", "sort-lines", "bsort", &.{ "--parallel=1", log }, &.{log}, 1),
    cli("bsort", "by number", "sort-lines", "bsort", &.{ "--parallel=1", "-n", nums }, &.{nums}, 8),
    cli("bsort", "each once", "sort-lines", "bsort", &.{ "--parallel=1", "-u", nums }, &.{nums}, 8),
    cli("bsort", "reversed", "sort-lines", "bsort", &.{ "--parallel=1", "-r", nums }, &.{nums}, 8),
    cli("bdu", "bytes in all", "disk-usage", "bdu", &.{ "-j", "1", "-sb", "tree" }, &.{"tree"}, 1),
    cli("bdu", "blocks in all", "disk-usage", "bdu", &.{ "-j", "1", "-sk", "tree" }, &.{"tree"}, 1),
    with(cli("bdu", "each folder", "disk-usage", "bdu", &.{ "-j", "1", "-b", "tree" }, &.{"tree"}, 1), .{ .any_order = true }),
    cli("bhash", "SHA-256", "checksum", "bhash", &.{ "--sha256", log }, &.{log}, 4),
    cli("bhash", "SHA-256 of seven files", "checksum", "bhash", &.{ "--sha256", log, "events.ndjson", "array15m.json", "rows500k.tsv", "rows500k.csv", "old50k.txt", "new50k.txt" }, &.{ log, "events.ndjson", "array15m.json", "rows500k.tsv", "rows500k.csv", "old50k.txt", "new50k.txt" }, 2),
    cli("bhash", "BLAKE3", "checksum", "bhash", &.{ "--blake3", log }, &.{log}, 8),
    // Planned there: it has the program and no runner. The workloads are ours.
    cli("1brc", "ten million rows", "brc", "brc", &.{"measurements.txt"}, &.{"measurements.txt"}, 1),
    cli("bcsv", "count", "csvkit", "bcsv", &.{ "count", "rows500k.csv" }, &.{"rows500k.csv"}, 16),
    cli("bcsv", "statistics", "csvkit", "bcsv", &.{ "--jobs", "1", "stats", "bytes", "rows500k.csv" }, &.{"rows500k.csv"}, 4),
    cli("bcsv", "filter", "csvkit", "bcsv", &.{ "filter", "status", "==", "500", "rows500k.csv" }, &.{"rows500k.csv"}, 4),
    cli("btoml", "format", "tomlfmt", "btoml", &.{ "fmt", "toml" }, &.{"toml"}, 2),
    // Our packages against Blood's, by their public functions.
    pair("ansi", 1),
    pair("arrow", 3),
    pair("cbor", 3),
    pair("color", 1),
    pair("git", 2),
    pair("image", 8),
    pair("lz4", 2),
    pair("ratelimit", 1),
    pair("regex", 2),
    pair("snappy", 2),
    pair("time", 1),
    pair("toml", 2),
    pair("vt", 1),
    pair("zstd", 2),
    substrate("words build", "words", &.{"words-build"}, "words-build", 5),
    substrate("words scan", "words", &.{"words-scan"}, "words-scan", 2),
    substrate("aHash", "keys", &.{ "ahash", "keys" }, "keys", 3),
    substrate("FxHash", "keys", &.{ "fx", "keys" }, "keys", 3),
    substrate("ordered map insert", "ordered", &.{ "insert", "ordered-insert" }, "ordered-insert", 1),
    substrate("ordered map get", "ordered", &.{ "get", "ordered-get" }, "ordered-get", 1),
    substrate("ordered map remove", "ordered", &.{ "remove", "ordered-remove" }, "ordered-remove", 1),
    substrate("ordered map walk", "ordered", &.{ "walk", "ordered-walk" }, "ordered-walk", 1),
}
    // Whole suites that measure a library from inside, or a system around the program: every workload by its name there.
    ++ missing("compress", &.{ "zstd.decode.bvr", "zstd.encode.bvr", "gzip.decode.text", "gzip.encode.text", "gzip.encode.binary", "gzip.encode.random", "brotli.decode.text" }, "nearest: packages zstd and deflate; brotli is missing") //
    ++ missing("ui", &.{ "short", "typical", "typical_memo", "long", "adversarial", "noop_warm_frame", "steady_hover" }, "nearest: packages/ui with graphics") //
    ++ missing("zoekt", &.{ "scan", "index" }, "nearest: packages/ripgrep and automaton; the trigram index is missing") //
    ++ missing("jsonbench", &.{ "canada DOM", "canada STRUCT", "citm_catalog DOM", "citm_catalog STRUCT", "twitter DOM", "twitter STRUCT" }, "nearest: packages/json. The three files are not in either repository") //
    ++ missing("tasks", &.{ "packed", "nested" }, "waves of 4,096 buffers; nearest: packages/parallel") //
    ++ missing("ingress", &.{ "steady", "overload", "storm", "recovery" }, "nearest: packages/net, live and rate") //
    ++ missing("wasm", &.{ "csv_parse", "csv_count", "regex_teddy", "json_ndjson", "blake3_4mb", "sha256_4mb" }, "Blaze has a wasm target; the driver is missing") //
    ++ missing("bvr", &.{
        "vec_sum_i64",       "bytes_eq",           "str_split_lines", "u64_to_str",         "str_to_u64",        "hex_encode",        "hex_decode",      "json_parse",    "blake3_16mb",       "arena_alloc_20k", "interner_100k",
        "bitset_and",        "map_u64_lookup",     "map_str_insert",  "diff_10k",           "str_push",          "map_count_words",   "vec_sort_str",    "str_join",      "vec_sort_u64",      "bytes_push",      "map_insert_u64",
        "vec_index_write",   "vec_push_pop",       "vec_push",        "heapsort",           "nbody",             "particles",         "hashmap",         "ast_enum_fold", "closure_hof_chain", "fails_propagate", "service_dispatch",
        "alloc_churn_mixed", "nested_map_vec_mut", "bytes_find_any",  "utf8_validate_16mb", "f64_parse_and_fmt", "wire_varint_codec", "zstd_decompress", "sha256_16mb",
    }, "Blood measures it only against itself") //
    ++ missing("bsqlite", &.{
        "PK",         "PREPARE",   "COUNT",      "SUM",           "FILTERED_AGG",  "GROUP_BY",     "TOP_K",        "FULL_SORT", "IN_NOT_IN",             "JOIN",           "WINDOW",
        "INDEXED_EQ", "RANGE_SUM", "RANGE_ROWS", "APPEND_INSERT", "RANDOM_INSERT", "PLAIN_UPDATE", "ARITH_UPDATE", "DELETE",    "WAL_AUTOCOMMIT_INSERT", "SPILLED_UPDATE", "CREATE_INDEX",
        "VACUUM",
    }, "nearest: packages/db and sql") //
    ++ missing("blood-sd", &.{"find and replace"}, "nearest: packages/regex and the program sed") //
    ++ missing("bmd", &.{"render Markdown"}, "nearest: packages/commonmark") //
    ++ missing("bfzf", &.{ "instclose", "cli_verdict", "test", "compiler blood !test" }, "no package ranks a fuzzy match") //
    ++ missing("terminal", &.{"vtebench"}, "nearest: packages/vt, whose parser is measured as packages vt") //
    ++ missing("blood-test", &.{ "cold", "warm", "after an edit" }, "measures the compiler: `blaze test` against `blood test`") //
    // In its bench/ and not in its manifest.
    ++ missing("everyday", &.{ "etl", "todobackend", "webhook-hub" }, "small services; no timings there, only tests") //
    ++ missing("concurrency-arena", &.{ "normal", "http", "ws", "workflows" }, "nearest: packages/http, ws and tasks") //
    ++ missing("scheduler-eval", &.{ "w1 compute scaling", "w2 fork and join", "w3 mixed blocking", "w4 channels", "w5 server shards", "w6 mutex storm", "w7 preemption", "w8 fork flood", "w9 dead connections", "w10 process limit", "w11 cancelled agents", "w12 caller runs", "w13 locked shards", "w14 wake-ups", "w15 join order", "w16 drain" }, "nearest: packages/parallel and tasks") //
    // Packages of Blood's without a counterpart here.
    ++ missing("packages", &.{"binfmt"}, "nearest: packages/machine and link; no reader with a public function of the same job") //
    ++ missing("packages", &.{"bitmap"}, "we have no compressed set of integers; own::BitCol is a plain column of bits") //
    ++ missing("packages", &.{"math"}, "theirs is vectors, matrices and boxes of f32, ours functions of one number") //
    ++ missing("packages", &.{"proto"}, "we have no protobuf package") //
    ++ missing("packages", &.{"quic"}, "theirs reads headers and varints and has no connection; ours reads whole packets in a connection only") //
    ++ missing("packages", &.{"shader"}, "we have no parser of a shading language") //
    ++ missing("packages", &.{"xz"}, "we have no xz package");

test "every suite of Blood's manifest has a row" {
    const manifest = [_]S{
        "cli-bgrep", "cli-bfd", "cli-bjq", "cli-bawk", "cli-bdiff", "cli-bwc", "compress", "ui",   "1brc",  "zoekt", "jsonbench", "tasks",    "ingress",    "wasm",
        "bvr",       "bsqlite", "bsed",    "bsort",    "bdu",       "bhash",   "blood-sd", "bcsv", "btoml", "bmd",   "bfzf",      "terminal", "blood-test",
    };
    try std.testing.expectEqual(27, manifest.len);
    for (manifest) |suite| {
        for (rows) |row| {
            if (std.mem.eql(u8, row.suite, suite)) break;
        } else return error.SuiteLeftOut;
    }
}
