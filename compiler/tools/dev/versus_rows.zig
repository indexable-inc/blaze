//! What `dev versus` compares: one row for each workload, with the arguments that both programs get. Every workload of
//! the rival is here. One without a program of ours says `missing` in the table until somebody writes it.
const std = @import("std");
const S = []const u8;
const mem = std.mem;
const testing = std.testing;

const canada = "canada.json";
const citm = "citm_catalog.json";
const twitter = "twitter.json";
const packages = "packages";
const dom = "dom";
const tree = "tree";
const events = "events.ndjson";
const array_15m = "array15m.json";
const rows_tsv = "rows500k.tsv";
const rows_csv = "rows500k.csv";
const old_50k = "old50k.txt";
const new_50k = "new50k.txt";
const bsed = "bsed";
const line_edit = "line-edit";
const bsort = "bsort";
const sort_lines = "sort-lines";
const one_thread = "--parallel=1";
const bdu = "bdu";
const bhash = "bhash";
const bcsv = "bcsv";
const csv_rows = "csv-rows";
const keys = "keys";
const ordered = "ordered";
const ordered_insert = "ordered-insert";
const bvr = "bvr";

pub const Program = union(enum) {
    /// packages/NAME, a program of ours.
    package: S,
    /// bench/NAME-job/src/main.bl: a package's public function over one whole file.
    job: S,
    /// A program of Blood's repository, by its entry.
    blood_app: S,
    /// bench/NAME-job/main.blood: the same over Blood's package.
    blood_job: S,
    /// A pair of freestanding modules executed under the same Wasm engine.
    wasm_job: S,
    blood_wasm_job: S,

    pub fn key(program: Program, a: mem.Allocator) !S {
        return switch (program) {
            inline else => |name, tag| std.fmt.allocPrint(a, "{t}-{s}{s}", .{
                tag,
                name,
                if (tag == .wasm_job or tag == .blood_wasm_job) ".wasm" else "",
            }),
        };
    }
};

/// A directory of Blood's sources that is a package beside its libraries, apps and our jobs.
pub const Member = struct {
    dir: S,
    /// Its package.blood, where Blood has none.
    manifest: ?S = null,
};

pub const members = [_]Member{
    .{ .dir = "bench/wasm/blood" },
    .{ .dir = "bench/zoekt/blood" },
    .{ .dir = "bench/1brc" },
    .{ .dir = "bench/jsonbench" },
    .{
        .dir = "bench/bvr",
        .manifest = "Package { name: \"bvr_rows\", src: \".\", deps: [Dep { name: \"tls\", caps: [.Fs] }], caps: [.Fs, .Env, .Stdio, .Process] }\n",
    },
};

/// An input that is somebody's file and not made by bench-inputs.
pub const Fetched = struct { name: S, url: S, sha256: S };

const json_benchmark =
    "https://raw.githubusercontent.com/serde-rs/json-benchmark/17b13dd2d7a5e5fdd5594e847077932f955b5e2b/data/";
pub const fetched = [_]Fetched{
    .{
        .name = "brotli_text.br",
        .url = "https://raw.githubusercontent.com/anomalyco/blood/aca318dd3399d2e5fd63f1c4ac201eb34419c615/bench/compress/corpora/brotli_text.br",
        .sha256 = "b92e301ca045d463671fbb684caf6a6c3561c266429ef45a5cc8571921c3d4cb",
    },
    .{
        .name = canada,
        .url = json_benchmark ++ canada,
        .sha256 = "f83b3b354030d5dd58740c68ac4fecef64cb730a0d12a90362a7f23077f50d78",
    },
    .{
        .name = citm,
        .url = json_benchmark ++ citm,
        .sha256 = "a73e7a883f6ea8de113dff59702975e60119b4b58d451d518a929f31c92e2059",
    },
    .{
        .name = twitter,
        .url = json_benchmark ++ twitter,
        .sha256 = "a08b769f32b95f426cbc3abafcec65c1a19d3eb544d4ddf320eae142c99efc5d",
    },
};

/// Generated, fixed-size corpora from the pinned release's bench/wasm/fixtures/SHA256SUMS.
pub const generated = [_]struct { name: S, sha256: S }{
    .{ .name = "rand_4mb.bin", .sha256 = "aec939e1948e860ea9ef40c85e67cbd926945a5425d08f41dea8072b1c581d61" },
    .{ .name = "csv_18k.csv", .sha256 = "e4eb5f0837737c2e8a1e1ceac551c94cfc59e18b9e5967b2f47a0b072357c7a0" },
    .{ .name = "regex_corpus.txt", .sha256 = "3f073a2fb8cfc9200feb4cd3dc8bd9c286ed16825bc9a8a6c012606ad4394927" },
    .{ .name = "ndjson_64k.ndjson", .sha256 = "213f0767f6388366c04fc3a34e01aae9d3163042a8a93006f2605754ae10000d" },
};

pub const Row = struct {
    suite: S,
    name: S,
    ours: ?Program = null,
    rival: ?Program = null,
    who: S = "Blood",
    /// Relative to the directory of the inputs. `{scale}` stands for the scale of the run, 0 for the one that only
    /// starts, and `{scale+1}` for one more.
    args: []const S = &.{"input"},
    /// Ours, where the two programs spell an option differently.
    our_args: ?[]const S = null,
    /// Some timing loops are silent. Also require the complete, nonempty answer from this invocation.
    check_args: ?[]const S = null,
    /// What bench-inputs writes for it.
    inputs: []const S = &.{},
    /// Reopen the first input as standard input for every invocation of either program.
    stdin: bool = false,
    /// Fixed for both sides. When calibrating, aim for thirty times each side's
    /// startup cost so ordinary variation clears the twentyfold gate.
    scale: u64 = 1,
    exit: u8 = 0,
    /// `LC_ALL` of both.
    locale: S = "C",
    /// Lines of the output may come in any order, as they do from a walk by several threads.
    any_order: bool = false,
    /// Whether both do the same. If not, the note says why, and the row is no win and no loss.
    same_work: bool = true,
    note: S = "",
};

fn cli(
    comptime suite: S,
    comptime name: S,
    comptime ours: S,
    comptime app: S,
    comptime args: []const S,
    comptime inputs: []const S,
    comptime scale: u64,
) Row {
    return .{
        .suite = suite,
        .name = name,
        .ours = .{ .package = ours },
        .rival = .{ .blood_app = app ++ ".main" },
        .args = args,
        .inputs = inputs,
        .scale = scale,
    };
}

fn with(comptime row: Row, comptime change: anytype) Row {
    var changed = row;
    for (@typeInfo(@TypeOf(change)).@"struct".field_names) |field| @field(changed, field) = @field(change, field);
    return changed;
}

/// A package of ours against the one of the same kind of Blood's.
fn pair(comptime name: S, comptime scale: u64) Row {
    return .{
        .suite = packages,
        .name = name,
        .ours = .{ .job = name },
        .rival = .{ .blood_job = name },
        .args = &.{name},
        .inputs = &.{name},
        .scale = scale,
    };
}

/// A job that languages are compared by: many words at once, a hash over many keys, an ordered map. Blood's side is
/// written with its own library where that has the thing, and with the same algorithm where it has not.
fn substrate(comptime name: S, comptime job: S, comptime args: []const S, comptime input: S, comptime scale: u64) Row {
    return .{
        .suite = "substrate",
        .name = name,
        .ours = .{ .job = job },
        .rival = .{ .blood_job = job },
        .args = args,
        .inputs = &.{input},
        .scale = scale,
    };
}

/// A workload that Blood's suite makes the data for: `NAME TURNS`, and no turns is the start.
fn turning(comptime of: S, comptime name: S, comptime turns: u64) Row {
    return .{
        .suite = of,
        .name = name,
        .ours = .{ .job = of },
        .rival = .{ .blood_job = of },
        .args = &.{ name, "{scale}" },
        .scale = turns,
    };
}

fn packing(comptime name: S, comptime job: S, comptime file: S, comptime turns: u64) Row {
    return .{
        .suite = "compress",
        .name = name,
        .ours = .{ .job = "compress" },
        .rival = .{ .blood_job = "compress" },
        .args = &.{ job, "{scale}", file },
        .inputs = &.{file},
        .scale = turns,
    };
}

/// Its program answers "failed" to no turns at all, so one is the start.
fn json(comptime name: S, comptime mode: S, comptime file: S, comptime turns: u64) Row {
    var row = cli("jsonbench", name, "json-bench", "jsonbench", &.{ "loop", mode, file, "{scale+1}" }, &.{file}, turns);
    if (mem.startsWith(u8, mode, dom)) row.check_args = &.{ "emit", dom, file };
    return row;
}

/// One turn at scale zero covers host startup, compilation and one pass over the same fixture.
fn wasm(comptime name: S, comptime file: S, comptime turns: u64) Row {
    return .{
        .suite = "wasm",
        .name = name,
        .ours = .{ .wasm_job = "wasm" },
        .rival = .{ .blood_wasm_job = "wasm" },
        .args = &.{ name, "{scale+1}", file },
        .inputs = &.{file},
        .scale = turns,
        .note = "import-free modules under Node/V8",
    };
}

/// Round zero emits every range in order. Positive rounds instead print clock readings.
fn zoekt(comptime mode: S, comptime documents: u64) Row {
    const inputs = &[_]S{ "zoekt-corpus", "zoekt-queries" };
    return .{
        .suite = "zoekt",
        .name = mode,
        .ours = .{ .job = "zoekt" },
        .rival = .{ .blood_app = "zoekt.main" },
        .args = &.{ inputs[0], inputs[1], mode, "0" },
        .inputs = inputs,
        .scale = documents,
        .note = "whole corpus, twelve queries and complete ordered hit ranges",
    };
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
    cli("cli-bgrep", "count lines", "line-search", "bgrep", &.{ "-c", "ERROR", log }, &.{log}, 24),
    cli(
        "cli-bgrep",
        "count in a tree",
        "line-search",
        "bgrep",
        &.{ "-c", "--sort", "path", "NEEDLE_A", tree },
        &.{tree},
        1,
    ),
    with(
        cli("cli-bfd", "by extension", "find-files", "bfd", &.{ "-t", "f", "-e", "log", ".", tree }, &.{tree}, 20),
        .{ .any_order = true },
    ),
    with(cli(
        "cli-bfd",
        "by name",
        "find-files",
        "bfd",
        &.{ "-t", "f", "file_07", tree },
        &.{tree},
        20,
    ), .{ .any_order = true }),
    cli("cli-bjq", "one field", "jq", "bjq", &.{ "-r", ".level", events }, &.{events}, 12),
    cli(
        "cli-bjq",
        "select and build",
        "jq",
        "bjq",
        &.{ "-c", "select(.status >= 400) | {id, level, ms}", events },
        &.{events},
        8,
    ),
    cli(
        "cli-bjq",
        "filter an array",
        "jq",
        "bjq",
        &.{ "-r", ".[] | select(.status >= 500) | .id", array_15m },
        &.{array_15m},
        8,
    ),
    cli(
        "cli-bawk",
        "sum a column",
        "line-script",
        "bawk2",
        &.{ "-F", "\\t", "{s+=$3} END{printf \"%.0f\\n\", s}", rows_tsv },
        &.{rows_tsv},
        8,
    ),
    cli(
        "cli-bawk",
        "count rows",
        "line-script",
        "bawk2",
        &.{ "-F,", "NR>1 && $5==500 {n++} END{print n}", rows_csv },
        &.{rows_csv},
        8,
    ),
    with(
        cli(
            "cli-bdiff",
            "unified",
            "file-diff",
            "bdiff",
            &.{ "-u", "--label", "old", "--label", "new", old_50k, new_50k },
            &.{ old_50k, new_50k },
            160,
        ),
        .{ .exit = 1 },
    ),
    cli("cli-bwc", "lines", "wc", "bwc", &.{ "-l", log }, &.{log}, 32),
    // With one byte for each character, the size of the file is the answer.
    with(cli("cli-bwc", "characters", "wc", "bwc", &.{ "-m", log }, &.{log}, 32), .{ .locale = "en_US.UTF-8" }),
    cli("cli-bwc", "words", "wc", "bwc", &.{ "-w", rows_tsv }, &.{rows_tsv}, 48),
    cli(bsed, "replace", line_edit, bsed, &.{ "s/ERROR/FATAL/g", log }, &.{log}, 16),
    cli(bsed, "delete", line_edit, bsed, &.{ "/DEBUG/d", log }, &.{log}, 16),
    cli(bsed, "print", line_edit, bsed, &.{ "-n", "/ERROR/p", log }, &.{log}, 16),
    cli(
        bsed,
        "several expressions",
        line_edit,
        bsed,
        &.{ "-E", "-e", "s/svc-([0-9]+)/S\\1/", "-e", "1,250000s/INFO/OK/", "-e", "/DEBUG/d", log },
        &.{log},
        4,
    ),
    cli(bsort, "by bytes", sort_lines, bsort, &.{ one_thread, log }, &.{log}, 3),
    cli(bsort, "by number", sort_lines, bsort, &.{ one_thread, "-n", nums }, &.{nums}, 14),
    cli(bsort, "each once", sort_lines, bsort, &.{ one_thread, "-u", nums }, &.{nums}, 14),
    cli(bsort, "reversed", sort_lines, bsort, &.{ one_thread, "-r", nums }, &.{nums}, 14),
    with(
        cli(bdu, "bytes in all", "disk-usage", bdu, &.{ "-j", "1", "-sb", tree }, &.{tree}, 10),
        .{ .our_args = &.{ "-sb", tree } },
    ),
    with(
        cli(bdu, "blocks in all", "disk-usage", bdu, &.{ "-j", "1", "-sk", tree }, &.{tree}, 10),
        .{ .our_args = &.{ "-sk", tree } },
    ),
    with(cli(
        bdu,
        "each folder",
        "disk-usage",
        bdu,
        &.{ "-j", "1", "-b", tree },
        &.{tree},
        10,
    ), .{ .our_args = &.{ "-b", tree }, .any_order = true }),
    cli(bhash, "SHA-256", "checksum", bhash, &.{ "--sha256", log }, &.{log}, 4),
    cli(
        bhash,
        "SHA-256 of seven files",
        "checksum",
        bhash,
        &.{
            "--sha256", log,     events, array_15m, rows_tsv, rows_csv,
            old_50k,    new_50k,
        },
        &.{ log, events, array_15m, rows_tsv, rows_csv, old_50k, new_50k },
        2,
    ),
    cli(bhash, "BLAKE3", "checksum", bhash, &.{ "--blake3", log }, &.{log}, 8),
    // Planned there: it has the program and no runner. The workloads are ours.
    cli("1brc", "ten million rows", "brc", "brc", &.{"measurements.txt"}, &.{"measurements.txt"}, 1),
    cli(bcsv, "count", csv_rows, bcsv, &.{ "count", rows_csv }, &.{rows_csv}, 64),
    with(
        cli(
            bcsv,
            "statistics",
            csv_rows,
            bcsv,
            &.{ "--jobs", "1", "stats", "bytes", rows_csv },
            &.{rows_csv},
            20,
        ),
        .{ .our_args = &.{ "stats", "bytes", rows_csv } },
    ),
    cli(
        bcsv,
        "filter",
        csv_rows,
        bcsv,
        &.{ "filter", "status", "==", "500", rows_csv },
        &.{rows_csv},
        20,
    ),
    cli("btoml", "format", "toml-layout", "btoml", &.{ "fmt", "toml" }, &.{"toml"}, 2),
    with(
        cli(
            "bmd",
            "render Markdown",
            "markdown-html",
            "bmd",
            &.{ "--commonmark", "--unsafe-html", "manual.md" },
            &.{"manual.md"},
            3,
        ),
        .{ .our_args = &.{"manual.md"} },
    ),
    // Our packages against Blood's, by their public functions.
    pair("ansi", 3),
    pair("arrow", 3),
    pair("cbor", 3),
    pair("bitmap", 10),
    pair("color", 1),
    pair("git", 2),
    pair("image", 8),
    pair("lz4", 2),
    pair("ratelimit", 1),
    pair("regex", 2),
    pair("snappy", 2),
    pair("time", 1),
    // Doubling 4 keeps the generated document within the parser's 64 MiB limit. Doubling 5 exceeds it.
    pair("toml", 4),
    pair("vt", 1),
    pair("zstd", 2),
    substrate("words build", "words", &.{"words-build"}, "words-build", 5),
    substrate("words scan", "words", &.{"words-scan"}, "words-scan", 2),
    substrate("aHash", keys, &.{ "ahash", keys }, keys, 3),
    substrate("FxHash", keys, &.{ "fx", keys }, keys, 3),
    substrate("ordered map insert", ordered, &.{ "insert", ordered_insert }, ordered_insert, 1),
    substrate("ordered map get", ordered, &.{ "get", "ordered-get" }, "ordered-get", 1),
    substrate("ordered map remove", ordered, &.{ "remove", "ordered-remove" }, "ordered-remove", 1),
    substrate("ordered map walk", ordered, &.{ "walk", "ordered-walk" }, "ordered-walk", 1),
    // Its suite of 41 loops, whose own checksums both sides print. The scale is how often one runs.
    turning(bvr, "vec_sum_i64", 900),
    turning(bvr, "bytes_eq", 4200),
    turning(bvr, "str_split_lines", 200),
    turning(bvr, "u64_to_str", 10),
    turning(bvr, "str_to_u64", 300),
    turning(bvr, "hex_encode", 1200),
    turning(bvr, "hex_decode", 600),
    turning(bvr, "json_parse", 40),
    turning(bvr, "blake3_16mb", 80),
    turning(bvr, "arena_alloc_20k", 200),
    turning(bvr, "interner_100k", 300),
    turning(bvr, "bitset_and", 72000),
    turning(bvr, "map_u64_lookup", 450),
    turning(bvr, "map_str_insert", 60),
    turning(bvr, "diff_10k", 30),
    turning(bvr, "str_push", 160),
    turning(bvr, "map_count_words", 7),
    turning(bvr, "vec_sort_str", 30),
    turning(bvr, "str_join", 4),
    turning(bvr, "vec_sort_u64", 80),
    turning(bvr, "bytes_push", 60),
    turning(bvr, "map_insert_u64", 3),
    turning(bvr, "vec_index_write", 50),
    turning(bvr, "vec_push_pop", 30),
    turning(bvr, "vec_push", 20),
    turning(bvr, "heapsort", 1),
    turning(bvr, "nbody", 2),
    turning(bvr, "particles", 1),
    turning(bvr, "hashmap", 14),
    turning(bvr, "ast_enum_fold", 30),
    turning(bvr, "closure_hof_chain", 100),
    turning(bvr, "fails_propagate", 20),
    turning(bvr, "service_dispatch", 10),
    turning(bvr, "alloc_churn_mixed", 3),
    turning(bvr, "nested_map_vec_mut", 18),
    turning(bvr, "bytes_find_any", 100),
    turning(bvr, "utf8_validate_16mb", 800),
    turning(bvr, "f64_parse_and_fmt", 20),
    turning(bvr, "wire_varint_codec", 60),
    with(turning(bvr, "zstd_decompress", 20), .{
        .args = &.{ "zstd_decompress", "{scale}", "zstd-frame" },
        .inputs = &.{"zstd-frame"},
    }),
    turning(bvr, "sha256_16mb", 60),
    // Coded once and decoded once is the start. The codes differ, so what counts is that the plain bytes come back.
    packing("zstd.decode.bvr", "zstd-decode", "zstd-frame", 100),
    packing("zstd.encode.bvr", "zstd-encode", "compress-source", 48),
    packing("gzip.decode.text", "gzip-decode", "compress-text.gz", 360),
    packing("gzip.encode.text", "gzip-encode", "compress-text", 30),
    packing("gzip.encode.binary", "gzip-encode", "compress-binary", 60),
    packing("gzip.encode.random", "gzip-encode", "compress-random", 600),
    packing("brotli.decode.text", "brotli-decode", "brotli_text.br", 500),
    // Reading one file into a value or into the types of that file, and there and back.
    json("canada DOM", dom, canada, 90),
    json("canada DOM and back", "dom-rt", canada, 80),
    json("canada STRUCT", "struct", canada, 60),
    json("canada STRUCT and back", "struct-rt", canada, 40),
    json("citm_catalog DOM", dom, citm, 100),
    json("citm_catalog DOM and back", "dom-rt", citm, 80),
    json("citm_catalog STRUCT", "struct", citm, 180),
    json("citm_catalog STRUCT and back", "struct-rt", citm, 120),
    json("twitter DOM", dom, twitter, 180),
    json("twitter DOM and back", "dom-rt", twitter, 160),
    json("twitter STRUCT", "struct", twitter, 240),
    json("twitter STRUCT and back", "struct-rt", twitter, 160),
    wasm("csv_parse", "csv_18k.csv", 2400),
    wasm("csv_count", "csv_18k.csv", 3000),
    with(wasm("regex_teddy", "regex_corpus.txt", 1400), .{
        .same_work = false,
        .note = "leftmost-longest on Node/V8: Blaze Aho-Corasick, Blood Teddy",
    }),
    wasm("json_ndjson", "ndjson_64k.ndjson", 200),
    wasm("blake3_4mb", "rand_4mb.bin", 700),
    wasm("sha256_4mb", "rand_4mb.bin", 280),
}
    // Whole suites that measure a library from inside, or a system around the program: every workload by its name
    // there.
    ++
    missing(
        "ui",
        &.{ "short", "typical", "typical_memo", "long", "adversarial", "noop_warm_frame", "steady_hover" },
        "nearest: packages/ui with graphics",
    ) //
    ++
    [_]Row{
        // One 8192-document corpus clears startup for the index. The scan needs three.
        zoekt("scan", 3 * 8192),
        zoekt("index", 8192),
    } //
    ++
    missing("tasks", &.{ "packed", "nested" }, "waves of 4,096 buffers; nearest: packages/parallel") //
    ++
    missing("ingress", &.{ "steady", "overload", "storm", "recovery" }, "nearest: packages/net, live and rate") //
    ++
    missing("bsqlite", &.{
        "PK",             "PREPARE",      "COUNT",         "SUM",
        "FILTERED_AGG",   "GROUP_BY",     "TOP_K",         "FULL_SORT",
        "IN_NOT_IN",      "JOIN",         "WINDOW",        "INDEXED_EQ",
        "RANGE_SUM",      "RANGE_ROWS",   "APPEND_INSERT", "RANDOM_INSERT",
        "PLAIN_UPDATE",   "ARITH_UPDATE", "DELETE",        "WAL_AUTOCOMMIT_INSERT",
        "SPILLED_UPDATE", "CREATE_INDEX", "VACUUM",
    }, "nearest: packages/db and sql") //
    ++
    [_]Row{
        // Blood plans a suite on the CLI log and text corpora but supplies no commands.
        // Its filter writes a named file in place. Give both filters stdin and compare all of stdout.
        with(
            cli("blood-sd", "find and replace", line_edit, "blood_sd", &.{ "-F", "svc-", "service-" }, &.{log}, 8),
            .{
                .stdin = true,
                .our_args = &.{"s/svc-/service-/g"},
            },
        ),
        with(
            cli("blood-sd", "capture", line_edit, "blood_sd", &.{ "value=([0-9]+)", "[$1]" }, &.{old_50k}, 64),
            .{
                .stdin = true,
                .our_args = &.{ "-E", "s/value=([0-9]+)/[\\1]/g" },
            },
        ),
        with(fuzzy("instclose", 64), .{ .exit = 1 }),
        fuzzy("cli_verdict", 64),
        fuzzy("test", 32),
        fuzzy("compiler blood !test", 32),
    } //
    ++
    missing("terminal", &.{"vtebench"}, "nearest: packages/vt, whose parser is measured as packages vt") //
    ++
    missing(
        "blood-test",
        &.{ "cold", "warm", "after an edit" },
        "measures the compiler: `blaze test` against `blood test`",
    ) //
    // In its bench/ and not in its manifest.
    ++
    missing("everyday", &.{ "etl", "todobackend", "webhook-hub" }, "small services; no timings there, only tests") //
    ++
    missing("concurrency-arena", &.{ "normal", "http", "ws", "workflows" }, "nearest: packages/http, ws and tasks") //
    ++
    missing(
        "scheduler-eval",
        &.{
            "w1 compute scaling",  "w2 fork and join",  "w3 mixed blocking",    "w4 channels",
            "w5 server shards",    "w6 mutex storm",    "w7 preemption",        "w8 fork flood",
            "w9 dead connections", "w10 process limit", "w11 cancelled agents", "w12 caller runs",
            "w13 locked shards",   "w14 wake-ups",      "w15 join order",       "w16 drain",
        },
        "nearest: packages/parallel and tasks",
    ) //
    // More public package APIs.
    ++
    [_]Row{
        with(pair("binfmt", 1), .{ .note = "Mach-O UUID extraction from thin 64-bit headers, including missing IDs" }),
        // Both jobs consume the entire file of random words, including the two header words.
        wordFile("math", 18, "all Vec3 cross products, Blaze gpu and Blood math"),
        wordFile("proto", 32, "all unsigned varint lengths, Blaze leb128 and Blood proto"),
    } //
    ++
    missing(
        packages,
        &.{"quic"},
        "theirs reads headers and varints and has no connection; ours reads whole packets in a connection only",
    ) //
    ++
    missing(packages, &.{"shader"}, "we have no parser of a shading language") //
    ++
    missing(packages, &.{"xz"}, "we have no xz package") //
    ++
    [_]Row{
        // Exercise the planned RFC 4180 suite with quoted commas, doubled quotes and multiline fields.
        cli(bcsv, "select", csv_rows, bcsv, &.{ "select", "note,id,region", quoted }, &.{quoted}, 3),
        cli(bcsv, "to-json", csv_rows, bcsv, &.{ "to-json", quoted }, &.{quoted}, 3),
    };

const quoted = "quoted500k.csv";

fn wordFile(comptime name: S, comptime scale: u64, comptime note: S) Row {
    return with(pair(name, scale), .{ .args = &.{ordered_insert}, .inputs = &.{ordered_insert}, .note = note });
}

fn fuzzy(comptime query: S, comptime scale: u64) Row {
    return cli(
        "bfzf",
        query,
        "fuzzy",
        "bfzf",
        &.{ "-j", "1", "-f", query, "paths100k.txt" },
        &.{"paths100k.txt"},
        scale,
    );
}

test "every suite of Blood's manifest has a row" {
    const manifest = [_]S{
        "cli-bgrep", "cli-bfd",  "cli-bjq",    "cli-bawk", "cli-bdiff", "cli-bwc", "compress", "ui",
        "1brc",      "zoekt",    "jsonbench",  "tasks",    "ingress",   "wasm",    "bvr",      "bsqlite",
        "bsed",      "bsort",    "bdu",        "bhash",    "blood-sd",  "bcsv",    "btoml",    "bmd",
        "bfzf",      "terminal", "blood-test",
    };
    try testing.expectEqual(27, manifest.len);
    for (manifest) |suite| {
        for (rows) |row| {
            if (mem.eql(u8, row.suite, suite)) break;
        } else return error.SuiteLeftOut;
    }
}

test "a silent DOM loop also compares the whole encoded document" {
    var count: usize = 0;
    for (rows) |row| {
        if (!mem.eql(u8, row.suite, "jsonbench") or !mem.startsWith(u8, row.args[1], "dom")) continue;
        const check = row.check_args orelse return error.MissingOutputCheck;
        try testing.expectEqualStrings("emit", check[0]);
        try testing.expectEqualStrings("dom", check[1]);
        try testing.expectEqualStrings(row.args[2], check[2]);
        count += 1;
    }
    try testing.expectEqual(6, count);
}

test "find and replace uses the real Blood filter and checks complete output" {
    var count: usize = 0;
    for (rows) |row| {
        if (!mem.eql(u8, row.suite, "blood-sd")) continue;
        const theirs = row.rival orelse return error.MissingFilter;
        try testing.expectEqualStrings("blood_sd.main", theirs.blood_app);
        try testing.expect(row.ours != null and row.our_args != null);
        try testing.expect(row.same_work and !row.any_order and row.exit == 0);
        try testing.expect(row.stdin and row.inputs.len == 1);
        for (row.args) |arg| try testing.expect(!mem.eql(u8, arg, row.inputs[0]));
        for (row.our_args.?) |arg| try testing.expect(!mem.eql(u8, arg, row.inputs[0]));
        count += 1;
    }
    try testing.expectEqual(2, count);
}

test "Mach-O UUIDs, cross products and varint lengths compare a whole file in order" {
    var count: usize = 0;
    for (rows) |row| {
        if (!mem.eql(u8, row.suite, "packages")) continue;
        const binfmt = mem.eql(u8, row.name, "binfmt");
        if (!binfmt and !mem.eql(u8, row.name, "math") and !mem.eql(u8, row.name, "proto")) continue;
        try testing.expect(row.ours != null and row.ours.? == .job);
        try testing.expect(row.rival != null and row.rival.? == .blood_job);
        try testing.expectEqualStrings(row.name, row.ours.?.job);
        try testing.expectEqualStrings(row.name, row.rival.?.blood_job);
        try testing.expect(row.same_work and !row.any_order and row.exit == 0);
        try testing.expect(row.our_args == null and row.args.len == 1 and row.inputs.len == 1);
        try testing.expectEqualStrings(row.inputs[0], row.args[0]);
        try testing.expectEqualStrings(if (binfmt) "binfmt" else "ordered-insert", row.inputs[0]);
        if (binfmt) try testing.expect(mem.find(u8, row.note, "Mach-O UUID") != null);
        count += 1;
    }
    try testing.expectEqual(3, count);
}

test "quoted CSV projection and JSON conversion compare all rows in order" {
    const commands = [_]S{ "select", "to-json" };
    var count: usize = 0;
    for (rows) |row| {
        if (!mem.eql(u8, row.suite, "bcsv")) continue;
        if (row.inputs.len != 1 or !mem.eql(u8, row.inputs[0], "quoted500k.csv")) continue;
        try testing.expect(count < commands.len);
        try testing.expectEqualStrings(commands[count], row.args[0]);
        try testing.expectEqualStrings(row.inputs[0], row.args[row.args.len - 1]);
        try testing.expect(row.same_work and !row.any_order and row.exit == 0);
        try testing.expect(row.our_args == null and row.check_args == null);
        try testing.expect(row.scale >= 1);
        count += 1;
    }
    try testing.expectEqual(commands.len, count);
}

test "Zoekt compares every byte range on the same documents and queries" {
    const modes = [_]S{ "scan", "index" };
    const sizes = [_]u64{ 3 * 8192, 8192 };
    var count: usize = 0;
    for (rows) |row| {
        if (!mem.eql(u8, row.suite, "zoekt")) continue;
        try testing.expect(count < modes.len);
        try testing.expectEqualStrings(modes[count], row.name);
        try testing.expect(row.ours != null and row.rival != null);
        try testing.expect(row.ours.? == .job and row.rival.? == .blood_app);
        try testing.expectEqualStrings("zoekt", row.ours.?.job);
        try testing.expectEqualStrings("zoekt.main", row.rival.?.blood_app);
        try testing.expect(row.same_work and !row.any_order and row.exit == 0);
        try testing.expect(row.our_args == null and row.args.len == 4 and row.inputs.len == 2);
        for (row.inputs, row.args[0..2]) |file, arg| try testing.expectEqualStrings(file, arg);
        try testing.expectEqualStrings(row.name, row.args[2]);
        try testing.expectEqualStrings("0", row.args[3]);
        try testing.expectEqual(sizes[count], row.scale);
        count += 1;
    }
    try testing.expectEqual(modes.len, count);
}

test "Wasm jobs use one pinned input for both modules at every scale" {
    var count: usize = 0;
    for (rows) |row| {
        if (!mem.eql(u8, row.suite, "wasm")) continue;
        try testing.expect(row.ours != null and row.rival != null);
        try testing.expect(row.ours.? == .wasm_job);
        try testing.expect(row.rival.? == .blood_wasm_job);
        try testing.expectEqualStrings(row.name, row.args[0]);
        try testing.expectEqualStrings("{scale+1}", row.args[1]);
        try testing.expectEqualStrings(row.inputs[0], row.args[2]);
        try testing.expect(row.our_args == null);
        if (mem.endsWith(u8, row.name, "_4mb")) {
            try testing.expectEqualStrings("rand_4mb.bin", row.inputs[0]);
        }
        for (generated) |pin| {
            if (mem.eql(u8, row.inputs[0], pin.name)) break;
        } else return error.MissingFixture;
        count += 1;
    }
    try testing.expectEqual(6, count);
}
