//! Built-in commands for `blaze-sh` (`bstd::sh`).
//!
//! Every builtin is pure sans-IO: filesystem, clock, process, system, and session effects go
//! through [`crate::protocol::Request`] via [`Evaluator::request`], and every allocation lives
//! in the caller's [`Alloc`].

use core::cmp::Ordering;
use core::fmt::Write as _;

use blaze_own::cap::{String, Vec};
use blaze_own::{ARc, Alloc, Rc, Share};

use crate::Scoped;

use crate::ast::{BinaryOp, CallArg, CallExpr, Expr, ExprKind, PathKey};
use crate::error::{ErrorKind, ShellError};
use crate::machine::{Control, Evaluator};
use crate::persist::{PMap, PVec};
use crate::protocol::{Answer, BuiltinSpec, FsOp, Request, StreamChunk};
use crate::span::Span;
use crate::value::{
    Bytes, ClosureData, DateTime, Nanos, PathMember, RangeVal, Record, Table, Value,
};

/// Single source of truth for `help` and editor tab-completion.
pub static BUILTIN_SPECS: &[BuiltinSpec] = &[
    // FS & OS
    BuiltinSpec {
        name: "ls",
        signature: "ls [-a|--all] [-l|--long] [path]",
        summary: "List directory entries as a structured table",
        flags: &["-a", "--all", "-l", "--long"],
    },
    BuiltinSpec {
        name: "tree",
        signature: "tree [path] [-L|--depth <n>] [-a|--all] [-d|--dirs-only]",
        summary: "List directory hierarchy as a structured table with tree connectors, sizes, and modified times",
        flags: &["-L", "--depth", "-a", "--all", "-d", "--dirs-only"],
    },
    BuiltinSpec {
        name: "cd",
        signature: "cd [path]",
        summary: "Change the current working directory",
        flags: &[],
    },
    BuiltinSpec {
        name: "pwd",
        signature: "pwd",
        summary: "Return the current working directory",
        flags: &[],
    },
    BuiltinSpec {
        name: "open",
        signature: "open [-r|--raw] <path>",
        summary: "Read a file, auto-parsing JSON, TOML, and CSV by extension",
        flags: &["-r", "--raw"],
    },
    BuiltinSpec {
        name: "save",
        signature: "save [-a|--append] [-r|--raw] <path>",
        summary: "Write the pipeline input value to a file",
        flags: &["-a", "--append", "-r", "--raw", "-f", "--force"],
    },
    BuiltinSpec {
        name: "cp",
        signature: "cp [-r|--recursive] <src> <dst>",
        summary: "Copy a file or directory",
        flags: &["-r", "--recursive"],
    },
    BuiltinSpec {
        name: "mv",
        signature: "mv <src> <dst>",
        summary: "Move or rename a file or directory",
        flags: &[],
    },
    BuiltinSpec {
        name: "rm",
        signature: "rm [-r|-f|-P|--permanent] <path>...",
        summary: "Move files or directories to macOS Trash by default (pass -P/--permanent to delete permanently)",
        flags: &["-r", "--recursive", "-f", "--force", "-P", "--permanent"],
    },
    BuiltinSpec {
        name: "mkdir",
        signature: "mkdir [-p|--parents] <path>...",
        summary: "Create one or more directories",
        flags: &["-p", "--parents"],
    },
    BuiltinSpec {
        name: "touch",
        signature: "touch <path>...",
        summary: "Create empty files or update modification timestamps",
        flags: &[],
    },
    BuiltinSpec {
        name: "which",
        signature: "which <command>...",
        summary: "Locate a builtin, custom def, alias, or external executable",
        flags: &[],
    },
    BuiltinSpec {
        name: "ps",
        signature: "ps",
        summary: "List running OS processes as a table",
        flags: &[],
    },
    BuiltinSpec {
        name: "sys",
        signature: "sys",
        summary: "Return host OS, CPU, memory, and uptime info as a record",
        flags: &[],
    },
    BuiltinSpec {
        name: "date",
        signature: "date now",
        summary: "Date and time operations (subcommand: now)",
        flags: &[],
    },
    BuiltinSpec {
        name: "date now",
        signature: "date now",
        summary: "Return the current timestamp from the host clock",
        flags: &[],
    },
    BuiltinSpec {
        name: "sleep",
        signature: "sleep <duration>",
        summary: "Pause execution for a typed duration (e.g. `sleep 500ms`, `sleep 15sec`, `sleep 2min`)",
        flags: &[],
    },
    BuiltinSpec {
        name: "env",
        signature: "env",
        summary: "Return the current environment variables as a sorted record",
        flags: &[],
    },
    // Table & List
    BuiltinSpec {
        name: "where",
        signature: "where <predicate|closure>",
        summary: "Filter rows of a table or items of a list by condition",
        flags: &[],
    },
    BuiltinSpec {
        name: "select",
        signature: "select <col|index>...",
        summary: "Select columns from a table/record or rows by index",
        flags: &[],
    },
    BuiltinSpec {
        name: "reject",
        signature: "reject <col|index>...",
        summary: "Remove columns from a table/record or rows by index",
        flags: &[],
    },
    BuiltinSpec {
        name: "get",
        signature: "get [-i|--ignore-errors] <path>",
        summary: "Extract a column, field, or index from a value",
        flags: &["-i", "--ignore-errors", "-o", "--optional"],
    },
    BuiltinSpec {
        name: "sort-by",
        signature: "sort-by [-r|--reverse] [-i|--ignore-case] [col|-col|closure]...",
        summary: "Sort a table or list by column(s) (-col for descending), closure, or natural order",
        flags: &["-r", "--reverse", "-i", "--ignore-case"],
    },
    BuiltinSpec {
        name: "sort",
        signature: "sort [col|-col]...",
        summary: "Sort a list or table (prefix column with `-` for descending, e.g. `sort -size`)",
        flags: &["-r", "--reverse", "-i", "--ignore-case"],
    },
    BuiltinSpec {
        name: "top",
        signature: "top [n] [col]",
        summary: "Return the top n rows/items sorted descending (e.g. `ls | top 10 size`)",
        flags: &[],
    },
    BuiltinSpec {
        name: "freq",
        signature: "freq [col]",
        summary: "Ranked frequency table with counts and percentage bars (e.g. `.package.version | freq`)",
        flags: &[],
    },
    BuiltinSpec {
        name: "find",
        signature: "find <query>",
        summary: "Case-insensitive search across every column/field of a table, list, or record",
        flags: &[],
    },
    BuiltinSpec {
        name: "count",
        signature: "count",
        summary: "Count rows, items, fields, or characters (alias of length)",
        flags: &[],
    },
    BuiltinSpec {
        name: "map",
        signature: "map <expr | { expr } | {|x| expr }>",
        summary: "Transform each row or item using `.` (e.g. `map $\"(.name)@(.version)\"`)",
        flags: &[],
    },
    BuiltinSpec {
        name: "reverse",
        signature: "reverse",
        summary: "Reverse a table, list, or string",
        flags: &[],
    },
    BuiltinSpec {
        name: "first",
        signature: "first [n]",
        summary: "Return the first element or the first n elements",
        flags: &[],
    },
    BuiltinSpec {
        name: "last",
        signature: "last [n]",
        summary: "Return the last element or the last n elements",
        flags: &[],
    },
    BuiltinSpec {
        name: "skip",
        signature: "skip <n>",
        summary: "Skip the first n rows or items",
        flags: &[],
    },
    BuiltinSpec {
        name: "take",
        signature: "take <n>",
        summary: "Take the first n rows or items (supports unbounded ranges)",
        flags: &[],
    },
    BuiltinSpec {
        name: "uniq",
        signature: "uniq [-c|--count]",
        summary: "Remove duplicate elements preserving first-seen order",
        flags: &["-c", "--count"],
    },
    BuiltinSpec {
        name: "length",
        signature: "length",
        summary: "Return the number of rows, elements, fields, or characters",
        flags: &[],
    },
    BuiltinSpec {
        name: "compact",
        signature: "compact [col]...",
        summary: "Drop nothing elements or rows containing nothing",
        flags: &[],
    },
    BuiltinSpec {
        name: "flatten",
        signature: "flatten [-a|--all] [col]...",
        summary: "Flatten nested lists or expand list columns in a table",
        flags: &["-a", "--all"],
    },
    BuiltinSpec {
        name: "enumerate",
        signature: "enumerate",
        summary: "Pair each item with its 0-based index in a table",
        flags: &[],
    },
    BuiltinSpec {
        name: "transpose",
        signature: "transpose [col_names...]",
        summary: "Transpose rows and columns of a table or record",
        flags: &[],
    },
    BuiltinSpec {
        name: "headers",
        signature: "headers",
        summary: "Promote the first row of a table or list-of-lists to column headers",
        flags: &[],
    },
    BuiltinSpec {
        name: "columns",
        signature: "columns",
        summary: "Return the column names of a table or keys of a record",
        flags: &[],
    },
    BuiltinSpec {
        name: "keys",
        signature: "keys",
        summary: "Return the keys of a record or column names of a table",
        flags: &[],
    },
    BuiltinSpec {
        name: "values",
        signature: "values",
        summary: "Return the values of a record or columns of a table",
        flags: &[],
    },
    BuiltinSpec {
        name: "append",
        signature: "append <value>",
        summary: "Append an element, list, record, or table to the end",
        flags: &[],
    },
    BuiltinSpec {
        name: "prepend",
        signature: "prepend <value>",
        summary: "Prepend an element, list, record, or table to the front",
        flags: &[],
    },
    BuiltinSpec {
        name: "zip",
        signature: "zip <other>",
        summary: "Combine two lists/tables element-wise into pairs",
        flags: &[],
    },
    BuiltinSpec {
        name: "each",
        signature: "each <closure>",
        summary: "Map a closure over each item (lifting records to a table)",
        flags: &[],
    },
    BuiltinSpec {
        name: "filter",
        signature: "filter <closure>",
        summary: "Keep items for which the closure returns truthy",
        flags: &[],
    },
    BuiltinSpec {
        name: "reduce",
        signature: "reduce [-f|--fold <init>] <closure>",
        summary: "Fold a list or table into a single value using a closure",
        flags: &["-f", "--fold"],
    },
    BuiltinSpec {
        name: "group-by",
        signature: "group-by [col|closure]",
        summary: "Group table rows or list items into a record of groups",
        flags: &[],
    },
    BuiltinSpec {
        name: "insert",
        signature: "insert <col> <value|closure>",
        summary: "Insert a field into a record or a column into a table",
        flags: &[],
    },
    BuiltinSpec {
        name: "update",
        signature: "update <col> <value|closure>",
        summary: "Update an existing field in a record or column in a table",
        flags: &[],
    },
    BuiltinSpec {
        name: "upsert",
        signature: "upsert <col> <value|closure>",
        summary: "Update an existing field/column or insert it if absent",
        flags: &[],
    },
    BuiltinSpec {
        name: "rename",
        signature: "rename <old> <new>",
        summary: "Rename a field in a record or a column in a table",
        flags: &[],
    },
    // Math
    BuiltinSpec {
        name: "math",
        signature: "math <sum|avg|min|max|median|abs|round|floor|ceil>",
        summary: "Numeric reductions and element-wise math functions",
        flags: &[],
    },
    BuiltinSpec {
        name: "math sum",
        signature: "math sum",
        summary: "Sum a list of numbers, sizes, or durations",
        flags: &[],
    },
    BuiltinSpec {
        name: "math avg",
        signature: "math avg",
        summary: "Compute the arithmetic mean of a list of numbers, sizes, or durations",
        flags: &[],
    },
    BuiltinSpec {
        name: "math min",
        signature: "math min",
        summary: "Return the minimum element of a list",
        flags: &[],
    },
    BuiltinSpec {
        name: "math max",
        signature: "math max",
        summary: "Return the maximum element of a list",
        flags: &[],
    },
    BuiltinSpec {
        name: "math median",
        signature: "math median",
        summary: "Compute the median of a list of numbers, sizes, or durations",
        flags: &[],
    },
    BuiltinSpec {
        name: "math abs",
        signature: "math abs",
        summary: "Absolute value of a number, size, duration, or list",
        flags: &[],
    },
    BuiltinSpec {
        name: "math round",
        signature: "math round",
        summary: "Round a number or list of numbers to the nearest integer",
        flags: &[],
    },
    BuiltinSpec {
        name: "math floor",
        signature: "math floor",
        summary: "Floor a number or list of numbers",
        flags: &[],
    },
    BuiltinSpec {
        name: "math ceil",
        signature: "math ceil",
        summary: "Ceiling of a number or list of numbers",
        flags: &[],
    },
    // String & Parsing
    BuiltinSpec {
        name: "str",
        signature: "str <trim|replace|split|join|upcase|downcase|contains|starts-with|ends-with|length|substring|index-of>",
        summary: "String manipulation commands",
        flags: &[],
    },
    BuiltinSpec {
        name: "str trim",
        signature: "str trim [-l|--left] [-r|--right] [-c|--char <ch>]",
        summary: "Trim whitespace or a specific character from a string",
        flags: &["-l", "--left", "-r", "--right", "-c", "--char", "-a", "--all"],
    },
    BuiltinSpec {
        name: "str replace",
        signature: "str replace [-a|--all] <find> <replace>",
        summary: "Replace first (or all) occurrences of a substring",
        flags: &["-a", "--all"],
    },
    BuiltinSpec {
        name: "str split",
        signature: "str split <sep>",
        summary: "Split a string by a separator into a list",
        flags: &[],
    },
    BuiltinSpec {
        name: "str join",
        signature: "str join [sep]",
        summary: "Join a list of values into a string",
        flags: &[],
    },
    BuiltinSpec {
        name: "str upcase",
        signature: "str upcase",
        summary: "Convert a string or list of strings to uppercase",
        flags: &[],
    },
    BuiltinSpec {
        name: "str downcase",
        signature: "str downcase",
        summary: "Convert a string or list of strings to lowercase",
        flags: &[],
    },
    BuiltinSpec {
        name: "str contains",
        signature: "str contains [-i|--ignore-case] <substr>",
        summary: "Check whether a string contains a substring",
        flags: &["-i", "--ignore-case"],
    },
    BuiltinSpec {
        name: "str starts-with",
        signature: "str starts-with <prefix>",
        summary: "Check whether a string starts with a prefix",
        flags: &[],
    },
    BuiltinSpec {
        name: "str ends-with",
        signature: "str ends-with <suffix>",
        summary: "Check whether a string ends with a suffix",
        flags: &[],
    },
    BuiltinSpec {
        name: "str length",
        signature: "str length",
        summary: "Return the character length of a string",
        flags: &[],
    },
    BuiltinSpec {
        name: "str substring",
        signature: "str substring <range|start end>",
        summary: "Extract a character-indexed slice of a string",
        flags: &[],
    },
    BuiltinSpec {
        name: "str index-of",
        signature: "str index-of <substr>",
        summary: "Return the index of a substring, or -1 if absent",
        flags: &[],
    },
    BuiltinSpec {
        name: "lines",
        signature: "lines",
        summary: "Split text into a list of lines",
        flags: &[],
    },
    BuiltinSpec {
        name: "split",
        signature: "split <row|column> <sep> [cols...]",
        summary: "Split text into rows or table columns",
        flags: &[],
    },
    BuiltinSpec {
        name: "split row",
        signature: "split row <sep>",
        summary: "Split a string into a list of rows by separator",
        flags: &[],
    },
    BuiltinSpec {
        name: "split column",
        signature: "split column <sep> [col_names...]",
        summary: "Split lines of text into a structured table by separator",
        flags: &[],
    },
    BuiltinSpec {
        name: "parse",
        signature: "parse <template>",
        summary: "Extract named `{field}` captures from text into a table",
        flags: &[],
    },
    // Conversions & Formats
    BuiltinSpec {
        name: "into",
        signature: "into <int|float|string|size|duration|bool|binary|datetime>",
        summary: "Convert a value to a target type",
        flags: &[],
    },
    BuiltinSpec {
        name: "into int",
        signature: "into int",
        summary: "Convert a value to an integer",
        flags: &[],
    },
    BuiltinSpec {
        name: "into float",
        signature: "into float",
        summary: "Convert a value to a floating-point number",
        flags: &[],
    },
    BuiltinSpec {
        name: "into string",
        signature: "into string",
        summary: "Convert a value to a string",
        flags: &[],
    },
    BuiltinSpec {
        name: "into size",
        signature: "into size",
        summary: "Convert a value to a byte size",
        flags: &[],
    },
    BuiltinSpec {
        name: "into duration",
        signature: "into duration",
        summary: "Convert a value to a duration",
        flags: &[],
    },
    BuiltinSpec {
        name: "into bool",
        signature: "into bool",
        summary: "Convert a value to a boolean",
        flags: &[],
    },
    BuiltinSpec {
        name: "into binary",
        signature: "into binary",
        summary: "Convert a value to raw binary bytes",
        flags: &[],
    },
    BuiltinSpec {
        name: "into datetime",
        signature: "into datetime",
        summary: "Convert a timestamp or ISO-8601 string to a datetime",
        flags: &[],
    },
    BuiltinSpec {
        name: "to",
        signature: "to <json|csv|toml|text>",
        summary: "Serialize a structured value to a text format",
        flags: &[],
    },
    BuiltinSpec {
        name: "to json",
        signature: "to json [-r|--raw]",
        summary: "Serialize a value to JSON text",
        flags: &["-r", "--raw"],
    },
    BuiltinSpec {
        name: "to csv",
        signature: "to csv",
        summary: "Serialize a table or record to RFC 4180 CSV text",
        flags: &[],
    },
    BuiltinSpec {
        name: "to toml",
        signature: "to toml",
        summary: "Serialize a record to TOML text",
        flags: &[],
    },
    BuiltinSpec {
        name: "to text",
        signature: "to text",
        summary: "Render a value as human-readable plain text",
        flags: &[],
    },
    BuiltinSpec {
        name: "from",
        signature: "from <json|csv|toml|lines>",
        summary: "Parse a text format into structured values",
        flags: &[],
    },
    BuiltinSpec {
        name: "from json",
        signature: "from json",
        summary: "Parse JSON text into structured values (lifting arrays of objects to tables)",
        flags: &[],
    },
    BuiltinSpec {
        name: "from csv",
        signature: "from csv [--noheaders] [-s|--separator <ch>]",
        summary: "Parse RFC 4180 CSV text into a structured table",
        flags: &["-n", "--noheaders", "-s", "--separator"],
    },
    BuiltinSpec {
        name: "from toml",
        signature: "from toml",
        summary: "Parse TOML text into a structured record",
        flags: &[],
    },
    BuiltinSpec {
        name: "from lines",
        signature: "from lines",
        summary: "Split text into a list of lines",
        flags: &[],
    },
    // Core / Meta / Session
    BuiltinSpec {
        name: "schema",
        signature: "schema [value]",
        summary: "Inspect the inferred schema, patterns, and distributions of a value (or $_)",
        flags: &[],
    },
    BuiltinSpec {
        name: "describe",
        signature: "describe [value]",
        summary: "Inspect the inferred schema, patterns, and distributions of a value (alias of schema)",
        flags: &[],
    },
    BuiltinSpec {
        name: "echo",
        signature: "echo [args...]",
        summary: "Return its arguments as a value or list",
        flags: &[],
    },
    BuiltinSpec {
        name: "print",
        signature: "print [-n|--no-newline] [args...]",
        summary: "Stream formatted output to the host immediately",
        flags: &["-n", "--no-newline"],
    },
    BuiltinSpec {
        name: "do",
        signature: "do <closure> [args...]",
        summary: "Invoke a closure with positional arguments and pipeline input",
        flags: &[],
    },
    BuiltinSpec {
        name: "ignore",
        signature: "ignore",
        summary: "Discard pipeline input and return nothing",
        flags: &[],
    },
    BuiltinSpec {
        name: "help",
        signature: "help [command]",
        summary: "List all builtins as a table or inspect one command",
        flags: &[],
    },
    BuiltinSpec {
        name: "fork",
        signature: "fork [label]",
        summary: "Fork the current O(1) CoW session branch on the host",
        flags: &[],
    },
];

pub fn find_spec(name: &str) -> Option<&'static BuiltinSpec> {
    for spec in BUILTIN_SPECS {
        if spec.name == name {
            return Some(spec);
        }
    }
    None
}

pub fn is_builtin(name: &str) -> bool {
    if find_spec(name).is_some() {
        return true;
    }
    matches!(
        name,
        "into filesize" | "into date" | "date" | "math" | "str" | "into" | "to" | "from" | "split"
    )
}

// =============================================================================
// Pure no_std math & string helpers
// =============================================================================

#[inline]
pub(crate) fn f64_abs(x: f64) -> f64 {
    f64::from_bits(x.to_bits() & 0x7fff_ffff_ffff_ffff)
}

#[inline]
pub(crate) fn f64_trunc(x: f64) -> f64 {
    let bits = x.to_bits();
    let exponent = (bits >> 52) & 0x7ff;
    if exponent < 1023 {
        return f64::from_bits(bits & (1 << 63));
    }
    if exponent >= 1023 + 52 {
        return x;
    }
    f64::from_bits(bits & (u64::MAX << (1023 + 52 - exponent)))
}

#[inline]
pub(crate) fn f64_floor(x: f64) -> f64 {
    if !x.is_finite() {
        return x;
    }
    let t = f64_trunc(x);
    if x < t { t - 1.0 } else { t }
}

#[inline]
pub(crate) fn f64_ceil(x: f64) -> f64 {
    if !x.is_finite() {
        return x;
    }
    let t = f64_trunc(x);
    if x > t { t + 1.0 } else { t }
}

#[inline]
pub(crate) fn f64_round(x: f64) -> f64 {
    if !x.is_finite() || f64_abs(x) >= 4_503_599_627_370_496.0 {
        return x;
    }
    let t = f64_trunc(x);
    let frac = f64_abs(x - t);
    if frac >= 0.5 {
        if x < 0.0 { t - 1.0 } else { t + 1.0 }
    } else {
        t
    }
}

pub(crate) fn f64_powi(mut base: f64, exp: i64) -> f64 {
    if exp == 0 {
        return 1.0;
    }
    let neg = exp < 0;
    let mut e = exp.unsigned_abs();
    let mut acc = 1.0f64;
    while e > 0 {
        if e & 1 == 1 {
            acc *= base;
        }
        e >>= 1;
        if e > 0 {
            base *= base;
        }
    }
    if neg { 1.0 / acc } else { acc }
}

fn f64_ln(x: f64) -> f64 {
    if x.is_nan() || x < 0.0 {
        return f64::NAN;
    }
    if x == 0.0 {
        return f64::NEG_INFINITY;
    }
    if x.is_infinite() {
        return f64::INFINITY;
    }
    // Extract binary exponent: x = m * 2^e with m in [1, 2).
    let bits = x.to_bits();
    let Ok(e_raw) = i32::try_from((bits >> 52) & 0x7ff) else { return f64::NAN };
    let (m, e) = if e_raw == 0 {
        // Subnormal: scale up by 2^54.
        let scaled = x * 18_014_398_509_481_984.0;
        let sb = scaled.to_bits();
        let Ok(se) = i32::try_from((sb >> 52) & 0x7ff) else { return f64::NAN };
        let se = se - 1023 - 54;
        let sm = f64::from_bits((sb & 0x000f_ffff_ffff_ffff) | 0x3ff0_0000_0000_0000);
        (sm, se)
    } else {
        let m = f64::from_bits((bits & 0x000f_ffff_ffff_ffff) | 0x3ff0_0000_0000_0000);
        (m, e_raw - 1023)
    };
    // Reduce m to [sqrt(0.5), sqrt(2)] for rapid convergence of atanh series.
    let (m, e) = if m > 1.414_213_562_373_095_1 { (m * 0.5, e + 1) } else { (m, e) };
    let y = (m - 1.0) / (m + 1.0);
    let y2 = y * y;
    let mut term = y;
    let mut sum = y;
    let mut denom = 3.0;
    for _ in 0..16 {
        term *= y2;
        sum += term / denom;
        denom += 2.0;
    }
    2.0 * sum + f64::from(e) * core::f64::consts::LN_2
}

fn f64_exp(x: f64) -> f64 {
    if x.is_nan() {
        return f64::NAN;
    }
    if x > 709.782_712_893_384 {
        return f64::INFINITY;
    }
    if x < -745.133_219_101_941_2 {
        return 0.0;
    }
    // The finite bounds above restrict this integral exponent to -1075..=1024.
    let rounded = f64_round(x / core::f64::consts::LN_2);
    let Some(k) = checked_integer(rounded) else { return f64::NAN };
    let r = x - rounded * core::f64::consts::LN_2;
    let mut term = 1.0f64;
    let mut sum = 1.0f64;
    for i in 1..=20 {
        term *= r / f64::from(i);
        sum += term;
    }
    // Scale by 2^k safely.
    let (bias, factor) = if k < -1022 {
        (1023 + 512, f64::from_bits((1023u64 - 512) << 52))
    } else if k > 1023 {
        (1023 - 512, f64::from_bits((1023u64 + 512) << 52))
    } else {
        (1023, 1.0)
    };
    let Ok(field) = u64::try_from(k + bias) else { return f64::NAN };
    sum * f64::from_bits(field << 52) * factor
}

pub(crate) fn f64_powf(base: f64, exp: f64) -> f64 {
    if exp == 0.0 {
        return 1.0;
    }
    if base == 1.0 {
        return 1.0;
    }
    if base.is_nan() || exp.is_nan() {
        return f64::NAN;
    }
    if f64_trunc(exp) == exp && f64_abs(exp) < 1_000_000_000.0 {
        return checked_integer(exp).map_or(f64::NAN, |n| f64_powi(base, n));
    }
    if base == 0.0 {
        return if exp > 0.0 { 0.0 } else { f64::INFINITY };
    }
    if base < 0.0 {
        return f64::NAN;
    }
    f64_exp(exp * f64_ln(base))
}

pub(crate) fn str_to_lowercase<'a>(s: &str, alloc: Alloc<'a>) -> Scoped<'a, String> {
    with alloc = alloc {
        let mut out = Scoped::new(String::with_capacity(s.len().min(crate::MAX_BYTES)), alloc);
        for ch in s.chars() {
            for lc in ch.to_lowercase() {
                out.inner_mut().push(lc);
            }
        }
        out
    }
}

pub(crate) fn str_to_uppercase<'a>(s: &str, alloc: Alloc<'a>) -> Scoped<'a, String> {
    with alloc = alloc {
        let mut out = Scoped::new(String::with_capacity(s.len().min(crate::MAX_BYTES)), alloc);
        for ch in s.chars() {
            for uc in ch.to_uppercase() {
                out.inner_mut().push(uc);
            }
        }
        out
    }
}

fn budget_err<'a>(span: Span, message: &str, alloc: Alloc<'a>) -> ShellError<'a> {
    ShellError::new(ErrorKind::Budget, span, message, alloc)
}

fn str_replace_in<'a>(
    s: &str, find: &str, repl: &str, all: bool, span: Span, alloc: Alloc<'a>,
) -> Result<Scoped<'a, String>, ShellError<'a>> {
    // Empty patterns match at every UTF-8 boundary, including the end.
    let matches = if all { s.matches(find).count() } else { usize::from(s.contains(find)) };
    let size = s.len().saturating_sub(find.len().saturating_mul(matches))
        .saturating_add(repl.len().saturating_mul(matches));
    if size > crate::MAX_BYTES {
        return Err(budget_err(span, "replacement exceeds byte limit", alloc));
    }
    with alloc = alloc {
        let mut out = Scoped::new(String::with_capacity(size.min(crate::MAX_BYTES)), alloc);
        if find.is_empty() {
            if all {
                out.inner_mut().push_str(repl);
                for ch in s.chars() {
                    out.inner_mut().push(ch);
                    out.inner_mut().push_str(repl);
                }
            } else {
                out.inner_mut().push_str(repl);
                out.inner_mut().push_str(s);
            }
            return Ok(out);
        }
        let mut rest = s;
        while let Some((prefix, suffix)) = rest.split_once(find) {
            out.inner_mut().push_str(prefix);
            out.inner_mut().push_str(repl);
            rest = suffix;
            if !all {
                break;
            }
        }
        out.inner_mut().push_str(rest);
        Ok(out)
    }
}

fn ext_lowercase<'a>(path: &str, alloc: Alloc<'a>) -> Option<Scoped<'a, String>> {
    let file = path.rsplit('/').next()?;
    let (stem, ext) = file.rsplit_once('.')?;
    if stem.is_empty() || ext.is_empty() {
        return None;
    }
    Some(str_to_lowercase(ext, alloc))
}

// =============================================================================
// Pure Sans-IO Path Resolution
// =============================================================================

/// Resolve a user-supplied path against `cwd` and optional `home`, normalizing `.` and `..`.
fn resolve_path<'a>(
    cwd: &str,
    raw: &str,
    home: Option<&str>,
    span: Span,
    alloc: Alloc<'a>,
) -> Result<Scoped<'a, String>, Control<'a>> {
    with alloc = alloc {
        if raw.is_empty() {
            return Err(type_err("empty path", span, alloc));
        }
        let (base, suffix) = if raw == "~" || raw.starts_with("~/") {
            let home = home.filter(|h| !h.is_empty()).ok_or_else(|| {
                Control::Error(ShellError::new(ErrorKind::Undefined, span, "HOME is unset or empty", alloc))
            })?;
            (home, raw.strip_prefix("~/").unwrap_or(""))
        } else if raw.starts_with('/') {
            ("", raw)
        } else {
            (cwd, raw)
        };

        // Reject invalid input before a later ".." can erase the offending component.
        if base.contains('\0') || suffix.contains('\0') {
            return Err(type_err("path contains NUL", span, alloc));
        }
        // Pop directly from the normalized path, avoiding a vector per component.
        let mut out = Scoped::new(String::new(), alloc);
        for seg in base.split('/').chain(suffix.split('/')) {
            match seg {
                "" | "." => {}
                ".." => {
                    if let Some(end) = out.as_str().rfind('/') {
                        out.inner_mut().truncate(end);
                    }
                }
                other => {
                    out.inner_mut().push('/');
                    out.inner_mut().push_str(other);
                }
            }
        }

        if out.as_str().is_empty() {
            out.inner_mut().push('/');
        }
        Ok(out)
    }
}

// =============================================================================
// JSON / TOML / CSV / Text Formatters & Parsers
// =============================================================================

pub(crate) fn to_json_string<'a>(
    val: &Value<'a>,
    compact: bool,
    span: Span,
    alloc: Alloc<'a>,
) -> Result<Scoped<'a, String>, ShellError<'a>> {
    let data = val.try_to_blaze_data(span, alloc)?;
    let opts = blaze_json::WriteOptions {
        style: if compact {
            blaze_json::Style::Compact
        } else {
            blaze_json::Style::Pretty { indent: 2 }
        },
        keys: blaze_json::KeyOrder::Insertion,
        bytes: blaze_json::BytesAs::Refuse,
    };
    let out = blaze_json::to_string_in(&data, opts, alloc).map_err(|e| {
        ShellError::formatted(
            ErrorKind::Format, span,
            format_args!("cannot serialize to JSON: {e}"),
            alloc,
        )
    })?;
    if out.len() > crate::MAX_BYTES {
        return Err(budget_err(span, "JSON output exceeds byte limit", alloc));
    }
    Ok(Scoped::new(with alloc = alloc { String::from_str(out.as_str()) }, alloc))
}

pub(crate) fn from_json_bytes<'a>(
    bytes: &[u8],
    span: Span,
    alloc: Alloc<'a>,
) -> Result<Value<'a>, ShellError<'a>> {
    let mut remaining = crate::MAX_ITEMS;
    from_json_bytes_counted(bytes, span, alloc, &mut remaining)
}

fn from_json_bytes_counted<'a>(
    bytes: &[u8],
    span: Span,
    alloc: Alloc<'a>,
    remaining: &mut usize,
) -> Result<Value<'a>, ShellError<'a>> {
    let limits = blaze_json::Limits { most_bytes: crate::MAX_BYTES, ..blaze_json::Limits::SHIPPED };
    let invalid = |e: blaze_json::Error| {
        ShellError::formatted(
            ErrorKind::Format, span,
            format_args!("invalid JSON at byte {}: {}", e.at, e.what),
            alloc,
        )
    };
    // A compact array can contain millions of values. Count before building the tree.
    let mut reader = blaze_json::Reader::new_in(bytes, limits, alloc).map_err(invalid)?;
    while let Some(item) = reader.next().map_err(invalid)? {
        if !matches!(item.event, blaze_json::Event::Key(_) | blaze_json::Event::EndList | blaze_json::Event::EndMap) {
            *remaining = remaining.checked_sub(1)
                .ok_or_else(|| budget_err(span, "JSON exceeds value limit", alloc))?;
        }
    }
    let data = blaze_json::read_in(bytes, limits, alloc).map_err(invalid)?;
    Value::try_from_blaze_data(&data, span, alloc)
}

pub(crate) fn from_toml_str<'a>(
    text: &str,
    span: Span,
    alloc: Alloc<'a>,
) -> Result<Value<'a>, ShellError<'a>> {
    let limits = blaze_toml::Limits {
        most_bytes: crate::MAX_BYTES,
        most_nodes: crate::MAX_ITEMS,
        most_depth: crate::MAX_DEPTH,
        most_key_parts: crate::MAX_DEPTH,
        ..blaze_toml::Limits::SHIPPED
    };
    let data = blaze_toml::Document::with_parsed(text, limits, alloc, |doc| {
        doc.to_value_in(alloc)
    })
    .map_err(|e| {
        ShellError::formatted(
            ErrorKind::Format, span,
            format_args!("invalid TOML at byte {}: {}", e.at, e.what),
            alloc,
        )
    })?;
    Value::try_from_blaze_data(&data, span, alloc)
}

pub(crate) fn to_toml_string<'a>(
    val: &Value<'a>,
    span: Span,
    alloc: Alloc<'a>,
) -> Result<Scoped<'a, String>, ShellError<'a>> {
    let data = val.try_to_blaze_data(span, alloc)?;
    let Some(map) = data.into_map() else {
        return Err(ShellError::new(
            ErrorKind::Type,
            span,
            "`to toml` requires a record as the root document",
            alloc,
        ));
    };
    // CARGO style repeats the root key in every [[array-of-tables]] header.
    let mut header_bytes = crate::MAX_BYTES;
    for (key, value) in map.iter() {
        if let Some(items) = value.as_list() {
            if items.iter().all(|v| v.as_map().is_some()) {
                header_bytes = header_bytes.checked_sub(key.len().saturating_mul(items.len()))
                    .ok_or_else(|| budget_err(span, "TOML table headers exceed byte limit", alloc))?;
            }
        }
    }
    // The TOML writer still requires an allocator-bearing output buffer.
    let mut out = blaze_own::String::new_in(alloc);
    blaze_toml::write_document(&map, &mut out, blaze_toml::DocumentOptions::CARGO).map_err(
        |e| {
            ShellError::formatted(
                ErrorKind::Format, span,
                format_args!("cannot serialize to TOML: {e}"),
                alloc,
            )
        },
    )?;
    if out.len() > crate::MAX_BYTES {
        return Err(budget_err(span, "TOML output exceeds byte limit", alloc));
    }
    Ok(Scoped::new(with alloc = alloc { String::from_str(out.as_str()) }, alloc))
}

fn column_headers<'a>(
    count: usize,
    names: &[Scoped<'a, String>],
) -> PVec<'a, ARc<'a, str>> using alloc: Alloc<'a> {
    let mut headers = PVec::new(alloc);
    for i in 0..count {
        if let Some(name) = names.get(i) {
            headers.push(Rc::from_str_in(name.as_str(), alloc));
        } else {
            let mut name = Scoped::new(String::new(), alloc);
            // Scoped<String> appends infallibly, and only a usize is formatted.
            let _ = write!(name, "column{i}");
            headers.push(Rc::from_str_in(name.as_str(), alloc));
        }
    }
    headers
}

/// RFC 4180 CSV parser into a columnar [`Table`].
pub(crate) fn parse_csv<'a>(
    text: &str,
    no_headers: bool,
    sep: char,
    span: Span,
    alloc: Alloc<'a>,
) -> Result<Table<'a>, ShellError<'a>> {
    if text.len() > crate::MAX_BYTES {
        return Err(budget_err(span, "CSV input exceeds byte limit", alloc));
    }
    with alloc = alloc {
        let mut fields_left = crate::MAX_ITEMS;
        let mut rows: Scoped<'a, Vec<Scoped<'a, Vec<Scoped<'a, String>>>>> = Scoped::new(Vec::new(), alloc);
        let mut cur_row: Scoped<'a, Vec<Scoped<'a, String>>> = Scoped::new(Vec::new(), alloc);
        let mut field = Scoped::new(String::new(), alloc);
        let mut chars = text.chars().peekable();
        let mut in_quotes = false;
        let mut at_field_start = true;

        while let Some(ch) = chars.next() {
            if !in_quotes && (ch == sep || ch == '\r' || ch == '\n') {
                fields_left = fields_left.checked_sub(1)
                    .ok_or_else(|| budget_err(span, "CSV exceeds field limit", alloc))?;
            }
            if in_quotes {
                if ch == '"' {
                    if chars.peek() == Some(&'"') {
                        chars.next();
                        field.inner_mut().push('"');
                    } else {
                        in_quotes = false;
                        if let Some(&next) = chars.peek() {
                            if next != sep && next != '\r' && next != '\n' {
                                return Err(ShellError::new(ErrorKind::Format, span, "text after closing CSV quote", alloc));
                            }
                        }
                    }
                } else {
                    field.inner_mut().push(ch);
                }
            } else if ch == '"' {
                if !at_field_start {
                    return Err(ShellError::new(ErrorKind::Format, span, "quote inside unquoted CSV field", alloc));
                }
                in_quotes = true;
                at_field_start = false;
            } else if ch == sep {
                cur_row.inner_mut().push(field);
                field = Scoped::new(String::new(), alloc);
                at_field_start = true;
            } else if ch == '\r' {
                if chars.peek() == Some(&'\n') {
                    chars.next();
                }
                cur_row.inner_mut().push(field);
                field = Scoped::new(String::new(), alloc);
                rows.inner_mut().push(cur_row);
                cur_row = Scoped::new(Vec::new(), alloc);
                at_field_start = true;
            } else if ch == '\n' {
                cur_row.inner_mut().push(field);
                field = Scoped::new(String::new(), alloc);
                rows.inner_mut().push(cur_row);
                cur_row = Scoped::new(Vec::new(), alloc);
                at_field_start = true;
            } else {
                field.inner_mut().push(ch);
                at_field_start = false;
            }
        }
        if in_quotes {
            return Err(ShellError::new(ErrorKind::Format, span, "unterminated quoted CSV field", alloc));
        }
        if !at_field_start || !cur_row.as_slice().is_empty() || !field.as_str().is_empty() {
            if fields_left == 0 {
                return Err(budget_err(span, "CSV exceeds field limit", alloc));
            }
            cur_row.inner_mut().push(field);
            rows.inner_mut().push(cur_row);
        }

        let Some(first_row) = rows.as_slice().first() else {
            return Ok(Table::new(PVec::new(alloc), alloc));
        };

        let (headers, data_start) = if no_headers {
            let max_cols = rows.as_slice().iter().map(|r| r.as_slice().len()).max().unwrap_or(0);
            (column_headers(max_cols, &[]), 0usize)
        } else {
            let mut h = PVec::new(alloc);
            for cell in first_row {
                h.push(Rc::from_str_in(cell.as_str(), alloc));
            }
            (h, 1usize)
        };

        // Ragged rows cost the full rectangular shape once missing cells are padded.
        if headers.len().saturating_mul(rows.as_slice().len() - data_start) > crate::MAX_ITEMS {
            return Err(budget_err(span, "CSV exceeds table cell limit", alloc));
        }
        let mut table = Table::new(headers, alloc);
        for row in rows.as_slice().iter().skip(data_start) {
            let mut vals = Vec::with_capacity(row.as_slice().len().min(crate::MAX_ITEMS));
            for cell in row {
                vals.push(Value::string(cell.as_str(), alloc));
            }
            table.push_row_values(vals.as_slice());
            vals.free();
        }
        Ok(table)
    }
}

struct BoundedWriter<'s, 'a>(&'s mut Scoped<'a, String>);

impl core::fmt::Write for BoundedWriter<'_, '_> {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        if self.0.as_str().len().saturating_add(text.len()) > crate::MAX_BYTES {
            return Err(core::fmt::Error);
        }
        self.0.write_str(text)
    }
}

fn write_csv_field(s: &str, out: &mut impl core::fmt::Write) -> core::fmt::Result {
    let needs_quote = s.bytes().any(|b| b == b',' || b == b'"' || b == b'\n' || b == b'\r');
    if !needs_quote {
        return out.write_str(s);
    }
    out.write_char('"')?;
    for ch in s.chars() {
        if ch == '"' {
            out.write_char('"')?;
        }
        out.write_char(ch)?;
    }
    out.write_char('"')
}

fn write_csv_cell(cell: &Value<'_>, out: &mut impl core::fmt::Write, alloc: Alloc<'_>) -> core::fmt::Result {
    let mut text = Scoped::new(String::new(), alloc);
    cell.format_cell(&mut BoundedWriter(&mut text))?;
    write_csv_field(text.as_str(), out)
}

pub(crate) fn to_csv_string<'a>(
    val: &Value<'a>,
    span: Span,
    alloc: Alloc<'a>,
) -> Result<Scoped<'a, String>, ShellError<'a>> {
    with alloc = alloc {
        let mut buffer = Scoped::new(String::new(), alloc);
        let mut out = BoundedWriter(&mut buffer);
        let too_large = |core::fmt::Error| budget_err(span, "formatted output exceeds byte limit", alloc);
        match val {
            Value::Table(t) => {
                for (c, element) in t.columns.iter().enumerate() {
                    if c > 0 {
                        out.write_char(',').map_err(too_large)?;
                    }
                    write_csv_field(element.as_ref(), &mut out).map_err(too_large)?;
                }
                out.write_char('\n').map_err(too_large)?;
                for r in 0..t.nrows() {
                    for c in 0..t.ncols() {
                        if c > 0 {
                            out.write_char(',').map_err(too_large)?;
                        }
                        let cell = t.cell(r, c).ok_or_else(|| {
                            ShellError::new(ErrorKind::Format, span, "missing table cell in CSV output", alloc)
                        })?;
                        write_csv_cell(cell, &mut out, alloc).map_err(too_large)?;
                    }
                    out.write_char('\n').map_err(too_large)?;
                }
                Ok(buffer)
            }
            Value::Record(rec) => {
                if rec.keys.len() != rec.values.len() {
                    return Err(ShellError::new(
                        ErrorKind::Format,
                        span,
                        "record key/value count mismatch",
                        alloc,
                    ));
                }
                for (i, element) in rec.keys.iter().enumerate() {
                    if i > 0 {
                        out.write_char(',').map_err(too_large)?;
                    }
                    write_csv_field(element.as_ref(), &mut out).map_err(too_large)?;
                }
                out.write_char('\n').map_err(too_large)?;
                for (i, element) in rec.values.iter().enumerate() {
                    if i > 0 {
                        out.write_char(',').map_err(too_large)?;
                    }
                    write_csv_cell(element, &mut out, alloc).map_err(too_large)?;
                }
                out.write_char('\n').map_err(too_large)?;
                Ok(buffer)
            }
            Value::List(items) => {
                if let Some(table) = Table::try_from_list(items, alloc) {
                    return to_csv_string(&Value::Table(table), span, alloc);
                }
                for element in items.iter() {
                    write_csv_cell(element, &mut out, alloc).map_err(too_large)?;
                    out.write_char('\n').map_err(too_large)?;
                }
                Ok(buffer)
            }
            Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::String(_)
            | Value::Path { .. } | Value::Size(_) | Value::Duration(_) | Value::Date(_)
            | Value::Range(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)
            | Value::Output(_) | Value::Binary(_) => {
                Err(ShellError::formatted(
                    ErrorKind::Type, span,
                    format_args!("cannot convert {} to CSV", val.type_name()),
                    alloc,
                ))
            }
        }
    }
}

pub(crate) fn to_text_string<'a>(
    val: &Value<'a>,
    span: Span,
    alloc: Alloc<'a>,
) -> Result<Scoped<'a, String>, ShellError<'a>> {
    with alloc = alloc {
        let mut buffer = Scoped::new(String::new(), alloc);
        let mut out = BoundedWriter(&mut buffer);
        let too_large = |core::fmt::Error| budget_err(span, "formatted output exceeds byte limit", alloc);
        match val {
            Value::Table(t) => {
                for (c, element) in t.columns.iter().enumerate() {
                    if c > 0 {
                        out.write_char('\t').map_err(too_large)?;
                    }
                    out.write_str(element.as_ref()).map_err(too_large)?;
                }
                out.write_char('\n').map_err(too_large)?;
                for r in 0..t.nrows() {
                    for c in 0..t.ncols() {
                        if c > 0 {
                            out.write_char('\t').map_err(too_large)?;
                        }
                        let cell = t.cell(r, c).ok_or_else(|| {
                            ShellError::new(
                                ErrorKind::Format,
                                span,
                                "missing table cell in text output",
                                alloc,
                            )
                        })?;
                        cell.format_cell(&mut out).map_err(too_large)?;
                    }
                    out.write_char('\n').map_err(too_large)?;
                }
            }
            Value::Record(rec) => {
                if rec.keys.len() != rec.values.len() {
                    return Err(ShellError::new(
                        ErrorKind::Format,
                        span,
                        "record key/value count mismatch",
                        alloc,
                    ));
                }
                for (k, v) in rec.iter() {
                    out.write_str(k).map_err(too_large)?;
                    out.write_str(": ").map_err(too_large)?;
                    v.format_cell(&mut out).map_err(too_large)?;
                    out.write_char('\n').map_err(too_large)?;
                }
            }
            Value::List(items) => {
                for (i, element) in items.iter().enumerate() {
                    if i > 0 {
                        out.write_char('\n').map_err(too_large)?;
                    }
                    element.format_cell(&mut out).map_err(too_large)?;
                }
            }
            Value::Binary(b) => match core::str::from_utf8(b.as_ref()) {
                Ok(s) => out.write_str(s).map_err(too_large)?,
                Err(_) => {
                    val.format_cell(&mut out).map_err(too_large)?;
                }
            },
            Value::Output(_) | Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::String(_)
            | Value::Path { .. } | Value::Size(_) | Value::Duration(_) | Value::Date(_)
            | Value::Range(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_) => {
                val.format_cell(&mut out).map_err(too_large)?;
            }
        }
        Ok(buffer)
    }
}

// =============================================================================
// Evaluated Call Arguments Helper
// =============================================================================

struct EvalArgs<'a> {
    pos: Scoped<'a, Vec<(Value<'a>, Span)>>,
    flags: Scoped<'a, Vec<(ARc<'a, str>, bool, Option<Value<'a>>, Option<usize>, Span)>>,
}

impl<'a> EvalArgs<'a> {
    fn eval(eval: &mut Evaluator<'a, '_>, args: &[CallArg<'a>]) -> Result<EvalArgs<'a>, Control<'a>> using alloc: Alloc<'a> {
        let mut pos = Scoped::new(Vec::new(), alloc);
        let mut flags = Scoped::new(Vec::new(), alloc);
        for (i, arg) in args.iter().enumerate() {
            match arg {
                CallArg::Positional(expr) => {
                    let v = eval.eval_expr(expr, Value::Nothing)?;
                    pos.inner_mut().push((v, expr.span));
                }
                CallArg::Flag { name, short, value, span } => {
                    let v = match value {
                        Some(e) => Some(eval.eval_expr(e, Value::Nothing)?),
                        None => None,
                    };
                    let next_pos = if v.is_none() && matches!(args.get(i + 1), Some(CallArg::Positional(_))) {
                        Some(pos.as_slice().len())
                    } else {
                        None
                    };
                    flags.inner_mut().push((name.share(), *short, v, next_pos, *span));
                }
            }
        }
        Ok(EvalArgs { pos, flags })
    }

    fn has_flag(&self, long: &str, short: &str) -> bool {
        for (name, is_short, _, _, _) in &self.flags {
            if *is_short && !short.is_empty() && name.as_ref() == short {
                return true;
            }
            if !*is_short && !long.is_empty() && name.as_ref() == long {
                return true;
            }
            // Also tolerate combined short flags like `-rf`!
            if *is_short && !short.is_empty() && short.len() == 1 && name.as_ref().contains(short) {
                return true;
            }
        }
        false
    }

    fn flag_value(&self, long: &str, short: &str) -> Option<&Value<'a>> {
        for (name, is_short, val, _, _) in &self.flags {
            let matched = if *is_short {
                !short.is_empty() && name.as_ref() == short
            } else {
                !long.is_empty() && name.as_ref() == long
            };
            if matched {
                return val.as_ref();
            }
        }
        None
    }

    /// Return a flag's value from either `--flag=val` or a space-separated `--flag val` / `-f val`.
    fn take_flag_value(&mut self, long: &str, short: &str) -> Option<Value<'a>> {
        let mut found_idx = None;
        for (idx, (name, is_short, val, next_pos, _)) in self.flags.as_slice().iter().enumerate() {
            let matched = if *is_short {
                !short.is_empty() && name.as_ref() == short
            } else {
                !long.is_empty() && name.as_ref() == long
            };
            if matched {
                if let Some(v) = val {
                    return Some(v.share());
                }
                if let Some(pi) = next_pos {
                    found_idx = Some((idx, *pi));
                    break;
                }
            }
        }
        let (fidx, pi) = found_idx?;
        if pi >= self.pos.as_slice().len() {
            return None;
        }
        self.flags.as_mut_slice().get_mut(fidx)?.3 = None;
        let (v, _) = self.pos.inner_mut().remove_shift(pi);
        for f in &mut self.flags {
            if let Some(ref mut np) = f.3 {
                if *np > pi {
                    *np -= 1;
                }
            }
        }
        Some(v)
    }

    fn skip_first_pos(&mut self) {
        if !self.pos.as_slice().is_empty() {
            self.pos.inner_mut().remove_shift(0);
            for f in &mut self.flags {
                if let Some(ref mut np) = f.3 {
                    if *np == 0 {
                        f.3 = None;
                    } else {
                        *np -= 1;
                    }
                }
            }
        }
    }
}

pub(crate) fn require_string<'a>(
    v: &Value<'a>,
    what: &str,
    span: Span,
    alloc: Alloc<'a>,
) -> Result<Scoped<'a, String>, ShellError<'a>> {
    with alloc = alloc {
        match v {
            Value::String(s) | Value::Path { path: s, .. } => {
                if s.len() > crate::MAX_BYTES {
                    return Err(budget_err(span, "word exceeds byte limit", alloc));
                }
                Ok(Scoped::new(String::from_str(s.as_ref()), alloc))
            }
            Value::Output(o) => o.try_stdout_string(span, alloc),
            Value::CellPath(path) => {
                if path.len() > crate::MAX_ITEMS {
                    return Err(budget_err(span, "cell path exceeds item limit", alloc));
                }
                let mut out = Scoped::new(String::new(), alloc);
                for (i, m) in path.iter().enumerate() {
                    let mut writer = BoundedWriter(&mut out);
                    let too_long = |core::fmt::Error| budget_err(span, "cell path exceeds byte limit", alloc);
                    if i > 0 {
                        writer.write_char('.').map_err(too_long)?;
                    }
                    match m {
                        PathMember::Field { name, .. } => writer.write_str(name.as_ref()),
                        PathMember::Index { index, .. } => write!(writer, "{index}"),
                    }.map_err(too_long)?;
                }
                Ok(out)
            }
            Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Size(_)
            | Value::Duration(_) | Value::Date(_) | Value::Range(_) | Value::Binary(_)
            | Value::List(_) | Value::Record(_) | Value::Table(_) | Value::Closure(_)
            | Value::Error(_) => Err(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("expected string for {what}, got {}", v.type_name()),
                alloc,
            )),
        }
    }
}

fn value_as_col_name<'a>(v: &Value<'a>, span: Span, alloc: Alloc<'a>) -> Result<Scoped<'a, String>, ShellError<'a>> {
    let name: &str = match v {
        Value::String(s) => s.as_ref(),
        Value::CellPath(path) if path.len() == 1 => match path.first() {
            Some(PathMember::Field { name, .. }) => name.as_ref(),
            None | Some(PathMember::Index { .. }) => return Err(ShellError::new(
                ErrorKind::Type,
                span,
                "expected a column name, got an integer index",
                alloc,
            )),
        },
        Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Path { .. }
        | Value::Size(_) | Value::Duration(_) | Value::Date(_) | Value::Range(_) | Value::Binary(_)
        | Value::Output(_) | Value::List(_) | Value::Record(_) | Value::Table(_) | Value::Closure(_)
        | Value::CellPath(_) | Value::Error(_) => {
            return Err(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("expected a column name, got {}", v.type_name()),
                alloc,
            ));
        }
    };
    if name.len() > crate::MAX_BYTES {
        return Err(budget_err(span, "column name exceeds byte limit", alloc));
    }
    Ok(Scoped::new(with alloc = alloc { String::from_str(name) }, alloc))
}

fn require_int<'a>(v: &Value<'a>, what: &str, span: Span, alloc: Alloc<'a>) -> Result<i64, ShellError<'a>> {
    if let Value::Int(n) = v {
        return Ok(*n);
    }
    Err(ShellError::formatted(
        ErrorKind::Type, span,
        format_args!("expected int for {what}, got {}", v.type_name()),
        alloc,
    ))
}

fn require_closure<'a>(
    v: &Value<'a>,
    cmd: &str,
    span: Span,
    alloc: Alloc<'a>,
) -> Result<ARc<'a, ClosureData<'a>>, ShellError<'a>> {
    if let Value::Closure(c) = v {
        return Ok(c.share());
    }
    Err(ShellError::formatted(
        ErrorKind::Type, span,
        format_args!("`{cmd}` expects a closure, got {}", v.type_name()),
        alloc,
    ))
}

fn arity_err<'a>(cmd: &str, expected: &str, span: Span, alloc: Alloc<'a>) -> Control<'a> {
    Control::Error(ShellError::formatted(
        ErrorKind::Arity, span,
        format_args!("`{cmd}`: {expected}"),
        alloc,
    ))
}

fn type_err<'a>(msg: &str, span: Span, alloc: Alloc<'a>) -> Control<'a> {
    Control::Error(ShellError::new(ErrorKind::Type, span, msg, alloc))
}

fn list_index_err<'a>(span: Span, alloc: Alloc<'a>) -> Control<'a> {
    Control::Error(ShellError::new(ErrorKind::IndexOutOfBounds, span, "list index out of bounds", alloc))
}

// =============================================================================
// Top-level Builtin Dispatcher
// =============================================================================

/// Dispatch `call` if it names a builtin command; returns `Ok(None)` if not a builtin.
pub(crate) fn dispatch_builtin<'a>(
    eval: &mut Evaluator<'a, '_>,
    call: &CallExpr<'a>,
    input: Value<'a>,
) -> Result<Option<Value<'a>>, Control<'a>> {
    let alloc = eval.alloc();
    with alloc = alloc {
        let head = call.head.as_ref();
        let span = call.head_span;
        if call.args.as_slice().len() > crate::MAX_ITEMS {
            return Err(Control::Error(budget_err(span, "too many command arguments", alloc)));
        }

        // `where` needs raw AST expressions so bare predicates like `where size > 1mb` work!
        if head == "where" {
            return builtin_where(eval, call, input).map(Some);
        }

        // Handle subcommand families whether parsed as `"math sum"` OR `"math"` + `"sum"`.
        if let Some((family, sub)) = split_builtin_head(head) {
            let args = EvalArgs::eval(eval, call.args.as_slice())?;
            return dispatch_subcommand(eval, family, sub, args, input, span).map(Some);
        }

        if matches!(head, "math" | "str" | "into" | "to" | "from" | "split" | "date") {
            let mut args = EvalArgs::eval(eval, call.args.as_slice())?;
            let Some((first, first_span)) = args.pos.as_slice().first() else {
                if head == "date" {
                    return dispatch_subcommand(eval, "date", "now", args, input, span).map(Some);
                }
                return Err(arity_err(head, "missing subcommand", span, alloc));
            };
            let sub = require_string(first, "subcommand", *first_span, alloc)
                .map_err(Control::Error)?;
            args.skip_first_pos();
            return dispatch_subcommand(eval, head, sub.as_str(), args, input, span).map(Some);
        }

        if !is_builtin(head) {
            return Ok(None);
        }

        let args = EvalArgs::eval(eval, call.args.as_slice())?;
        let val = match head {
            // FS & OS
            "ls" => builtin_ls(eval, args, span)?,
            "tree" => builtin_tree(eval, args, span)?,
            "cd" => builtin_cd(eval, args, span)?,
            "pwd" => Value::Path { path: eval.state().cwd.share(), kind: crate::value::PathKind::Dir },
            "open" => builtin_open(eval, args, span)?,
            "save" => builtin_save(eval, args, input, span)?,
            "cp" => builtin_cp(eval, args, span)?,
            "mv" => builtin_mv(eval, args, span)?,
            "rm" => builtin_rm(eval, args, span)?,
            "mkdir" => builtin_mkdir(eval, args, span)?,
            "touch" => builtin_touch(eval, args, span)?,
            "which" => builtin_which(eval, args, span)?,
            "sleep" => builtin_sleep(eval, args, span)?,
            "ps" => builtin_ps(eval, span)?,
            "sys" => builtin_sys(eval, span)?,
            "env" => Value::Record(eval.state().env_record()),
            // Table & List
            "select" => builtin_select(eval, args, input, span)?,
            "reject" => builtin_reject(eval, args, input, span)?,
            "get" => builtin_get(eval, args, input, span)?,
            "sort-by" | "sort" => builtin_sort_by(eval, args, input, span)?,
            "top" => builtin_top(eval, args, input, span)?,
            "freq" => builtin_freq(eval, args, input, span)?,
            "find" => builtin_find(eval, args, input, span)?,
            "reverse" => builtin_reverse(eval, input, span)?,
            "first" => builtin_first(eval, args, input, span)?,
            "last" => builtin_last(eval, args, input, span)?,
            "skip" => builtin_skip(eval, args, input, span)?,
            "take" => builtin_take(eval, args, input, span)?,
            "uniq" => builtin_uniq(eval, args, input, span)?,
            "length" | "count" => builtin_length(eval, input, span)?,
            "compact" => builtin_compact(eval, args, input, span)?,
            "flatten" => builtin_flatten(eval, args, input, span)?,
            "enumerate" => builtin_enumerate(eval, input, span)?,
            "transpose" => builtin_transpose(eval, args, input, span)?,
            "headers" => builtin_headers(eval, input, span)?,
            "columns" | "keys" => builtin_columns(eval, input, span)?,
            "values" => builtin_values(eval, input, span)?,
            "append" => builtin_append(eval, args, input, span)?,
            "prepend" => builtin_prepend(eval, args, input, span)?,
            "zip" => builtin_zip(eval, args, input, span)?,
            "each" | "map" => builtin_each(eval, args, input, span)?,
            "filter" => builtin_filter(eval, args, input, span)?,
            "reduce" => builtin_reduce(eval, args, input, span)?,
            "group-by" => builtin_group_by(eval, args, input, span)?,
            "insert" => builtin_insert_update_upsert(eval, args, input, span, UpsertMode::Insert)?,
            "update" => builtin_insert_update_upsert(eval, args, input, span, UpsertMode::Update)?,
            "upsert" => builtin_insert_update_upsert(eval, args, input, span, UpsertMode::Upsert)?,
            "rename" => builtin_rename(eval, args, input, span)?,
            // String & Parsing
            "lines" => builtin_lines(eval, input, span)?,
            "parse" => builtin_parse(eval, args, input, span)?,
            // Core / Meta / Session
            "schema" | "describe" => builtin_schema(eval, &args, input, span)?,
            "echo" => builtin_echo(eval, args),
            "print" => builtin_print(eval, args, input, span)?,
            "do" => builtin_do(eval, args, input, span)?,
            "ignore" => Value::Nothing,
            "help" => builtin_help(eval, args, span)?,
            "fork" => builtin_fork(eval, args, span)?,
            _ => return Ok(None),
        };
        Ok(Some(val))
    }
}

fn split_builtin_head(head: &str) -> Option<(&str, &str)> {
    let (family, sub) = head.split_once(' ')?;
    if matches!(family, "math" | "str" | "into" | "to" | "from" | "split" | "date") {
        Some((family, sub))
    } else {
        None
    }
}

fn dispatch_subcommand<'a>(
    eval: &mut Evaluator<'a, '_>,
    family: &str,
    sub: &str,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    match (family, sub) {
        ("date", "now") => match eval.request(Request::Now, span)? {
            Answer::Now(dt) => Ok(Value::Date(dt)),
            Answer::DirEntries(_) | Answer::Stat(_) | Answer::FileBytes(_) | Answer::Ok
            | Answer::ChangedDir(_) | Answer::FoundPath(_) | Answer::Sys(_) | Answer::Processes(_)
            | Answer::External(_) | Answer::Rust(_) | Answer::Forked(_) | Answer::Err(_) => Err(Control::Error(ShellError::new(
                ErrorKind::Io,
                span,
                "unexpected host answer for `date now`",
                alloc,
            ))),
        },
        ("math", s) => builtin_math(eval, s, input, span),
        ("str", s) => builtin_str(eval, s, args, input, span),
        ("split", "row") => builtin_split_row(eval, args, input, span),
        ("split", "column") => builtin_split_column(eval, args, input, span),
        ("into", s) => builtin_into(eval, s, input, span),
        ("to", s) => builtin_to(eval, s, args, input, span),
        ("from", s) => builtin_from(eval, s, args, input, span),
        _ => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Undefined, span,
                format_args!("unknown subcommand `{family} {sub}`"),
                alloc,
            )))
        }
    }
}

// =============================================================================
// 1. FS & OS Builtins
// =============================================================================

fn builtin_ls<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    let show_hidden = args.has_flag("all", "a");
    let long = args.has_flag("long", "l");
    let cwd = eval.state().cwd.share();
    let home = eval.state().get_env("HOME");
    let path = if let Some((v, s)) = args.pos.as_slice().first() {
        let raw = require_string(v, "path", *s, alloc).map_err(Control::Error)?;
        resolve_path(cwd.as_ref(), raw.as_str(), home, *s, alloc)?
    } else {
        Scoped::new(String::from_str(cwd.as_ref()), alloc)
    };
    let ans = eval.request(Request::ReadDir { path, show_hidden }, span)?;
    let Answer::DirEntries(entries) = ans else {
        return Err(Control::Error(ShellError::new(
            ErrorKind::Io,
            span,
            "unexpected host answer for `ls`",
            alloc,
        )));
    };
    eval.charge_cells(if long { 5 } else { 4 }, entries.as_slice().len(), span)?;
    let mut table = if long {
        Table::from_col_names(&["name", "type", "size", "modified", "readonly"], alloc)
    } else {
        Table::from_col_names(&["name", "type", "size", "modified"], alloc)
    };
    table.default_grid = !long;
    table.set_col_display("name", crate::value::ColDisplay::FileEntry);
    table.set_col_display("size", crate::value::ColDisplay::FileSize);
    table.set_col_display("modified", crate::value::ColDisplay::HumanTime);
    // File icons already communicate entry kind; keep `type` in the table for pipelines/sorting
    // and one-click expansion, but hide it by default in table view.
    table.hide_col_by_name("type");
    if long {
        table.set_col_display("readonly", crate::value::ColDisplay::Status);
        table.hide_col_by_name("readonly");
    }
    // Sort directories first, then case-insensitive by name (like `eza --group-directories-first`).
    let mut order = Scoped::new(Vec::with_capacity(entries.as_slice().len().min(crate::MAX_ITEMS)), alloc);
    for entry in &entries {
        order.inner_mut().push(entry);
    }
    order.as_mut_slice().sort_unstable_by(|ea, eb| {
        let da = !matches!(ea.kind, crate::protocol::FileKind::Dir);
        let db = !matches!(eb.kind, crate::protocol::FileKind::Dir);
        da.cmp(&db).then_with(|| {
            ea.name.as_str()
                .as_bytes()
                .iter()
                .map(u8::to_ascii_lowercase)
                .cmp(eb.name.as_str().as_bytes().iter().map(u8::to_ascii_lowercase))
                .then_with(|| ea.name.as_str().cmp(eb.name.as_str()))
        })
    });
    for &e in &order {
        let type_str = e
            .analysis
            .as_ref()
            .map(|a| a.as_str())
            .unwrap_or(e.kind.as_str());
        if long {
            let row = [
                Value::string(e.name.as_str(), alloc),
                Value::string(type_str, alloc),
                Value::Size(e.size),
                Value::Date(e.modified),
                Value::Bool(e.readonly),
            ];
            table.push_row_values(&row);
        } else {
            let row = [
                Value::string(e.name.as_str(), alloc),
                Value::string(type_str, alloc),
                Value::Size(e.size),
                Value::Date(e.modified),
            ];
            table.push_row_values(&row);
        }
    }
    Ok(Value::Table(table))
}

const TREE_DEFAULT_DEPTH: usize = 3;
const TREE_MIN_DEPTH: i64 = 1;
const TREE_MAX_DEPTH: i64 = 8;
const TREE_MAX_ENTRIES: usize = 500;

struct TreeWalkCtx<'a> {
    table: Table<'a>,
    max_depth: usize,
    remaining_entries: usize,
    remaining_path_bytes: usize,
    show_hidden: bool,
    dirs_only: bool,
    span: Span,
}

fn builtin_tree<'a>(
    eval: &mut Evaluator<'a, '_>,
    mut args: EvalArgs<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    let show_hidden = args.has_flag("all", "a");
    let dirs_only = args.has_flag("dirs-only", "d");
    let max_depth = if let Some(val) = args.take_flag_value("depth", "L") {
        let n = match &val {
            Value::Int(n) => *n,
            Value::String(s) => s.as_ref().parse::<i64>().map_err(|error| {
                Control::Error(ShellError::formatted(
                    ErrorKind::Type, span,
                    format_args!("expected integer for `-L`/`--depth`: {error}"),
                    alloc,
                ))
            })?,
            Value::Nothing | Value::Bool(_) | Value::Float(_) | Value::Path { .. }
            | Value::Size(_) | Value::Duration(_) | Value::Date(_) | Value::Range(_)
            | Value::Binary(_) | Value::Output(_) | Value::List(_) | Value::Record(_)
            | Value::Table(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_) => require_int(&val, "depth", span, alloc).map_err(Control::Error)?,
        };
        Control::integer(
            n.clamp(TREE_MIN_DEPTH, TREE_MAX_DEPTH), ErrorKind::Type, "tree depth out of range", span, alloc,
        )?
    } else if args.has_flag("depth", "L") {
        return Err(arity_err("tree", "`-L`/`--depth` requires an integer depth", span, alloc));
    } else {
        TREE_DEFAULT_DEPTH
    };

    let cwd = eval.state().cwd.share();
    let home = eval.state().get_env("HOME");
    let root_abs = if let Some((v, s)) = args.pos.as_slice().first() {
        let raw = require_string(v, "path", *s, alloc).map_err(Control::Error)?;
        resolve_path(cwd.as_ref(), raw.as_str(), home, *s, alloc)?
    } else {
        Scoped::new(String::from_str(cwd.as_ref()), alloc)
    };

    let mut table = Table::from_col_names(
        &["name", "size", "modified", "type", "path", "tree_prefix", "depth"],
        alloc,
    );
    table.default_grid = false;
    table.set_col_display("name", crate::value::ColDisplay::TreeEntry);
    table.set_col_display("size", crate::value::ColDisplay::FileSize);
    table.set_col_display("modified", crate::value::ColDisplay::HumanTime);
    table.hide_col_by_name("type");
    table.hide_col_by_name("path");
    table.hide_col_by_name("tree_prefix");
    table.hide_col_by_name("depth");

    let mut ctx = TreeWalkCtx {
        table, max_depth, show_hidden, dirs_only, span,
        remaining_entries: crate::MAX_ITEMS,
        remaining_path_bytes: crate::MAX_BYTES,
    };
    tree_walk(eval, &mut ctx, root_abs.as_str(), "", "", 0)?;
    Ok(Value::Table(ctx.table))
}

fn tree_walk<'a>(
    eval: &mut Evaluator<'a, '_>,
    ctx: &mut TreeWalkCtx<'a>,
    dir_abs: &str,
    dir_rel: &str,
    ancestor_prefix: &str,
    depth: usize,
) -> Result<(), Control<'a>> using alloc: Alloc<'a> {
    if depth >= ctx.max_depth || ctx.table.nrows() >= TREE_MAX_ENTRIES {
        return Ok(());
    }
    ctx.remaining_path_bytes = ctx.remaining_path_bytes.checked_sub(dir_abs.len())
        .ok_or_else(|| Control::Error(budget_err(ctx.span, "tree path budget exceeded", alloc)))?;
    let ans = eval.request(
        Request::ReadDir {
            path: Scoped::new(String::from_str(dir_abs), alloc),
            show_hidden: ctx.show_hidden,
        },
        ctx.span,
    )?;
    let Answer::DirEntries(entries) = ans else {
        return Err(Control::Error(ShellError::new(
            ErrorKind::Io,
            ctx.span,
            "unexpected host answer for `tree`",
            alloc,
        )));
    };

    ctx.remaining_entries = ctx.remaining_entries.checked_sub(entries.as_slice().len())
        .ok_or_else(|| Control::Error(budget_err(ctx.span, "too many directory entries for tree", alloc)))?;
    let mut order = Scoped::new(Vec::with_capacity(entries.as_slice().len().min(crate::MAX_ITEMS)), alloc);
    for e in &entries {
        if !ctx.show_hidden && e.name.as_str().starts_with('.') {
            continue;
        }
        if ctx.dirs_only && !matches!(e.kind, crate::protocol::FileKind::Dir) {
            continue;
        }
        order.inner_mut().push(e);
    }
    order.as_mut_slice().sort_unstable_by(|ea, eb| {
        let da = !matches!(ea.kind, crate::protocol::FileKind::Dir);
        let db = !matches!(eb.kind, crate::protocol::FileKind::Dir);
        da.cmp(&db).then_with(|| {
            ea.name.as_str()
                .as_bytes()
                .iter()
                .map(u8::to_ascii_lowercase)
                .cmp(eb.name.as_str().as_bytes().iter().map(u8::to_ascii_lowercase))
                .then_with(|| ea.name.as_str().cmp(eb.name.as_str()))
        })
    });

    let total = order.as_slice().len();
    for (pos, &e) in order.as_slice().iter().enumerate() {
        if ctx.table.nrows() >= TREE_MAX_ENTRIES {
            break;
        }
        eval.charge(1, ctx.span)?;

        let is_last = pos + 1 == total;
        let is_dir = matches!(e.kind, crate::protocol::FileKind::Dir);

        let rel_len = dir_rel.len().saturating_add(1).saturating_add(e.name.as_str().len());
        ctx.remaining_path_bytes = ctx.remaining_path_bytes.checked_sub(rel_len)
            .ok_or_else(|| Control::Error(budget_err(ctx.span, "tree path budget exceeded", alloc)))?;
        let mut rel = Scoped::new(String::with_capacity(rel_len.min(crate::MAX_BYTES)), alloc);
        if !dir_rel.is_empty() {
            rel.inner_mut().push_str(dir_rel);
            rel.inner_mut().push('/');
        }
        rel.inner_mut().push_str(e.name.as_str());

        let connector = if is_last { "└── " } else { "├── " };
        let mut prefix = Scoped::new(String::with_capacity(ancestor_prefix.len().saturating_add(connector.len()).min(crate::MAX_BYTES)), alloc);
        prefix.inner_mut().push_str(ancestor_prefix);
        prefix.inner_mut().push_str(connector);

        let type_str = e.analysis.as_ref().map(|a| a.as_str()).unwrap_or(e.kind.as_str());
        let row = [
            Value::string(e.name.as_str(), alloc),
            Value::Size(e.size),
            Value::Date(e.modified),
            Value::string(type_str, alloc),
            Value::string(rel.as_str(), alloc),
            Value::string(prefix.as_str(), alloc),
            Value::Int(Control::integer(depth, ErrorKind::Type, "tree depth out of range", ctx.span, alloc)?),
        ];
        ctx.table.push_row_values(&row);

        if is_dir && depth + 1 < ctx.max_depth && ctx.table.nrows() < TREE_MAX_ENTRIES {
            let child_len = dir_abs.len().saturating_add(1).saturating_add(e.name.as_str().len());
            if child_len > ctx.remaining_path_bytes {
                return Err(Control::Error(budget_err(ctx.span, "tree path budget exceeded", alloc)));
            }
            let mut child_abs = Scoped::new(String::with_capacity(child_len.min(crate::MAX_BYTES)), alloc);
            child_abs.inner_mut().push_str(dir_abs);
            if !dir_abs.ends_with('/') {
                child_abs.inner_mut().push('/');
            }
            child_abs.inner_mut().push_str(e.name.as_str());

            let next_seg = if is_last { "    " } else { "│   " };
            let mut next_ancestor =
                Scoped::new(String::with_capacity(ancestor_prefix.len().saturating_add(next_seg.len()).min(crate::MAX_BYTES)), alloc);
            next_ancestor.inner_mut().push_str(ancestor_prefix);
            next_ancestor.inner_mut().push_str(next_seg);

            tree_walk(
                eval,
                ctx,
                child_abs.as_str(),
                rel.as_str(),
                next_ancestor.as_str(),
                depth + 1,
            )?;
        }
    }
    Ok(())
}

fn builtin_cd<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    let cwd = eval.state().cwd.share();
    let home = eval.state().get_env("HOME");
    let target = if let Some((v, s)) = args.pos.as_slice().first() {
        let raw = require_string(v, "path", *s, alloc).map_err(Control::Error)?;
        if raw.as_str() == "-" {
            let old = eval.state().get_env("OLDPWD").filter(|p| !p.is_empty()).ok_or_else(|| {
                Control::Error(ShellError::new(ErrorKind::Undefined, *s, "OLDPWD is unset or empty", alloc))
            })?;
            Scoped::new(String::from_str(old), alloc)
        } else {
            resolve_path(cwd.as_ref(), raw.as_str(), home, *s, alloc)?
        }
    } else {
        resolve_path(cwd.as_ref(), "~", home, span, alloc)?
    };

    let ans = eval.request(Request::ChangeDir { path: target }, span)?;
    let Answer::ChangedDir(new_cwd) = ans else {
        return Err(Control::Error(ShellError::new(
            ErrorKind::Io,
            span,
            "unexpected host answer for `cd`",
            alloc,
        )));
    };
    let old = eval.state().cwd.share();
    eval.state_mut().set_env("OLDPWD", old.as_ref());
    eval.state_mut().set_cwd(new_cwd.as_str());
    Ok(Value::Nothing)
}

fn read_json_lines<'a>(
    bytes: &[u8],
    lines: usize,
    span: Span,
    alloc: Alloc<'a>,
) -> Result<Value<'a>, ShellError<'a>> {
    let text = core::str::from_utf8(bytes).map_err(|err| {
        ShellError::formatted(ErrorKind::Format, span, format_args!("invalid JSONL: {err}"), alloc)
    })?;
    // One shared budget across the file, even for many individually small lines.
    let mut remaining_items = crate::MAX_ITEMS;
    let mut list = PVec::new(alloc);
    for (i, line) in text.lines().take(lines).enumerate() {
        if !line.trim().is_empty() {
            let value = from_json_bytes_counted(line.as_bytes(), span, alloc, &mut remaining_items).map_err(|err| {
                ShellError::formatted(
                    err.kind, span, format_args!("JSONL line {}: {}", i + 1, err.message.as_str()), alloc,
                )
            })?;
            list.push(value);
        }
    }
    match Table::try_from_list(&list, alloc) {
        Some(table) => Ok(Value::Table(table)),
        None => Ok(Value::List(list)),
    }
}

fn builtin_open<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    let raw_mode = args.has_flag("raw", "r");
    let Some((v, s)) = args.pos.as_slice().first() else {
        return Err(arity_err("open", "missing file path", span, alloc));
    };
    let raw_path = require_string(v, "path", *s, alloc).map_err(Control::Error)?;
    let cwd = eval.state().cwd.share();
    let home = eval.state().get_env("HOME");
    let path = resolve_path(cwd.as_ref(), raw_path.as_str(), home, *s, alloc)?;
    let path_for_sniff = path.clone();
    let ans = eval.request(Request::ReadFile { path }, span)?;
    let Answer::FileBytes(bytes) = ans else {
        return Err(Control::Error(ShellError::new(
            ErrorKind::Io,
            span,
            "unexpected host answer for `open`",
            alloc,
        )));
    };

    if bytes.as_slice().len() > crate::MAX_BYTES {
        return Err(Control::Error(budget_err(span, "file exceeds open byte limit", alloc)));
    }
    if !raw_mode {
        let parsed = parse_structured_file(path_for_sniff.as_str(), bytes.as_slice(), usize::MAX, span, alloc)
            .map_err(Control::Error)?;
        if let Some(value) = parsed {
            return Ok(value);
        }
    }

    match core::str::from_utf8(bytes.as_slice()) {
        Ok(text) => Ok(Value::string(text, alloc)),
        Err(_) => Ok(Value::binary(bytes.as_slice(), alloc)),
    }
}

/// Pure `#![no_std]` structured file parser matching `open`'s format sniffer (JSON, JSONL,
/// TOML / `Cargo.toml` / `Cargo.lock`, CSV, TSV), used for zero-Tab live autocomplete in
/// pipelines like `open Cargo.lock | .package.version`.
pub fn parse_open_preview<'a>(path: &str, bytes: &[u8], alloc: Alloc<'a>) -> Option<Value<'a>> {
    // Invalid or over-budget data has no completion preview. `open` reports the error.
    match parse_structured_file(path, bytes, 64, Span::ZERO, alloc) {
        Ok(value) => value,
        Err(_) => None,
    }
}

fn decode_utf8<'a, 'b>(
    bytes: &'b [u8],
    source: &str,
    span: Span,
    alloc: Alloc<'a>,
) -> Result<&'b str, ShellError<'a>> {
    core::str::from_utf8(bytes).map_err(|error| {
        ShellError::formatted(
            ErrorKind::Format, span,
            format_args!("{source} is not valid UTF-8: {error}"),
            alloc,
        )
    })
}

fn parse_structured_file<'a>(
    path: &str,
    bytes: &[u8],
    lines: usize,
    span: Span,
    alloc: Alloc<'a>,
) -> Result<Option<Value<'a>>, ShellError<'a>> {
    if bytes.len() > crate::MAX_BYTES || path.len() > crate::MAX_BYTES {
        return Err(budget_err(span, "file or path exceeds open byte limit", alloc));
    }
    let sniff = blaze_sniff::sniff_file(path, bytes);
    let value = match sniff.label {
        "JSON" | "Node manifest" | "TS config" | "Nix lock" => from_json_bytes(bytes, span, alloc)?,
        "JSONL" => read_json_lines(bytes, lines, span, alloc)?,
        "TOML" | "Cargo manifest" | "Cargo lock" | "uv lock" | "Blaze lock"
        | "Clippy config" | "Rustfmt config" | "Python proj" | "Rust pin" => {
            let text = decode_utf8(bytes, "TOML file", span, alloc)?;
            from_toml_str(text, span, alloc)?
        }
        "CSV" | "TSV" => {
            let text = decode_utf8(bytes, "delimited file", span, alloc)?;
            let sep = if sniff.label == "TSV" { '\t' } else { ',' };
            Value::Table(parse_csv(text, false, sep, span, alloc)?)
        }
        _ => return Ok(None),
    };
    Ok(Some(value))
}

fn builtin_save<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    let append = args.has_flag("append", "a");
    let raw_mode = args.has_flag("raw", "r");
    let Some((v, s)) = args.pos.as_slice().first() else {
        return Err(arity_err("save", "missing file path", span, alloc));
    };
    let raw_path = require_string(v, "path", *s, alloc).map_err(Control::Error)?;
    let cwd = eval.state().cwd.share();
    let home = eval.state().get_env("HOME");
    let path = resolve_path(cwd.as_ref(), raw_path.as_str(), home, *s, alloc)?;
    let ext = ext_lowercase(path.as_str(), alloc);

    let bytes = match &input {
        Value::Binary(b) => {
            if b.len() > crate::MAX_BYTES {
                return Err(Control::Error(budget_err(span, "binary exceeds save byte limit", alloc)));
            }
            Scoped::new(Vec::from_slice(b.as_ref()), alloc)
        }
        Value::Output(o) => {
            if !o.fits_capture() {
                return Err(Control::Error(budget_err(span, "output exceeds save limit", alloc)));
            }
            o.stdout_bytes(alloc)
        }
        Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
        | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
        | Value::Date(_) | Value::Range(_) | Value::List(_) | Value::Record(_)
        | Value::Table(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_) => {
            let text = if !raw_mode {
                match ext.as_ref().map(|e| e.as_str()) {
                    Some("json") => to_json_string(&input, false, span, alloc).map_err(Control::Error)?,
                    Some("toml") => to_toml_string(&input, span, alloc).map_err(Control::Error)?,
                    Some("csv") => to_csv_string(&input, span, alloc).map_err(Control::Error)?,
                    Some(_) | None => to_text_string(&input, span, alloc).map_err(Control::Error)?,
                }
            } else {
                to_text_string(&input, span, alloc).map_err(Control::Error)?
            };
            if text.as_str().len() > crate::MAX_BYTES {
                return Err(Control::Error(budget_err(span, "text exceeds save byte limit", alloc)));
            }
            Scoped::new(Vec::from_slice(text.as_str().as_bytes()), alloc)
        }
    };

    eval.charge_bytes(bytes.as_slice().len(), span)?;
    request_ok(eval, Request::WriteFile { path, bytes, append }, span, "unexpected host answer for `save`")
}

#[derive(Clone, Copy)]
enum PathRole {
    Removal,
    Other,
}

fn resolve_arg_path<'a>(
    eval: &mut Evaluator<'a, '_>,
    val: &Value<'a>,
    span: Span,
    role: PathRole,
) -> Result<Scoped<'a, String>, Control<'a>> {
    let alloc = eval.alloc();
    let raw = require_string(val, "path", span, alloc).map_err(Control::Error)?;
    let cwd = eval.state().cwd.as_ref();
    let home = eval.state().get_env("HOME");
    let path = resolve_path(cwd, raw.as_str(), home, span, alloc)?;
    if let PathRole::Removal = role {
        // Normalization hides a final dot or parent from the host's removal guard.
        let reserved = |s: &str| matches!(s.trim_end_matches('/').rsplit('/').next(), Some("" | "." | ".."));
        if reserved(raw.as_str()) || reserved(path.as_str())
            || (raw.as_str().trim_end_matches('/') == "~" && home.is_some_and(reserved))
        {
            return Err(type_err("refusing to remove or move root, . or ..", span, alloc));
        }
    }
    eval.charge_bytes(path.as_str().len(), span)?;
    Ok(path)
}

const UNEXPECTED_FS_ANSWER: &str = "unexpected host answer for filesystem operation";

fn request_ok<'a>(
    eval: &mut Evaluator<'a, '_>,
    request: Request<'a>,
    span: Span,
    unexpected: &str,
) -> Result<Value<'a>, Control<'a>> {
    let Answer::Ok = eval.request(request, span)? else {
        return Err(Control::Error(ShellError::new(
            ErrorKind::Io, span, unexpected, eval.alloc(),
        )));
    };
    Ok(Value::Nothing)
}

fn request_paths<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: &EvalArgs<'a>,
    span: Span,
    role: PathRole,
    op: impl Fn(Scoped<'a, String>) -> FsOp<'a>,
) -> Result<Value<'a>, Control<'a>> {
    // Host effects cannot be undone. Validate every operand before the first request.
    let alloc = eval.alloc();
    let mut paths = Scoped::new(Vec::new(), alloc);
    for (value, at) in &args.pos {
        let path = resolve_arg_path(eval, value, *at, role)?;
        with alloc = alloc { paths.inner_mut().push((path, *at)); }
    }
    eval.check_request_batch(paths.as_slice().len(), span)?;
    paths.as_mut_slice().reverse();
    while let Some((path, at)) = paths.inner_mut().pop() {
        request_ok(eval, Request::FsOp(op(path)), at, UNEXPECTED_FS_ANSWER)?;
    }
    Ok(Value::Nothing)
}

fn builtin_cp<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let [(from, from_span), (to, to_span)] = args.pos.as_slice() else {
        return Err(arity_err("cp", "expected <src> <dst>", span, alloc));
    };
    let recursive = args.has_flag("recursive", "r");
    let src = resolve_arg_path(eval, from, *from_span, PathRole::Other)?;
    let dst = resolve_arg_path(eval, to, *to_span, PathRole::Other)?;
    request_ok(eval, Request::FsOp(FsOp::Cp { src, dst, recursive }), span, UNEXPECTED_FS_ANSWER)
}

fn builtin_mv<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let [(from, from_span), (to, to_span)] = args.pos.as_slice() else {
        return Err(arity_err("mv", "expected <src> <dst>", span, alloc));
    };
    let src = resolve_arg_path(eval, from, *from_span, PathRole::Removal)?;
    let dst = resolve_arg_path(eval, to, *to_span, PathRole::Other)?;
    request_ok(eval, Request::FsOp(FsOp::Mv { src, dst }), span, UNEXPECTED_FS_ANSWER)
}

fn builtin_rm<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    if args.pos.as_slice().is_empty() {
        return Err(arity_err("rm", "expected at least one path", span, alloc));
    }
    let recursive = args.has_flag("recursive", "r");
    let force = args.has_flag("force", "f");
    let permanent = args.has_flag("permanent", "P");
    request_paths(eval, &args, span, PathRole::Removal, |path| FsOp::Rm { path, recursive, force, permanent })
}

fn builtin_mkdir<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    if args.pos.as_slice().is_empty() {
        return Err(arity_err("mkdir", "expected at least one directory path", span, alloc));
    }
    let parents = args.has_flag("parents", "p");
    request_paths(eval, &args, span, PathRole::Other, |path| FsOp::Mkdir { path, parents })
}

fn builtin_touch<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    if args.pos.as_slice().is_empty() {
        return Err(arity_err("touch", "expected at least one file path", span, alloc));
    }
    request_paths(eval, &args, span, PathRole::Other, |path| FsOp::Touch { path })
}

fn builtin_sleep<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let Some((val, vspan)) = args.pos.as_slice().first() else {
        return Err(arity_err("sleep", "expected a duration (e.g. `sleep 500ms`, `sleep 15sec`)", span, alloc));
    };
    let duration = match val {
        Value::Duration(d) => *d,
        Value::Int(secs) => Nanos(secs.checked_mul(1_000_000_000).ok_or_else(|| {
            Control::Error(ShellError::new(ErrorKind::Overflow, *vspan, "sleep duration overflow", alloc))
        })?),
        Value::Float(secs) => Nanos(integer_result(f64_round(secs * 1_000_000_000.0), *vspan, alloc)?),
        Value::String(s) => parse_duration_str(s.as_ref(), alloc).ok_or_else(|| {
            Control::Error(ShellError::new(
                ErrorKind::Type,
                *vspan,
                "invalid duration for `sleep` (use e.g. `500ms`, `15sec`, `2min`)",
                alloc,
            ))
        })?,
        Value::Nothing | Value::Bool(_) | Value::Path { .. } | Value::Size(_) | Value::Date(_)
        | Value::Range(_) | Value::Binary(_) | Value::Output(_) | Value::List(_) | Value::Record(_)
        | Value::Table(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_) => {
            return Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, *vspan,
                format_args!("`sleep` expects a duration, got {}", val.type_name()),
                alloc,
            )));
        }
    };
    if duration.0 < 0 {
        return Err(Control::Error(ShellError::new(
            ErrorKind::Type,
            *vspan,
            "`sleep` duration must not be negative",
            alloc,
        )));
    }
    request_ok(eval, Request::Sleep { duration }, span, "unexpected host answer for `sleep`")
}

fn builtin_which<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    if args.pos.as_slice().is_empty() {
        return Err(arity_err("which", "expected command name", span, alloc));
    }
    eval.charge_cells(3, args.pos.as_slice().len(), span)?;
    let mut table = Table::from_col_names(&["command", "path", "type"], alloc);
    let mut remaining_bytes = crate::MAX_BYTES;
    for (v, s) in &args.pos {
        let name = require_string(v, "command", *s, alloc).map_err(Control::Error)?;
        remaining_bytes = remaining_bytes.checked_sub(name.as_str().len())
            .ok_or_else(|| Control::Error(budget_err(*s, "which command names exceed byte limit", alloc)))?;
        if let Some(exp) = eval.state().aliases.get(name.as_str()) {
            let row = [
                Value::string(name.as_str(), alloc),
                Value::String(exp.share()),
                Value::string("alias", alloc),
            ];
            table.push_row_values(&row);
        } else if eval.state().defs.contains_key(name.as_str()) {
            let row = [
                Value::string(name.as_str(), alloc),
                Value::string("custom", alloc),
                Value::string("custom", alloc),
            ];
            table.push_row_values(&row);
        } else if is_builtin(name.as_str()) {
            let row = [
                Value::string(name.as_str(), alloc),
                Value::string("built-in", alloc),
                Value::string("built-in", alloc),
            ];
            table.push_row_values(&row);
        } else {
            let ans = eval.request(Request::Which { name: Scoped::new(String::from_str(name.as_str()), alloc) }, *s)?;
            let Answer::FoundPath(path) = ans else {
                return Err(Control::Error(ShellError::new(
                    ErrorKind::Io, *s, "unexpected host answer for `which`", alloc,
                )));
            };
            if let Some(found) = path {
                let row = [
                    Value::string(name.as_str(), alloc),
                    Value::string(found.as_str(), alloc),
                    Value::string("external", alloc),
                ];
                table.push_row_values(&row);
            }
        }
    }
    Ok(Value::Table(table))
}

fn builtin_ps<'a>(eval: &mut Evaluator<'a, '_>, span: Span) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let ans = eval.request(Request::ProcessList, span)?;
    let Answer::Processes(mut procs) = ans else {
        return Err(Control::Error(ShellError::new(
            ErrorKind::Io,
            span,
            "unexpected host answer for `ps`",
            alloc,
        )));
    };
    eval.charge_cells(6, procs.as_slice().len(), span)?;
    procs.as_mut_slice().sort_unstable_by(|a, b| {
        a.pid.cmp(&b.pid)
            .then_with(|| a.ppid.cmp(&b.ppid))
            .then_with(|| a.name.cmp(&b.name))
            .then_with(|| a.status.cmp(&b.status))
            .then_with(|| a.cpu_pct.total_cmp(&b.cpu_pct))
            .then_with(|| a.mem.cmp(&b.mem))
    });
    let mut table = Table::from_col_names(&["pid", "ppid", "name", "status", "cpu", "mem"], alloc);
    table.set_col_display("name", crate::value::ColDisplay::Process);
    table.set_col_display("status", crate::value::ColDisplay::Status);
    table.set_col_display("cpu", crate::value::ColDisplay::Percent);
    table.set_col_display("mem", crate::value::ColDisplay::FileSize);
    for p in &procs {
        let row = [
            Value::Int(i64::from(p.pid)),
            Value::Int(i64::from(p.ppid)),
            Value::string(p.name.as_str(), alloc),
            Value::string(p.status.as_str(), alloc),
            Value::Float(p.cpu_pct),
            Value::Size(p.mem),
        ];
        table.push_row_values(&row);
    }
    Ok(Value::Table(table))
}

fn builtin_sys<'a>(eval: &mut Evaluator<'a, '_>, span: Span) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let ans = eval.request(Request::SysInfo, span)?;
    let Answer::Sys(s) = ans else {
        return Err(Control::Error(ShellError::new(
            ErrorKind::Io,
            span,
            "unexpected host answer for `sys`",
            alloc,
        )));
    };
    let mut rec = Record::new(alloc);
    rec.insert_str("host", Value::string(s.host.as_str(), alloc));
    rec.insert_str("os", Value::string(s.os.as_str(), alloc));
    rec.insert_str("arch", Value::string(s.arch.as_str(), alloc));
    rec.insert_str("cpus", Value::Int(i64::from(s.cpu_count)));
    rec.insert_str("mem_total", Value::Size(s.mem_total));
    rec.insert_str("mem_used", Value::Size(s.mem_used));
    rec.insert_str("uptime", Value::Duration(Nanos(s.uptime_ns)));
    Ok(Value::Record(rec))
}

// =============================================================================
// 2. Table & List Builtins
// =============================================================================

fn parse_binop_word(s: &str) -> Option<BinaryOp> {
    match s {
        "==" => Some(BinaryOp::Eq),
        "!=" => Some(BinaryOp::Ne),
        "<" => Some(BinaryOp::Lt),
        "<=" => Some(BinaryOp::Le),
        ">" => Some(BinaryOp::Gt),
        ">=" => Some(BinaryOp::Ge),
        "=~" => Some(BinaryOp::RegexMatch),
        "!~" => Some(BinaryOp::RegexNotMatch),
        "in" => Some(BinaryOp::In),
        "not-in" => Some(BinaryOp::NotIn),
        "starts-with" => Some(BinaryOp::StartsWith),
        "ends-with" => Some(BinaryOp::EndsWith),
        _ => None,
    }
}

enum WherePred<'a, 'e> {
    Closure(ARc<'a, ClosureData<'a>>),
    Expr(&'e Expr<'a>),
    Triple { lhs: &'e Expr<'a>, op: BinaryOp, rhs: Value<'a>, op_span: Span },
}

fn eval_where_pred<'a, 'm>(
    eval: &mut Evaluator<'a, 'm>,
    pred: &WherePred<'a, '_>,
    item: Value<'a>,
    span: Span,
) -> Result<bool, Control<'a>> {
    match pred {
        WherePred::Closure(c) => {
            let res = eval.invoke_closure(c, core::slice::from_ref(&item), item.share(), span)?;
            Ok(res.is_truthy())
        }
        WherePred::Expr(e) => {
            let res = eval.eval_expr_with_row(e, item)?;
            Ok(res.is_truthy())
        }
        WherePred::Triple { lhs, op, rhs, op_span } => {
            let lval = eval.eval_expr_with_row(lhs, item)?;
            let res = eval.eval_binary_val(*op, lval, rhs.share(), *op_span)?;
            Ok(res.is_truthy())
        }
    }
}

fn builtin_where<'a>(
    eval: &mut Evaluator<'a, '_>,
    call: &CallExpr<'a>,
    input: Value<'a>,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    let span = call.head_span;
    let mut pos_exprs: Scoped<'a, Vec<&Expr<'a>>> = Scoped::new(Vec::new(), alloc);
    for a in &call.args {
        if let CallArg::Positional(e) = a {
            pos_exprs.inner_mut().push(e);
        }
    }
    if pos_exprs.as_slice().is_empty() {
        return Err(arity_err("where", "expected predicate expression or closure", span, alloc));
    }

    let pred = if let &[e] = pos_exprs.as_slice() {
        if matches!(e.kind, ExprKind::Closure { .. } | ExprKind::Var(_)) {
            let v = eval.eval_expr(e, Value::Nothing)?;
            if let Value::Closure(c) = v {
                WherePred::Closure(c)
            } else {
                WherePred::Expr(e)
            }
        } else {
            WherePred::Expr(e)
        }
    } else if let &[lhs, operator, right] = pos_exprs.as_slice() {
        let op_val = eval.eval_expr(operator, Value::Nothing)?;
        let op_word = require_string(&op_val, "comparison operator in `where`", operator.span, alloc)
            .map_err(Control::Error)?;
        let op = parse_binop_word(op_word.as_str())
            .ok_or_else(|| type_err("unknown comparison operator in `where`", operator.span, alloc))?;
        let rhs = eval.eval_expr(right, Value::Nothing)?;
        WherePred::Triple { lhs, op, rhs, op_span: operator.span }
    } else {
        return Err(arity_err("where", "expected a single predicate expression or closure", span, alloc));
    };

    match input {
        Value::Table(t) => {
            let mut out = t.empty_like();
            for r in 0..t.nrows() {
                eval.charge(1, span)?;
                let rec = t.require_row(r, span).map_err(Control::Error)?;
                if eval_where_pred(eval, &pred, Value::Record(rec.share()), span)? {
                    out.try_push_record(&rec, span).map_err(Control::Error)?;
                }
            }
            Ok(Value::Table(out))
        }
        Value::List(items) => {
            let mut out = PVec::new(alloc);
            for element in items.iter() {
                eval.charge(1, span)?;
                let item = element.share();
                if eval_where_pred(eval, &pred, item.share(), span)? {
                    out.push(item);
                }
            }
            Ok(Value::List(out))
        }
        Value::Range(range) => {
            let items = range.collect_bounded(crate::MAX_ITEMS, alloc).map_err(Control::Error)?;
            let mut out = PVec::new(alloc);
            for element in items.iter() {
                eval.charge(1, span)?;
                let item = element.share();
                if eval_where_pred(eval, &pred, item.share(), span)? {
                    out.push(item);
                }
            }
            Ok(Value::List(out))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Binary(_) | Value::Output(_) | Value::Record(_)
            | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`where` expects a table, list, or range, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn builtin_select<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    if args.pos.as_slice().is_empty() {
        return Err(arity_err("select", "expected at least one column or index", span, alloc));
    }
    let all_ints = args.pos.as_slice().iter().all(|(v, _)| matches!(v, Value::Int(_)));
    if all_ints {
        return match input {
            Value::Table(t) => {
                eval.charge_cells(t.ncols(), args.pos.as_slice().len(), span)?;
                let mut out = t.empty_like();
                for (v, s) in &args.pos {
                    let idx = require_int(v, "index", *s, alloc).map_err(Control::Error)?;
                    let index: usize = Control::integer(
                        idx, ErrorKind::IndexOutOfBounds, "row index out of bounds", *s, alloc,
                    )?;
                    let rec = t.require_row(index, *s).map_err(Control::Error)?;
                    out.try_push_record(&rec, span).map_err(Control::Error)?;
                }
                Ok(Value::Table(out))
            }
            Value::List(items) => {
                let mut out = PVec::new(alloc);
                for (v, s) in &args.pos {
                    let idx = require_int(v, "index", *s, alloc).map_err(Control::Error)?;
                    let index: usize = Control::integer(
                        idx, ErrorKind::IndexOutOfBounds, "list index out of bounds", *s, alloc,
                    )?;
                    let item = items.get(index).ok_or_else(|| list_index_err(*s, alloc))?;
                    out.push(item.share());
                }
                Ok(Value::List(out))
            }
            other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
                | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
                | Value::Record(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
                Err(Control::Error(ShellError::formatted(
                    ErrorKind::Type, span,
                    format_args!("cannot select row indices from {}", other.type_name()),
                    alloc,
                )))
            }
        };
    }

    let mut names = Scoped::new(Vec::with_capacity(args.pos.as_slice().len().min(crate::MAX_ITEMS)), alloc);
    for (v, s) in &args.pos {
        let name = value_as_col_name(v, *s, alloc).map_err(Control::Error)?;
        eval.charge_bytes(name.as_str().len(), *s)?;
        names.inner_mut().push(name);
    }
    let mut name_refs = Scoped::new(Vec::with_capacity(names.as_slice().len().min(crate::MAX_ITEMS)), alloc);
    for n in &names {
        name_refs.inner_mut().push(n.as_str());
    }

    match input {
        Value::Table(t) => t.select_columns(name_refs.as_slice()).map(Value::Table).map_err(|mut e| {
            e.span = span;
            Control::Error(e)
        }),
        Value::Record(rec) => {
            let mut out = Record::new(alloc);
            for &n in &name_refs {
                match rec.get(n) {
                    Some(v) => out.insert_str(n, v.share()),
                    None => {
                        return Err(Control::Error(ShellError::formatted(
                            ErrorKind::MissingColumn, span,
                            format_args!("record has no field `{n}`"),
                            alloc,
                        )));
                    }
                }
            }
            Ok(Value::Record(out))
        }
        Value::Output(o) => {
            let mut out = Record::new(alloc);
            for &n in &name_refs {
                if out.contains_key(n) {
                    continue;
                }
                let val = match n {
                    "stdout" => o.stdout_value(alloc),
                    "stderr" => o.stderr_value(alloc),
                    "exit_code" | "status" => Value::Int(i64::from(o.exit_code)),
                    "duration" => Value::Duration(o.duration),
                    "events" | "chunks" | "streams" => Value::Table(o.events_table(alloc)),
                    other => {
                        return Err(Control::Error(ShellError::formatted(
                            ErrorKind::MissingColumn, span,
                            format_args!("output has no field `{other}` (expected stdout, stderr, exit_code, duration, or events)"),
                            alloc,
                        )));
                    }
                };
                out.insert_str(n, val);
            }
            Ok(Value::Record(out))
        }
        Value::List(items) => {
            eval.charge_cells(name_refs.as_slice().len(), items.len(), span)?;
            let mut table = Table::from_col_names(name_refs.as_slice(), alloc);
            for element in items.iter() {
                eval.charge(1, span)?;
                let Value::Record(rec) = element else {
                    return Err(type_err("`select` on a list requires records", span, alloc));
                };
                let mut row = Scoped::new(Vec::with_capacity(name_refs.as_slice().len().min(crate::MAX_ITEMS)), alloc);
                for &n in &name_refs {
                    let Some(v) = rec.get(n) else {
                        return Err(Control::Error(ShellError::formatted(
                            ErrorKind::MissingColumn, span,
                            format_args!("record has no field `{n}`"),
                            alloc,
                        )));
                    };
                    row.inner_mut().push(v.share());
                }
                table.push_row_values(row.as_slice());
            }
            Ok(Value::Table(table))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Closure(_)
            | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`select` expects a table, record, or list, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn builtin_reject<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    if args.pos.as_slice().is_empty() {
        return Err(arity_err("reject", "expected at least one column or index", span, alloc));
    }
    let all_ints = args.pos.as_slice().iter().all(|(v, _)| matches!(v, Value::Int(_)));
    if all_ints {
        let mut drops = Scoped::new(Vec::with_capacity(args.pos.as_slice().len().min(crate::MAX_ITEMS)), alloc);
        for (v, s) in &args.pos {
            let index = require_int(v, "index", *s, alloc).map_err(Control::Error)?;
            // Unrepresentable indices cannot designate an existing row.
            if let Ok(index) = usize::try_from(index) {
                drops.inner_mut().push(index);
            }
        }
        drops.as_mut_slice().sort_unstable();
        return match input {
            Value::Table(t) => {
                let mut out = t.empty_like();
                for r in 0..t.nrows() {
                    eval.charge(1, span)?;
                    if drops.as_slice().binary_search(&r).is_err() {
                        out.try_push_record(&t.require_row(r, span).map_err(Control::Error)?, span).map_err(Control::Error)?;
                    }
                }
                Ok(Value::Table(out))
            }
            Value::List(items) => {
                let mut out = PVec::new(alloc);
                for (i, element) in items.iter().enumerate() {
                    eval.charge(1, span)?;
                    if drops.as_slice().binary_search(&i).is_err() {
                        out.push(element.share());
                    }
                }
                Ok(Value::List(out))
            }
            other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
                | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
                | Value::Record(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
                Err(Control::Error(ShellError::formatted(
                    ErrorKind::Type, span,
                    format_args!("cannot reject row indices from {}", other.type_name()),
                    alloc,
                )))
            }
        };
    }

    let mut names = Scoped::new(Vec::with_capacity(args.pos.as_slice().len().min(crate::MAX_ITEMS)), alloc);
    for (v, s) in &args.pos {
        let name = value_as_col_name(v, *s, alloc).map_err(Control::Error)?;
        eval.charge_bytes(name.as_str().len(), *s)?;
        names.inner_mut().push(name);
    }
    let mut name_refs = Scoped::new(Vec::with_capacity(names.as_slice().len().min(crate::MAX_ITEMS)), alloc);
    for n in &names {
        name_refs.inner_mut().push(n.as_str());
    }

    name_refs.as_mut_slice().sort_unstable();
    let project = |rec: &Record<'a>| {
        let mut out = Record::new(alloc);
        for (key, value) in rec.keys.iter().zip(rec.values.iter()) {
            if name_refs.as_slice().binary_search(&key.as_ref()).is_err() {
                out.insert(key.share(), value.share());
            }
        }
        out
    };
    match input {
        Value::Table(t) => Ok(Value::Table(t.reject_columns(name_refs.as_slice()))),
        Value::Record(rec) => Ok(Value::Record(project(&rec))),
        Value::List(items) => {
            let mut out = PVec::new(alloc);
            for element in items.iter() {
                eval.charge(1, span)?;
                match element {
                    Value::Record(r) => out.push(Value::Record(project(r))),
                    other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                        | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
                        | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
                        | Value::List(_) | Value::Table(_) | Value::Closure(_) | Value::CellPath(_)
                        | Value::Error(_)) => out.push(other.share()),
                }
            }
            Ok(Value::List(out))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`reject` expects a table, record, or list, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn builtin_get<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let optional = args.has_flag("ignore-errors", "i") || args.has_flag("optional", "o");
    if args.pos.as_slice().is_empty() {
        return Err(arity_err("get", "expected a field name, index, or cell path", span, alloc));
    }
    let mut cur = input;
    for (v, s) in &args.pos {
        match v {
            Value::String(name) => {
                let raw = name.as_ref();
                let direct_hit = match &cur {
                    Value::Record(r) => r.contains_key(raw),
                    Value::Table(t) => t.col_index(raw).is_some(),
                    Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                    | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
                    | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
                    | Value::List(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_) => false,
                };
                if direct_hit || !raw.contains('.') {
                    let member = PathMember::Field { name: name.share(), optional };
                    cur = cur.follow_member(&member, *s, alloc).map_err(Control::Error)?;
                } else {
                    for seg in raw.split('.') {
                        if seg.is_empty() {
                            continue;
                        }
                        eval.charge(1, *s)?;
                        let (clean, seg_opt) = match seg.strip_suffix('?') {
                            Some(s) => (s, true),
                            None => (seg, false),
                        };
                        let opt = optional || seg_opt;
                        let member = if let Ok(idx) = clean.parse::<usize>() {
                            PathMember::Index { index: idx, optional: opt }
                        } else {
                            PathMember::Field { name: Rc::from_str_in(clean, alloc), optional: opt }
                        };
                        cur = cur.follow_member(&member, *s, alloc).map_err(Control::Error)?;
                    }
                }
            }
            Value::Int(idx) => {
                if let Ok(index) = usize::try_from(*idx) {
                    let member = PathMember::Index { index, optional };
                    cur = cur.follow_member(&member, *s, alloc).map_err(Control::Error)?;
                } else if optional {
                    cur = Value::Nothing;
                } else {
                    return Err(Control::Error(ShellError::new(
                        ErrorKind::IndexOutOfBounds, *s, "index out of bounds in `get`", alloc,
                    )));
                }
            }
            Value::CellPath(path) => {
                for m in path.iter() {
                    eval.charge(1, *s)?;
                    let m = match m {
                        PathMember::Field { name, optional: mo } => {
                            PathMember::Field { name: name.share(), optional: *mo || optional }
                        }
                        PathMember::Index { index, optional: mo } => {
                            PathMember::Index { index: *index, optional: *mo || optional }
                        }
                    };
                    cur = cur.follow_member(&m, *s, alloc).map_err(Control::Error)?;
                }
            }
            other @ (Value::Nothing | Value::Bool(_) | Value::Float(_) | Value::Path { .. }
                | Value::Size(_) | Value::Duration(_) | Value::Date(_) | Value::Range(_)
                | Value::Binary(_) | Value::Output(_) | Value::List(_) | Value::Record(_)
                | Value::Table(_) | Value::Closure(_) | Value::Error(_)) => {
                return Err(Control::Error(ShellError::formatted(
                    ErrorKind::Type, *s,
                    format_args!("`get` expects a field, index, or cell-path, got {}", other.type_name()),
                    alloc,
                )));
            }
        }
    }
    Ok(cur)
}

fn compare_values_for_sort<'a>(a: &Value<'a>, b: &Value<'a>, ignore_case: bool, _alloc: Alloc<'a>) -> Ordering {
    if ignore_case {
        if let (Some(sa), Some(sb)) = (a.as_str(), b.as_str()) {
            return sa.chars().flat_map(char::to_lowercase).cmp(sb.chars().flat_map(char::to_lowercase));
        }
    }
    if let (Value::Float(fa), Value::Float(fb)) = (a, b) {
        return fa.total_cmp(fb);
    }
    if let (Value::Int(ia), Value::Float(fb)) = (a, b) {
        return a.compare(b).unwrap_or(Ordering::Equal).then_with(|| crate::int_float(*ia).total_cmp(fb));
    }
    if let (Value::Float(fa), Value::Int(ib)) = (a, b) {
        return a.compare(b).unwrap_or(Ordering::Equal).then_with(|| fa.total_cmp(&crate::int_float(*ib)));
    }
    // Comparable variants must also sort together relative to unrelated types.
    let class = |v: &Value<'a>| {
        if matches!(v, Value::Int(_) | Value::Float(_)) {
            "int"
        } else if matches!(v, Value::String(_) | Value::Path { .. }) {
            "string"
        } else {
            v.type_name()
        }
    };
    a.compare(b).unwrap_or_else(|| class(a).cmp(class(b)))
}

fn builtin_sort_by<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    let reverse = args.has_flag("reverse", "r");
    let ignore_case = args.has_flag("ignore-case", "i");

    match input {
        Value::Table(t) => {
            // Collect per-column sort specs `(col_index, descending)`:
            // - positional `col` -> ascending (flipped by `-r`)
            // - short flag `-col` (not `-r`/`-i`, or matching a column) -> descending!
            let mut desc_flag_cols: Scoped<'a, Vec<(usize, bool)>> = Scoped::new(Vec::new(), alloc);
            for (fname, short, fval, _, fspan) in &args.flags {
                if *short && fval.is_none() && fname.as_ref() != "r" && fname.as_ref() != "i" {
                    let Some(ci) = t.col_index(fname.as_ref()) else {
                        return Err(Control::Error(ShellError::formatted(
                            ErrorKind::MissingColumn, *fspan,
                            format_args!("table has no column `{}`", fname.as_ref()),
                            alloc,
                        )));
                    };
                    desc_flag_cols.inner_mut().push((ci, !reverse));
                }
            }
            if args.pos.as_slice().is_empty() && desc_flag_cols.as_slice().is_empty() {
                return Err(arity_err("sort-by", "expected column name (`col` or `-col`) or closure for table", span, alloc));
            }
            let n = t.nrows();
            check_collection_size(n, span, alloc)?;
            let mut keys: Scoped<'a, Vec<(usize, Scoped<'a, Vec<Value<'a>>>)>> = Scoped::new(Vec::with_capacity(n.min(crate::MAX_ITEMS)), alloc);
            let mut col_dirs: Scoped<'a, Vec<bool>> = Scoped::new(Vec::new(), alloc);
            let mut first_sort_col: Option<(usize, bool)> = None;
            if let Some((Value::Closure(c), _)) = args.pos.as_slice().first() {
                let c = c.share();
                col_dirs.inner_mut().push(reverse);
                for r in 0..n {
                    eval.charge(1, span)?;
                    let rec = Value::Record(t.require_row(r, span).map_err(Control::Error)?);
                    let k = eval.invoke_closure(&c, core::slice::from_ref(&rec), rec.share(), span)?;
                    let mut kv = Scoped::new(Vec::with_capacity(1), alloc);
                    kv.inner_mut().push(k);
                    keys.inner_mut().push((r, kv));
                }
            } else {
                let mut col_specs: Scoped<'a, Vec<(usize, bool)>> = Scoped::new(Vec::new(), alloc);
                for (v, s) in &args.pos {
                    let cname = value_as_col_name(v, *s, alloc).map_err(Control::Error)?;
                    eval.charge_bytes(cname.as_str().len(), *s)?;
                    let (raw_col, col_desc) = match cname.as_str().strip_prefix('-') {
                        Some(stripped) if !stripped.is_empty() => (stripped, !reverse),
                        Some(_) | None => (cname.as_str(), reverse),
                    };
                    let Some(ci) = t.col_index(raw_col) else {
                        return Err(Control::Error(ShellError::formatted(
                            ErrorKind::MissingColumn, *s,
                            format_args!("table has no column `{raw_col}`"),
                            alloc,
                        )));
                    };
                    col_specs.inner_mut().push((ci, col_desc));
                }
                for &(ci, desc) in &desc_flag_cols {
                    col_specs.inner_mut().push((ci, desc));
                }
                eval.charge_cells(col_specs.as_slice().len(), n, span)?;
                first_sort_col = col_specs.as_slice().first().copied();
                for &(_, desc) in &col_specs {
                    col_dirs.inner_mut().push(desc);
                }
                for r in 0..n {
                    eval.charge(1, span)?;
                    let mut kv = Scoped::new(Vec::with_capacity(col_specs.as_slice().len().min(crate::MAX_ITEMS)), alloc);
                    for &(ci, _) in &col_specs {
                        kv.inner_mut().push(t.cell(r, ci).ok_or_else(|| type_err("missing table cell", span, alloc))?.share());
                    }
                    keys.inner_mut().push((r, kv));
                }
            }

            keys.as_mut_slice().sort_unstable_by(|(ia, ka), (ib, kb)| {
                for (idx, (va, vb)) in ka.as_slice().iter().zip(kb.as_slice().iter()).enumerate() {
                    let ord = compare_values_for_sort(va, vb, ignore_case, alloc);
                    if ord != Ordering::Equal {
                        let desc = col_dirs.as_slice().get(idx).copied().unwrap_or(reverse);
                        return if desc { ord.reverse() } else { ord };
                    }
                }
                ia.cmp(ib)
            });

            let mut out = t.empty_like();
            out.initial_sort = first_sort_col;
            for (r, _) in &keys {
                eval.charge(1, span)?;
                out.try_push_record(&t.require_row(*r, span).map_err(Control::Error)?, span).map_err(Control::Error)?;
            }
            Ok(Value::Table(out))
        }
        Value::List(items) => {
            let n = items.len();
            check_collection_size(n, span, alloc)?;
            let mut keyed: Scoped<'a, Vec<(usize, Value<'a>)>> = Scoped::new(Vec::with_capacity(n.min(crate::MAX_ITEMS)), alloc);
            if args.pos.as_slice().is_empty() {
                for (i, element) in items.iter().enumerate() {
                    eval.charge(1, span)?;
                    keyed.inner_mut().push((i, element.share()));
                }
            } else if let Some((Value::Closure(c), _)) = args.pos.as_slice().first() {
                let c = c.share();
                for (i, element) in items.iter().enumerate() {
                    eval.charge(1, span)?;
                    let item = element.share();
                    let k = eval.invoke_closure(&c, core::slice::from_ref(&item), item.share(), span)?;
                    keyed.inner_mut().push((i, k));
                }
            } else {
                let (key, key_span) = args.pos.as_slice().first().ok_or_else(|| list_index_err(span, alloc))?;
                let cname = value_as_col_name(key, *key_span, alloc).map_err(Control::Error)?;
                let member = PathMember::Field {
                    name: Rc::from_str_in(cname.as_str(), alloc),
                    optional: false,
                };
                for (i, element) in items.iter().enumerate() {
                    eval.charge(1, span)?;
                    let k = element.follow_member(&member, span, alloc).map_err(Control::Error)?;
                    keyed.inner_mut().push((i, k));
                }
            }

            keyed.as_mut_slice().sort_unstable_by(|(ia, ka), (ib, kb)| {
                let ord = compare_values_for_sort(ka, kb, ignore_case, alloc);
                if ord != Ordering::Equal {
                    if reverse { ord.reverse() } else { ord }
                } else {
                    ia.cmp(ib)
                }
            });

            let mut out = PVec::new(alloc);
            for (i, _) in &keyed {
                let item = items.get(*i).ok_or_else(|| list_index_err(span, alloc))?;
                out.push(item.share());
            }
            Ok(Value::List(out))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::Record(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`sort-by` expects a table or list, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn builtin_reverse<'a>(
    eval: &mut Evaluator<'a, '_>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    match input {
        Value::Table(t) => {
            let mut out = t.empty_like();
            for r in (0..t.nrows()).rev() {
                eval.charge(1, span)?;
                out.try_push_record(&t.require_row(r, span).map_err(Control::Error)?, span).map_err(Control::Error)?;
            }
            Ok(Value::Table(out))
        }
        Value::List(items) => {
            let mut out = PVec::new(alloc);
            for i in (0..items.len()).rev() {
                eval.charge(1, span)?;
                let item = items.get(i).ok_or_else(|| list_index_err(span, alloc))?;
                out.push(item.share());
            }
            Ok(Value::List(out))
        }
        Value::String(s) => {
            eval.charge_bytes(s.len(), span)?;
            let mut out = String::with_capacity(s.len().min(crate::MAX_BYTES));
            for ch in s.as_ref().chars().rev() {
                out.push(ch);
            }
            let reversed = Value::string(out.as_str(), alloc);
            out.free();
            Ok(reversed)
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Path { .. } | Value::Size(_) | Value::Duration(_) | Value::Date(_)
            | Value::Range(_) | Value::Binary(_) | Value::Output(_) | Value::Record(_)
            | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`reverse` expects a table, list, or string, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn take_range_n<'a>(
    eval: &mut Evaluator<'a, '_>,
    range: RangeVal,
    n: usize,
    span: Span,
) -> Result<PVec<'a, Value<'a>>, Control<'a>> {
    let alloc = eval.alloc();
    if range.step == 0 {
        return Err(Control::Error(ShellError::new(
            ErrorKind::Type,
            span,
            "range step cannot be 0",
            alloc,
        )));
    }
    let mut out = PVec::new(alloc);
    let mut cur = range.start;
    for _ in 0..n {
        if let Some(end) = range.end {
            let in_bounds = if range.step > 0 {
                if range.inclusive { cur <= end } else { cur < end }
            } else if range.inclusive {
                cur >= end
            } else {
                cur > end
            };
            if !in_bounds {
                break;
            }
        }
        check_collection_size(out.len().saturating_add(1), span, alloc)?;
        eval.charge(1, span)?;
        out.push(Value::Int(cur));
        match cur.checked_add(range.step) {
            Some(next) => cur = next,
            None => break,
        }
    }
    Ok(out)
}

fn collection_limit(n: i64) -> usize {
    usize::try_from(n.max(0)).unwrap_or(usize::MAX)
}

fn builtin_first<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    if let Some((v, s)) = args.pos.as_slice().first() {
        let n = require_int(v, "count", *s, alloc).map_err(Control::Error)?;
        return take_n(eval, input, collection_limit(n), span);
    }
    match input {
        Value::Table(t) => match t.row_record(0) {
            Some(r) => Ok(Value::Record(r)),
            None => Err(Control::Error(ShellError::new(
                ErrorKind::IndexOutOfBounds,
                span,
                "cannot take `first` of empty table",
                alloc,
            ))),
        },
        Value::List(items) => match items.first() {
            Some(v) => Ok(v.share()),
            None => Err(Control::Error(ShellError::new(
                ErrorKind::IndexOutOfBounds,
                span,
                "cannot take `first` of empty list",
                alloc,
            ))),
        },
        Value::Range(r) => {
            let items = take_range_n(eval, r, 1, span)?;
            match items.first() {
                Some(v) => Ok(v.share()),
                None => Err(Control::Error(ShellError::new(
                    ErrorKind::IndexOutOfBounds,
                    span,
                    "cannot take `first` of empty range",
                    alloc,
                ))),
            }
        }
        Value::Binary(b) => match b.first() {
            Some(&byte) => Ok(Value::Int(i64::from(byte))),
            None => Err(Control::Error(ShellError::new(
                ErrorKind::IndexOutOfBounds,
                span,
                "cannot take `first` of empty binary",
                alloc,
            ))),
        },
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Output(_) | Value::Record(_) | Value::Closure(_)
            | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`first` expects a table, list, or range, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn take_n<'a>(
    eval: &mut Evaluator<'a, '_>,
    input: Value<'a>,
    n: usize,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    match input {
        Value::Table(t) => {
            let count = n.min(t.nrows());
            let mut out = t.empty_like();
            for r in 0..count {
                eval.charge(1, span)?;
                out.try_push_record(&t.require_row(r, span).map_err(Control::Error)?, span).map_err(Control::Error)?;
            }
            Ok(Value::Table(out))
        }
        Value::List(items) => {
            let count = n.min(items.len());
            let mut out = PVec::new(alloc);
            for element in items.iter().take(count) {
                eval.charge(1, span)?;
                out.push(element.share());
            }
            Ok(Value::List(out))
        }
        Value::Range(r) => Ok(Value::List(take_range_n(eval, r, n, span)?)),
        Value::Binary(b) => {
            let count = n.min(b.len());
            eval.charge_bytes(count, span)?;
            Ok(Value::binary(b.as_ref().get(..count).ok_or_else(|| list_index_err(span, alloc))?, alloc))
        }
        Value::String(s) => {
            let end = s.char_indices().nth(n).map_or(s.len(), |(offset, _)| offset);
            eval.charge_bytes(end, span)?;
            Ok(Value::string(s.get(..end).ok_or_else(|| type_err("invalid string boundary", span, alloc))?, alloc))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Path { .. } | Value::Size(_) | Value::Duration(_) | Value::Date(_)
            | Value::Output(_) | Value::Record(_) | Value::Closure(_) | Value::CellPath(_)
            | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`take` expects a table, list, or range, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn builtin_last<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    if let Some((v, s)) = args.pos.as_slice().first() {
        let n = collection_limit(require_int(v, "count", *s, alloc).map_err(Control::Error)?);
        return match input {
            Value::Table(t) => {
                let start = t.nrows().saturating_sub(n);
                let mut out = t.empty_like();
                for r in start..t.nrows() {
                    eval.charge(1, span)?;
                    out.try_push_record(&t.require_row(r, span).map_err(Control::Error)?, span).map_err(Control::Error)?;
                }
                Ok(Value::Table(out))
            }
            Value::List(items) => {
                let start = items.len().saturating_sub(n);
                let mut out = PVec::new(alloc);
                for i in start..items.len() {
                    eval.charge(1, span)?;
                    let item = items.get(i).ok_or_else(|| list_index_err(span, alloc))?;
                    out.push(item.share());
                }
                Ok(Value::List(out))
            }
            other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
                | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
                | Value::Record(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
                Err(Control::Error(ShellError::formatted(
                    ErrorKind::Type, span,
                    format_args!("`last` expects a table or list, got {}", other.type_name()),
                    alloc,
                )))
            }
        };
    }
    match input {
        Value::Table(t) => {
            if t.nrows() == 0 {
                return Err(Control::Error(ShellError::new(
                    ErrorKind::IndexOutOfBounds,
                    span,
                    "cannot take `last` of empty table",
                    alloc,
                )));
            }
            Ok(Value::Record(t.require_row(t.nrows() - 1, span).map_err(Control::Error)?))
        }
        Value::List(items) => match items.last() {
            Some(v) => Ok(v.share()),
            None => Err(Control::Error(ShellError::new(
                ErrorKind::IndexOutOfBounds,
                span,
                "cannot take `last` of empty list",
                alloc,
            ))),
        },
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::Record(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`last` expects a table or list, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn builtin_skip<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let Some((v, s)) = args.pos.as_slice().first() else {
        return Err(arity_err("skip", "expected count", span, alloc));
    };
    let count = require_int(v, "count", *s, alloc).map_err(Control::Error)?.max(0);
    let n = collection_limit(count);
    match input {
        Value::Table(t) => {
            let mut out = t.empty_like();
            for r in n.min(t.nrows())..t.nrows() {
                eval.charge(1, span)?;
                out.try_push_record(&t.require_row(r, span).map_err(Control::Error)?, span).map_err(Control::Error)?;
            }
            Ok(Value::Table(out))
        }
        Value::List(items) => {
            let mut out = PVec::new(alloc);
            for i in n.min(items.len())..items.len() {
                eval.charge(1, span)?;
                let item = items.get(i).ok_or_else(|| list_index_err(span, alloc))?;
                out.push(item.share());
            }
            Ok(Value::List(out))
        }
        Value::Range(mut r) => {
            let next = i128::from(r.start) + i128::from(count) * i128::from(r.step);
            if let Ok(start) = i64::try_from(next) {
                r.start = start;
            } else {
                // Like take_range_n, stop after the last representable element.
                r.end = Some(r.start);
                r.inclusive = false;
            }
            Ok(Value::Range(r))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Binary(_) | Value::Output(_) | Value::Record(_)
            | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`skip` expects a table, list, or range, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn builtin_take<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    let Some((v, s)) = args.pos.as_slice().first() else {
        return Err(arity_err("take", "expected count", span, alloc));
    };
    let n = collection_limit(require_int(v, "count", *s, alloc).map_err(Control::Error)?);
    take_n(eval, input, n, span)
}

// Value equality crosses int/float and path/string boundaries. Index candidates
// by the shared representation, then check equality in first-seen order. NaNs
// and closures cannot match even themselves, including inside a record.
fn uniq_key<'a>(
    eval: &mut Evaluator<'a, '_>,
    value: &Value<'a>,
    span: Span,
) -> Result<Option<u64>, Control<'a>> using alloc: Alloc<'a> {
    use core::hash::{Hash, Hasher};

    let mut hash = crate::persist::FixedHasher::new();
    let mut stack = Scoped::new(Vec::new(), alloc);
    let mut next = Some(value);
    while let Some(v) = next {
        eval.charge(1, span)?;
        match v {
            Value::Int(n) => ("number", crate::int_float(*n).to_bits()).hash(&mut hash),
            Value::Float(n) => {
                if n.is_nan() {
                    return Ok(None);
                }
                ("number", if *n == 0.0 { 0 } else { n.to_bits() }).hash(&mut hash);
            }
            Value::String(s) | Value::Path { path: s, .. } => ("text", s.as_ref()).hash(&mut hash),
            Value::Nothing => "nothing".hash(&mut hash),
            Value::Bool(b) => ("bool", b).hash(&mut hash),
            Value::Size(n) => ("size", n).hash(&mut hash),
            Value::Duration(n) => ("duration", n).hash(&mut hash),
            Value::Date(d) => ("date", d).hash(&mut hash),
            Value::Range(r) => ("range", r).hash(&mut hash),
            Value::Binary(b) => ("binary", b.as_ref()).hash(&mut hash),
            Value::Output(o) => {
                ("output", o.exit_code, o.duration, o.chunks.len()).hash(&mut hash);
                for chunk in o.chunks.iter() {
                    (chunk.at, chunk.stream, chunk.bytes.as_ref()).hash(&mut hash);
                }
            }
            Value::List(items) => {
                ("list", items.len()).hash(&mut hash);
                stack.inner_mut().extend_from_iter(items.iter());
            }
            Value::Record(record) => {
                ("record", record.len()).hash(&mut hash);
                for (key, item) in record.iter() {
                    key.hash(&mut hash);
                    stack.inner_mut().push(item);
                }
            }
            Value::Table(table) => {
                ("table", table.nrows(), table.ncols()).hash(&mut hash);
                for name in table.columns.iter() {
                    name.as_ref().hash(&mut hash);
                }
                for column in table.cols.iter() {
                    column.len().hash(&mut hash);
                    stack.inner_mut().extend_from_iter(column.iter());
                }
            }
            Value::Closure(_) => return Ok(None),
            Value::CellPath(path) => {
                ("cell-path", path.len()).hash(&mut hash);
                for step in path.iter() {
                    match step {
                        PathMember::Field { name, optional } => (0u8, name.as_ref(), optional).hash(&mut hash),
                        PathMember::Index { index, optional } => (1u8, index, optional).hash(&mut hash),
                    }
                }
            }
            Value::Error(e) => {
                ("error", e.kind.as_str(), e.span, e.message.as_str(), e.help.as_ref().map(|s| s.as_str()))
                    .hash(&mut hash);
            }
        }
        next = stack.inner_mut().pop();
    }
    Ok(Some(hash.finish()))
}

struct CountedValue<'a> {
    value: Value<'a>,
    count: i64,
    next: Option<usize>,
}

fn count_values<'a>(
    eval: &mut Evaluator<'a, '_>,
    input: &Value<'a>,
    span: Span,
) -> Result<Scoped<'a, Vec<CountedValue<'a>>>, Control<'a>> using alloc: Alloc<'a> {
    input.check_structure(span, alloc).map_err(Control::Error)?;
    let mut seen: Scoped<'a, Vec<CountedValue<'a>>> = Scoped::new(Vec::new(), alloc);
    let mut chains: PMap<'a, u64, (usize, usize)> = PMap::new(alloc);
    let mut add = |value: Value<'a>| -> Result<(), Control<'a>> {
        if let Some(key) = uniq_key(eval, &value, span)? {
            let index = seen.as_slice().len();
            if let Some((head, tail)) = chains.get(&key).copied() {
                let mut candidate = Some(head);
                while let Some(i) = candidate {
                    eval.charge(1, span)?;
                    let entry = seen.as_mut_slice().get_mut(i).ok_or_else(|| list_index_err(span, alloc))?;
                    if entry.value == value {
                        entry.count = entry.count.checked_add(1).ok_or_else(|| {
                            Control::Error(ShellError::new(ErrorKind::Overflow, span, "count exceeds i64", alloc))
                        })?;
                        return Ok(());
                    }
                    candidate = entry.next;
                }
                seen.as_mut_slice().get_mut(tail).ok_or_else(|| list_index_err(span, alloc))?.next = Some(index);
                let _previous_chain = chains.insert(key, (head, index));
            } else {
                let _previous_chain = chains.insert(key, (index, index));
            }
        }
        check_collection_size(seen.as_slice().len().saturating_add(1), span, alloc)?;
        seen.inner_mut().push(CountedValue { value, count: 1, next: None });
        Ok(())
    };
    match input {
        Value::List(items) => {
            for item in items.iter() {
                add(item.share())?;
            }
        }
        Value::Table(table) => {
            for row in 0..table.nrows() {
                add(Value::Record(table.require_row(row, span).map_err(Control::Error)?))?;
            }
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::Record(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => return Err(Control::Error(ShellError::formatted(
            ErrorKind::Type, span, format_args!("`uniq` expects a list or table, got {}", other.type_name()), alloc,
        ))),
    }
    Ok(seen)
}

fn builtin_uniq<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    let seen = count_values(eval, &input, span)?;
    if args.has_flag("count", "c") {
        eval.charge_cells(2, seen.as_slice().len(), span)?;
        let mut table = Table::from_col_names(&["value", "count"], alloc);
        for entry in &seen {
            table.push_row_values(&[entry.value.share(), Value::Int(entry.count)]);
        }
        Ok(Value::Table(table))
    } else if let Value::Table(table) = input {
        let mut out = table.empty_like();
        for entry in &seen {
            let Value::Record(row) = &entry.value else {
                return Err(type_err("expected a record in table output", span, alloc));
            };
            out.try_push_record(row, span).map_err(Control::Error)?;
        }
        Ok(Value::Table(out))
    } else {
        let mut out = PVec::new(alloc);
        for entry in &seen {
            out.push(entry.value.share());
        }
        Ok(Value::List(out))
    }
}

// Direct reads of the previous output bypass expression validation.
fn previous_output<'a>(eval: &Evaluator<'a, '_>, span: Span) -> Result<Option<Value<'a>>, Control<'a>> {
    let Some(slot) = eval.state().get_var("_") else {
        return Ok(None);
    };
    slot.value.check_structure(span, eval.alloc()).map_err(Control::Error)?;
    Ok(Some(slot.value.share()))
}

fn builtin_length<'a>(
    eval: &Evaluator<'a, '_>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let input = if matches!(input, Value::Nothing) {
        previous_output(eval, span)?.unwrap_or(Value::Nothing)
    } else {
        input
    };
    let length = |n: usize| {
        Control::integer(n, ErrorKind::Overflow, "length exceeds i64", span, alloc).map(Value::Int)
    };
    match input {
        Value::Table(t) => length(t.nrows()),
        Value::List(l) => length(l.len()),
        Value::Record(r) => length(r.len()),
        Value::String(s) => length(s.as_ref().chars().count()),
        Value::Binary(b) => length(b.len()),
        Value::Output(o) => length(o.stdout_len()),
        Value::Range(r) => {
            let Some(end) = r.end else {
                return Err(Control::Error(ShellError::new(
                    ErrorKind::Budget,
                    span,
                    "cannot take `length` of unbounded range",
                    alloc,
                )));
            };
            if r.step == 0 {
                return Err(Control::Error(ShellError::new(
                    ErrorKind::Type,
                    span,
                    "range step cannot be 0",
                    alloc,
                )));
            }
            let count = if r.step > 0 {
                if (r.inclusive && r.start > end) || (!r.inclusive && r.start >= end) {
                    0
                } else {
                    let span_len = i128::from(end) - i128::from(r.start) + if r.inclusive { 0 } else { -1 };
                    span_len / i128::from(r.step) + 1
                }
            } else if (r.inclusive && r.start < end) || (!r.inclusive && r.start <= end) {
                0
            } else {
                let span_len = i128::from(r.start) - i128::from(end) + if r.inclusive { 0 } else { -1 };
                span_len / -i128::from(r.step) + 1
            };
            Control::integer(count, ErrorKind::Overflow, "range length exceeds i64", span, alloc).map(Value::Int)
        }
        Value::Nothing => Ok(Value::Int(0)),
        other @ (Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Path { .. }
            | Value::Size(_) | Value::Duration(_) | Value::Date(_) | Value::Closure(_)
            | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("cannot take `length` of {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn builtin_compact<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    match input {
        Value::List(items) => {
            let mut out = PVec::new(alloc);
            for v in items.iter() {
                eval.charge(1, span)?;
                if !matches!(v, Value::Nothing) {
                    out.push(v.share());
                }
            }
            Ok(Value::List(out))
        }
        Value::Table(t) => {
            let mut col_idxs = Scoped::new(Vec::new(), alloc);
            for (v, s) in &args.pos {
                let cname = value_as_col_name(v, *s, alloc).map_err(Control::Error)?;
                eval.charge_bytes(cname.as_str().len(), *s)?;
                let Some(ci) = t.col_index(cname.as_str()) else {
                    return Err(Control::Error(ShellError::formatted(
                        ErrorKind::MissingColumn, *s,
                        format_args!("table has no column `{}`", cname.as_str()),
                        alloc,
                    )));
                };
                col_idxs.inner_mut().push(ci);
            }
            let width = if col_idxs.as_slice().is_empty() { t.ncols() } else { col_idxs.as_slice().len() };
            eval.charge_cells(width, t.nrows(), span)?;
            let mut out = t.empty_like();
            for r in 0..t.nrows() {
                eval.charge(1, span)?;
                let keep = if col_idxs.as_slice().is_empty() {
                    (0..t.ncols()).any(|c| !matches!(t.cell(r, c), Some(Value::Nothing)))
                } else {
                    col_idxs.as_slice().iter().all(|&c| !matches!(t.cell(r, c), Some(Value::Nothing)))
                };
                if keep {
                    out.try_push_record(&t.require_row(r, span).map_err(Control::Error)?, span).map_err(Control::Error)?;
                }
            }
            Ok(Value::Table(out))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::Record(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`compact` expects a list or table, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn flatten_list_into<'a>(
    eval: &mut Evaluator<'a, '_>,
    items: &PVec<'a, Value<'a>>,
    recursive: bool,
    depth: usize,
    out: &mut PVec<'a, Value<'a>>,
    span: Span,
) -> Result<(), Control<'a>> {
    let child_depth = depth.checked_sub(1).ok_or_else(|| {
        Control::Error(ShellError::new(ErrorKind::Budget, span, "flatten nesting limit exceeded", eval.alloc()))
    })?;
    let alloc = eval.alloc();
    for element in items.iter() {
        eval.charge(1, span)?;
        match element {
            Value::List(inner) => {
                if recursive {
                    flatten_list_into(eval, inner, true, child_depth, out, span)?;
                } else {
                    check_collection_size(out.len().saturating_add(inner.len()), span, alloc)?;
                    for element in inner.iter() {
                        eval.charge(1, span)?;
                        out.push(element.share());
                    }
                }
            }
            Value::Table(t) => {
                check_collection_size(out.len().saturating_add(t.nrows()), span, alloc)?;
                for r in 0..t.nrows() {
                    eval.charge(1, span)?;
                    out.push(Value::Record(t.require_row(r, span).map_err(Control::Error)?));
                }
            }
            other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
                | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
                | Value::Record(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
                check_collection_size(out.len().saturating_add(1), span, alloc)?;
                out.push(other.share());
            }
        }
    }
    Ok(())
}

fn builtin_flatten<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let all = args.has_flag("all", "a");
    match input {
        Value::List(items) => {
            let mut out = PVec::new(alloc);
            flatten_list_into(eval, &items, all, crate::MAX_DEPTH, &mut out, span)?;
            if let Some(table) = Table::try_from_list(&out, alloc) {
                Ok(Value::Table(table))
            } else {
                Ok(Value::List(out))
            }
        }
        Value::Table(t) => {
            if args.pos.as_slice().is_empty() {
                return Ok(Value::Table(t));
            }
            let mut cur = t;
            for (v, s) in &args.pos {
                let cname = value_as_col_name(v, *s, alloc).map_err(Control::Error)?;
                eval.charge_bytes(cname.as_str().len(), *s)?;
                let Some(ci) = cur.col_index(cname.as_str()) else {
                    return Err(Control::Error(ShellError::formatted(
                        ErrorKind::MissingColumn, *s,
                        format_args!("table has no column `{}`", cname.as_str()),
                        alloc,
                    )));
                };
                eval.charge_cells(cur.ncols(), cur.nrows().max(1), span)?;
                let mut next = Table::new(cur.columns.share(), alloc);
                for r in 0..cur.nrows() {
                    eval.charge(1, span)?;
                    let rec = cur.require_row(r, span).map_err(Control::Error)?;
                    match cur.cell(r, ci).ok_or_else(|| type_err("missing table cell", span, alloc))? {
                        Value::List(inner) => {
                            eval.charge_cells(cur.ncols(), inner.len(), span)?;
                            let key = cur.columns.get(ci).ok_or_else(|| type_err("missing table column", span, alloc))?;
                            for element in inner.iter() {
                                eval.charge(1, span)?;
                                let mut expanded = rec.share();
                                expanded.insert(key.share(), element.share());
                                next.try_push_record(&expanded, span).map_err(Control::Error)?;
                            }
                        }
                        Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                        | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
                        | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
                        | Value::Record(_) | Value::Table(_) | Value::Closure(_) | Value::CellPath(_)
                        | Value::Error(_) => next.try_push_record(&rec, span).map_err(Control::Error)?,
                    }
                }
                cur = next;
            }
            Ok(Value::Table(cur))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::Record(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => Ok(other),
    }
}

fn check_collection_size<'a>(count: usize, span: Span, alloc: Alloc<'a>) -> Result<(), Control<'a>> {
    if count > crate::MAX_ITEMS {
        return Err(Control::Error(budget_err(span, "collection exceeds element budget", alloc)));
    }
    Ok(())
}

fn builtin_enumerate<'a>(
    eval: &mut Evaluator<'a, '_>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let mut table = Table::from_col_names(&["index", "item"], alloc);
    let index_value = |index: usize| {
        Control::integer(index, ErrorKind::IndexOutOfBounds, "enumeration index exceeds i64", span, alloc)
            .map(Value::Int)
    };
    match input {
        Value::List(items) => {
            eval.charge_cells(2, items.len(), span)?;
            for (i, element) in items.iter().enumerate() {
                table.push_row_values(&[index_value(i)?, element.share()]);
            }
            Ok(Value::Table(table))
        }
        Value::Table(t) => {
            eval.charge_cells(t.ncols().saturating_add(2), t.nrows(), span)?;
            for r in 0..t.nrows() {
                table.push_row_values(&[index_value(r)?, Value::Record(t.require_row(r, span).map_err(Control::Error)?)]);
            }
            Ok(Value::Table(table))
        }
        Value::Range(r) => {
            let items = r.collect_bounded(crate::MAX_ITEMS / 2, alloc).map_err(Control::Error)?;
            eval.charge_cells(2, items.len(), span)?;
            for (i, element) in items.iter().enumerate() {
                table.push_row_values(&[index_value(i)?, element.share()]);
            }
            Ok(Value::Table(table))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Binary(_) | Value::Output(_) | Value::Record(_)
            | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`enumerate` expects a list, table, or range, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn builtin_transpose<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    check_collection_size(args.pos.as_slice().len(), span, alloc)?;
    let mut custom_names = Scoped::new(Vec::with_capacity(args.pos.as_slice().len().min(crate::MAX_ITEMS)), alloc);
    for (v, s) in &args.pos {
        let name = value_as_col_name(v, *s, alloc).map_err(Control::Error)?;
        eval.charge_bytes(name.as_str().len(), *s)?;
        custom_names.inner_mut().push(name);
    }

    match input {
        Value::Record(rec) => {
            eval.charge_cells(2, rec.len(), span)?;
            let c0 = custom_names.as_slice().first().map(|s| s.as_str()).unwrap_or("column0");
            let c1 = custom_names.as_slice().get(1).map(|s| s.as_str()).unwrap_or("column1");
            let mut table = Table::from_col_names(&[c0, c1], alloc);
            for (k, v) in rec.keys.iter().zip(rec.values.iter()) {
                table.push_row_values(&[Value::String(k.share()), v.share()]);
            }
            Ok(Value::Table(table))
        }
        Value::Table(t) => {
            let total_cols = t.nrows().saturating_add(1);
            eval.charge_cells(total_cols, t.ncols().max(1), span)?;
            let headers = column_headers(total_cols, custom_names.as_slice());
            let mut out = Table::new(headers, alloc);
            for (c, element) in t.columns.iter().enumerate() {
                let mut row = Scoped::new(Vec::with_capacity(total_cols.min(crate::MAX_ITEMS)), alloc);
                row.inner_mut().push(Value::String(element.share()));
                for r in 0..t.nrows() {
                    row.inner_mut().push(t.cell(r, c).ok_or_else(|| type_err("missing table cell", span, alloc))?.share());
                }
                out.push_row_values(row.as_slice());
            }
            Ok(Value::Table(out))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::List(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`transpose` expects a table or record, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn builtin_headers<'a>(
    eval: &mut Evaluator<'a, '_>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    match input {
        Value::Table(t) => {
            if t.nrows() == 0 {
                return Ok(Value::Table(t));
            }
            eval.charge_cells(t.ncols().max(1), t.nrows(), span)?;
            let mut headers = PVec::new(alloc);
            for c in 0..t.ncols() {
                let h = t.cell(0, c).ok_or_else(|| type_err("missing table cell", span, alloc))?.to_display_string(alloc);
                eval.charge_bytes(h.as_str().len(), span)?;
                headers.push(Rc::from_str_in(h.as_str(), alloc));
            }
            let mut out = Table::new(headers, alloc);
            for r in 1..t.nrows() {
                let mut row = Scoped::new(Vec::with_capacity(t.ncols().min(crate::MAX_ITEMS)), alloc);
                for c in 0..t.ncols() {
                    row.inner_mut().push(t.cell(r, c).ok_or_else(|| type_err("missing table cell", span, alloc))?.share());
                }
                out.push_row_values(row.as_slice());
            }
            Ok(Value::Table(out))
        }
        Value::List(rows) => {
            if rows.is_empty() {
                return Ok(Value::Table(Table::new(PVec::new(alloc), alloc)));
            }
            let Some(Value::List(first_row)) = rows.first() else {
                return Err(type_err("`headers` on a list expects a list of lists", span, alloc));
            };
            // A single wide header would otherwise pad every short row to its width.
            eval.charge_cells(first_row.len().max(1), rows.len(), span)?;
            let mut headers = PVec::new(alloc);
            for element in first_row.iter() {
                let h = element.to_display_string(alloc);
                eval.charge_bytes(h.as_str().len(), span)?;
                headers.push(Rc::from_str_in(h.as_str(), alloc));
            }
            let mut out = Table::new(headers, alloc);
            for element in rows.iter().skip(1) {
                let Value::List(cells) = element else {
                    return Err(type_err("`headers` expects all rows to be lists", span, alloc));
                };
                let width = cells.len().min(first_row.len());
                let mut vals = Vec::with_capacity(width.min(crate::MAX_ITEMS));
                for element in cells.iter().take(width) {
                    vals.push(element.share());
                }
                out.push_row_values(vals.as_slice());
                vals.free();
            }
            Ok(Value::Table(out))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::Record(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`headers` expects a table or list of lists, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn builtin_columns<'a>(
    eval: &Evaluator<'a, '_>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    match input {
        Value::Table(t) => {
            let mut out = PVec::new(alloc);
            for element in t.columns.iter() {
                out.push(Value::String(element.share()));
            }
            Ok(Value::List(out))
        }
        Value::Record(r) => {
            let mut out = PVec::new(alloc);
            for element in r.keys.iter() {
                out.push(Value::String(element.share()));
            }
            Ok(Value::List(out))
        }
        Value::Output(_) => {
            let mut out = PVec::new(alloc);
            for name in ["stdout", "stderr", "exit_code", "duration", "events"] {
                out.push(Value::string(name, alloc));
            }
            Ok(Value::List(out))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::List(_)
            | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`columns` expects a table or record, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn builtin_values<'a>(
    eval: &Evaluator<'a, '_>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    match input {
        Value::Record(r) => Ok(Value::List(r.values.share())),
        Value::Table(t) => {
            let mut out = PVec::new(alloc);
            for element in t.cols.iter() {
                out.push(Value::List(element.share()));
            }
            Ok(Value::List(out))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::List(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`values` expects a record or table, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn builtin_append<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let Some((rhs, _)) = args.pos.as_slice().first() else {
        return Err(arity_err("append", "expected value to append", span, alloc));
    };
    match (input, rhs) {
        (Value::List(mut items), Value::List(more)) => {
            check_collection_size(items.len().saturating_add(more.len()), span, alloc)?;
            for element in more.iter() {
                eval.charge(1, span)?;
                items.push(element.share());
            }
            Ok(Value::List(items))
        }
        (Value::List(mut items), other) => {
            check_collection_size(items.len().saturating_add(1), span, alloc)?;
            items.push(other.share());
            Ok(Value::List(items))
        }
        (Value::Table(mut t), Value::Record(r)) => {
            t.try_push_record(r, span).map_err(Control::Error)?;
            Ok(Value::Table(t))
        }
        (Value::Table(mut t), Value::Table(other)) => {
            for r in 0..other.nrows() {
                eval.charge(1, span)?;
                t.try_push_record(&other.require_row(r, span).map_err(Control::Error)?, span)
                    .map_err(Control::Error)?;
            }
            Ok(Value::Table(t))
        }
        (lhs, rhs) => {
            let mut out = PVec::new(alloc);
            out.push(lhs);
            if let Value::List(more) = rhs {
                check_collection_size(more.len().saturating_add(1), span, alloc)?;
                for element in more.iter() {
                    eval.charge(1, span)?;
                    out.push(element.share());
                }
            } else {
                out.push(rhs.share());
            }
            Ok(Value::List(out))
        }
    }
}

fn builtin_prepend<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let Some((lhs, _)) = args.pos.as_slice().first() else {
        return Err(arity_err("prepend", "expected value to prepend", span, alloc));
    };
    match (lhs, input) {
        (Value::List(front), Value::List(back)) => {
            check_collection_size(front.len().saturating_add(back.len()), span, alloc)?;
            let mut out = front.share();
            for element in back.iter() {
                eval.charge(1, span)?;
                out.push(element.share());
            }
            Ok(Value::List(out))
        }
        (val, Value::List(back)) => {
            check_collection_size(back.len().saturating_add(1), span, alloc)?;
            let mut out = PVec::new(alloc);
            out.push(val.share());
            for element in back.iter() {
                eval.charge(1, span)?;
                out.push(element.share());
            }
            Ok(Value::List(out))
        }
        (Value::Record(r), Value::Table(back)) => {
            check_collection_size(back.ncols(), span, alloc)?;
            let mut out = Table::new(back.columns.share(), alloc);
            out.try_push_record(r, span).map_err(Control::Error)?;
            for i in 0..back.nrows() {
                eval.charge(1, span)?;
                out.try_push_record(&back.require_row(i, span).map_err(Control::Error)?, span)
                    .map_err(Control::Error)?;
            }
            Ok(Value::Table(out))
        }
        (Value::Table(front), Value::Table(back)) => {
            let mut out = front.share();
            for i in 0..back.nrows() {
                eval.charge(1, span)?;
                out.try_push_record(&back.require_row(i, span).map_err(Control::Error)?, span)
                    .map_err(Control::Error)?;
            }
            Ok(Value::Table(out))
        }
        (front, back) => {
            let mut out = PVec::new(alloc);
            out.push(front.share());
            out.push(back);
            Ok(Value::List(out))
        }
    }
}

fn iter_to_pvec<'a>(
    eval: &mut Evaluator<'a, '_>,
    v: Value<'a>,
    span: Span,
) -> Result<PVec<'a, Value<'a>>, Control<'a>> {
    let alloc = eval.alloc();
    match v {
        Value::List(l) => {
            check_collection_size(l.len(), span, alloc)?;
            Ok(l)
        }
        Value::Table(t) => {
            eval.charge_cells(t.ncols().max(1), t.nrows(), span)?;
            let mut out = PVec::new(alloc);
            for r in 0..t.nrows() {
                out.push(Value::Record(t.require_row(r, span).map_err(Control::Error)?));
            }
            Ok(out)
        }
        Value::Range(r) => r.collect_bounded(crate::MAX_ITEMS, alloc).map_err(Control::Error),
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Binary(_) | Value::Output(_) | Value::Record(_)
            | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("expected a list, table, or range, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn builtin_zip<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let Some((other_val, other_span)) = args.pos.as_slice().first() else {
        return Err(arity_err("zip", "expected a list, table, or range to zip with", span, alloc));
    };
    let left = iter_to_pvec(eval, input, span)?;
    let right = iter_to_pvec(eval, other_val.share(), *other_span)?;
    let mut out = PVec::new(alloc);
    for (a, b) in left.iter().zip(right.iter()) {
        eval.charge(1, span)?;
        let mut pair = PVec::new(alloc);
        pair.push(a.share());
        pair.push(b.share());
        out.push(Value::List(pair));
    }
    Ok(Value::List(out))
}

fn builtin_each<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let Some((cval, cspan)) = args.pos.as_slice().first() else {
        return Err(arity_err("each", "expected a closure", span, alloc));
    };
    let closure = require_closure(cval, "each", *cspan, alloc).map_err(Control::Error)?;
    let items = iter_to_pvec(eval, input, span)?;
    let mut out = PVec::new(alloc);
    let mut remaining = crate::MAX_BYTES;
    for element in items.iter() {
        eval.charge(1, span)?;
        let item = element.share();
        let res = eval.invoke_closure(&closure, core::slice::from_ref(&item), item.share(), span)?;
        remaining = remaining.checked_sub(res.structure_bytes(span, alloc).map_err(Control::Error)?)
            .ok_or_else(|| Control::Error(budget_err(span, "each results exceed byte budget", alloc)))?;
        out.push(res);
    }
    if let Some(table) = Table::try_from_list(&out, alloc) {
        Ok(Value::Table(table))
    } else {
        Ok(Value::List(out))
    }
}

fn builtin_filter<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let Some((cval, cspan)) = args.pos.as_slice().first() else {
        return Err(arity_err("filter", "expected a closure", span, alloc));
    };
    let closure = require_closure(cval, "filter", *cspan, alloc).map_err(Control::Error)?;
    match input {
        Value::Table(t) => {
            let mut out = t.empty_like();
            for r in 0..t.nrows() {
                eval.charge(1, span)?;
                let rec = t.require_row(r, span).map_err(Control::Error)?;
                let rv = Value::Record(rec.share());
                let res = eval.invoke_closure(&closure, core::slice::from_ref(&rv), rv.share(), span)?;
                if res.is_truthy() {
                    out.try_push_record(&rec, span).map_err(Control::Error)?;
                }
            }
            Ok(Value::Table(out))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::List(_) | Value::Record(_) | Value::Closure(_) | Value::CellPath(_)
            | Value::Error(_)) => {
            let items = iter_to_pvec(eval, other, span)?;
            let mut out = PVec::new(alloc);
            for element in items.iter() {
                eval.charge(1, span)?;
                let item = element.share();
                let res =
                    eval.invoke_closure(&closure, core::slice::from_ref(&item), item.share(), span)?;
                if res.is_truthy() {
                    out.push(item);
                }
            }
            Ok(Value::List(out))
        }
    }
}

fn builtin_reduce<'a>(
    eval: &mut Evaluator<'a, '_>,
    mut args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let fold_init = args.take_flag_value("fold", "f");
    let Some((cval, cspan)) = args.pos.as_slice().first() else {
        return Err(arity_err("reduce", "expected a closure", span, alloc));
    };
    let closure = require_closure(cval, "reduce", *cspan, alloc).map_err(Control::Error)?;
    let items = iter_to_pvec(eval, input, span)?;
    let (mut acc, start_idx) = if let Some(init) = fold_init {
        (init, 0usize)
    } else {
        let Some(first) = items.first() else {
            return Err(Control::Error(ShellError::new(
                ErrorKind::IndexOutOfBounds,
                span,
                "cannot `reduce` empty collection without `--fold` initial value",
                alloc,
            )));
        };
        (first.share(), 1usize)
    };
    for element in items.iter().skip(start_idx) {
        eval.charge(1, span)?;
        let item = element.share();
        let call_args = [item, acc.share()];
        acc = eval.invoke_closure(&closure, &call_args, acc, span)?;
    }
    Ok(acc)
}

fn builtin_group_by<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    match input {
        Value::Table(t) => {
            let Some((arg, aspan)) = args.pos.as_slice().first() else {
                return Err(arity_err("group-by", "expected column name or closure", span, alloc));
            };
            eval.charge_cells(t.ncols().max(1), t.nrows(), span)?;
            let mut positions: PMap<'a, ARc<'a, str>, usize> = PMap::new(alloc);
            let mut groups: Scoped<'a, Vec<(ARc<'a, str>, Table<'a>)>> = Scoped::new(Vec::new(), alloc);
            let col_idx = if matches!(arg, Value::Closure(_)) {
                None
            } else {
                let cname = value_as_col_name(arg, *aspan, alloc).map_err(Control::Error)?;
                let Some(ci) = t.col_index(cname.as_str()) else {
                    return Err(Control::Error(ShellError::formatted(
                        ErrorKind::MissingColumn, *aspan,
                        format_args!("table has no column `{}`", cname.as_str()),
                        alloc,
                    )));
                };
                Some(ci)
            };
            for r in 0..t.nrows() {
                eval.charge(1, span)?;
                let rec = t.require_row(r, span).map_err(Control::Error)?;
                let key_val = if let Some(ci) = col_idx {
                    t.cell(r, ci).ok_or_else(|| type_err("missing table cell", span, alloc))?.share()
                } else if let Value::Closure(c) = arg {
                    let rv = Value::Record(rec.share());
                    eval.invoke_closure(c, core::slice::from_ref(&rv), rv.share(), span)?
                } else {
                    Value::Nothing
                };
                let key_str = key_val.to_display_string(alloc);
                eval.charge_bytes(key_str.as_str().len(), span)?;
                if let Some(&pos) = positions.get(key_str.as_str()) {
                    let group = groups.as_mut_slice().get_mut(pos).ok_or_else(|| list_index_err(span, alloc))?;
                    group.1.try_push_record(&rec, span).map_err(Control::Error)?;
                } else {
                    let mut gt = Table::new(t.columns.share(), alloc);
                    gt.try_push_record(&rec, span).map_err(Control::Error)?;
                    let key = Rc::from_str_in(key_str.as_str(), alloc);
                    positions.insert(key.share(), groups.as_slice().len());
                    groups.inner_mut().push((key, gt));
                }
            }
            let mut out = Record::new(alloc);
            groups.as_mut_slice().reverse();
            while let Some((key, group)) = groups.inner_mut().pop() {
                out.insert(key, Value::Table(group));
            }
            Ok(Value::Record(out))
        }
        Value::List(items) => {
            let mut positions: PMap<'a, ARc<'a, str>, usize> = PMap::new(alloc);
            let mut groups: Scoped<'a, Vec<(ARc<'a, str>, PVec<'a, Value<'a>>)>> = Scoped::new(Vec::new(), alloc);
            check_collection_size(items.len(), span, alloc)?;
            for element in items.iter() {
                eval.charge(1, span)?;
                let item = element.share();
                let key_val = match args.pos.as_slice().first() {
                    None => item.share(),
                    Some((Value::Closure(c), _)) => {
                        eval.invoke_closure(c, core::slice::from_ref(&item), item.share(), span)?
                    }
                    Some((v, s)) => {
                        let cname = value_as_col_name(v, *s, alloc).map_err(Control::Error)?;
                        eval.charge_bytes(cname.as_str().len(), *s)?;
                        let member = PathMember::Field {
                            name: Rc::from_str_in(cname.as_str(), alloc),
                            optional: false,
                        };
                        item.follow_member(&member, *s, alloc).map_err(Control::Error)?
                    }
                };
                let key_str = key_val.to_display_string(alloc);
                eval.charge_bytes(key_str.as_str().len(), span)?;
                if let Some(&pos) = positions.get(key_str.as_str()) {
                    let group = groups.as_mut_slice().get_mut(pos).ok_or_else(|| list_index_err(span, alloc))?;
                    group.1.push(item);
                } else {
                    let mut gv = PVec::new(alloc);
                    gv.push(item);
                    let key = Rc::from_str_in(key_str.as_str(), alloc);
                    positions.insert(key.share(), groups.as_slice().len());
                    groups.inner_mut().push((key, gv));
                }
            }
            let mut out = Record::new(alloc);
            groups.as_mut_slice().reverse();
            while let Some((key, group)) = groups.inner_mut().pop() {
                out.insert(key, Value::List(group));
            }
            Ok(Value::Record(out))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::Record(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`group-by` expects a table or list, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum UpsertMode {
    Insert,
    Update,
    Upsert,
}

fn builtin_insert_update_upsert<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
    mode: UpsertMode,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let cmd = match mode {
        UpsertMode::Insert => "insert",
        UpsertMode::Update => "update",
        UpsertMode::Upsert => "upsert",
    };
    let [(column, column_span), (rhs, _), ..] = args.pos.as_slice() else {
        return Err(arity_err(cmd, "expected <col> <value|closure>", span, alloc));
    };
    let cname = value_as_col_name(column, *column_span, alloc).map_err(Control::Error)?;

    match input {
        Value::Record(mut rec) => {
            if !rec.contains_key(cname.as_str()) {
                check_collection_size(rec.len().saturating_add(1), span, alloc)?;
            }
            if mode == UpsertMode::Update && !rec.contains_key(cname.as_str()) {
                return Err(Control::Error(ShellError::formatted(
                    ErrorKind::MissingColumn, *column_span,
                    format_args!("record has no field `{}`", cname.as_str()),
                    alloc,
                )));
            }
            let new_val = if let Value::Closure(c) = rhs {
                let arg = Value::Record(rec.share());
                let prev = rec.get(cname.as_str()).map(Share::share).unwrap_or(Value::Nothing);
                eval.invoke_closure(c, core::slice::from_ref(&arg), prev, span)?
            } else {
                rhs.share()
            };
            rec.insert_str(cname.as_str(), new_val);
            Ok(Value::Record(rec))
        }
        Value::Table(mut t) => {
            let existing = t.col_index(cname.as_str());
            let width = if existing.is_some() { t.ncols() } else { t.ncols().saturating_add(1) };
            check_collection_size(width.saturating_mul(t.nrows().max(1)), span, alloc)?;
            if mode == UpsertMode::Update && existing.is_none() {
                return Err(Control::Error(ShellError::formatted(
                    ErrorKind::MissingColumn, *column_span,
                    format_args!("table has no column `{}`", cname.as_str()),
                    alloc,
                )));
            }
            let mut new_col = PVec::new(alloc);
            for r in 0..t.nrows() {
                eval.charge(1, span)?;
                let val = if let Value::Closure(c) = rhs {
                    let rec = Value::Record(t.require_row(r, span).map_err(Control::Error)?);
                    let prev = existing
                        .and_then(|ci| t.cell(r, ci))
                        .map(Share::share)
                        .unwrap_or(Value::Nothing);
                    eval.invoke_closure(c, core::slice::from_ref(&rec), prev, span)?
                } else {
                    rhs.share()
                };
                new_col.push(val);
            }
            if let Some(ci) = existing {
                t.cols.set(ci, new_col);
            } else {
                t.columns.push(Rc::from_str_in(cname.as_str(), alloc));
                t.cols.push(new_col);
            }
            Ok(Value::Table(t))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::List(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`{cmd}` expects a record or table, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn builtin_rename<'a>(
    eval: &Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let [(old, old_span), (new, new_span), ..] = args.pos.as_slice() else {
        return Err(arity_err("rename", "expected <old> <new>", span, alloc));
    };
    let old_name = value_as_col_name(old, *old_span, alloc).map_err(Control::Error)?;
    let new_name = value_as_col_name(new, *new_span, alloc).map_err(Control::Error)?;

    match input {
        Value::Table(mut t) => {
            let Some(ci) = t.col_index(old_name.as_str()) else {
                return Err(Control::Error(ShellError::formatted(
                    ErrorKind::MissingColumn, *old_span,
                    format_args!("table has no column `{}`", old_name.as_str()),
                    alloc,
                )));
            };
            t.columns.set(ci, Rc::from_str_in(new_name.as_str(), alloc));
            Ok(Value::Table(t))
        }
        Value::Record(rec) => {
            if !rec.contains_key(old_name.as_str()) {
                return Err(Control::Error(ShellError::formatted(
                    ErrorKind::MissingColumn, *old_span,
                    format_args!("record has no field `{}`", old_name.as_str()),
                    alloc,
                )));
            }
            let mut out = Record::new(alloc);
            for (k, v) in rec.iter() {
                if k == old_name.as_str() {
                    out.insert_str(new_name.as_str(), v.share());
                } else {
                    out.insert_str(k, v.share());
                }
            }
            Ok(Value::Record(out))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
            | Value::List(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`rename` expects a table or record, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

// =============================================================================
// 3. Math Builtins
// =============================================================================

fn math_unary_scalar<'a>(op: &str, v: &Value<'a>, span: Span, alloc: Alloc<'a>) -> Result<Value<'a>, Control<'a>> {
    match (op, v) {
        ("abs", Value::Int(n)) => n.checked_abs().map(Value::Int).ok_or_else(|| {
            Control::Error(ShellError::new(ErrorKind::Overflow, span, "integer overflow in `math abs`", alloc))
        }),
        ("abs", Value::Float(f)) => Ok(Value::Float(f64_abs(*f))),
        ("abs", Value::Size(Bytes(n))) => n.checked_abs().map(|x| Value::Size(Bytes(x))).ok_or_else(|| {
            Control::Error(ShellError::new(ErrorKind::Overflow, span, "size overflow in `math abs`", alloc))
        }),
        ("abs", Value::Duration(Nanos(n))) => n.checked_abs().map(|x| Value::Duration(Nanos(x))).ok_or_else(|| {
            Control::Error(ShellError::new(ErrorKind::Overflow, span, "duration overflow in `math abs`", alloc))
        }),
        ("round", Value::Int(n)) => Ok(Value::Int(*n)),
        ("round", Value::Float(f)) => integer_result(f64_round(*f), span, alloc).map(Value::Int),
        ("floor", Value::Int(n)) => Ok(Value::Int(*n)),
        ("floor", Value::Float(f)) => integer_result(f64_floor(*f), span, alloc).map(Value::Int),
        ("ceil", Value::Int(n)) => Ok(Value::Int(*n)),
        ("ceil", Value::Float(f)) => integer_result(f64_ceil(*f), span, alloc).map(Value::Int),
        (_, Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
        | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
        | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
        | Value::List(_) | Value::Record(_) | Value::Table(_) | Value::Closure(_)
        | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`math {op}` does not support {}", v.type_name()),
                alloc,
            )))
        }
    }
}

fn builtin_math<'a>(
    eval: &mut Evaluator<'a, '_>,
    sub: &str,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    if matches!(sub, "abs" | "round" | "floor" | "ceil") {
        return match input {
            Value::List(items) => {
                check_collection_size(items.len(), span, alloc)?;
                let mut out = PVec::new(alloc);
                for element in items.iter() {
                    eval.charge(1, span)?;
                    out.push(math_unary_scalar(sub, element, span, alloc)?);
                }
                Ok(Value::List(out))
            }
            scalar @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
                | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
                | Value::Record(_) | Value::Table(_) | Value::Closure(_) | Value::CellPath(_)
                | Value::Error(_)) => math_unary_scalar(sub, &scalar, span, alloc),
        };
    }

    let items = match input {
        Value::List(l) => {
            check_collection_size(l.len(), span, alloc)?;
            l
        }
        Value::Range(r) => r.collect_bounded(crate::MAX_ITEMS, alloc).map_err(Control::Error)?,
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
            | Value::Date(_) | Value::Binary(_) | Value::Output(_) | Value::Record(_)
            | Value::Table(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            return Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`math {sub}` expects a list or range, got {}", other.type_name()),
                alloc,
            )));
        }
    };

    let mean = |total: i128, count: usize| -> Result<i64, Control<'a>> {
        let n: i128 = Control::integer(count, ErrorKind::Overflow, "mean count too large", span, alloc)?;
        let avg = total.checked_div(n).ok_or_else(|| {
            Control::Error(ShellError::new(ErrorKind::DivisionByZero, span, "empty mean", alloc))
        })?;
        Control::integer(avg, ErrorKind::Overflow, "integer mean overflow", span, alloc)
    };
    match sub {
        "sum" => {
            let Some(first) = items.first() else {
                return Ok(Value::Int(0));
            };
            match first {
                first @ (Value::Size(_) | Value::Duration(_)) => {
                    let mut total = 0i128;
                    for item in items.iter() {
                        eval.charge(1, span)?;
                        let ((Value::Size(_), Value::Size(Bytes(n)))
                            | (Value::Duration(_), Value::Duration(Nanos(n)))) = (first, item) else {
                            return Err(type_err("mixed types in `math sum`", span, alloc));
                        };
                        total += i128::from(*n);
                    }
                    let total: i64 = Control::integer(total, ErrorKind::Overflow, "overflow in `math sum`", span, alloc)?;
                    if matches!(first, Value::Size(_)) {
                        Ok(Value::Size(Bytes(total)))
                    } else {
                        Ok(Value::Duration(Nanos(total)))
                    }
                }
                Value::Int(_) | Value::Float(_) => {
                    // An i128 holds every possible prefix of a usize-sized list
                    // of i64s, including one followed by a float or cancellation.
                    let mut int_sum = 0i128;
                    let mut float_sum = 0.0f64;
                    let mut is_float = false;
                    for element in items.iter() {
                        eval.charge(1, span)?;
                        match element {
                            Value::Int(n) => {
                                if is_float {
                                    float_sum += crate::int_float(*n);
                                } else {
                                    int_sum += i128::from(*n);
                                }
                            }
                            Value::Float(f) => {
                                if !is_float {
                                    is_float = true;
                                    float_sum = crate::wide_float(int_sum);
                                }
                                float_sum += *f;
                            }
                            Value::Nothing | Value::Bool(_) | Value::String(_) | Value::Path { .. }
                            | Value::Size(_) | Value::Duration(_) | Value::Date(_) | Value::Range(_)
                            | Value::Binary(_) | Value::Output(_) | Value::List(_) | Value::Record(_)
                            | Value::Table(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_) => return Err(type_err("non-numeric element in `math sum`", span, alloc)),
                        }
                    }
                    if is_float {
                        Ok(Value::Float(float_sum))
                    } else {
                        Control::integer(int_sum, ErrorKind::Overflow, "overflow in `math sum`", span, alloc).map(Value::Int)
                    }
                }
                Value::Nothing | Value::Bool(_) | Value::String(_) | Value::Path { .. }
                | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
                | Value::List(_) | Value::Record(_) | Value::Table(_) | Value::Closure(_)
                | Value::CellPath(_) | Value::Error(_) => Err(type_err("`math sum` expects numbers, sizes, or durations", span, alloc)),
            }
        }
        "avg" => {
            let Some(first) = items.first() else {
                return Err(Control::Error(ShellError::new(
                    ErrorKind::IndexOutOfBounds,
                    span,
                    "cannot take `math avg` of empty list",
                    alloc,
                )));
            };
            match first {
                Value::Size(_) => {
                    let mut total = 0i128;
                    for element in items.iter() {
                        eval.charge(1, span)?;
                        let Value::Size(Bytes(x)) = element else {
                            return Err(type_err("mixed types in `math avg`", span, alloc));
                        };
                        total += i128::from(*x);
                    }
                    Ok(Value::Size(Bytes(mean(total, items.len())?)))
                }
                Value::Duration(_) => {
                    let mut total = 0i128;
                    for element in items.iter() {
                        eval.charge(1, span)?;
                        let Value::Duration(Nanos(x)) = element else {
                            return Err(type_err("mixed types in `math avg`", span, alloc));
                        };
                        total += i128::from(*x);
                    }
                    Ok(Value::Duration(Nanos(mean(total, items.len())?)))
                }
                Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                | Value::String(_) | Value::Path { .. } | Value::Date(_) | Value::Range(_)
                | Value::Binary(_) | Value::Output(_) | Value::List(_) | Value::Record(_)
                | Value::Table(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_) => {
                    let mut sum = 0.0f64;
                    for element in items.iter() {
                        eval.charge(1, span)?;
                        let Some(f) = element.as_float() else {
                            return Err(type_err("non-numeric element in `math avg`", span, alloc));
                        };
                        sum += f;
                    }
                    Ok(Value::Float(sum / crate::len_float(items.len())))
                }
            }
        }
        "min" | "max" => {
            let Some(first) = items.first() else {
                return Err(Control::Error(ShellError::new(
                    ErrorKind::IndexOutOfBounds,
                    span,
                    "cannot compute min/max of empty list",
                    alloc,
                )));
            };
            let want_max = sub == "max";
            let mut best = first.share();
            for cur in items.iter().skip(1) {
                eval.charge(1, span)?;
                let Some(ord) = cur.compare(&best) else {
                    return Err(type_err("incomparable elements in `math min/max`", span, alloc));
                };
                if (want_max && ord == Ordering::Greater) || (!want_max && ord == Ordering::Less) {
                    best = cur.share();
                }
            }
            Ok(best)
        }
        "median" => {
            let Some(first) = items.first() else {
                return Err(Control::Error(ShellError::new(
                    ErrorKind::IndexOutOfBounds,
                    span,
                    "cannot compute `math median` of empty list",
                    alloc,
                )));
            };
            for item in items.iter() {
                eval.charge(1, span)?;
                if !matches!((first, item),
                    (Value::Int(_) | Value::Float(_), Value::Int(_) | Value::Float(_))
                    | (Value::Size(_), Value::Size(_))
                    | (Value::Duration(_), Value::Duration(_))
                ) {
                    return Err(type_err("`math median` expects numbers, sizes, or durations", span, alloc));
                }
            }
            let mut sorted = items.to_avec();
            sorted.as_mut_slice().sort_unstable_by(|a, b| compare_values_for_sort(a, b, false, alloc));
            let mid = sorted.as_slice().len() / 2;
            let right = sorted.as_slice().get(mid).ok_or_else(|| list_index_err(span, alloc))?;
            if sorted.as_slice().len() % 2 == 1 {
                Ok(right.share())
            } else {
                let left = sorted.as_slice().get(mid.saturating_sub(1)).ok_or_else(|| list_index_err(span, alloc))?;
                match (left, right) {
                    (Value::Int(a), Value::Int(b)) => {
                        Ok(Value::Float(crate::wide_float(i128::from(*a) + i128::from(*b)) * 0.5))
                    }
                    (Value::Size(Bytes(a)), Value::Size(Bytes(b))) => {
                        Ok(Value::Size(Bytes(mean(i128::from(*a) + i128::from(*b), 2)?)))
                    }
                    (Value::Duration(Nanos(a)), Value::Duration(Nanos(b))) => {
                        Ok(Value::Duration(Nanos(mean(i128::from(*a) + i128::from(*b), 2)?)))
                    }
                    (a, b) => match (a.as_float(), b.as_float()) {
                        (Some(fa), Some(fb)) => {
                            let sum = fa + fb;
                            let mid = if sum.is_finite() { sum * 0.5 } else { fa * 0.5 + fb * 0.5 };
                            Ok(Value::Float(mid))
                        }
                        (None, None) | (None, Some(_)) | (Some(_), None) => Err(type_err("non-numeric element in `math median`", span, alloc)),
                    },
                }
            }
        }
        _ => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Undefined, span,
                format_args!("unknown `math` subcommand `{sub}`"),
                alloc,
            )))
        }
    }
}

// =============================================================================
// 4. String & Parsing Builtins
// =============================================================================

fn map_str_or_list<'a>(
    eval: &mut Evaluator<'a, '_>,
    input: Value<'a>,
    span: Span,
    mut f: impl FnMut(&str, Alloc<'a>) -> Result<Value<'a>, Control<'a>>,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    match input {
        Value::String(s) | Value::Path { path: s, .. } => f(s.as_ref(), alloc),
        Value::Output(o) => {
            let s = o.try_stdout_string(span, alloc).map_err(Control::Error)?;
            f(s.as_str(), alloc)
        }
        Value::List(items) => {
            let mut out = PVec::new(alloc);
            let mut remaining = crate::MAX_BYTES;
            for element in items.iter() {
                eval.charge(1, span)?;
                let Some(s) = element.as_str() else {
                    return Err(type_err("expected string elements in list", span, alloc));
                };
                let value = f(s, alloc)?;
                if let Value::String(text) = &value {
                    remaining = remaining.checked_sub(text.len()).ok_or_else(|| {
                        Control::Error(budget_err(span, "string list exceeds byte limit", alloc))
                    })?;
                }
                out.push(value);
            }
            Ok(Value::List(out))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Size(_) | Value::Duration(_) | Value::Date(_) | Value::Range(_)
            | Value::Binary(_) | Value::Record(_) | Value::Table(_) | Value::Closure(_)
            | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("expected string or list of strings, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

fn builtin_str<'a>(
    eval: &mut Evaluator<'a, '_>,
    sub: &str,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    match sub {
        "trim" => {
            let left = args.has_flag("left", "l");
            let right = args.has_flag("right", "r");
            let trim_char = match args.flag_value("char", "c") {
                Some(v) => {
                    let s = require_string(v, "--char", span, alloc).map_err(Control::Error)?;
                    s.as_str().chars().next()
                }
                None => None,
            };
            map_str_or_list(eval, input, span, |s, a| {
                let res = match (left, right, trim_char) {
                    (true, false, Some(ch)) => s.trim_start_matches(ch),
                    (false, true, Some(ch)) => s.trim_end_matches(ch),
                    (true, true, Some(ch)) | (false, false, Some(ch)) => s.trim_matches(ch),
                    (true, false, None) => s.trim_start(),
                    (false, true, None) => s.trim_end(),
                    (true, true, None) | (false, false, None) => s.trim(),
                };
                Ok(Value::string(res, a))
            })
        }
        "replace" => {
            let [(pattern, pattern_span), (replacement, replacement_span), ..] = args.pos.as_slice() else {
                return Err(arity_err("str replace", "expected <find> <replace>", span, alloc));
            };
            let all = args.has_flag("all", "a");
            let find = require_string(pattern, "find", *pattern_span, alloc).map_err(Control::Error)?;
            let repl = require_string(replacement, "replace", *replacement_span, alloc).map_err(Control::Error)?;
            map_str_or_list(eval, input, span, |s, a| {
                let r = str_replace_in(s, find.as_str(), repl.as_str(), all, span, a).map_err(Control::Error)?;
                Ok(Value::string(r.as_str(), a))
            })
        }
        "split" => {
            let Some((v, s)) = args.pos.as_slice().first() else {
                return Err(arity_err("str split", "expected <separator>", span, alloc));
            };
            let sep = require_string(v, "separator", *s, alloc).map_err(Control::Error)?;
            let Some(text) = input.as_str() else {
                return Err(type_err("`str split` expects a string", span, alloc));
            };
            let mut out = PVec::new(alloc);
            for part in text.split(sep.as_str()) {
                eval.charge(1, span)?;
                if out.len() >= crate::MAX_ITEMS {
                    return Err(Control::Error(budget_err(span, "too many string fields", alloc)));
                }
                out.push(Value::string(part, alloc));
            }
            Ok(Value::List(out))
        }
        "join" => {
            let sep = match args.pos.as_slice().first() {
                Some((v, s)) => require_string(v, "separator", *s, alloc).map_err(Control::Error)?,
                None => Scoped::new(String::new(), alloc),
            };
            let items = iter_to_pvec(eval, input, span)?;
            let mut out = Scoped::new(String::new(), alloc);
            let mut writer = BoundedWriter(&mut out);
            let too_large = |core::fmt::Error| Control::Error(budget_err(span, "joined string exceeds byte limit", alloc));
            for (i, element) in items.iter().enumerate() {
                eval.charge(1, span)?;
                if i > 0 {
                    writer.write_str(sep.as_str()).map_err(too_large)?;
                }
                element.format_cell(&mut writer).map_err(too_large)?;
            }
            Ok(Value::string(out.as_str(), alloc))
        }
        "upcase" => map_str_or_list(eval, input, span, |s, a| {
            let up = str_to_uppercase(s, a);
            Ok(Value::string(up.as_str(), a))
        }),
        "downcase" => map_str_or_list(eval, input, span, |s, a| {
            let dn = str_to_lowercase(s, a);
            Ok(Value::string(dn.as_str(), a))
        }),
        "contains" => {
            let Some((v, s)) = args.pos.as_slice().first() else {
                return Err(arity_err("str contains", "expected <substring>", span, alloc));
            };
            let ignore_case = args.has_flag("ignore-case", "i");
            let needle = require_string(v, "substring", *s, alloc).map_err(Control::Error)?;
            let needle_lc = if ignore_case { Some(str_to_lowercase(needle.as_str(), alloc)) } else { None };
            map_str_or_list(eval, input, span, |s, a| {
                let matched = if let Some(nlc) = &needle_lc {
                    str_to_lowercase(s, a).as_str().contains(nlc.as_str())
                } else {
                    s.contains(needle.as_str())
                };
                Ok(Value::Bool(matched))
            })
        }
        "starts-with" => {
            let Some((v, s)) = args.pos.as_slice().first() else {
                return Err(arity_err("str starts-with", "expected <prefix>", span, alloc));
            };
            let prefix = require_string(v, "prefix", *s, alloc).map_err(Control::Error)?;
            map_str_or_list(eval, input, span, |s, _| Ok(Value::Bool(s.starts_with(prefix.as_str()))))
        }
        "ends-with" => {
            let Some((v, s)) = args.pos.as_slice().first() else {
                return Err(arity_err("str ends-with", "expected <suffix>", span, alloc));
            };
            let suffix = require_string(v, "suffix", *s, alloc).map_err(Control::Error)?;
            map_str_or_list(eval, input, span, |s, _| Ok(Value::Bool(s.ends_with(suffix.as_str()))))
        }
        "length" => map_str_or_list(eval, input, span, |s, _| {
            Ok(Value::Int(i64::try_from(s.chars().count()).unwrap_or(i64::MAX)))
        }),
        "substring" => {
            let Some((arg, arg_span)) = args.pos.as_slice().first() else {
                return Err(arity_err("str substring", "expected range or <start> <end>", span, alloc));
            };
            let (start, end, inclusive) = match arg {
                Value::Range(r) => (r.start, r.end, r.inclusive),
                Value::Int(st) => {
                    let en = match args.pos.as_slice().get(1) {
                        Some((v, s)) => Some(require_int(v, "end", *s, alloc).map_err(Control::Error)?),
                        None => None,
                    };
                    (*st, en, false)
                }
                other @ (Value::Nothing | Value::Bool(_) | Value::Float(_) | Value::String(_)
                    | Value::Path { .. } | Value::Size(_) | Value::Duration(_) | Value::Date(_)
                    | Value::Binary(_) | Value::Output(_) | Value::List(_) | Value::Record(_)
                    | Value::Table(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
                    return Err(Control::Error(ShellError::formatted(
                        ErrorKind::Type, *arg_span,
                        format_args!("`str substring` expects a range or ints, got {}", other.type_name()),
                        alloc,
                    )));
                }
            };
            map_str_or_list(eval, input, span, |s, a| {
                let total = i64::try_from(s.chars().count()).unwrap_or(i64::MAX);
                let index = |n: i64| usize::try_from(n.clamp(0, total)).unwrap_or(s.len());
                let s_idx = index(if start < 0 { total.saturating_add(start) } else { start });
                let e_idx = match end {
                    None => index(total),
                    Some(e) => {
                        let norm = if e < 0 { total.saturating_add(e) } else { e };
                        let excl = if inclusive { norm.saturating_add(1) } else { norm };
                        index(excl)
                    }
                };
                if s_idx >= e_idx {
                    return Ok(Value::string("", a));
                }
                let start = s.char_indices().nth(s_idx).map_or(s.len(), |(i, _)| i);
                let end = s.char_indices().nth(e_idx).map_or(s.len(), |(i, _)| i);
                let part = s.get(start..end).ok_or_else(|| type_err("invalid substring boundary", span, a))?;
                Ok(Value::string(part, a))
            })
        }
        "index-of" => {
            let Some((v, s)) = args.pos.as_slice().first() else {
                return Err(arity_err("str index-of", "expected <substring>", span, alloc));
            };
            let needle = require_string(v, "substring", *s, alloc).map_err(Control::Error)?;
            map_str_or_list(eval, input, span, |s, _| {
                let idx = match s.find(needle.as_str()) {
                    Some(byte_pos) => {
                        let prefix = s.get(..byte_pos).ok_or_else(|| type_err("invalid match boundary", span, alloc))?;
                        i64::try_from(prefix.chars().count()).unwrap_or(i64::MAX)
                    }
                    None => -1,
                };
                Ok(Value::Int(idx))
            })
        }
        _ => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Undefined, span,
                format_args!("unknown `str` subcommand `{sub}`"),
                alloc,
            )))
        }
    }
}

fn builtin_lines<'a>(
    eval: &mut Evaluator<'a, '_>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let owned;
    let text = match &input {
        Value::String(s) | Value::Path { path: s, .. } => s.as_ref(),
        Value::Output(o) => {
            owned = o.try_stdout_string(span, alloc).map_err(Control::Error)?;
            owned.as_str()
        }
        Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
        | Value::Size(_) | Value::Duration(_) | Value::Date(_) | Value::Range(_)
        | Value::Binary(_) | Value::List(_) | Value::Record(_) | Value::Table(_)
        | Value::Closure(_) | Value::CellPath(_) | Value::Error(_) => return Err(type_err("`lines` expects a string or command output", span, alloc)),
    };
    let mut out = PVec::new(alloc);
    for line in text.lines() {
        eval.charge(1, span)?;
        if out.len() >= crate::MAX_ITEMS {
            return Err(Control::Error(budget_err(span, "too many string fields", alloc)));
        }
        out.push(Value::string(line, alloc));
    }
    Ok(Value::List(out))
}

fn builtin_split_row<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let Some((v, s)) = args.pos.as_slice().first() else {
        return Err(arity_err("split row", "expected <separator>", span, alloc));
    };
    let sep = require_string(v, "separator", *s, alloc).map_err(Control::Error)?;
    let owned;
    let text = match &input {
        Value::String(s) | Value::Path { path: s, .. } => s.as_ref(),
        Value::Output(o) => {
            owned = o.try_stdout_string(span, alloc).map_err(Control::Error)?;
            owned.as_str()
        }
        Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
        | Value::Size(_) | Value::Duration(_) | Value::Date(_) | Value::Range(_)
        | Value::Binary(_) | Value::List(_) | Value::Record(_) | Value::Table(_)
        | Value::Closure(_) | Value::CellPath(_) | Value::Error(_) => return Err(type_err("`split row` expects a string or command output", span, alloc)),
    };
    let mut out = PVec::new(alloc);
    for part in text.split(sep.as_str()) {
        eval.charge(1, span)?;
        if out.len() >= crate::MAX_ITEMS {
            return Err(Control::Error(budget_err(span, "too many string fields", alloc)));
        }
        out.push(Value::string(part, alloc));
    }
    Ok(Value::List(out))
}

fn builtin_split_column<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    let Some((v, s)) = args.pos.as_slice().first() else {
        return Err(arity_err("split column", "expected <separator> [col_names...]", span, alloc));
    };
    let sep = require_string(v, "separator", *s, alloc).map_err(Control::Error)?;
    if args.pos.as_slice().len().saturating_sub(1) > crate::MAX_ITEMS {
        return Err(Control::Error(budget_err(span, "too many column names", alloc)));
    }
    let mut custom_cols = Scoped::new(Vec::new(), alloc);
    for (cv, cs) in args.pos.as_slice().iter().skip(1) {
        let name = value_as_col_name(cv, *cs, alloc).map_err(Control::Error)?;
        eval.charge_bytes(name.as_str().len(), *cs)?;
        custom_cols.inner_mut().push(name);
    }

    let mut lines: Scoped<'a, Vec<Scoped<'a, String>>> = Scoped::new(Vec::new(), alloc);
    match &input {
        Value::String(text) => {
            for line in text.as_ref().lines() {
                eval.charge(1, span)?;
                if lines.as_slice().len() >= crate::MAX_ITEMS {
                    return Err(Control::Error(budget_err(span, "too many split rows", alloc)));
                }
                lines.inner_mut().push(Scoped::new(String::from_str(line), alloc));
            }
        }
        Value::List(items) => {
            for element in items.iter() {
                eval.charge(1, span)?;
                if lines.as_slice().len() >= crate::MAX_ITEMS {
                    return Err(Control::Error(budget_err(span, "too many split rows", alloc)));
                }
                lines.inner_mut().push(element.try_display_string(span, alloc).map_err(Control::Error)?);
            }
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Path { .. } | Value::Size(_) | Value::Duration(_) | Value::Date(_)
            | Value::Range(_) | Value::Binary(_) | Value::Output(_) | Value::Record(_)
            | Value::Table(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            return Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`split column` expects a string or list, got {}", other.type_name()),
                alloc,
            )));
        }
    }

    let mut split_rows: Scoped<'a, Vec<Scoped<'a, Vec<Value<'a>>>>> = Scoped::new(Vec::with_capacity(lines.as_slice().len().min(crate::MAX_ITEMS)), alloc);
    let mut max_cols = custom_cols.as_slice().len();
    // A single wide row forces every short row to be padded to that width.
    let width_limit = crate::MAX_ITEMS / lines.as_slice().len().max(1);
    if max_cols > width_limit {
        return Err(Control::Error(budget_err(span, "split table exceeds cell limit", alloc)));
    }
    for line in &lines {
        eval.charge(1, span)?;
        eval.charge_bytes(sep.as_str().len(), span)?;
        let mut row = Scoped::new(Vec::new(), alloc);
        for part in line.as_str().split(sep.as_str()) {
            if row.as_slice().len() >= width_limit {
                return Err(Control::Error(budget_err(span, "split table exceeds cell limit", alloc)));
            }
            row.inner_mut().push(Value::string(part, alloc));
        }
        if row.as_slice().len() > max_cols {
            max_cols = row.as_slice().len();
        }
        split_rows.inner_mut().push(row);
    }

    eval.charge_cells(max_cols, lines.as_slice().len(), span)?;
    let headers = column_headers(max_cols, custom_cols.as_slice());
    let mut table = Table::new(headers, alloc);
    for row in &split_rows {
        table.push_row_values(row.as_slice());
    }
    Ok(Value::Table(table))
}

enum ParseToken<'a> {
    Literal(Scoped<'a, String>),
    Capture,
}

fn compile_parse_template<'a>(
    template: &str,
    span: Span,
    alloc: Alloc<'a>,
) -> Result<(Scoped<'a, Vec<ParseToken<'a>>>, PVec<'a, ARc<'a, str>>), ShellError<'a>> {
    with alloc = alloc {
        let mut tokens = Scoped::new(Vec::new(), alloc);
        let mut cols = PVec::new(alloc);
        let mut lit = Scoped::new(String::new(), alloc);
        let mut chars = template.chars().peekable();

        while let Some(ch) = chars.next() {
            if ch == '{' {
                if chars.peek() == Some(&'{') {
                    chars.next();
                    lit.inner_mut().push('{');
                    continue;
                }
                if !lit.as_str().is_empty() {
                    tokens.inner_mut().push(ParseToken::Literal(lit));
                    lit = Scoped::new(String::new(), alloc);
                }
                let mut name = Scoped::new(String::new(), alloc);
                let mut closed = false;
                for c in chars.by_ref() {
                    if c == '}' {
                        closed = true;
                        break;
                    }
                    name.inner_mut().push(c);
                }
                if !closed || name.as_str().is_empty() {
                    return Err(ShellError::new(
                        ErrorKind::Format,
                        span,
                        "invalid `{field}` capture in `parse` template",
                        alloc,
                    ));
                }
                if cols.len() >= crate::MAX_ITEMS {
                    return Err(budget_err(span, "too many parse captures", alloc));
                }
                cols.push(Rc::from_str_in(name.as_str(), alloc));
                tokens.inner_mut().push(ParseToken::Capture);
            } else if ch == '}' && chars.peek() == Some(&'}') {
                chars.next();
                lit.inner_mut().push('}');
            } else {
                lit.inner_mut().push(ch);
            }
        }
        if !lit.as_str().is_empty() {
            tokens.inner_mut().push(ParseToken::Literal(lit));
        }
        Ok((tokens, cols))
    }
}

fn match_parse_line<'a>(
    line: &str,
    tokens: &[ParseToken<'a>],
    alloc: Alloc<'a>,
) -> Option<Scoped<'a, Vec<Value<'a>>>> {
    with alloc = alloc {
        let mut captures = Scoped::new(Vec::new(), alloc);
        let mut rest = line;
        for (i, token) in tokens.iter().enumerate() {
            match token {
                ParseToken::Literal(lit) => rest = rest.strip_prefix(lit.as_str())?,
                ParseToken::Capture => {
                    if let Some(ParseToken::Literal(next_lit)) = tokens.get(i + 1) {
                        let end = rest.find(next_lit.as_str())?;
                        captures.inner_mut().push(Value::string(rest.get(..end)?, alloc));
                        rest = rest.get(end..)?;
                    } else {
                        captures.inner_mut().push(Value::string(rest, alloc));
                        rest = "";
                    }
                }
            }
        }
        if rest.is_empty() {
            Some(captures)
        } else {
            None
        }
    }
}

fn builtin_parse<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let Some((v, s)) = args.pos.as_slice().first() else {
        return Err(arity_err("parse", "expected template pattern like \"{a} {b}\"", span, alloc));
    };
    let pattern = require_string(v, "template", *s, alloc).map_err(Control::Error)?;
    let (tokens, cols) = compile_parse_template(pattern.as_str(), *s, alloc).map_err(Control::Error)?;
    // Count failed matches too. They may allocate all but the final capture.
    let width = cols.len().max(1);
    let mut attempts = crate::MAX_ITEMS / width;
    let mut table = Table::new(cols, alloc);

    match input {
        Value::String(text) => {
            for line in text.as_ref().lines() {
                eval.charge(1, span)?;
                eval.charge_cells(width, 1, span)?;
                eval.charge_bytes(pattern.as_str().len(), span)?;
                attempts = attempts.checked_sub(1).ok_or_else(|| {
                    Control::Error(budget_err(span, "parse exceeds capture limit", alloc))
                })?;
                if let Some(row) = match_parse_line(line, tokens.as_slice(), alloc) {
                    table.push_row_values(row.as_slice());
                }
            }
            Ok(Value::Table(table))
        }
        Value::List(items) => {
            for element in items.iter() {
                eval.charge(1, span)?;
                let line = element.try_display_string(span, alloc).map_err(Control::Error)?;
                eval.charge_cells(width, 1, span)?;
                eval.charge_bytes(pattern.as_str().len(), span)?;
                attempts = attempts.checked_sub(1).ok_or_else(|| {
                    Control::Error(budget_err(span, "parse exceeds capture limit", alloc))
                })?;
                if let Some(row) = match_parse_line(line.as_str(), tokens.as_slice(), alloc) {
                    table.push_row_values(row.as_slice());
                }
            }
            Ok(Value::Table(table))
        }
        other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Path { .. } | Value::Size(_) | Value::Duration(_) | Value::Date(_)
            | Value::Range(_) | Value::Binary(_) | Value::Output(_) | Value::Record(_)
            | Value::Table(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Type, span,
                format_args!("`parse` expects a string or list of strings, got {}", other.type_name()),
                alloc,
            )))
        }
    }
}

// =============================================================================
// 5. Conversions & Formats
// =============================================================================

fn parse_int_str(s: &str) -> Option<i64> {
    let t = s.trim();
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        i64::from_str_radix(hex, 16).ok()
    } else if let Some(bin) = t.strip_prefix("0b").or_else(|| t.strip_prefix("0B")) {
        i64::from_str_radix(bin, 2).ok()
    } else if let Some(oct) = t.strip_prefix("0o").or_else(|| t.strip_prefix("0O")) {
        i64::from_str_radix(oct, 8).ok()
    } else {
        t.parse::<i64>().ok()
    }
}

/// Truncate finite binary64 values toward zero, rejecting out-of-range magnitudes.
pub(crate) fn checked_integer(n: f64) -> Option<i64> {
    let bits = n.to_bits();
    let exponent = (bits >> 52) & 0x7ff;
    if exponent < 1023 {
        return Some(0);
    }
    if exponent > 1023 + 63 {
        return None;
    }
    let mantissa = (bits & ((1 << 52) - 1)) | (1 << 52);
    let magnitude = (i128::from(mantissa) << (exponent - 1023)) >> 52;
    i64::try_from(if n.is_sign_negative() { -magnitude } else { magnitude }).ok()
}

pub(crate) fn integer_result<'a>(n: f64, span: Span, alloc: Alloc<'a>) -> Result<i64, Control<'a>> {
    checked_integer(n).ok_or_else(|| {
        Control::Error(ShellError::new(ErrorKind::Overflow, span, "value outside integer range", alloc))
    })
}

fn scaled_integer(text: &str, mult: i64) -> Option<i64> {
    let magnitude = text.strip_prefix('-').or_else(|| text.strip_prefix('+')).unwrap_or(text);
    let Some((whole, fraction)) = magnitude.split_once('.') else {
        return text.parse::<i64>().ok()?.checked_mul(mult);
    };
    if (whole.is_empty() && fraction.is_empty()) || !whole.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let units = if whole.is_empty() { 0 } else { whole.parse::<i128>().ok()? };
    // Multiply from the least significant digit, retaining the tenths digit
    // for ties away from zero. No precision loss near either i64 boundary.
    let scale = i128::from(mult);
    let mut tenths = 0i128;
    for digit in fraction.bytes().rev() {
        if !digit.is_ascii_digit() {
            return None;
        }
        tenths = i128::from(digit - b'0') * scale + tenths / 10;
    }
    let scaled = units.checked_mul(scale)?.checked_add((tenths + 5) / 10)?;
    i64::try_from(if text.starts_with('-') { -scaled } else { scaled }).ok()
}

fn parse_size_str<'a>(s: &str, alloc: Alloc<'a>) -> Option<Bytes> {
    let t = s.trim();
    let split_at = t
        .find(|c: char| !c.is_ascii_digit() && c != '.' && c != '-' && c != '+')
        .unwrap_or(t.len());
    let num_str = t.get(..split_at)?.trim();
    let unit = str_to_lowercase(t.get(split_at..)?.trim(), alloc);
    let mult: i64 = match unit.as_str() {
        "" | "b" => 1,
        "kb" => 1_000,
        "mb" => 1_000_000,
        "gb" => 1_000_000_000,
        "tb" => 1_000_000_000_000,
        "kib" => 1_024,
        "mib" => 1_048_576,
        "gib" => 1_073_741_824,
        "tib" => 1_099_511_627_776,
        _ => return None,
    };
    scaled_integer(num_str, mult).map(Bytes)
}

fn parse_duration_str<'a>(s: &str, alloc: Alloc<'a>) -> Option<Nanos> {
    let t = s.trim();
    let split_at = t
        .find(|c: char| !c.is_ascii_digit() && c != '.' && c != '-' && c != '+')
        .unwrap_or(t.len());
    let num_str = t.get(..split_at)?.trim();
    let unit = str_to_lowercase(t.get(split_at..)?.trim(), alloc);
    let mult: i64 = match unit.as_str() {
        "ns" => 1,
        "us" | "µs" => 1_000,
        "ms" => 1_000_000,
        "s" | "sec" | "secs" => 1_000_000_000,
        "m" | "min" | "mins" => 60_000_000_000,
        "h" | "hr" | "hrs" => 3_600_000_000_000,
        "d" | "day" | "days" => 86_400_000_000_000,
        "wk" | "wks" => 604_800_000_000_000,
        _ => return None,
    };
    scaled_integer(num_str, mult).map(Nanos)
}

fn days_from_civil(year: i64, month: u32, day: u32) -> i64 {
    let y = if month <= 2 { year - 1 } else { year };
    let era = if y >= 0 { y } else { y - 399 } / 400;
    let yoe = y - era * 400;
    let m = i64::from(month);
    let doy = (153 * (if m > 2 { m - 3 } else { m + 9 }) + 2) / 5 + i64::from(day) - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + doe - 719_468
}

fn parse_iso_datetime(s: &str) -> Option<DateTime> {
    let t = s.trim();
    // Fixed-width ISO fields are ASCII. Validate before slicing any byte offsets.
    if t.len() < 10 || !t.is_ascii() {
        return None;
    }
    let b = t.as_bytes();
    if *b.get(4)? != b'-' || *b.get(7)? != b'-' {
        return None;
    }
    let digits = |field: &str| {
        if field.bytes().all(|c| c.is_ascii_digit()) {
            field.parse::<u32>().ok()
        } else {
            None
        }
    };
    let year = i64::from(digits(t.get(..4)?)?);
    let month = digits(t.get(5..7)?)?;
    let day = digits(t.get(8..10)?)?;
    let leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
    let last_day = match month {
        2 => if leap { 29 } else { 28 },
        4 | 6 | 9 | 11 => 30,
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        _ => return None,
    };
    if day == 0 || day > last_day {
        return None;
    }
    let mut hour = 0i64;
    let mut minute = 0i64;
    let mut second = 0i64;
    let mut offset_secs = 0i32;
    let mut nanos = 0i64;
    if t.len() > 10 {
        if t.len() < 19 || !matches!(*b.get(10)?, b'T' | b't' | b' ') || *b.get(13)? != b':' || *b.get(16)? != b':' {
            return None;
        }
        hour = i64::from(digits(t.get(11..13)?)?);
        minute = i64::from(digits(t.get(14..16)?)?);
        second = i64::from(digits(t.get(17..19)?)?);
        if hour > 23 || minute > 59 || second > 59 {
            return None;
        }
        let mut rest = t.get(19..)?;
        if let Some(frac) = rest.strip_prefix('.') {
            let n = frac.bytes().take_while(|c| c.is_ascii_digit()).count();
            if n == 0 || n > 9 {
                return None;
            }
            nanos = i64::from(digits(frac.get(..n)?)?);
            for _ in n..9 {
                nanos *= 10;
            }
            rest = frac.get(n..)?;
        }
        if !matches!(rest, "" | "Z" | "z") {
            if rest.len() != 6 || *rest.as_bytes().get(3)? != b':' || !matches!(*rest.as_bytes().first()?, b'+' | b'-') {
                return None;
            }
            let sign = if rest.starts_with('-') { -1 } else { 1 };
            let oh = i32::try_from(digits(rest.get(1..3)?)?).ok()?;
            let om = i32::try_from(digits(rest.get(4..6)?)?).ok()?;
            if oh > 23 || om > 59 {
                return None;
            }
            offset_secs = sign * (oh * 3600 + om * 60);
        }
    }
    let days = days_from_civil(year, month, day);
    let local_secs = days * 86_400 + hour * 3600 + minute * 60 + second;
    let utc_secs = local_secs - i64::from(offset_secs);
    let total = i128::from(utc_secs) * 1_000_000_000 + i128::from(nanos);
    Some(DateTime { utc_ns: i64::try_from(total).ok()?, offset_secs })
}

fn convert_into_scalar<'a>(
    sub: &str,
    v: &Value<'a>,
    span: Span,
    alloc: Alloc<'a>,
) -> Result<Value<'a>, Control<'a>> {
    match sub {
        "int" => match v {
            Value::Int(n) => Ok(Value::Int(*n)),
            Value::Float(f) => integer_result(f64_trunc(*f), span, alloc).map(Value::Int),
            Value::Bool(b) => Ok(Value::Int(i64::from(*b))),
            Value::Size(Bytes(n)) => Ok(Value::Int(*n)),
            Value::Duration(Nanos(n)) => Ok(Value::Int(*n)),
            Value::Date(dt) => Ok(Value::Int(dt.utc_ns)),
            Value::String(s) => parse_int_str(s.as_ref()).map(Value::Int).ok_or_else(|| {
                Control::Error(ShellError::new(
                    ErrorKind::Format,
                    span,
                    "cannot parse string as int",
                    alloc,
                ))
            }),
            other @ (Value::Nothing | Value::Path { .. } | Value::Range(_) | Value::Binary(_)
                | Value::Output(_) | Value::List(_) | Value::Record(_) | Value::Table(_)
                | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
                Err(Control::Error(ShellError::formatted(
                    ErrorKind::Type, span,
                    format_args!("cannot convert {} into int", other.type_name()),
                    alloc,
                )))
            }
        },
        "float" => match v {
            Value::Float(f) => Ok(Value::Float(*f)),
            Value::Int(n) => Ok(Value::Float(crate::int_float(*n))),
            Value::String(s) => s.as_ref().trim().parse::<f64>().map(Value::Float).map_err(|error| {
                Control::Error(ShellError::formatted(
                    ErrorKind::Format, span,
                    format_args!("cannot parse string as float: {error}"),
                    alloc,
                ))
            }),
            other @ (Value::Nothing | Value::Bool(_) | Value::Path { .. } | Value::Size(_)
                | Value::Duration(_) | Value::Date(_) | Value::Range(_) | Value::Binary(_)
                | Value::Output(_) | Value::List(_) | Value::Record(_) | Value::Table(_)
                | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
                Err(Control::Error(ShellError::formatted(
                    ErrorKind::Type, span,
                    format_args!("cannot convert {} into float", other.type_name()),
                    alloc,
                )))
            }
        },
        "string" => match v {
            Value::String(s) => Ok(Value::String(s.share())),
            Value::Binary(b) => decode_utf8(b.as_ref(), "binary", span, alloc)
                .map(|s| Value::string(s, alloc))
                .map_err(Control::Error),
            other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                | Value::Path { .. } | Value::Size(_) | Value::Duration(_) | Value::Date(_)
                | Value::Range(_) | Value::Output(_) | Value::List(_) | Value::Record(_)
                | Value::Table(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
                let s = other.try_display_string(span, alloc).map_err(Control::Error)?;
                Ok(Value::string(s.as_str(), alloc))
            }
        },
        "size" | "filesize" => match v {
            Value::Size(b) => Ok(Value::Size(*b)),
            Value::Int(n) => Ok(Value::Size(Bytes(*n))),
            Value::Float(f) => Ok(Value::Size(Bytes(integer_result(f64_round(*f), span, alloc)?))),
            Value::String(s) => parse_size_str(s.as_ref(), alloc).map(Value::Size).ok_or_else(|| {
                Control::Error(ShellError::new(
                    ErrorKind::Format,
                    span,
                    "cannot parse string as size",
                    alloc,
                ))
            }),
            other @ (Value::Nothing | Value::Bool(_) | Value::Path { .. } | Value::Duration(_)
                | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
                | Value::List(_) | Value::Record(_) | Value::Table(_) | Value::Closure(_)
                | Value::CellPath(_) | Value::Error(_)) => {
                Err(Control::Error(ShellError::formatted(
                    ErrorKind::Type, span,
                    format_args!("cannot convert {} into size", other.type_name()),
                    alloc,
                )))
            }
        },
        "duration" => match v {
            Value::Duration(d) => Ok(Value::Duration(*d)),
            Value::Int(n) => Ok(Value::Duration(Nanos(*n))),
            Value::String(s) => {
                parse_duration_str(s.as_ref(), alloc).map(Value::Duration).ok_or_else(|| {
                    Control::Error(ShellError::new(
                        ErrorKind::Format,
                        span,
                        "cannot parse string as duration",
                        alloc,
                    ))
                })
            }
            other @ (Value::Nothing | Value::Bool(_) | Value::Float(_) | Value::Path { .. }
                | Value::Size(_) | Value::Date(_) | Value::Range(_) | Value::Binary(_)
                | Value::Output(_) | Value::List(_) | Value::Record(_) | Value::Table(_)
                | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
                Err(Control::Error(ShellError::formatted(
                    ErrorKind::Type, span,
                    format_args!("cannot convert {} into duration", other.type_name()),
                    alloc,
                )))
            }
        },
        "bool" => match v {
            Value::Bool(b) => Ok(Value::Bool(*b)),
            Value::Int(n) => Ok(Value::Bool(*n != 0)),
            Value::Float(f) => Ok(Value::Bool(*f != 0.0 && !f.is_nan())),
            Value::String(s) => match str_to_lowercase(s.as_ref().trim(), alloc).as_str() {
                "true" | "1" | "yes" => Ok(Value::Bool(true)),
                "false" | "0" | "no" => Ok(Value::Bool(false)),
                _ => Err(Control::Error(ShellError::new(
                    ErrorKind::Format,
                    span,
                    "cannot parse string as bool",
                    alloc,
                ))),
            },
            other @ (Value::Nothing | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
                | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
                | Value::List(_) | Value::Record(_) | Value::Table(_) | Value::Closure(_)
                | Value::CellPath(_) | Value::Error(_)) => {
                Err(Control::Error(ShellError::formatted(
                    ErrorKind::Type, span,
                    format_args!("cannot convert {} into bool", other.type_name()),
                    alloc,
                )))
            }
        },
        "binary" => match v {
            Value::Binary(b) => Ok(Value::Binary(b.share())),
            Value::String(s) => Ok(Value::binary(s.as_bytes(), alloc)),
            Value::Int(n) => Ok(Value::binary(&n.to_le_bytes(), alloc)),
            other @ (Value::Nothing | Value::Bool(_) | Value::Float(_) | Value::Path { .. }
                | Value::Size(_) | Value::Duration(_) | Value::Date(_) | Value::Range(_)
                | Value::Output(_) | Value::List(_) | Value::Record(_) | Value::Table(_)
                | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
                Err(Control::Error(ShellError::formatted(
                    ErrorKind::Type, span,
                    format_args!("cannot convert {} into binary", other.type_name()),
                    alloc,
                )))
            }
        },
        "datetime" | "date" => match v {
            Value::Date(dt) => Ok(Value::Date(*dt)),
            Value::Int(n) => Ok(Value::Date(DateTime { utc_ns: *n, offset_secs: 0 })),
            Value::String(s) => parse_iso_datetime(s.as_ref()).map(Value::Date).ok_or_else(|| {
                Control::Error(ShellError::new(
                    ErrorKind::Format,
                    span,
                    "cannot parse string as ISO-8601 datetime",
                    alloc,
                ))
            }),
            other @ (Value::Nothing | Value::Bool(_) | Value::Float(_) | Value::Path { .. }
                | Value::Size(_) | Value::Duration(_) | Value::Range(_) | Value::Binary(_)
                | Value::Output(_) | Value::List(_) | Value::Record(_) | Value::Table(_)
                | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
                Err(Control::Error(ShellError::formatted(
                    ErrorKind::Type, span,
                    format_args!("cannot convert {} into datetime", other.type_name()),
                    alloc,
                )))
            }
        },
        _ => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Undefined, span,
                format_args!("unknown `into` target `{sub}`"),
                alloc,
            )))
        }
    }
}

fn builtin_into<'a>(
    eval: &mut Evaluator<'a, '_>,
    sub: &str,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    if let Value::List(items) = input {
        let mut out = PVec::new(alloc);
        for element in items.iter() {
            eval.charge(1, span)?;
            out.push(convert_into_scalar(sub, element, span, alloc)?);
        }
        return Ok(Value::List(out));
    }
    convert_into_scalar(sub, &input, span, alloc)
}

fn builtin_to<'a>(
    eval: &Evaluator<'a, '_>,
    sub: &str,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    match sub {
        "json" => {
            let raw = args.has_flag("raw", "r");
            let s = to_json_string(&input, raw, span, alloc).map_err(Control::Error)?;
            Ok(Value::string(s.as_str(), alloc))
        }
        "csv" => {
            let s = to_csv_string(&input, span, alloc).map_err(Control::Error)?;
            Ok(Value::string(s.as_str(), alloc))
        }
        "toml" => {
            let s = to_toml_string(&input, span, alloc).map_err(Control::Error)?;
            Ok(Value::string(s.as_str(), alloc))
        }
        "text" => {
            let s = to_text_string(&input, span, alloc).map_err(Control::Error)?;
            Ok(Value::string(s.as_str(), alloc))
        }
        _ => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Undefined, span,
                format_args!("unknown `to` format `{sub}`"),
                alloc,
            )))
        }
    }
}

fn builtin_from<'a>(
    eval: &mut Evaluator<'a, '_>,
    sub: &str,
    mut args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    match sub {
        "json" => match &input {
            Value::String(s) => from_json_bytes(s.as_bytes(), span, alloc).map_err(Control::Error),
            Value::Binary(b) => from_json_bytes(b.as_ref(), span, alloc).map_err(Control::Error),
            Value::Output(o) => {
                let raw = o.stdout_bytes(alloc);
                from_json_bytes(raw.as_slice(), span, alloc).map_err(Control::Error)
            }
            other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                | Value::Path { .. } | Value::Size(_) | Value::Duration(_) | Value::Date(_)
                | Value::Range(_) | Value::List(_) | Value::Record(_) | Value::Table(_)
                | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
                Err(Control::Error(ShellError::formatted(
                    ErrorKind::Type, span,
                    format_args!("`from json` expects string or binary, got {}", other.type_name()),
                    alloc,
                )))
            }
        },
        "toml" => {
            let owned_out;
            let text = match &input {
                Value::String(s) => s.as_ref(),
                Value::Binary(b) => decode_utf8(b.as_ref(), "TOML input", span, alloc).map_err(Control::Error)?,
                Value::Output(o) => {
                    owned_out = o.try_stdout_string(span, alloc).map_err(Control::Error)?;
                    owned_out.as_str()
                }
                other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                    | Value::Path { .. } | Value::Size(_) | Value::Duration(_) | Value::Date(_)
                    | Value::Range(_) | Value::List(_) | Value::Record(_) | Value::Table(_)
                    | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
                    return Err(Control::Error(ShellError::formatted(
                        ErrorKind::Type, span,
                        format_args!("`from toml` expects string or binary, got {}", other.type_name()),
                        alloc,
                    )));
                }
            };
            from_toml_str(text, span, alloc).map_err(Control::Error)
        }
        "csv" => {
            let no_headers = args.has_flag("noheaders", "n");
            let sep = match args.take_flag_value("separator", "s") {
                Some(v) => {
                    let s = require_string(&v, "--separator", span, alloc).map_err(Control::Error)?;
                    let mut chars = s.as_str().chars();
                    let Some(ch) = chars.next() else {
                        return Err(type_err("empty CSV separator", span, alloc));
                    };
                    if chars.next().is_some() || matches!(ch, '"' | '\r' | '\n' | '\0') {
                        return Err(type_err("expected one CSV separator other than quote, CR, LF or NUL", span, alloc));
                    }
                    ch
                }
                None if args.has_flag("separator", "s") => {
                    return Err(type_err("missing CSV separator", span, alloc));
                }
                None => ',',
            };
            let owned_out;
            let text = match &input {
                Value::String(s) => s.as_ref(),
                Value::Binary(b) => decode_utf8(b.as_ref(), "CSV input", span, alloc).map_err(Control::Error)?,
                Value::Output(o) => {
                    owned_out = o.try_stdout_string(span, alloc).map_err(Control::Error)?;
                    owned_out.as_str()
                }
                other @ (Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
                    | Value::Path { .. } | Value::Size(_) | Value::Duration(_) | Value::Date(_)
                    | Value::Range(_) | Value::List(_) | Value::Record(_) | Value::Table(_)
                    | Value::Closure(_) | Value::CellPath(_) | Value::Error(_)) => {
                    return Err(Control::Error(ShellError::formatted(
                        ErrorKind::Type, span,
                        format_args!("`from csv` expects string or binary, got {}", other.type_name()),
                        alloc,
                    )));
                }
            };
            Ok(Value::Table(parse_csv(text, no_headers, sep, span, alloc).map_err(Control::Error)?))
        }
        "lines" => builtin_lines(eval, input, span),
        _ => {
            Err(Control::Error(ShellError::formatted(
                ErrorKind::Undefined, span,
                format_args!("unknown `from` format `{sub}`"),
                alloc,
            )))
        }
    }
}

// =============================================================================
// 6. Core / Meta / Session Builtins
// =============================================================================

fn builtin_top<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    let input = if matches!(input, Value::Nothing) {
        previous_output(eval, span)?.unwrap_or(Value::Nothing)
    } else {
        input
    };
    let (limit, col_arg): (usize, Option<(&Value<'a>, Span)>) = match args.pos.as_slice() {
        [] => (10, None),
        [(Value::Int(n), _)] => (collection_limit(*n), None),
        [(Value::Int(n), _), (col, cspan), ..] => (collection_limit(*n), Some((col, *cspan))),
        [(col, cspan), ..] => (10, Some((col, *cspan))),
    };

    match input {
        Value::Table(t) => {
            let n = t.nrows();
            if n > crate::MAX_ITEMS {
                return Err(Control::Error(budget_err(span, "too many rows to sort", alloc)));
            }
            let mut rows_ord: Scoped<'a, Vec<usize>> = Scoped::new(Vec::with_capacity(n.min(crate::MAX_ITEMS)), alloc);
            for r in 0..n {
                rows_ord.inner_mut().push(r);
            }
            let mut sort_col = None;
            if let Some((col_v, cspan)) = col_arg {
                let cname = value_as_col_name(col_v, cspan, alloc).map_err(Control::Error)?;
                let Some(ci) = t.col_index(cname.as_str()) else {
                    return Err(Control::Error(ShellError::formatted(
                        ErrorKind::MissingColumn, cspan,
                        format_args!("table has no column `{}`", cname.as_str()),
                        alloc,
                    )));
                };
                let Some(column) = t.cols.get(ci) else {
                    return Err(type_err("missing table column", span, alloc));
                };
                if column.len() != n {
                    return Err(type_err("inconsistent table column length", span, alloc));
                }
                sort_col = Some(ci);
                rows_ord.as_mut_slice().sort_unstable_by(|&a, &b| {
                    let missing = Value::Nothing;
                    let va = column.get(a).unwrap_or(&missing);
                    let vb = column.get(b).unwrap_or(&missing);
                    compare_values_for_sort(va, vb, false, alloc)
                        .reverse()
                        .then_with(|| a.cmp(&b))
                });
            }
            let mut out = t.empty_like();
            out.initial_sort = sort_col.map(|ci| (ci, true));
            for &r in rows_ord.as_slice().iter().take(limit) {
                eval.charge(1, span)?;
                out.try_push_record(&t.require_row(r, span).map_err(Control::Error)?, span).map_err(Control::Error)?;
            }
            Ok(Value::Table(out))
        }
        Value::List(items) => {
            let n = items.len();
            if n > crate::MAX_ITEMS {
                return Err(Control::Error(budget_err(span, "too many items to sort", alloc)));
            }
            let mut keyed: Scoped<'a, Vec<(usize, Value<'a>)>> = Scoped::new(Vec::with_capacity(n.min(crate::MAX_ITEMS)), alloc);
            for (i, element) in items.iter().enumerate() {
                eval.charge(1, span)?;
                keyed.inner_mut().push((i, element.share()));
            }
            keyed.as_mut_slice().sort_unstable_by(|(ia, a), (ib, b)| {
                compare_values_for_sort(a, b, false, alloc)
                    .reverse()
                    .then_with(|| ia.cmp(ib))
            });
            let mut out = PVec::new(alloc);
            for (_, value) in keyed.as_slice().iter().take(limit) {
                out.push(value.share());
            }
            Ok(Value::List(out))
        }
        Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
        | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
        | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
        | Value::Record(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_) => Err(type_err("`top` expects a table or list", span, alloc)),
    }
}

fn builtin_freq<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    let input = if matches!(input, Value::Nothing) {
        previous_output(eval, span)?.unwrap_or(Value::Nothing)
    } else {
        input
    };
    let series: PVec<'a, Value<'a>> = match input {
        Value::List(items) => items,
        Value::Table(t) => {
            let Some((col_v, cspan)) = args.pos.as_slice().first() else {
                return Err(arity_err("freq", "expected column name for table (e.g. `freq version`)", span, alloc));
            };
            let cname = value_as_col_name(col_v, *cspan, alloc).map_err(Control::Error)?;
            let Some(ci) = t.col_index(cname.as_str()) else {
                return Err(Control::Error(ShellError::formatted(
                    ErrorKind::MissingColumn, *cspan,
                    format_args!("table has no column `{}`", cname.as_str()),
                    alloc,
                )));
            };
            t.cols.get(ci).ok_or_else(|| type_err("missing table column", span, alloc))?.share()
        }
        Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
        | Value::String(_) | Value::Path { .. } | Value::Size(_) | Value::Duration(_)
        | Value::Date(_) | Value::Range(_) | Value::Binary(_) | Value::Output(_)
        | Value::Record(_) | Value::Closure(_) | Value::CellPath(_) | Value::Error(_) => return Err(type_err("`freq` expects a list or table", span, alloc)),
    };

    let total = series.len();
    let entries = count_values(eval, &Value::List(series), span)?;
    let mut counts = Scoped::new(Vec::new(), alloc);
    for (index, entry) in entries.as_slice().iter().enumerate() {
        let mut label = Scoped::new(String::new(), alloc);
        entry.value.format_cell(&mut BoundedWriter(&mut label)).map_err(|core::fmt::Error| {
            Control::Error(budget_err(span, "frequency label exceeds byte limit", alloc))
        })?;
        counts.inner_mut().push((index, label, entry.count));
    }
    // Display text only breaks frequency ties. Distinct values can render identically.
    counts.as_mut_slice().sort_unstable_by(|a, b| {
        b.2.cmp(&a.2).then_with(|| a.1.as_str().cmp(b.1.as_str())).then_with(|| a.0.cmp(&b.0))
    });

    eval.charge_cells(3, counts.as_slice().len(), span)?;
    let mut cols = PVec::new(alloc);
    cols.push(Rc::from_str_in("value", alloc));
    cols.push(Rc::from_str_in("count", alloc));
    cols.push(Rc::from_str_in("pct", alloc));
    let mut table = Table::new(cols, alloc);
    table.set_col_display("pct", crate::value::ColDisplay::Percent);
    table.initial_sort = Some((1, true));
    let denom = crate::len_float(total.max(1));
    for (index, _, cnt) in &counts {
        let pct = (crate::int_float(*cnt) * 100.0) / denom;
        let entry = entries.as_slice().get(*index).ok_or_else(|| list_index_err(span, alloc))?;
        let row = [entry.value.share(), Value::Int(*cnt), Value::Float(pct)];
        table.push_row_values(&row);
    }
    Ok(Value::Table(table))
}

fn builtin_find<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    let Some((qv, qspan)) = args.pos.as_slice().first() else {
        return Err(arity_err("find", "expected search query string", span, alloc));
    };
    let needle_raw = require_string(qv, "query", *qspan, alloc).map_err(Control::Error)?;
    let needle_lower = str_to_lowercase(needle_raw.as_str(), alloc);
    let contains_ci = |hay: &str, needle: &str, alloc: Alloc<'a>| -> bool {
        needle.is_empty() || str_to_lowercase(hay, alloc).as_str().contains(needle)
    };
    let input = if matches!(input, Value::Nothing) {
        previous_output(eval, span)?.unwrap_or(Value::Nothing)
    } else {
        input
    };
    let mut cell_buf = Scoped::new(String::new(), alloc);
    let too_large = |core::fmt::Error| Control::Error(budget_err(span, "search cell exceeds byte limit", alloc));
    match input {
        Value::Table(t) => {
            let mut out = t.empty_like();
            for r in 0..t.nrows() {
                eval.charge(1, span)?;
                let mut matched = false;
                for c in 0..t.ncols() {
                    cell_buf.inner_mut().clear();
                    if let Some(v) = t.cell(r, c) {
                        v.format_cell(&mut BoundedWriter(&mut cell_buf)).map_err(too_large)?;
                        if contains_ci(cell_buf.as_str(), needle_lower.as_str(), alloc) {
                            matched = true;
                            break;
                        }
                    }
                }
                if matched {
                    out.try_push_record(&t.require_row(r, span).map_err(Control::Error)?, span).map_err(Control::Error)?;
                }
            }
            Ok(Value::Table(out))
        }
        Value::List(items) => {
            let mut out = PVec::new(alloc);
            for v in items.iter() {
                eval.charge(1, span)?;
                cell_buf.inner_mut().clear();
                v.format_cell(&mut BoundedWriter(&mut cell_buf)).map_err(too_large)?;
                if contains_ci(cell_buf.as_str(), needle_lower.as_str(), alloc) {
                    out.push(v.share());
                }
            }
            Ok(Value::List(out))
        }
        Value::Record(r) => {
            let mut out = Record::new(alloc);
            for (k, v) in r.iter() {
                eval.charge(1, span)?;
                cell_buf.inner_mut().clear();
                v.format_cell(&mut BoundedWriter(&mut cell_buf)).map_err(too_large)?;
                if contains_ci(k, needle_lower.as_str(), alloc)
                    || contains_ci(cell_buf.as_str(), needle_lower.as_str(), alloc)
                {
                    out.insert(Rc::from_str_in(k, alloc), v.share());
                }
            }
            Ok(Value::Record(out))
        }
        Value::String(s) => {
            let mut out = PVec::new(alloc);
            for line in s.as_ref().lines() {
                eval.charge(1, span)?;
                if contains_ci(line, needle_lower.as_str(), alloc) {
                    if out.len() >= crate::MAX_ITEMS {
                        return Err(Control::Error(budget_err(span, "too many string fields", alloc)));
                    }
                    out.push(Value::string(line, alloc));
                }
            }
            Ok(Value::List(out))
        }
        Value::Nothing | Value::Bool(_) | Value::Int(_) | Value::Float(_)
        | Value::Path { .. } | Value::Size(_) | Value::Duration(_) | Value::Date(_)
        | Value::Range(_) | Value::Binary(_) | Value::Output(_) | Value::Closure(_)
        | Value::CellPath(_) | Value::Error(_) => Err(type_err("`find` expects a table, list, record, or string", span, alloc)),
    }
}

fn builtin_schema<'a>(
    eval: &Evaluator<'a, '_>,
    args: &EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let target = if let Some((first, _)) = args.pos.as_slice().first() {
        first.share()
    } else if !matches!(input, Value::Nothing) {
        input
    } else if let Some(value) = previous_output(eval, span)? {
        value
    } else {
        return Err(Control::Error(ShellError::new(
            ErrorKind::Undefined,
            span,
            "no pipeline input, argument, or previous output (`$_`) to inspect with `schema`",
            alloc,
        )));
    };
    Ok(crate::schema::infer_schema_value(&target, alloc))
}

fn builtin_echo<'a>(eval: &Evaluator<'a, '_>, args: EvalArgs<'a>) -> Value<'a> {
    let alloc = eval.alloc();
    match args.pos.as_slice() {
        [] => Value::Nothing,
        [(value, _)] => value.share(),
        [_, _, ..] => {
            let mut list = PVec::new(alloc);
            for (v, _) in &args.pos {
                list.push(v.share());
            }
            Value::List(list)
        }
    }
}

fn builtin_print<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    eval.emit_stream(|| {
        let mut text = Scoped::new(String::new(), alloc);
        let mut out = BoundedWriter(&mut text);
        let too_large = |core::fmt::Error| {
            Control::Error(budget_err(span, "print output exceeds byte limit", alloc))
        };
        if args.pos.as_slice().is_empty() {
            input.format_cell(&mut out).map_err(too_large)?;
        } else {
            for (i, (value, _)) in args.pos.as_slice().iter().enumerate() {
                if i > 0 {
                    out.write_char(' ').map_err(too_large)?;
                }
                value.format_cell(&mut out).map_err(too_large)?;
            }
        }
        Ok(StreamChunk::Text { text, newline: !args.has_flag("no-newline", "n") })
    })?;
    Ok(Value::Nothing)
}

fn builtin_do<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    input: Value<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    let Some((cval, cspan)) = args.pos.as_slice().first() else {
        return Err(arity_err("do", "expected a closure", span, alloc));
    };
    let closure = require_closure(cval, "do", *cspan, alloc).map_err(Control::Error)?;
    if args.pos.as_slice().len().saturating_sub(1) > crate::MAX_ITEMS {
        return Err(Control::Error(budget_err(span, "too many closure arguments", alloc)));
    }
    let mut call_args = Vec::with_capacity(args.pos.as_slice().len().saturating_sub(1).min(crate::MAX_ITEMS));
    for (v, _) in args.pos.as_slice().iter().skip(1) {
        call_args.push(v.share());
    }
    let result = eval.invoke_closure(&closure, call_args.as_slice(), input, span);
    call_args.free();
    result
}

fn builtin_help<'a>(
    eval: &Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> using alloc: Alloc<'a> {
    if args.pos.as_slice().is_empty() {
        let mut table = Table::from_col_names(&["command", "signature", "summary"], alloc);
        for spec in BUILTIN_SPECS {
            let row = [
                Value::string(spec.name, alloc),
                Value::string(spec.signature, alloc),
                Value::string(spec.summary, alloc),
            ];
            table.push_row_values(&row);
        }
        return Ok(Value::Table(table));
    }

    let mut name = Scoped::new(String::new(), alloc);
    let mut writer = BoundedWriter(&mut name);
    let too_large = |core::fmt::Error| Control::Error(budget_err(span, "command name exceeds byte limit", alloc));
    for (i, (v, s)) in args.pos.as_slice().iter().enumerate() {
        let w = require_string(v, "command", *s, alloc).map_err(Control::Error)?;
        if i > 0 {
            writer.write_char(' ').map_err(too_large)?;
        }
        writer.write_str(w.as_str()).map_err(too_large)?;
    }

    if let Some(spec) = find_spec(name.as_str()) {
        let mut rec = Record::new(alloc);
        rec.insert_str("command", Value::string(spec.name, alloc));
        rec.insert_str("signature", Value::string(spec.signature, alloc));
        rec.insert_str("summary", Value::string(spec.summary, alloc));
        let mut flags = PVec::new(alloc);
        for &f in spec.flags {
            flags.push(Value::string(f, alloc));
        }
        rec.insert_str("flags", Value::List(flags));
        return Ok(Value::Record(rec));
    }

    if let Some(def) = eval.state().defs.get(name.as_str()) {
        let mut rec = Record::new(alloc);
        rec.insert_str("command", Value::String(def.name.share()));
        rec.insert_str("signature", Value::string("custom command", alloc));
        rec.insert_str("summary", Value::string("User-defined `def`", alloc));
        rec.insert_str("flags", Value::List(PVec::new(alloc)));
        return Ok(Value::Record(rec));
    }

    if let Some(exp) = eval.state().aliases.get(name.as_str()) {
        let mut rec = Record::new(alloc);
        rec.insert_str("command", Value::string(name.as_str(), alloc));
        rec.insert_str("signature", Value::String(exp.share()));
        rec.insert_str("summary", Value::string("User-defined `alias`", alloc));
        rec.insert_str("flags", Value::List(PVec::new(alloc)));
        return Ok(Value::Record(rec));
    }

    Err(Control::Error(ShellError::formatted(
        ErrorKind::Undefined, span,
        format_args!("no help found for `{}`", name.as_str()),
        alloc,
    )))
}

fn builtin_fork<'a>(
    eval: &mut Evaluator<'a, '_>,
    args: EvalArgs<'a>,
    span: Span,
) -> Result<Value<'a>, Control<'a>> {
    let alloc = eval.alloc();
    let label = match args.pos.as_slice().first() {
        Some((v, s)) => Some(require_string(v, "label", *s, alloc).map_err(Control::Error)?),
        None => None,
    };
    let ans = eval.request(Request::ForkSession { label }, span)?;
    match ans {
        Answer::Forked(branch) => Ok(Value::string(branch.as_str(), alloc)),
        Answer::DirEntries(_) | Answer::Stat(_) | Answer::FileBytes(_) | Answer::Ok
        | Answer::ChangedDir(_) | Answer::FoundPath(_) | Answer::Now(_) | Answer::Sys(_)
        | Answer::Processes(_) | Answer::External(_) | Answer::Rust(_) | Answer::Err(_) => Err(Control::Error(ShellError::new(
            ErrorKind::Io,
            span,
            "unexpected host answer for `fork`",
            alloc,
        ))),
    }
}

/// Convert AST `PathStep` list to runtime `PathMember` list.
pub(crate) fn path_steps_to_members<'a>(
    steps: &[crate::ast::PathStep<'a>],
    alloc: Alloc<'a>,
) -> Scoped<'a, Vec<PathMember<'a>>> {
    with alloc = alloc {
        let mut out = Scoped::new(Vec::with_capacity(steps.len().min(crate::MAX_ITEMS)), alloc);
        for st in steps {
            match &st.key {
                PathKey::Field(name) => {
                    out.inner_mut().push(PathMember::Field { name: name.share(), optional: st.optional });
                }
                PathKey::Index(index) => {
                    out.inner_mut().push(PathMember::Index { index: *index, optional: st.optional });
                }
            }
        }
        out
    }
}
