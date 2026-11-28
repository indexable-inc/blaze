//! Thin CLI over `astlog-core`: evaluate a rules file against paths, print
//! derived relations, emit lint findings, or apply rewrites.
#![expect(clippy::print_stdout, clippy::print_stderr, reason = "astlog CLI output")]

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use astlog_core::{Analysis, Finding, Severity, SuppressedFinding, Value, one_line};
use blaze_data::value;
use blaze_json::{BytesAs, KeyOrder, Style, WriteError, WriteOptions};
use blaze_own::Alloc;
use error_chain::args::{ArgError, Args};

/// JSON as serde_json's `Display` wrote it: compact, keys in the order written.
const JSON: WriteOptions = WriteOptions { style: Style::Compact, keys: KeyOrder::Insertion, bytes: BytesAs::Refuse };

/// A JSON value of the output, in the process heap's handle.
type Json = blaze_data::Value<Alloc<'static>>;

enum Command {
    /// Evaluate rules and print derived relations (pure inspection; `scan`
    /// is the lint gate).
    Query { rules: PathBuf, paths: Vec<PathBuf>, relation: Option<String>, json: bool },
    /// Evaluate rules and emit one finding per row of each `(lint ...)`
    /// relation, minus `astlog-ignore` suppressions. Exits nonzero when any
    /// error-severity finding survives.
    Scan { rules: PathBuf, paths: Vec<PathBuf>, json: bool, error: bool },
    /// Evaluate rules and list every finding an `astlog-ignore` comment
    /// suppresses, with the comment behind each (pure inspection; exits zero).
    Suppressions { rules: PathBuf, paths: Vec<PathBuf>, json: bool },
    /// Evaluate rules and apply `(rewrite ...)` edits.
    Fix { rules: PathBuf, paths: Vec<PathBuf>, write: bool },
}

const COMMANDS: &str = "`query`, `scan`, `suppressions`, `fix`, `help`";

const VERSION: &str = concat!("astlog ", env!("CARGO_PKG_VERSION"), "\n");

const HELP: &str = concat!(
    env!("CARGO_PKG_DESCRIPTION"),
    "

Usage: astlog <COMMAND>

Commands:
  query         Evaluate rules and print derived relations (pure inspection; `scan` is the lint
                gate)
  scan          Evaluate rules and emit one finding per row of each `(lint ...)` relation, minus
                `astlog-ignore` suppressions. Exits nonzero when any error-severity finding
                survives
  suppressions  Evaluate rules and list every finding an `astlog-ignore` comment suppresses, with
                the comment behind each (pure inspection; exits zero)
  fix           Evaluate rules and apply `(rewrite ...)` edits
  help          Print this message or the help of the given command

Options:
  -h, --help     Print help
  -V, --version  Print version
"
);

const QUERY_HELP: &str = "\
Evaluate rules and print derived relations (pure inspection; `scan` is the lint gate).

Usage: astlog query [OPTIONS] <RULES> <PATHS>...

Arguments:
  <RULES>     Rules file (`.astlog`)
  <PATHS>...  Files or directories to load (directories walk gitignore-aware)

Options:
      --relation <RELATION>  Print only this relation
      --json                 Emit JSON instead of text
  -h, --help                 Print help
";

const SCAN_HELP: &str = "\
Evaluate rules and emit one finding per row of each `(lint ...)` relation, minus `astlog-ignore`
suppressions. Exits nonzero when any error-severity finding survives.

Usage: astlog scan [OPTIONS] <RULES> [PATHS]...

Arguments:
  <RULES>     Rules file (`.astlog`)
  [PATHS]...  Files or directories to scan (default: the current directory)

Options:
      --json   Emit a JSON array of findings instead of text
      --error  Promote warnings to errors for the exit-code decision
  -h, --help   Print help
";

const SUPPRESSIONS_HELP: &str = "\
Evaluate rules and list every finding an `astlog-ignore` comment suppresses, with the comment
behind each (pure inspection; exits zero).

Usage: astlog suppressions [OPTIONS] <RULES> [PATHS]...

Arguments:
  <RULES>     Rules file (`.astlog`)
  [PATHS]...  Files or directories to scan (default: the current directory)

Options:
      --json  Emit a JSON array of suppressed findings instead of text
  -h, --help  Print help
";

const FIX_HELP: &str = "\
Evaluate rules and apply `(rewrite ...)` edits.

Usage: astlog fix [OPTIONS] <RULES> <PATHS>...

Arguments:
  <RULES>     Rules file (`.astlog`)
  <PATHS>...  Files or directories to load

Options:
      --write  Write changes to disk instead of printing the diff
  -h, --help   Print help
";

/// What the command line asks for: a command to run, or text to print (help, the version).
enum Parsed {
    Run(Command),
    Print(&'static str),
}

/// Read the command line. A `--help` (or `-h`) wins over every other refusal of its command.
fn parse(mut args: Args) -> Result<Parsed, ArgError> {
    let Some(first) = args.first() else {
        return Err(ArgError::MissingCommand { commands: COMMANDS });
    };
    let help = |args: &mut Args, text| args.switch(&["-h", "--help"]).map(|it| it.then_some(text));
    let command = match first.as_str() {
        "-h" | "--help" => return Ok(Parsed::Print(HELP)),
        "-V" | "--version" => return Ok(Parsed::Print(VERSION)),
        "help" => {
            let text = match args.positional().as_deref() {
                None => HELP,
                Some(name) => command_help(name)?,
            };
            if let Some(extra) = args.finish()?.into_iter().next() {
                return Err(ArgError::Unexpected { arg: extra });
            }
            return Ok(Parsed::Print(text));
        }
        name => command_help(name)?,
    };
    if let Some(text) = help(&mut args, command)? {
        return Ok(Parsed::Print(text));
    }
    let command = match first.as_str() {
        "query" => {
            let relation = args.value("--relation")?;
            let json = args.switch(&["--json"])?;
            let (rules, paths) = rules_and_paths(args, true)?;
            Command::Query { rules, paths, relation, json }
        }
        "scan" => {
            let json = args.switch(&["--json"])?;
            let error = args.switch(&["--error"])?;
            let (rules, paths) = rules_and_paths(args, false)?;
            Command::Scan { rules, paths, json, error }
        }
        "suppressions" => {
            let json = args.switch(&["--json"])?;
            let (rules, paths) = rules_and_paths(args, false)?;
            Command::Suppressions { rules, paths, json }
        }
        _ => {
            let write = args.switch(&["--write"])?;
            let (rules, paths) = rules_and_paths(args, true)?;
            Command::Fix { rules, paths, write }
        }
    };
    Ok(Parsed::Run(command))
}

/// The help of the command `name`, which also checks that it is one.
fn command_help(name: &str) -> Result<&'static str, ArgError> {
    match name {
        "query" => Ok(QUERY_HELP),
        "scan" => Ok(SCAN_HELP),
        "suppressions" => Ok(SUPPRESSIONS_HELP),
        "fix" => Ok(FIX_HELP),
        flag if flag.starts_with('-') => Err(ArgError::UnknownFlag { flag: flag.to_owned() }),
        _ => Err(ArgError::UnknownCommand { name: name.to_owned(), commands: COMMANDS }),
    }
}

/// The `<RULES>` positional and the paths after it, which `required` says may not be none.
fn rules_and_paths(mut args: Args, required: bool) -> Result<(PathBuf, Vec<PathBuf>), ArgError> {
    let rules = args.positional().ok_or(ArgError::Missing { what: "<RULES>" })?;
    let paths: Vec<PathBuf> = args.finish()?.into_iter().map(PathBuf::from).collect();
    if required && paths.is_empty() {
        return Err(ArgError::Missing { what: "<PATHS>..." });
    }
    Ok((PathBuf::from(rules), paths))
}

#[derive(Debug)]
enum Error {
    ReadRules { path: PathBuf, source: std::io::Error },

    /// Displays as the core error itself.
    Core { source: astlog_core::Error },

    NoRelation { name: String, available: String },

    WriteFixed { path: PathBuf, source: std::io::Error },

    Findings { count: usize },

    /// The `--json` output holds what JSON cannot say: a path that is not UTF-8.
    Json { source: WriteError<Alloc<'static>> },
}

impl From<astlog_core::Error> for Error {
    fn from(source: astlog_core::Error) -> Self {
        Self::Core { source }
    }
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::ReadRules { path, .. } => write!(f, "read rules {}", path.display()),
            Self::Core { source } => core::fmt::Display::fmt(source, f),
            Self::NoRelation { name, available } => {
                write!(f, "relation `{name}` is not defined; available: {available}")
            }
            Self::WriteFixed { path, .. } => write!(f, "write {}", path.display()),
            Self::Findings { count } => write!(f, "{count} blocking finding(s)"),
            Self::Json { source } => write!(f, "write the JSON output: {source}"),
        }
    }
}

impl core::error::Error for Error {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::ReadRules { source, .. } | Self::WriteFixed { source, .. } => Some(source),
            // Transparent: the core error displays as this one, so its own source is next.
            Self::Core { source } => core::error::Error::source(source),
            Self::NoRelation { .. } | Self::Findings { .. } | Self::Json { .. } => None,
        }
    }
}

fn main() -> ExitCode {
    let command = match Args::from_env().and_then(parse) {
        Ok(Parsed::Run(command)) => command,
        Ok(Parsed::Print(text)) => {
            print!("{text}");
            return ExitCode::SUCCESS;
        }
        Err(error) => {
            // A command line the command refuses exits 2, as a usage error does.
            eprintln!("astlog: {error}\n\nFor more information, try `astlog --help`.");
            return ExitCode::from(2);
        }
    };
    // The program's entry: the one place the process heap is taken, for the JSON output.
    let alloc = blaze_own::Heap::process().alloc();
    error_chain::main("astlog", || run(&command, alloc))
}

fn run(command: &Command, alloc: Alloc<'static>) -> Result<(), Error> {
    match command {
        Command::Query { rules, paths, relation, json } => {
            let analysis = load(rules, paths)?;
            let selected = select(&analysis, relation.as_deref())?;
            if *json {
                print_json(&analysis, &selected, alloc)?;
            } else {
                print_text(&analysis, &selected);
            }
            Ok(())
        }
        Command::Scan { rules, paths, json, error } => {
            let paths = if paths.is_empty() { vec![PathBuf::from(".")] } else { paths.clone() };
            let analysis = load(rules, &paths)?;
            let findings = analysis.findings()?;
            if *json {
                print_findings_json(&findings, alloc)?;
            } else {
                print_findings_text(&findings);
            }
            match blocking_count(&findings, *error) {
                0 => Ok(()),
                count => Err(Error::Findings { count }),
            }
        }
        Command::Suppressions { rules, paths, json } => {
            let paths = if paths.is_empty() { vec![PathBuf::from(".")] } else { paths.clone() };
            let analysis = load(rules, &paths)?;
            let suppressed = analysis.suppressed()?;
            if *json {
                print_suppressed_json(&suppressed, alloc)?;
            } else {
                print_suppressed_text(&suppressed);
            }
            Ok(())
        }
        Command::Fix { rules, paths, write } => {
            let analysis = load(rules, paths)?;
            if *write {
                for fixed in analysis.rewritten() {
                    if let Err(source) = std::fs::write(&fixed.path, fixed.content) {
                        return Err(Error::WriteFixed { path: fixed.path, source });
                    }
                }
                eprintln!("astlog: applied {} edit(s)", analysis.edits.len());
            } else {
                print!("{}", analysis.diff());
            }
            Ok(())
        }
    }
}

fn load(rules: &Path, paths: &[PathBuf]) -> Result<Analysis, Error> {
    let source = std::fs::read_to_string(rules)
        .map_err(|source| Error::ReadRules { path: rules.to_path_buf(), source })?;
    Ok(astlog_core::analyze(&source, paths)?)
}

/// How many findings gate the exit code: every error, plus every warning when
/// `--error` promotes warnings (parity with `ast-grep scan --error`).
fn blocking_count(findings: &[Finding], promote_warnings: bool) -> usize {
    findings
        .iter()
        .filter(|finding| match finding.severity {
            Severity::Error => true,
            Severity::Warning => promote_warnings,
        })
        .count()
}

fn print_findings_text(findings: &[Finding]) {
    for finding in findings {
        println!(
            "{file}:{line}:{column}: {severity}[{rule}]: {message} `{text}`",
            file = finding.file.display(),
            line = finding.line,
            column = finding.column,
            severity = finding.severity.as_str(),
            rule = finding.rule,
            message = finding.message,
            text = finding.text,
        );
    }
}

/// The `scan --json` contract consumed by CI and sibling repos: an array of
/// `{"rule","severity","message","file","line","column","endLine",
/// "endColumn","text"}` objects.
fn print_findings_json(findings: &[Finding], alloc: Alloc<'static>) -> Result<(), Error> {
    let mut rows = blaze_own::Vec::with_capacity_in(findings.len(), alloc);
    for finding in findings {
        rows.push(finding_json(finding, alloc));
    }
    print_value(&Json::List(rows), alloc)
}

/// A finding's object of `scan --json`, its fields in the contract's order.
fn finding_json(finding: &Finding, alloc: Alloc<'static>) -> Json {
    value!(in alloc; {
        "rule": finding.rule,
        "severity": finding.severity.as_str(),
        "message": finding.message,
        "file": finding.file,
        "line": finding.line,
        "column": finding.column,
        "endLine": finding.end_line,
        "endColumn": finding.end_column,
        "text": finding.text,
    })
}

/// `value` as one line of compact JSON on stdout.
fn print_value(value: &Json, alloc: Alloc<'static>) -> Result<(), Error> {
    let text = blaze_json::to_string_in(value, JSON, alloc).map_err(|source| Error::Json { source })?;
    println!("{text}");
    Ok(())
}

fn print_suppressed_text(suppressed: &[SuppressedFinding]) {
    for entry in suppressed {
        let finding = &entry.finding;
        // The suppressing comment is always in the finding's own file, so the
        // location reads `{file}:{commentLine}`.
        println!(
            "{file}:{line}:{column}: ignored[{rule}]: {message} `{text}` \
             (by {file}:{comment_line} `{comment_text}`)",
            file = finding.file.display(),
            line = finding.line,
            column = finding.column,
            rule = finding.rule,
            message = finding.message,
            text = finding.text,
            comment_line = entry.comment_line,
            comment_text = entry.comment_text,
        );
    }
}

/// The `suppressions --json` shape: the `scan --json` fields plus the
/// suppressing comment's line and text.
fn print_suppressed_json(suppressed: &[SuppressedFinding], alloc: Alloc<'static>) -> Result<(), Error> {
    let mut rows = blaze_own::Vec::with_capacity_in(suppressed.len(), alloc);
    for entry in suppressed {
        let mut row = finding_json(&entry.finding, alloc);
        let Json::Map(map) = &mut row else { unreachable!("a finding's JSON is an object") };
        map.insert(blaze_own::String::from_str_in("commentLine", alloc), value!(in alloc; entry.comment_line));
        map.insert(blaze_own::String::from_str_in("commentText", alloc), value!(in alloc; entry.comment_text));
        rows.push(row);
    }
    print_value(&Json::List(rows), alloc)
}

fn select(analysis: &Analysis, relation: Option<&str>) -> Result<Vec<String>, Error> {
    let all: Vec<String> = analysis.database.relations.keys().cloned().collect();
    match relation {
        None => Ok(all),
        Some(name) if all.iter().any(|key| key == name) => Ok(vec![name.to_owned()]),
        Some(name) => Err(Error::NoRelation { name: name.to_owned(), available: all.join(", ") }),
    }
}

fn render_value(analysis: &Analysis, value: &Value) -> String {
    match value {
        Value::Node(node) => {
            let info = analysis.corpus.node_info(*node);
            let at = analysis.corpus.position(node.file, info.start);
            let path = analysis.corpus.files[node.file].path.display();
            let text = one_line(analysis.corpus.node_text(*node));
            format!("{path}:{line}:{column} `{text}`", line = at.line, column = at.column)
        }
        Value::Text(text) => format!("\"{text}\""),
        Value::Int(int) => int.to_string(),
    }
}

fn print_text(analysis: &Analysis, selected: &[String]) {
    for name in selected {
        let relation = &analysis.database.relations[name.as_str()];
        for row in relation.rows() {
            let cells: Vec<String> = relation
                .columns
                .iter()
                .zip(row)
                .map(|(column, value)| format!("{column} = {}", render_value(analysis, value)))
                .collect();
            println!("{name}({cells})", cells = cells.join(", "));
        }
    }
}

fn print_json(analysis: &Analysis, selected: &[String], alloc: Alloc<'static>) -> Result<(), Error> {
    let mut output = blaze_data::Map::new_in(alloc);
    for name in selected {
        let relation = &analysis.database.relations[name.as_str()];
        let mut rows = blaze_own::Vec::with_capacity_in(relation.rows().len(), alloc);
        for row in relation.rows() {
            let mut cells = blaze_data::Map::new_in(alloc);
            for (column, value) in relation.columns.iter().zip(row) {
                cells.insert(blaze_own::String::from_str_in(column, alloc), json_value(analysis, value, alloc));
            }
            rows.push(Json::Map(cells));
        }
        output.insert(blaze_own::String::from_str_in(name, alloc), Json::List(rows));
    }
    print_value(&Json::Map(output), alloc)
}

fn json_value(analysis: &Analysis, value: &Value, alloc: Alloc<'static>) -> Json {
    match value {
        Value::Node(node) => {
            let info = analysis.corpus.node_info(*node);
            let at = analysis.corpus.position(node.file, info.start);
            value!(in alloc; {
                "path": analysis.corpus.files[node.file].path,
                "kind": info.kind,
                "start": info.start,
                "end": info.end,
                "line": at.line,
                "column": at.column,
                "text": analysis.corpus.node_text(*node),
            })
        }
        Value::Text(text) => value!(in alloc; &**text),
        Value::Int(int) => value!(in alloc; *int),
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use astlog_core::{Finding, Severity};

    use super::blocking_count;

    fn finding(severity: Severity) -> Finding {
        Finding {
            rule: "r".to_owned(),
            severity,
            message: "m".to_owned(),
            file: PathBuf::from("f.nix"),
            line: 1,
            column: 1,
            end_line: 1,
            end_column: 2,
            text: "t".to_owned(),
        }
    }

    #[test]
    fn errors_always_block_warnings_only_when_promoted() {
        let findings = [finding(Severity::Error), finding(Severity::Warning)];
        assert_eq!(blocking_count(&findings, false), 1);
        assert_eq!(blocking_count(&findings, true), 2);
    }

    /// A finding of `scan --json` is these bytes: the contract's fields in its order, compact,
    /// text escaped as serde_json escaped it.
    #[test]
    fn a_finding_is_this_json() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut it = finding(Severity::Error);
        it.message = "a \"b\"\n\u{e9}".to_owned();
        let text = blaze_json::to_string_in(&super::finding_json(&it, alloc), super::JSON, alloc).unwrap();
        assert_eq!(
            text.as_str(),
            r#"{"rule":"r","severity":"error","message":"a \"b\"\né","file":"f.nix","line":1,"column":1,"endLine":1,"endColumn":2,"text":"t"}"#
        );
    }

    /// A path JSON cannot say (not UTF-8) is refused naming its field, not written lossily.
    #[cfg(unix)]
    #[test]
    fn a_path_not_utf8_is_refused() {
        use std::os::unix::ffi::OsStrExt as _;
        let alloc = blaze_own::testing::heap().alloc();
        let mut it = finding(Severity::Warning);
        it.file = PathBuf::from(std::ffi::OsStr::from_bytes(b"f\xff.rs"));
        let why = blaze_json::to_string_in(&super::finding_json(&it, alloc), super::JSON, alloc).unwrap_err();
        assert!(why.to_string().starts_with("file: bytes have no JSON form"), "{why}");
    }

    #[test]
    fn warnings_alone_pass_without_promotion() {
        let findings = [finding(Severity::Warning)];
        assert_eq!(blocking_count(&findings, false), 0);
        assert_eq!(blocking_count(&findings, true), 1);
    }
}
