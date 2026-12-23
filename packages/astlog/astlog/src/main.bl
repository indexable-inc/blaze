//! Thin CLI over `astlog-core`: evaluate a rules file against paths, print
//! derived relations, emit lint findings, or apply rewrites.
#![forbid(unsafe_code)]

use std::io::Write;
#[cfg(unix)]
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::{fs, io};

use astlog_core::{
    Analysis, Finding, NodeInfo, NodeRef, Relation, Severity, SourceFile, SuppressedFinding, Value,
    one_line,
};
use blaze_data::{ToValue, value};
use blaze_json::{BytesAs, KeyOrder, Style, WriteError, WriteOptions};
use blaze_own::Alloc;
use error_chain::args::{ArgError, Args};

/// JSON as serde_json's `Display` wrote it: compact, keys in the order written.
const JSON: WriteOptions = WriteOptions { style: Style::Compact, keys: KeyOrder::Insertion, bytes: BytesAs::Refuse };

/// A JSON value of the output, in the process heap's handle.
type Json = blaze_data::Value<Alloc<'static>>;

/// The path impl in blaze-data is Unix-only. Keep non-Unicode paths as bytes
/// so the JSON writer reports the offending field on every platform.
struct JsonPath<'a>(&'a Path);

impl ToValue<Alloc<'static>> for JsonPath<'_> {
    fn to_value(&self, alloc: Alloc<'static>) -> Json {
        match self.0.to_str() {
            Some(text) => text.to_value(alloc),
            None => Json::Bytes(blaze_own::Vec::from_slice_in(self.0.as_os_str().as_encoded_bytes(), alloc)),
        }
    }
}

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
        "fix" => {
            let write = args.switch(&["--write"])?;
            let (rules, paths) = rules_and_paths(args, true)?;
            Command::Fix { rules, paths, write }
        }
        name => return Err(ArgError::UnknownCommand { name: name.to_owned(), commands: COMMANDS }),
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

/// Read `<RULES>` and its paths. Only commands with optional paths default to `.`.
fn rules_and_paths(args: Args, required: bool) -> Result<(PathBuf, Vec<PathBuf>), ArgError> {
    let mut rest = args.finish()?.into_iter();
    let rules = rest.next().filter(|arg| !arg.is_empty()).ok_or(ArgError::Missing { what: "<RULES>" })?;
    let mut paths = Vec::new();
    for path in rest {
        if path.is_empty() {
            return Err(ArgError::Missing { what: "nonempty source path" });
        }
        paths.push(PathBuf::from(path));
    }
    if paths.is_empty() {
        if required {
            return Err(ArgError::Missing { what: "<PATHS>..." });
        }
        paths.push(PathBuf::from("."));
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

    InvalidOutput(&'static str),
    Output(io::Error),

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
            Self::InvalidOutput(reason) => write!(f, "invalid analysis output: {reason}"),
            Self::Output(_) => f.write_str("write command output"),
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
            Self::Output(source) => Some(source),
            Self::NoRelation { .. } | Self::Findings { .. } | Self::Json { .. }
            | Self::InvalidOutput(_) => None,
        }
    }
}

fn main() -> ExitCode {
    let command = match Args::from_env().and_then(parse) {
        Ok(Parsed::Run(command)) => command,
        Ok(Parsed::Print(text)) => {
            return error_chain::main("astlog", || io::stdout().lock().write_all(text.as_bytes()));
        }
        Err(error) => {
            // A command line the command refuses exits 2, as a usage error does.
            let _diagnostic = writeln!(
                io::stderr().lock(),
                "astlog: {}\n\nFor more information, try `astlog --help`.",
                error_chain::format(&error)
            );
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
            check_query_output(&analysis, &selected, *json)?;
            if *json {
                print_json(&analysis, &selected, alloc)?;
            } else {
                print_text(&analysis, &selected)?;
            }
            Ok(())
        }
        Command::Scan { rules, paths, json, error } => {
            let analysis = load(rules, paths)?;
            let findings = analysis.findings()?;
            if *json {
                print_findings_json(&findings, alloc)?;
            } else {
                print_findings_text(&findings).map_err(Error::Output)?;
            }
            match blocking_count(&findings, *error) {
                0 => Ok(()),
                count => Err(Error::Findings { count }),
            }
        }
        Command::Suppressions { rules, paths, json } => {
            let analysis = load(rules, paths)?;
            let suppressed = analysis.suppressed()?;
            if *json {
                print_suppressed_json(&suppressed, alloc)?;
            } else {
                print_suppressed_text(&suppressed).map_err(Error::Output)?;
            }
            Ok(())
        }
        Command::Fix { rules, paths, write } => {
            let analysis = load(rules, paths)?;
            if *write {
                write_rewrites(&analysis)?;
                writeln!(io::stderr().lock(), "astlog: applied {} edit(s)", analysis.edits.len())
                    .map_err(Error::Output)?;
            } else {
                write!(io::stdout().lock(), "{}", analysis.diff()).map_err(Error::Output)?;
            }
            Ok(())
        }
    }
}

/// Different spellings of a path may name the same file. Resolve the entire batch
/// before publishing anything so conflicting rewrites cannot partially apply.
fn write_rewrites(analysis: &Analysis) -> Result<(), Error> {
    let files = &analysis.corpus.files;
    let rewrites = analysis.rewritten();
    let expected = analysis.edits.iter().map(|edit| edit.file).collect::<std::collections::BTreeSet<_>>();
    if rewrites.len() != expected.len() {
        return Err(Error::InvalidOutput("could not apply every file's edits"));
    }
    let mut seen = std::collections::BTreeMap::new();
    let mut pending = Vec::new();
    for fixed in &rewrites {
        let fail = |source| Error::WriteFixed { path: fixed.path.clone(), source };
        let index = files
            .binary_search_by(|file| file.path.cmp(&fixed.path))
            .map_err(|position| {
                fail(io::Error::other(format!(
                    "rewrite has no original in the corpus (insertion index {position} of {})",
                    files.len()
                )))
            })?;
        let original = files.get(index)
            .ok_or_else(|| fail(io::Error::new(io::ErrorKind::Other, "invalid original file index")))?;
        let meta = original.rewrite_metadata().map_err(fail)?;
        check_snapshot(&original.metadata, &meta).map_err(fail)?;
        #[cfg(unix)]
        let key = (meta.dev(), meta.ino());
        #[cfg(not(unix))]
        let key = fs::canonicalize(&fixed.path).map_err(fail)?;
        let change = (original.text.as_str(), fixed.content.as_str());
        if let Some(previous) = seen.insert(key, change) {
            if previous != change {
                return Err(fail(io::Error::new(io::ErrorKind::Other, "conflicting rewrites for the same file")));
            }
        } else if change.0 != change.1 {
            pending.push((original, change.1));
        }
    }
    for (original, content) in pending {
        write_fixed(original, content)
            .map_err(|source| Error::WriteFixed { path: original.path.clone(), source })?;
    }
    Ok(())
}

fn check_snapshot(expected: &fs::Metadata, actual: &fs::Metadata) -> io::Result<()> {
    if !actual.is_file() || actual.permissions().readonly() {
        return Err(io::Error::new(io::ErrorKind::Other, "expected a writable regular file"));
    }
    #[cfg(unix)]
    {
        if actual.nlink() != 1 || actual.mode() & 0o7000 != 0 {
            return Err(io::Error::new(io::ErrorKind::Other, "refusing a hard-linked, set-ID or sticky file"));
        }
        if expected.dev() != actual.dev()
            || expected.ino() != actual.ino()
            || expected.uid() != actual.uid()
            || expected.gid() != actual.gid()
            || expected.mode() != actual.mode()
            || expected.ctime() != actual.ctime()
            || expected.ctime_nsec() != actual.ctime_nsec()
        {
            return Err(io::Error::new(io::ErrorKind::Other, "file identity or metadata changed"));
        }
    }
    #[cfg(windows)]
    if expected.created()? != actual.created()? {
        return Err(io::Error::new(io::ErrorKind::Other, "file creation time changed"));
    }
    if expected.len() != actual.len() || expected.modified()? != actual.modified()? {
        return Err(io::Error::new(io::ErrorKind::Other, "file changed after analysis"));
    }
    Ok(())
}

fn create_temp(path: &Path) -> io::Result<(PathBuf, fs::File)> {
    let mut options = fs::OpenOptions::new();
    options.create_new(true).write(true);
    #[cfg(unix)]
    options.mode(0o600);
    #[cfg(target_os = "macos")]
    options.custom_flags(0x2000_0000); // O_NOFOLLOW_ANY
    for nonce in 0..128 {
        let temp = path.with_file_name(format!(".astlog-{}-{nonce}.tmp", std::process::id()));
        match options.open(&temp) {
            Ok(file) => return Ok((temp, file)),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error),
        }
    }
    Err(io::Error::new(io::ErrorKind::AlreadyExists, "all rewrite temporary names taken"))
}

/// Waiters on a replaced inode must check the name again after acquiring the lock.
fn write_fixed(original: &SourceFile, content: &str) -> io::Result<()> {
    use std::io::{Error, Read};

    let path = &original.path;
    let meta = &original.metadata;
    let mut locked = original.open_for_rewrite()?;
    locked.lock()?;
    check_snapshot(meta, &locked.metadata()?)?;
    check_snapshot(meta, &original.rewrite_metadata()?)?;
    #[cfg(unix)]
    let directory = {
        let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
        let mut options = fs::OpenOptions::new();
        options.read(true);
        #[cfg(target_os = "macos")]
        options.custom_flags(0x2000_0000); // O_NOFOLLOW_ANY
        #[cfg(target_os = "linux")]
        options.custom_flags(0o4000); // O_NONBLOCK
        let directory = options.open(parent)?;
        if !directory.metadata()?.is_dir() {
            return Err(Error::new(io::ErrorKind::Other, "rewrite parent is no longer a directory"));
        }
        directory
    };
    // On Linux keep both names relative to the opened directory through rename and
    // cleanup, even if another process moves an ancestor in the meantime.
    #[cfg(target_os = "linux")]
    let anchored = {
        use std::os::fd::AsRawFd;
        let name = path.file_name().ok_or_else(|| Error::new(io::ErrorKind::Other, "missing rewrite filename"))?;
        PathBuf::from(format!("/proc/self/fd/{}", directory.as_raw_fd())).join(name)
    };
    #[cfg(target_os = "linux")]
    let path = anchored.as_path();
    check_snapshot(meta, &fs::symlink_metadata(path)?)?;
    let (temp, mut file) = create_temp(path)?;
    let mut publish = || {
        #[cfg(unix)]
        {
            let created = file.metadata()?;
            if created.uid() != meta.uid() || created.gid() != meta.gid() {
                return Err(Error::new(io::ErrorKind::Other, "rewrite would change file ownership"));
            }
        }
        file.write_all(content.as_bytes())?;
        file.flush()?;
        file.set_permissions(meta.permissions())?;
        file.sync_all()?;
        let replacement = file.metadata()?;
        if replacement.permissions() != meta.permissions() {
            return Err(Error::new(io::ErrorKind::Other, "rewrite would change file permissions"));
        }
        let mut buffer = [0_u8; 8192];
        for chunk in original.text.as_bytes().chunks(buffer.len()) {
            let bytes = buffer.get_mut(..chunk.len())
                .ok_or_else(|| Error::new(io::ErrorKind::Other, "source chunk exceeds verification buffer"))?;
            locked.read_exact(bytes)?;
            if &*bytes != chunk {
                return Err(Error::new(io::ErrorKind::Other, "source changed after analysis"));
            }
        }
        if locked.read(&mut [0_u8; 1])? != 0 {
            return Err(Error::new(io::ErrorKind::Other, "source changed after analysis"));
        }
        check_snapshot(&replacement, &fs::symlink_metadata(&temp)?)?;
        check_snapshot(meta, &locked.metadata()?)?;
        check_snapshot(meta, &original.rewrite_metadata()?)?;
        #[cfg(target_os = "linux")]
        check_snapshot(meta, &fs::symlink_metadata(path)?)?;
        fs::rename(&temp, path)
    };
    if let Err(source) = publish() {
        let cleanup = || -> io::Result<()> {
            #[cfg(unix)]
            {
                let named = fs::symlink_metadata(&temp)?;
                let created = file.metadata()?;
                if named.dev() != created.dev() || named.ino() != created.ino() {
                    return Err(Error::new(io::ErrorKind::Other, "temporary file was replaced"));
                }
            }
            fs::remove_file(&temp)
        };
        if let Err(cleanup) = cleanup() {
            return Err(Error::new(io::ErrorKind::Other, format!(
                "{source}, also failed to remove {}: {cleanup}", temp.display()
            )));
        }
        return Err(source);
    }
    #[cfg(unix)]
    directory.sync_all().map_err(|source| Error::new(
        source.kind(), format!("replacement published but parent directory sync failed: {source}"),
    ))?;
    Ok(())
}

fn load(rules: &Path, paths: &[PathBuf]) -> Result<Analysis, Error> {
    let source = astlog_core::read_rules(rules)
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

fn print_findings_text(findings: &[Finding]) -> io::Result<()> {
    let mut out = io::stdout().lock();
    for finding in findings {
        writeln!(
            out,
            "{file}:{line}:{column}: {severity}[{rule}]: {message} `{text}`",
            file = finding.file.display(),
            line = finding.line,
            column = finding.column,
            severity = finding.severity.as_str(),
            rule = finding.rule,
            message = finding.message,
            text = finding.text,
        )?;
    }
    Ok(())
}

/// The `scan --json` contract consumed by CI and sibling repos: an array of
/// `{"rule","severity","message","file","line","column","endLine",
/// "endColumn","text"}` objects.
fn print_findings_json(findings: &[Finding], alloc: Alloc<'static>) -> Result<(), Error> {
    check_findings_json(findings.iter().map(|finding| (finding, "")))?;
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
        "file": JsonPath(&finding.file),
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
    writeln!(io::stdout().lock(), "{text}").map_err(Error::Output)
}

fn print_suppressed_text(suppressed: &[SuppressedFinding]) -> io::Result<()> {
    let mut out = io::stdout().lock();
    for entry in suppressed {
        let finding = &entry.finding;
        // The suppressing comment is always in the finding's own file, so the
        // location reads `{file}:{commentLine}`.
        writeln!(
            out,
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
        )?;
    }
    Ok(())
}

/// The `suppressions --json` shape: the `scan --json` fields plus the
/// suppressing comment's line and text.
fn print_suppressed_json(suppressed: &[SuppressedFinding], alloc: Alloc<'static>) -> Result<(), Error> {
    check_findings_json(suppressed.iter().map(|entry| (&entry.finding, entry.comment_text.as_str())))?;
    let mut rows = blaze_own::Vec::with_capacity_in(suppressed.len(), alloc);
    for entry in suppressed {
        let mut row = finding_json(&entry.finding, alloc);
        let Json::Map(map) = &mut row else {
            return Err(Error::InvalidOutput("finding JSON must be an object"));
        };
        map.insert(blaze_own::String::from_str_in("commentLine", alloc), value!(in alloc; entry.comment_line));
        map.insert(blaze_own::String::from_str_in("commentText", alloc), value!(in alloc; entry.comment_text));
        rows.push(row);
    }
    print_value(&Json::List(rows), alloc)
}

fn select<'a>(
    analysis: &'a Analysis,
    relation: Option<&str>,
) -> Result<Vec<(&'a str, &'a Relation)>, Error> {
    let all = &analysis.database.relations;
    match relation {
        None => Ok(all.iter().map(|(name, relation)| (name.as_str(), relation)).collect()),
        Some(name) => match all.get_key_value(name) {
            Some((key, relation)) => Ok(vec![(key.as_str(), relation)]),
            None => Err(Error::NoRelation {
                name: name.to_owned(),
                available: all.keys().map(String::as_str).collect::<Vec<_>>().join(", "),
            }),
        },
    }
}

fn node_parts(analysis: &Analysis, node: NodeRef) -> Result<(&Path, &NodeInfo, &str), Error> {
    let file = analysis.corpus.files.get(node.file).ok_or(Error::InvalidOutput("invalid file index"))?;
    let info = file.nodes.get(node.node).ok_or(Error::InvalidOutput("invalid node index"))?;
    let text = file.text.get(info.start..info.end).ok_or(Error::InvalidOutput("invalid node span"))?;
    Ok((&file.path, info, text))
}

// Charge raw bytes before scanning them. A JSON control byte can take six bytes.
fn charge_output(remaining: &mut usize, overhead: usize, bytes: &[u8], json: bool) -> Result<(), Error> {
    let limit = || Error::InvalidOutput("output exceeds storage limit");
    *remaining = remaining.checked_sub(overhead).and_then(|n| n.checked_sub(bytes.len()))
        .ok_or_else(limit)?;
    if json {
        for &byte in bytes {
            let extra = match byte {
                b'"' | b'\\' | b'\n' | b'\r' | b'\t' | 8 | 12 => 1,
                0..=31 => 5,
                _ => 0,
            };
            *remaining = remaining.checked_sub(extra).ok_or_else(limit)?;
        }
    }
    Ok(())
}

fn check_findings_json<'a>(entries: impl Iterator<Item = (&'a Finding, &'a str)>) -> Result<(), Error> {
    let mut remaining = 128usize << 20;
    for (finding, comment) in entries {
        charge_output(&mut remaining, 768, finding.file.as_os_str().as_encoded_bytes(), true)?;
        for text in [finding.rule.as_str(), &finding.message, &finding.text, comment] {
            charge_output(&mut remaining, 0, text.as_bytes(), true)?;
        }
    }
    Ok(())
}

// A cheap NodeRef can expand into the entire file, repeated across many rows.
fn check_query_output(analysis: &Analysis, selected: &[(&str, &Relation)], json: bool) -> Result<(), Error> {
    let mut remaining = 128usize << 20;
    for &(name, relation) in selected {
        if json {
            charge_output(&mut remaining, 128, name.as_bytes(), true)?;
        }
        for row in relation.rows() {
            charge_output(&mut remaining, 128, if json { &[] } else { name.as_bytes() }, false)?;
            for (column, value) in relation.columns.iter().zip(row) {
                charge_output(&mut remaining, 128, column.as_bytes(), json)?;
                match value {
                    Value::Node(node) => {
                        let (path, info, text) = node_parts(analysis, *node)?;
                        charge_output(&mut remaining, 768, path.as_os_str().as_encoded_bytes(), json)?;
                        if json {
                            charge_output(&mut remaining, 0, info.kind.as_bytes(), true)?;
                        }
                        charge_output(&mut remaining, 0, text.as_bytes(), json)?;
                    }
                    Value::Text(text) => charge_output(&mut remaining, 0, text.as_bytes(), json)?,
                    Value::Int(_) => {}
                }
            }
        }
    }
    Ok(())
}

fn render_value(analysis: &Analysis, value: &Value) -> Result<String, Error> {
    Ok(match value {
        Value::Node(node) => {
            let (path, info, text) = node_parts(analysis, *node)?;
            let at = analysis.corpus.position(node.file, info.start);
            let path = path.display();
            let text = one_line(text);
            format!("{path}:{line}:{column} `{text}`", line = at.line, column = at.column)
        }
        Value::Text(text) => format!("\"{text}\""),
        Value::Int(int) => int.to_string(),
    })
}

fn print_text(analysis: &Analysis, selected: &[(&str, &Relation)]) -> Result<(), Error> {
    let mut out = io::stdout().lock();
    for &(name, relation) in selected {
        for row in relation.rows() {
            let mut cells = Vec::new();
            for (column, value) in relation.columns.iter().zip(row) {
                cells.push(format!("{column} = {}", render_value(analysis, value)?));
            }
            writeln!(out, "{name}({cells})", cells = cells.join(", ")).map_err(Error::Output)?;
        }
    }
    Ok(())
}

fn print_json(
    analysis: &Analysis,
    selected: &[(&str, &Relation)],
    alloc: Alloc<'static>,
) -> Result<(), Error> {
    let mut output = blaze_data::Map::new_in(alloc);
    for &(name, relation) in selected {
        let mut rows = blaze_own::Vec::with_capacity_in(relation.rows().len(), alloc);
        for row in relation.rows() {
            let mut cells = blaze_data::Map::new_in(alloc);
            for (column, value) in relation.columns.iter().zip(row) {
                cells.insert(
                    blaze_own::String::from_str_in(column, alloc),
                    json_value(analysis, value, alloc)?,
                );
            }
            rows.push(Json::Map(cells));
        }
        output.insert(blaze_own::String::from_str_in(name, alloc), Json::List(rows));
    }
    print_value(&Json::Map(output), alloc)
}

fn json_value(analysis: &Analysis, value: &Value, alloc: Alloc<'static>) -> Result<Json, Error> {
    Ok(match value {
        Value::Node(node) => {
            let (path, info, text) = node_parts(analysis, *node)?;
            let at = analysis.corpus.position(node.file, info.start);
            value!(in alloc; {
                "path": JsonPath(path),
                "kind": info.kind,
                "start": info.start,
                "end": info.end,
                "line": at.line,
                "column": at.column,
                "text": text,
            })
        }
        Value::Text(text) => value!(in alloc; &**text),
        Value::Int(int) => value!(in alloc; *int),
    })
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use astlog_core::{Finding, Severity};

    use super::blocking_count;

    #[test]
    fn rejects_empty_paths_and_reports_unread_flags() -> Result<(), super::ArgError> {
        let parse = |line: &[&str]| super::Args::new(line.iter().map(Into::into)).and_then(super::parse);
        assert!(matches!(
            parse(&["scan", ""]),
            Err(super::ArgError::Missing { what: "<RULES>" })
        ));
        assert!(matches!(
            parse(&["scan", "rules.astlog", ""]),
            Err(super::ArgError::Missing { what: "nonempty source path" })
        ));
        assert!(matches!(
            parse(&["query", "--jsn"]),
            Err(super::ArgError::UnknownFlag { flag }) if flag == "--jsn"
        ));
        let args = super::Args::new(["rules.astlog".into(), "--".into(), "--jsn".into()])?;
        let (_, paths) = super::rules_and_paths(args, true)?;
        assert_eq!(paths, [PathBuf::from("--jsn")]);
        Ok(())
    }

    #[test]
    fn only_optional_paths_default_to_current_directory() -> Result<(), super::ArgError> {
        let args = || super::Args::new(["rules.astlog".into()]);
        let (_, paths) = super::rules_and_paths(args()?, false)?;
        assert_eq!(paths, [PathBuf::from(".")]);
        assert!(matches!(
            super::rules_and_paths(args()?, true),
            Err(super::ArgError::Missing { what: "<PATHS>..." })
        ));
        Ok(())
    }

    #[test]
    fn output_budget_counts_json_escapes() {
        let mut remaining = 8;
        assert!(super::charge_output(&mut remaining, 0, b"\0\n", true).is_ok());
        assert_eq!(remaining, 0);
        assert!(super::charge_output(&mut remaining, 0, b"x", true).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn rewrite_replaces_one_inode_and_refuses_a_stale_snapshot() -> Result<(), Box<dyn std::error::Error>> {
        use std::fs;
        use std::io::Write as _;
        use std::os::unix::fs::MetadataExt as _;

        let path = std::env::temp_dir().canonicalize()?
            .join(format!("astlog-rewrite-{}.rs", std::process::id()));
        let mut source = fs::OpenOptions::new().write(true).create_new(true).open(&path)?;
        source.write_all(b"fn before() {}")?;
        drop(source);
        let corpus = astlog_core::Corpus::load(std::slice::from_ref(&path))?;
        let original = corpus.files.first().ok_or("missing source")?;
        super::write_fixed(original, "fn after() {}")?;
        assert_ne!(original.metadata.ino(), fs::metadata(&path)?.ino());
        assert!(super::write_fixed(original, "stale").is_err());
        assert_eq!(fs::read_to_string(&path)?, "fn after() {}");
        fs::remove_file(path)?;
        Ok(())
    }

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
        let text = blaze_json::to_string_in(&super::finding_json(&it, alloc), super::JSON, alloc)
            .unwrap_or_else(|error| panic!("failed to encode finding as JSON: {error}"));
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
        let Err(why) = blaze_json::to_string_in(&super::finding_json(&it, alloc), super::JSON, alloc) else {
            panic!("JSON encoding accepted a non-UTF-8 file name");
        };
        assert!(why.to_string().starts_with("file: bytes have no JSON form"), "{why}");
    }

    #[test]
    fn warnings_alone_pass_without_promotion() {
        let findings = [finding(Severity::Warning)];
        assert_eq!(blocking_count(&findings, false), 0);
        assert_eq!(blocking_count(&findings, true), 1);
    }
}
