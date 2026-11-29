//! `blaze fmt <files>`: rustfmt's `src/bin/main.rs` at rust-lang/rust 12433c307 (MIT or
//! Apache-2.0), run in process with blaze's arguments instead of as a binary.

use io::Error as IoError;

use std::collections::HashMap;
use std::fs::File;
use std::io::{self, Read, Write, stdout};
use std::path::{Path, PathBuf};
use core::str::FromStr;

use blaze_own::Alloc;

use crate::config::file_lines::FileLinesError;
use crate::config::{ConfigError, ToTomlError};
use crate::getopts::{Fail, Matches, Options};

use crate::term;
use crate::{
    CliOptions, Color, Config, Edition, EmitMode, ErrorKind, FileLines, FileName,
    FormatReportFormatterBuilder, Input, Session, StyleEdition, Verbosity, Version, load_config,
};

/// Runs rustfmt's command line on `args` (without the program name) and returns its exit code.
/// A rustfmt.toml is read, `--print-config` written and `required_version` checked in `alloc`.
pub fn main(args: Vec<String>, alloc: Alloc<'_>) -> i32 {
    let opts = make_opts();

    let exit_code = match execute(&opts, args, alloc) {
        Ok(code) => code,
        Err(e) => {
            eprintln!("{e:#}");
            1
        }
    };
    // Make sure standard output is flushed before we exit.
    let _ = std::io::stdout().flush();
    exit_code
}

/// Rustfmt operations.
enum Operation {
    /// Format files and their child modules.
    Format {
        files: Vec<PathBuf>,
        minimal_config_path: Option<String>,
    },
    /// Print the help message.
    Help(HelpOp),
    /// Print version information
    Version,
    /// Output default config to a file, or stdout if None
    ConfigOutputDefault { path: Option<String> },
    /// Output current config (as if formatting to a file) to stdout
    ConfigOutputCurrent { path: Option<String> },
    /// No file specified, read from stdin
    Stdin { input: String },
}

/// Rustfmt operations errors; a TOML write error's path is in the run's allocator (`'a`).
#[derive(Debug)]
pub(crate) enum OperationError<'a> {
    /// An unknown help topic was requested.
    UnknownHelpTopic(String),
    /// An unknown print-config option was requested.
    UnknownPrintConfigTopic(String),
    /// Attempt to generate a minimal config from standard input.
    MinimalPathWithStdin,
    /// An io error during reading or writing.
    IoError(IoError),
    /// Attempt to use --emit with a mode which is not currently
    /// supported with standard input.
    StdinBadEmit(EmitMode),
    /// The command line is no options rustfmt takes.
    Getopts(Fail),
    /// `--file-lines` is no list of file line ranges.
    FileLines(FileLinesError),
    /// A rustfmt.toml could not be found, read or used.
    Config(ConfigError),
    /// The config could not be written out as TOML.
    ToToml(ToTomlError<'a>),
    /// `--print-config current` without its PATH.
    CurrentConfigWithoutPath,
    /// `--verbose` and `--quiet` together.
    VerboseAndQuiet,
    /// Unstable options without `--unstable-features`: each option as written.
    UnstableWithoutFeatures(Vec<&'static str>),
    /// A `--config` item that is no known option with a value it takes.
    InvalidKeyVal(String),
    /// A `--config` item with no `=`.
    ConfigNotKeyVal(String),
    /// `--emit` and `--check` together.
    EmitAndCheck,
    /// `--config=emit_mode=<mode>` and `--check` together.
    EmitModeConfigAndCheck,
    /// `--config=emit_mode=<mode>` and `--emit` together.
    EmitModeConfigAndEmit,
    /// An unstable `--emit` value without `--unstable-features`.
    UnstableEmit,
    /// A `--color` value that is none of always, never and auto.
    InvalidColor(String),
    /// A `--edition` value that is no edition.
    InvalidEdition,
    /// A `--style-edition` value that is no style edition.
    InvalidStyleEdition,
    /// A `--emit` value that is no emit mode.
    InvalidEmit,
}

impl core::fmt::Display for OperationError<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            OperationError::UnknownHelpTopic(topic) => {
                write!(f, "Unknown help topic: `{topic}`.")
            }
            OperationError::UnknownPrintConfigTopic(topic) => {
                write!(f, "Unknown print-config option: `{topic}`.")
            }
            OperationError::MinimalPathWithStdin => f.write_str(
                "The `--print-config=minimal` option doesn't work with standard input.",
            ),
            OperationError::IoError(e) => write!(f, "{e}"),
            OperationError::StdinBadEmit(mode) => {
                write!(f, "Emit mode {mode} not supported with standard output.")
            }
            OperationError::Getopts(e) => write!(f, "{e}"),
            OperationError::FileLines(e) => write!(f, "{e}"),
            OperationError::Config(e) => write!(f, "{e}"),
            OperationError::ToToml(e) => write!(f, "{e}"),
            OperationError::CurrentConfigWithoutPath => {
                f.write_str("PATH required for `--print-config current`")
            }
            OperationError::VerboseAndQuiet => {
                f.write_str("Can't use both `--verbose` and `--quiet`")
            }
            OperationError::UnstableWithoutFeatures(options) => {
                let s = if options.len() == 1 { "" } else { "s" };
                write!(
                    f,
                    "Unstable option{s} ({}) used without `--unstable-features`",
                    options.join(", ")
                )
            }
            OperationError::InvalidKeyVal(key_val) => {
                write!(f, "invalid key=val pair: `{key_val}`")
            }
            OperationError::ConfigNotKeyVal(key_val) => write!(
                f,
                "--config expects comma-separated list of key=val pairs, found `{key_val}`"
            ),
            OperationError::EmitAndCheck => f.write_str("Invalid to use `--emit` and `--check`"),
            OperationError::EmitModeConfigAndCheck => {
                f.write_str("Invalid to use `--config=emit_mode=<mode>` and `--check`")
            }
            OperationError::EmitModeConfigAndEmit => {
                f.write_str("Invalid to use `--config=emit_mode=<mode>` and `--emit`")
            }
            OperationError::UnstableEmit => f.write_str(
                "Invalid value for `--emit` - using an unstable value without \
                 `--unstable-features`",
            ),
            OperationError::InvalidColor(color) => write!(f, "Invalid color: {color}"),
            OperationError::InvalidEdition => f.write_str("Invalid value for `--edition`"),
            OperationError::InvalidStyleEdition => {
                f.write_str("Invalid value for `--style-edition`")
            }
            OperationError::InvalidEmit => f.write_str("Invalid value for `--emit`"),
        }
    }
}

impl core::error::Error for OperationError<'_> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            OperationError::IoError(e) => Some(e),
            OperationError::Getopts(e) => Some(e),
            OperationError::FileLines(e) => Some(e),
            OperationError::Config(e) => Some(e),
            // A TOML write error borrows its allocator: no `'static` source; `Display` says it.
            _ => None,
        }
    }
}

impl From<IoError> for OperationError<'_> {
    fn from(e: IoError) -> Self {
        OperationError::IoError(e)
    }
}

impl From<Fail> for OperationError<'_> {
    fn from(e: Fail) -> Self {
        OperationError::Getopts(e)
    }
}

impl From<FileLinesError> for OperationError<'_> {
    fn from(e: FileLinesError) -> Self {
        OperationError::FileLines(e)
    }
}

impl From<ConfigError> for OperationError<'_> {
    fn from(e: ConfigError) -> Self {
        OperationError::Config(e)
    }
}

impl<'a> From<ToTomlError<'a>> for OperationError<'a> {
    fn from(e: ToTomlError<'a>) -> Self {
        OperationError::ToToml(e)
    }
}

type Result<'a, T, E = OperationError<'a>> = core::result::Result<T, E>;

/// Arguments to `--help`
enum HelpOp {
    None,
    Config,
    FileLines,
}

fn make_opts() -> Options {
    let mut opts = Options::new();

    opts.optflag(
        "",
        "check",
        "Run in 'check' mode. Exits with 0 if input is formatted correctly. Exits \
         with 1 and prints a diff if formatting is required.",
    );
    let is_nightly = is_nightly();
    let emit_opts = if is_nightly {
        "[files|stdout|coverage|checkstyle|json]"
    } else {
        "[files|stdout]"
    };
    opts.optopt("", "emit", "What data to emit and how", emit_opts);
    opts.optflag("", "backup", "Backup any modified files.");
    opts.optopt(
        "",
        "config-path",
        "Recursively searches the given path for the rustfmt.toml config file. If not \
         found reverts to the input file path",
        "[Path for the configuration file]",
    );
    opts.optopt(
        "",
        "edition",
        "Rust edition to use",
        "[2015|2018|2021|2024]",
    );
    opts.optopt(
        "",
        "color",
        "Use colored output (if supported)",
        "[always|never|auto]",
    );
    opts.optopt(
        "",
        "print-config",
        "Dumps a default or minimal config to PATH. A minimal config is the \
         subset of the current config file used for formatting the current program. \
         `current` writes to stdout current config as if formatting the file at PATH.",
        "[default|minimal|current] PATH",
    );
    opts.optflag(
        "l",
        "files-with-diff",
        "Prints the names of mismatched files that were formatted. Prints the names of \
         files that would be formatted when used with `--check` mode. ",
    );
    opts.optmulti(
        "",
        "config",
        "Set options from command line. These settings take priority over .rustfmt.toml",
        "[key1=val1,key2=val2...]",
    );
    opts.optopt(
        "",
        "style-edition",
        "The edition of the Style Guide.",
        "[2015|2018|2021|2024]",
    );

    if is_nightly {
        opts.optflag(
            "",
            "unstable-features",
            "Enables unstable features. Only available on nightly channel.",
        );
        opts.optopt(
            "",
            "file-lines",
            "Format specified line ranges. Run with `--help=file-lines` for \
             more detail (unstable).",
            "JSON",
        );
        opts.optflag(
            "",
            "error-on-unformatted",
            "Error if unable to get comments or string literals within max_width, \
             or they are left with trailing whitespaces (unstable).",
        );
        opts.optflag(
            "",
            "skip-children",
            "Don't reformat child modules (unstable).",
        );
    }

    opts.optflag("v", "verbose", "Print verbose output");
    opts.optflag("q", "quiet", "Print less output");
    opts.optflag("V", "version", "Show version information");
    let help_topics = if is_nightly {
        "`config` or `file-lines`"
    } else {
        "`config`"
    };
    let mut help_topic_msg = "Show this message or help about a specific topic: ".to_owned();
    help_topic_msg.push_str(help_topics);

    opts.optflagopt("h", "help", &help_topic_msg, "=TOPIC");

    opts
}

fn is_nightly() -> bool {
    option_env!("CFG_RELEASE_CHANNEL").map_or(true, |c| c == "nightly" || c == "dev")
}

// Returned i32 is an exit code
fn execute<'a>(opts: &Options, args: Vec<String>, alloc: Alloc<'a>) -> Result<'a, i32> {
    let matches = opts.parse(args)?;
    let options = GetOptsOptions::from_matches(&matches)?;

    match determine_operation(&matches)? {
        Operation::Help(HelpOp::None) => {
            print_usage_to_stdout(opts, "");
            Ok(0)
        }
        Operation::Help(HelpOp::Config) => {
            Config::print_docs(&mut stdout(), options.unstable_features);
            Ok(0)
        }
        Operation::Help(HelpOp::FileLines) => {
            print_help_file_lines();
            Ok(0)
        }
        Operation::Version => {
            print_version();
            Ok(0)
        }
        Operation::ConfigOutputDefault { path } => {
            let toml = Config::default().all_options().to_toml(alloc)?;
            if let Some(path) = path {
                let mut file = File::create(path)?;
                file.write_all(toml.as_bytes())?;
            } else {
                io::stdout().write_all(toml.as_bytes())?;
            }
            Ok(0)
        }
        Operation::ConfigOutputCurrent { path } => {
            let path = match path {
                Some(path) => path,
                None => return Err(OperationError::CurrentConfigWithoutPath),
            };

            let file = PathBuf::from(path);
            let file = file.canonicalize().unwrap_or(file);

            let (config, _) = load_config(Some(file.parent().unwrap()), Some(options), alloc)?;
            let toml = config.all_options().to_toml(alloc)?;
            io::stdout().write_all(toml.as_bytes())?;

            Ok(0)
        }
        Operation::Stdin { input } => format_string(input, options, alloc),
        Operation::Format {
            files,
            minimal_config_path,
        } => format(files, minimal_config_path, &options, alloc),
    }
}

fn format_string<'a>(input: String, options: GetOptsOptions, alloc: Alloc<'a>) -> Result<'a, i32> {
    // try to read config from local directory
    let (mut config, _) = load_config(Some(Path::new(".")), Some(options.clone()), alloc)?;

    if options.check {
        config.set_cli().emit_mode(EmitMode::Diff);
    } else {
        match options.emit_mode {
            // Emit modes which work with standard input
            // None means default, which is Stdout.
            None => {
                config
                    .set()
                    .emit_mode(options.emit_mode.unwrap_or(EmitMode::Stdout));
            }
            Some(EmitMode::Stdout) | Some(EmitMode::Checkstyle) | Some(EmitMode::Json) => {
                config
                    .set_cli()
                    .emit_mode(options.emit_mode.unwrap_or(EmitMode::Stdout));
            }
            Some(emit_mode) => {
                return Err(OperationError::StdinBadEmit(emit_mode));
            }
        }
    }
    config.set().verbose(Verbosity::Quiet);

    // parse file_lines
    if options.file_lines.is_all() {
        config.set().file_lines(options.file_lines);
    } else {
        config.set_cli().file_lines(options.file_lines);
    }

    for f in config.file_lines().files() {
        match *f {
            FileName::Stdin => {}
            _ => eprintln!("Warning: Extra file listed in file_lines option '{f}'"),
        }
    }

    let out = &mut stdout();
    let mut session = Session::new(config, Some(out), alloc);
    format_and_emit_report(&mut session, Input::Text(input), alloc);

    let exit_code = if session.has_operational_errors() || session.has_parsing_errors() {
        1
    } else {
        0
    };
    Ok(exit_code)
}

fn format<'a>(
    files: Vec<PathBuf>,
    minimal_config_path: Option<String>,
    options: &GetOptsOptions,
    alloc: Alloc<'a>,
) -> Result<'a, i32> {
    options.verify_file_lines(&files);
    let (config, config_path) = load_config(None, Some(options.clone()), alloc)?;

    if config.verbose() == Verbosity::Verbose {
        if let Some(path) = config_path.as_ref() {
            println!("Using rustfmt config file {}", path.display());
        }
    }

    let out = &mut stdout();
    let mut session = Session::new(config, Some(out), alloc);

    for file in files {
        if !file.exists() {
            eprintln!("Error: file `{}` does not exist", file.display());
            session.add_operational_error();
        } else if file.is_dir() {
            eprintln!("Error: `{}` is a directory", file.display());
            session.add_operational_error();
        } else {
            // Check the file directory if the config-path could not be read or not provided
            if config_path.is_none() {
                let (local_config, config_path) =
                    load_config(Some(file.parent().unwrap()), Some(options.clone()), alloc)?;
                if local_config.verbose() == Verbosity::Verbose {
                    if let Some(path) = config_path {
                        println!(
                            "Using rustfmt config file {} for {}",
                            path.display(),
                            file.display()
                        );
                    }
                }

                session.override_config(local_config, |sess| {
                    format_and_emit_report(sess, Input::File(file), alloc)
                });
            } else {
                format_and_emit_report(&mut session, Input::File(file), alloc);
            }
        }
    }

    // If we were given a path via dump-minimal-config, output any options
    // that were used during formatting as TOML.
    if let Some(path) = minimal_config_path {
        let mut file = File::create(path)?;
        let toml = session.config.used_options().to_toml(alloc)?;
        file.write_all(toml.as_bytes())?;
    }

    let exit_code = if session.has_operational_errors()
        || session.has_parsing_errors()
        || ((session.has_diff() || session.has_check_errors()) && options.check)
    {
        1
    } else {
        0
    };
    Ok(exit_code)
}

fn format_and_emit_report<T: Write>(session: &mut Session<'_, T>, input: Input, alloc: Alloc<'_>) {
    match session.format(input, alloc) {
        Ok(report) => {
            if report.has_warnings() {
                eprintln!(
                    "{}",
                    FormatReportFormatterBuilder::new(&report)
                        .enable_colors(should_print_with_colors(session))
                        .build()
                );
            }
        }
        // blaze: a module that does not resolve is not a write failure; its message names the
        // `mod`, where it is declared and the file it points at, one line each.
        Err(ErrorKind::ModuleResolutionError(errors)) => {
            for error in &errors.0 {
                eprintln!("error: {error}");
            }
            session.add_operational_error();
        }
        Err(msg) => {
            eprintln!("Error writing files: {msg}");
            session.add_operational_error();
        }
    }
}

fn should_print_with_colors<T: Write>(session: &mut Session<'_, T>) -> bool {
    term::stderr().is_some_and(|t| {
        session.config.color().use_colored_tty()
            && t.supports_color()
            && t.supports_attr(term::Attr::Bold)
    })
}

fn print_usage_to_stdout(opts: &Options, reason: &str) {
    let sep = if reason.is_empty() {
        String::new()
    } else {
        format!("{reason}\n\n")
    };
    let msg = format!("{sep}Format Rust code\n\nusage: rustfmt [options] <file>...");
    println!("{}", opts.usage(&msg));
}

fn print_help_file_lines() {
    println!(
        "If you want to restrict reformatting to specific sets of lines, you can
use the `--file-lines` option. Its argument is a JSON array of objects
with `file` and `range` properties, where `file` is a file name, and
`range` is an array representing a range of lines like `[7,13]`. Ranges
are 1-based and inclusive of both end points. Specifying an empty array
will result in no files being formatted. For example,

```
rustfmt src/lib.rs src/foo.rs --file-lines '[
    {{\"file\":\"src/lib.rs\",\"range\":[7,13]}},
    {{\"file\":\"src/lib.rs\",\"range\":[21,29]}},
    {{\"file\":\"src/foo.rs\",\"range\":[10,11]}},
    {{\"file\":\"src/foo.rs\",\"range\":[15,15]}}]'
```

would format lines `7-13` and `21-29` of `src/lib.rs`, and lines `10-11`,
and `15` of `src/foo.rs`. No other files would be formatted, even if they
are included as out of line modules from `src/lib.rs`."
    );
}

fn print_version() {
    println!(
        "rustfmt {}-nightly (blaze, rust-lang/rust 12433c307)",
        crate::RUSTFMT_VERSION
    );
}

fn determine_operation<'a>(matches: &Matches) -> Result<'a, Operation> {
    if matches.opt_present("h") {
        let Some(topic) = matches.opt_str("h") else {
            return Ok(Operation::Help(HelpOp::None));
        };

        return match topic.as_str() {
            "config" => Ok(Operation::Help(HelpOp::Config)),
            "file-lines" if is_nightly() => Ok(Operation::Help(HelpOp::FileLines)),
            _ => Err(OperationError::UnknownHelpTopic(topic)),
        };
    }
    let mut free_matches = matches.free.iter();

    let mut minimal_config_path = None;
    if let Some(kind) = matches.opt_str("print-config") {
        let path = free_matches.next().cloned();
        match kind.as_str() {
            "default" => return Ok(Operation::ConfigOutputDefault { path }),
            "current" => return Ok(Operation::ConfigOutputCurrent { path }),
            "minimal" => {
                minimal_config_path = path;
                if minimal_config_path.is_none() {
                    eprintln!("WARNING: PATH required for `--print-config minimal`.");
                }
            }
            _ => {
                return Err(OperationError::UnknownPrintConfigTopic(kind));
            }
        }
    }

    if matches.opt_present("version") {
        return Ok(Operation::Version);
    }

    let files: Vec<_> = free_matches
        .map(|s| {
            let p = PathBuf::from(s);
            // we will do comparison later, so here tries to canonicalize first
            // to get the expected behavior.
            p.canonicalize().unwrap_or(p)
        })
        .collect();

    // if no file argument is supplied, read from stdin
    if files.is_empty() {
        if minimal_config_path.is_some() {
            return Err(OperationError::MinimalPathWithStdin);
        }
        let mut buffer = String::new();
        io::stdin().read_to_string(&mut buffer)?;

        return Ok(Operation::Stdin { input: buffer });
    }

    Ok(Operation::Format {
        files,
        minimal_config_path,
    })
}

const STABLE_EMIT_MODES: [EmitMode; 3] = [EmitMode::Files, EmitMode::Stdout, EmitMode::Diff];

/// Parsed command line options.
#[derive(Clone, Debug, Default)]
struct GetOptsOptions {
    skip_children: Option<bool>,
    quiet: bool,
    verbose: bool,
    config_path: Option<PathBuf>,
    inline_config: HashMap<String, String>,
    emit_mode: Option<EmitMode>,
    backup: bool,
    check: bool,
    edition: Option<Edition>,
    style_edition: Option<StyleEdition>,
    color: Option<Color>,
    file_lines: FileLines, // Default is all lines in all files.
    unstable_features: bool,
    error_on_unformatted: Option<bool>,
    print_misformatted_file_names: bool,
}

impl GetOptsOptions {
    pub(crate) fn from_matches<'a>(matches: &Matches) -> Result<'a, GetOptsOptions> {
        let mut options = GetOptsOptions::default();
        options.verbose = matches.opt_present("verbose");
        options.quiet = matches.opt_present("quiet");
        if options.verbose && options.quiet {
            return Err(OperationError::VerboseAndQuiet);
        }

        let rust_nightly = is_nightly();

        if rust_nightly {
            options.unstable_features = matches.opt_present("unstable-features");

            if options.unstable_features {
                if matches.opt_present("skip-children") {
                    options.skip_children = Some(true);
                }
                if matches.opt_present("error-on-unformatted") {
                    options.error_on_unformatted = Some(true);
                }
                if let Some(ref file_lines) = matches.opt_str("file-lines") {
                    options.file_lines = file_lines.parse()?;
                }
            } else {
                let mut unstable_options = vec![];
                if matches.opt_present("skip-children") {
                    unstable_options.push("`--skip-children`");
                }
                if matches.opt_present("error-on-unformatted") {
                    unstable_options.push("`--error-on-unformatted`");
                }
                if matches.opt_present("file-lines") {
                    unstable_options.push("`--file-lines`");
                }
                if !unstable_options.is_empty() {
                    return Err(OperationError::UnstableWithoutFeatures(unstable_options));
                }
            }
        }

        options.config_path = matches.opt_str("config-path").map(PathBuf::from);

        options.inline_config = matches
            .opt_strs("config")
            .iter()
            .flat_map(|config| config.split(','))
            .map(
                |key_val| match key_val.char_indices().find(|(_, ch)| *ch == '=') {
                    Some((middle, _)) => {
                        let (key, val) = (&key_val[..middle], &key_val[middle + 1..]);
                        if !Config::is_valid_key_val(key, val) {
                            Err(OperationError::InvalidKeyVal(key_val.to_owned()))
                        } else {
                            Ok((key.to_string(), val.to_string()))
                        }
                    }

                    None => Err(OperationError::ConfigNotKeyVal(key_val.to_owned())),
                },
            )
            .collect::<Result<'_, HashMap<_, _>, _>>()?;

        options.check = matches.opt_present("check");
        if let Some(ref emit_str) = matches.opt_str("emit") {
            if options.check {
                return Err(OperationError::EmitAndCheck);
            }

            options.emit_mode = Some(emit_mode_from_emit_str(emit_str)?);
        }

        if options.inline_config.contains_key("emit_mode") {
            if options.check {
                return Err(OperationError::EmitModeConfigAndCheck);
            }
            if options.emit_mode.is_some() {
                return Err(OperationError::EmitModeConfigAndEmit);
            }
        }

        if let Some(ref edition_str) = matches.opt_str("edition") {
            options.edition = Some(edition_from_edition_str(edition_str)?);
        }

        if let Some(ref edition_str) = matches.opt_str("style-edition") {
            options.style_edition = Some(style_edition_from_style_edition_str(edition_str)?);
        }

        if matches.opt_present("backup") {
            options.backup = true;
        }

        if matches.opt_present("files-with-diff") {
            options.print_misformatted_file_names = true;
        }

        if !rust_nightly {
            if let Some(ref emit_mode) = options.emit_mode {
                if !STABLE_EMIT_MODES.contains(emit_mode) {
                    return Err(OperationError::UnstableEmit);
                }
            }
        }

        if let Some(ref color) = matches.opt_str("color") {
            match Color::from_str(color) {
                Ok(color) => options.color = Some(color),
                _ => return Err(OperationError::InvalidColor(color.to_owned())),
            }
        }

        if let Some(ref edition_str) = matches.opt_str("style-edition") {
            options.style_edition = Some(style_edition_from_style_edition_str(edition_str)?);
        }

        Ok(options)
    }

    fn verify_file_lines(&self, files: &[PathBuf]) {
        for f in self.file_lines.files() {
            match *f {
                FileName::Real(ref f) if files.contains(f) => {}
                FileName::Real(_) => {
                    eprintln!("Warning: Extra file listed in file_lines option '{f}'")
                }
                FileName::Stdin => eprintln!("Warning: Not a file '{f}'"),
            }
        }
    }
}

impl CliOptions for GetOptsOptions {
    fn apply_to(self, config: &mut Config) {
        if self.verbose {
            config.set_cli().verbose(Verbosity::Verbose);
        } else if self.quiet {
            config.set_cli().verbose(Verbosity::Quiet);
        } else {
            config.set().verbose(Verbosity::Normal);
        }

        if self.file_lines.is_all() {
            config.set().file_lines(self.file_lines);
        } else {
            config.set_cli().file_lines(self.file_lines);
        }

        if self.unstable_features {
            config.set_cli().unstable_features(self.unstable_features);
        } else {
            config.set().unstable_features(self.unstable_features);
        }
        if let Some(skip_children) = self.skip_children {
            config.set_cli().skip_children(skip_children);
        }
        if let Some(error_on_unformatted) = self.error_on_unformatted {
            config.set_cli().error_on_unformatted(error_on_unformatted);
        }
        if let Some(edition) = self.edition {
            config.set_cli().edition(edition);
        }
        if let Some(edition) = self.style_edition {
            config.set_cli().style_edition(edition);
        }
        if self.check {
            config.set_cli().emit_mode(EmitMode::Diff);
        } else if let Some(emit_mode) = self.emit_mode {
            config.set_cli().emit_mode(emit_mode);
        }
        if self.backup {
            config.set_cli().make_backup(true);
        }
        if let Some(color) = self.color {
            config.set_cli().color(color);
        }
        if self.print_misformatted_file_names {
            config.set_cli().print_misformatted_file_names(true);
        }

        for (key, val) in self.inline_config {
            config.override_value(&key, &val);
        }
    }

    fn config_path(&self) -> Option<&Path> {
        self.config_path.as_deref()
    }

    fn edition(&self) -> Option<Edition> {
        self.inline_config
            .get("edition")
            .map_or(self.edition, |e| Edition::from_str(e).ok())
    }

    fn style_edition(&self) -> Option<StyleEdition> {
        self.inline_config
            .get("style_edition")
            .map_or(self.style_edition, |se| StyleEdition::from_str(se).ok())
    }

    fn version(&self) -> Option<Version> {
        self.inline_config
            .get("version")
            .map(|version| Version::from_str(version).ok())
            .flatten()
    }
}

fn edition_from_edition_str<'a>(edition_str: &str) -> Result<'a, Edition> {
    match edition_str {
        "2015" => Ok(Edition::Edition2015),
        "2018" => Ok(Edition::Edition2018),
        "2021" => Ok(Edition::Edition2021),
        "2024" => Ok(Edition::Edition2024),
        _ => Err(OperationError::InvalidEdition),
    }
}

fn style_edition_from_style_edition_str<'a>(edition_str: &str) -> Result<'a, StyleEdition> {
    match edition_str {
        "2015" => Ok(StyleEdition::Edition2015),
        "2018" => Ok(StyleEdition::Edition2018),
        "2021" => Ok(StyleEdition::Edition2021),
        "2024" => Ok(StyleEdition::Edition2024),
        "2027" => Ok(StyleEdition::Edition2027),
        _ => Err(OperationError::InvalidStyleEdition),
    }
}

fn emit_mode_from_emit_str<'a>(emit_str: &str) -> Result<'a, EmitMode> {
    match emit_str {
        "files" => Ok(EmitMode::Files),
        "stdout" => Ok(EmitMode::Stdout),
        "coverage" => Ok(EmitMode::Coverage),
        "checkstyle" => Ok(EmitMode::Checkstyle),
        "json" => Ok(EmitMode::Json),
        _ => Err(OperationError::InvalidEmit),
    }
}
