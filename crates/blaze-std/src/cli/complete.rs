//! Multi-shell completion script generators (Fish, Nushell, Bash, Zsh) and sans-IO dynamic
//! `__complete` planning engine for [`crate::cli::CommandSpec`].
//!
//! - Script generation ([`render_completions_into`]) is zero-allocation, iterative (bounded by
//!   [`MAX_SUBCOMMAND_DEPTH`]), and wires both static metadata (subcommands, aliases, flags,
//!   options, `possible_values`, [`ValueHint`]) and dynamic `<bin> __complete` callbacks
//!   ([`ValueCompleter::Dynamic`] and [`ValueCompleter::Prefixed`]).
//! - Dynamic completion planning ([`resolve_complete_target`], [`plan_completions_in`]) is
//!   strictly sans-IO: it resolves the active command and cursor target, emits matching static
//!   candidates, and returns typed [`DynamicNeed`] requests for the binary's host driver to
//!   fulfill from workspace/cache/network sources.

use core::alloc::Allocator;
use core::fmt::{self, Write as _};
use core::str::FromStr;

use blaze_own::{AllocFailure, String, Vec};

use super::{
    CommandSpec, MAX_SUBCOMMAND_DEPTH, OptSpec, PositionalSpec, PossibleValue, SubcommandSpec,
    TryStringWriter, ValueCompleter, ValueHint, find_long_opt, find_short_flag, find_short_opt,
    find_subcommand, has_long, has_short, has_visible_possible_values,
};

/// Stack capacity for iterative command-tree traversals (`root` + `MAX_SUBCOMMAND_DEPTH` levels).
const TREE_STACK_CAP: usize = MAX_SUBCOMMAND_DEPTH + 1;

/// Maximum distinct dynamic completer kinds emitted as Nushell helper functions per spec.
const MAX_DYNAMIC_KINDS: usize = 64;

/// Target shell for completion script generation and dynamic candidate formatting.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Shell {
    /// Fish shell (`<bin>.fish`).
    Fish,
    /// Nushell (`<bin>.nu`).
    Nushell,
    /// GNU Bash (`<bin>.bash`).
    Bash,
    /// Zsh (`_<bin>`).
    Zsh,
}

/// Error returned when parsing an unrecognized shell name via [`FromStr`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UnknownShell;

impl fmt::Display for UnknownShell {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("bstd::cli::complete: unknown shell (expected one of: fish, nushell, nu, bash, zsh)")
    }
}

impl core::error::Error for UnknownShell {}

impl Shell {
    /// Canonical lowercase shell identifier (`"fish"`, `"nushell"`, `"bash"`, `"zsh"`).
    #[inline]
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Shell::Fish => "fish",
            Shell::Nushell => "nushell",
            Shell::Bash => "bash",
            Shell::Zsh => "zsh",
        }
    }

    /// File extension associated with this shell's completion script.
    #[inline]
    #[must_use]
    pub const fn extension(self) -> &'static str {
        match self {
            Shell::Fish => "fish",
            Shell::Nushell => "nu",
            Shell::Bash => "bash",
            Shell::Zsh => "zsh",
        }
    }

    /// Write the conventional completion filename for `bin_name` into `out`
    /// (`<bin>.fish`, `<bin>.nu`, `<bin>.bash`, or `_<bin>` for Zsh).
    pub fn write_default_filename<W: fmt::Write>(
        self,
        bin_name: &str,
        out: &mut W,
    ) -> fmt::Result {
        match self {
            Shell::Fish => write!(out, "{bin_name}.fish"),
            Shell::Nushell => write!(out, "{bin_name}.nu"),
            Shell::Bash => write!(out, "{bin_name}.bash"),
            Shell::Zsh => write!(out, "_{bin_name}"),
        }
    }

    /// Allocate the conventional completion filename for `bin_name` in `alloc`.
    pub fn default_filename_in<A: Allocator + Copy>(
        self,
        bin_name: &str,
        alloc: A,
    ) -> Result<String<A>, AllocFailure> {
        let mut buf = String::new_in(alloc);
        let mut writer = TryStringWriter { buf: &mut buf, err: None };
        if self.write_default_filename(bin_name, &mut writer).is_err() {
            let len = writer.buf.len();
            return Err(writer.err.unwrap_or(AllocFailure::CapacityOverflow {
                what: "bstd::cli::complete::Shell::default_filename_in",
                len,
                additional: 1,
            }));
        }
        Ok(buf)
    }
}

impl fmt::Display for Shell {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl FromStr for Shell {
    type Err = UnknownShell;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        if s.eq_ignore_ascii_case("fish") {
            Ok(Shell::Fish)
        } else if s.eq_ignore_ascii_case("nu") || s.eq_ignore_ascii_case("nushell") {
            Ok(Shell::Nushell)
        } else if s.eq_ignore_ascii_case("bash") {
            Ok(Shell::Bash)
        } else if s.eq_ignore_ascii_case("zsh") {
            Ok(Shell::Zsh)
        } else {
            Err(UnknownShell)
        }
    }
}

/// One completion candidate returned by static planning or a dynamic `__complete` provider.
pub struct Candidate<A: Allocator> {
    /// Text inserted into the user's command line.
    pub value: String<A>,
    /// Optional human-readable description displayed alongside `value`.
    pub description: String<A>,
    /// Optional grouping label (for example `"commands"` or `"flags"`).
    pub group: Option<String<A>>,
}

impl<A: Allocator + Copy> Candidate<A> {
    /// Construct a [`Candidate`] with no group in `alloc`.
    pub fn new_in(
        value: &str,
        description: &str,
        alloc: A,
    ) -> Result<Self, AllocFailure> {
        Ok(Self {
            value: String::try_from_str_in(value, alloc)?,
            description: String::try_from_str_in(description, alloc)?,
            group: None,
        })
    }

    /// Construct a [`Candidate`] with an explicit group label in `alloc`.
    pub fn with_group_in(
        value: &str,
        description: &str,
        group: &str,
        alloc: A,
    ) -> Result<Self, AllocFailure> {
        Ok(Self {
            value: String::try_from_str_in(value, alloc)?,
            description: String::try_from_str_in(description, alloc)?,
            group: Some(String::try_from_str_in(group, alloc)?),
        })
    }
}

impl<A: Allocator> fmt::Debug for Candidate<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Candidate")
            .field("value", &self.value.as_str())
            .field("description", &self.description.as_str())
            .field("group", &self.group.as_ref().map(String::as_str))
            .finish()
    }
}

impl<A: Allocator> PartialEq for Candidate<A> {
    fn eq(&self, other: &Self) -> bool {
        self.value.as_str() == other.value.as_str()
            && self.description.as_str() == other.description.as_str()
            && self.group.as_ref().map(String::as_str) == other.group.as_ref().map(String::as_str)
    }
}

impl<A: Allocator> Eq for Candidate<A> {}

/// Syntactic completion position resolved from `(root, words, cursor_index)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CompleteTarget<'a> {
    /// Completing a subcommand name (or a root/subcommand positional when both are accepted).
    SubcommandOrFlag { command: &'a CommandSpec<'a>, prefix: &'a str },
    /// Completing a `-short` or `--long` flag/option name.
    FlagName { command: &'a CommandSpec<'a>, prefix: &'a str },
    /// Completing the value of `opt` (with optional `inline_flag` such as `Some("--color=")`).
    OptValue {
        command: &'a CommandSpec<'a>,
        opt: &'a OptSpec<'a>,
        prefix: &'a str,
        inline_flag: Option<&'a str>,
    },
    /// Completing a positional argument at 0-based `positional_index`.
    Positional {
        command: &'a CommandSpec<'a>,
        positional: Option<&'a PositionalSpec<'a>>,
        positional_index: usize,
        prefix: &'a str,
    },
}

/// One dynamic completion query requested by [`plan_completions_in`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DynamicNeed<'a> {
    /// Provider kind from [`ValueCompleter::Dynamic`] or [`ValueCompleter::Prefixed`].
    pub kind: &'a str,
    /// Query substring after stripping `trigger_prefix` (if any).
    pub query: &'a str,
    /// Prefix that triggered completion (for example `Some("github:")`), or `None` for
    /// unconditional [`ValueCompleter::Dynamic`].
    pub trigger_prefix: Option<&'a str>,
}

/// Complete sans-IO plan returned by [`plan_completions_in`].
pub struct CompletePlan<'a, A: Allocator> {
    /// Candidates already resolved purely from the declarative [`CommandSpec`].
    pub static_candidates: Vec<Candidate<A>, A>,
    /// Dynamic providers the host driver should query and append to `static_candidates`.
    pub dynamic: Vec<DynamicNeed<'a>, A>,
    /// Semantic hint for fallback file/directory completion.
    pub value_hint: ValueHint,
}

impl<A: Allocator> fmt::Debug for CompletePlan<'_, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompletePlan")
            .field("static_candidates", &self.static_candidates.as_slice())
            .field("dynamic", &self.dynamic.as_slice())
            .field("value_hint", &self.value_hint)
            .finish()
    }
}

impl<A: Allocator> PartialEq for CompletePlan<'_, A> {
    fn eq(&self, other: &Self) -> bool {
        self.static_candidates.as_slice() == other.static_candidates.as_slice()
            && self.dynamic.as_slice() == other.dynamic.as_slice()
            && self.value_hint == other.value_hint
    }
}

impl<A: Allocator> Eq for CompletePlan<'_, A> {}

// ---------------------------------------------------------------------------
// Dynamic completion engine (sans-IO)
// ---------------------------------------------------------------------------

fn positional_spec_at<'a>(
    spec: &'a CommandSpec<'a>,
    idx: usize,
) -> Option<&'a PositionalSpec<'a>> {
    if let Some(pos) = spec.positionals.get(idx) {
        return Some(pos);
    }
    spec.positionals.last().filter(|p| p.multiple)
}

/// Walk `words` up to `cursor_index` against `root` to determine what syntactic element is
/// currently being completed.
#[must_use]
pub fn resolve_complete_target<'a>(
    root: &'a CommandSpec<'a>,
    words: &[&'a str],
    cursor_index: usize,
) -> CompleteTarget<'a> {
    if cursor_index == 0 {
        let prefix = words.first().copied().unwrap_or("");
        return CompleteTarget::SubcommandOrFlag { command: root, prefix };
    }

    let mut active = root;
    let mut depth = 0usize;
    let mut positional_index = 0usize;
    let mut after_double_dash = false;
    let mut pending_opt: Option<&'a OptSpec<'a>> = None;
    let mut rest_opt: Option<&'a OptSpec<'a>> = None;

    let stop = cursor_index.min(words.len());
    for idx in 1..stop {
        let Some(&tok) = words.get(idx) else {
            break;
        };
        if after_double_dash {
            positional_index += 1;
            continue;
        }
        if pending_opt.take().is_some() {
            continue;
        }
        if rest_opt.is_some() {
            if !tok.starts_with("--") {
                continue;
            }
            rest_opt = None;
        }
        if tok == "--" {
            after_double_dash = true;
            continue;
        }
        if let Some(rest) = tok.strip_prefix("--") {
            if rest.contains('=') {
                continue;
            }
            if let Some(opt) = find_long_opt(active, rest) {
                if opt.rest_until_flag {
                    rest_opt = Some(opt);
                } else if opt.default_missing_value.is_none() {
                    pending_opt = Some(opt);
                }
            }
            continue;
        }
        if let Some(rest) = tok.strip_prefix('-').filter(|s| !s.is_empty()) {
            for (byte_pos, ch) in rest.char_indices() {
                if find_short_flag(active, ch).is_some() {
                    continue;
                }
                if let Some(opt) = find_short_opt(active, ch) {
                    let tail_start = byte_pos + ch.len_utf8();
                    let has_tail = rest.get(tail_start..).is_some_and(|t| !t.is_empty());
                    if !has_tail {
                        if opt.rest_until_flag {
                            rest_opt = Some(opt);
                        } else if opt.default_missing_value.is_none() {
                            pending_opt = Some(opt);
                        }
                    }
                    break;
                }
                break;
            }
            continue;
        }

        if !active.subcommands.is_empty()
            && positional_index == 0
            && depth < MAX_SUBCOMMAND_DEPTH
        {
            if let Some(sub) = find_subcommand(active, tok) {
                active = sub.spec;
                depth += 1;
                continue;
            }
        }

        positional_index += 1;
    }

    let cur = words.get(cursor_index).copied().unwrap_or("");

    if after_double_dash {
        return CompleteTarget::Positional {
            command: active,
            positional: positional_spec_at(active, positional_index),
            positional_index,
            prefix: cur,
        };
    }

    if let Some(opt) = pending_opt {
        return CompleteTarget::OptValue { command: active, opt, prefix: cur, inline_flag: None };
    }

    if !cur.starts_with("--") {
        if let Some(opt) = rest_opt {
            return CompleteTarget::OptValue { command: active, opt, prefix: cur, inline_flag: None };
        }
    }

    if let Some(rest) = cur.strip_prefix("--") {
        if let Some((name, val)) = rest.split_once('=') {
            if let Some(opt) = find_long_opt(active, name) {
                let inline_flag = cur.get(..2 + name.len() + 1);
                return CompleteTarget::OptValue { command: active, opt, prefix: val, inline_flag };
            }
        }
        return CompleteTarget::FlagName { command: active, prefix: cur };
    }

    if cur.starts_with('-') {
        return CompleteTarget::FlagName { command: active, prefix: cur };
    }

    if !active.subcommands.is_empty() && positional_index == 0 {
        return CompleteTarget::SubcommandOrFlag { command: active, prefix: cur };
    }

    CompleteTarget::Positional {
        command: active,
        positional: positional_spec_at(active, positional_index),
        positional_index,
        prefix: cur,
    }
}

fn push_prefixed_candidate<A: Allocator + Copy>(
    out: &mut Vec<Candidate<A>, A>,
    inline_flag: Option<&str>,
    value: &str,
    description: &str,
    group: Option<&str>,
    alloc: A,
) -> Result<(), AllocFailure> {
    let mut full_val = String::new_in(alloc);
    if let Some(flag_prefix) = inline_flag {
        full_val.try_push_str(flag_prefix)?;
    }
    full_val.try_push_str(value)?;
    let desc = String::try_from_str_in(description, alloc)?;
    let grp = match group {
        Some(g) => Some(String::try_from_str_in(g, alloc)?),
        None => None,
    };
    out.try_push(Candidate { value: full_val, description: desc, group: grp })
        .map_err(|r| r.why)
}

fn fill_value_plan<'a, A: Allocator + Copy>(
    possible_values: &'a [PossibleValue<'a>],
    completers: &'a [ValueCompleter<'a>],
    value_hint: ValueHint,
    prefix: &'a str,
    inline_flag: Option<&'a str>,
    plan: &mut CompletePlan<'a, A>,
    alloc: A,
) -> Result<(), AllocFailure> {
    let mut matched_prefixed = false;

    for &comp in completers {
        match comp {
            ValueCompleter::Dynamic { kind } => {
                plan.dynamic
                    .try_push(DynamicNeed { kind, query: prefix, trigger_prefix: None })
                    .map_err(|r| r.why)?;
            }
            ValueCompleter::Prefixed { prefix: trig, kind } => {
                if let Some(query) = prefix.strip_prefix(trig) {
                    matched_prefixed = true;
                    plan.dynamic
                        .try_push(DynamicNeed { kind, query, trigger_prefix: Some(trig) })
                        .map_err(|r| r.why)?;
                } else if !prefix.is_empty() && trig.starts_with(prefix) {
                    push_prefixed_candidate(
                        &mut plan.static_candidates,
                        inline_flag,
                        trig,
                        kind,
                        None,
                        alloc,
                    )?;
                }
            }
        }
    }

    if !matched_prefixed {
        for pv in possible_values {
            if !pv.hidden && pv.name.starts_with(prefix) {
                push_prefixed_candidate(
                    &mut plan.static_candidates,
                    inline_flag,
                    pv.name,
                    pv.help,
                    None,
                    alloc,
                )?;
            }
        }
        plan.value_hint = value_hint;
    }

    Ok(())
}

fn push_flag_candidates<A: Allocator + Copy>(
    cmd: &CommandSpec<'_>,
    prefix: &str,
    out: &mut Vec<Candidate<A>, A>,
    alloc: A,
) -> Result<(), AllocFailure> {
    let want_long = prefix.is_empty() || prefix == "-" || prefix.starts_with("--");
    let want_short = prefix == "-" || (prefix.starts_with('-') && !prefix.starts_with("--"));

    let mut scratch = String::new_in(alloc);

    if want_long {
        for f in cmd.flags {
            if f.hidden {
                continue;
            }
            scratch.clear();
            scratch.try_push_str("--")?;
            scratch.try_push_str(f.long)?;
            if scratch.as_str().starts_with(prefix) {
                out.try_push(Candidate::with_group_in(scratch.as_str(), f.help, "flags", alloc)?)
                    .map_err(|r| r.why)?;
            }
        }
        for o in cmd.opts {
            if o.hidden {
                continue;
            }
            scratch.clear();
            scratch.try_push_str("--")?;
            scratch.try_push_str(o.long)?;
            if scratch.as_str().starts_with(prefix) {
                out.try_push(Candidate::with_group_in(scratch.as_str(), o.help, "options", alloc)?)
                    .map_err(|r| r.why)?;
            }
        }
        if !has_long(cmd, "help") && "--help".starts_with(prefix) {
            out.try_push(Candidate::with_group_in("--help", "Print help", "flags", alloc)?)
                .map_err(|r| r.why)?;
        }
        if cmd.version.is_some()
            && !has_long(cmd, "version")
            && "--version".starts_with(prefix)
        {
            out.try_push(Candidate::with_group_in("--version", "Print version", "flags", alloc)?)
                .map_err(|r| r.why)?;
        }
    }

    if want_short {
        for f in cmd.flags {
            if f.hidden {
                continue;
            }
            if let Some(ch) = f.short {
                scratch.clear();
                scratch.try_push('-')?;
                scratch.try_push(ch)?;
                if scratch.as_str().starts_with(prefix) {
                    out.try_push(Candidate::with_group_in(
                        scratch.as_str(),
                        f.help,
                        "flags",
                        alloc,
                    )?)
                    .map_err(|r| r.why)?;
                }
            }
        }
        for o in cmd.opts {
            if o.hidden {
                continue;
            }
            if let Some(ch) = o.short {
                scratch.clear();
                scratch.try_push('-')?;
                scratch.try_push(ch)?;
                if scratch.as_str().starts_with(prefix) {
                    out.try_push(Candidate::with_group_in(
                        scratch.as_str(),
                        o.help,
                        "options",
                        alloc,
                    )?)
                    .map_err(|r| r.why)?;
                }
            }
        }
        if !has_long(cmd, "help") && !has_short(cmd, 'h') && "-h".starts_with(prefix) {
            out.try_push(Candidate::with_group_in("-h", "Print help", "flags", alloc)?)
                .map_err(|r| r.why)?;
        }
        if cmd.version.is_some()
            && !has_long(cmd, "version")
            && !has_short(cmd, 'V')
            && "-V".starts_with(prefix)
        {
            out.try_push(Candidate::with_group_in("-V", "Print version", "flags", alloc)?)
                .map_err(|r| r.why)?;
        }
    }

    Ok(())
}

/// Plan static and dynamic completions for `words` at `cursor_index` against `root`.
pub fn plan_completions_in<'a, A: Allocator + Copy>(
    root: &'a CommandSpec<'a>,
    words: &[&'a str],
    cursor_index: usize,
    alloc: A,
) -> Result<CompletePlan<'a, A>, AllocFailure> {
    let mut plan = CompletePlan {
        static_candidates: Vec::new_in(alloc),
        dynamic: Vec::new_in(alloc),
        value_hint: ValueHint::Any,
    };

    let target = resolve_complete_target(root, words, cursor_index);
    match target {
        CompleteTarget::FlagName { command, prefix } => {
            push_flag_candidates(command, prefix, &mut plan.static_candidates, alloc)?;
        }
        CompleteTarget::SubcommandOrFlag { command, prefix } => {
            for sub in command.subcommands {
                if sub.hidden {
                    continue;
                }
                if sub.name.starts_with(prefix) {
                    plan.static_candidates
                        .try_push(Candidate::with_group_in(
                            sub.name,
                            sub.about,
                            "commands",
                            alloc,
                        )?)
                        .map_err(|r| r.why)?;
                }
                if !prefix.is_empty() {
                    for &alias in sub.aliases {
                        if alias.starts_with(prefix) {
                            plan.static_candidates
                                .try_push(Candidate::with_group_in(
                                    alias,
                                    sub.about,
                                    "commands",
                                    alloc,
                                )?)
                                .map_err(|r| r.why)?;
                        }
                    }
                }
            }
            if let Some(pos) = positional_spec_at(command, 0) {
                fill_value_plan(
                    pos.possible_values,
                    pos.completers,
                    pos.value_hint,
                    prefix,
                    None,
                    &mut plan,
                    alloc,
                )?;
            }
        }
        CompleteTarget::OptValue { opt, prefix, inline_flag, .. } => {
            fill_value_plan(
                opt.possible_values,
                opt.completers,
                opt.value_hint,
                prefix,
                inline_flag,
                &mut plan,
                alloc,
            )?;
        }
        CompleteTarget::Positional { positional, prefix, .. } => {
            if let Some(pos) = positional {
                fill_value_plan(
                    pos.possible_values,
                    pos.completers,
                    pos.value_hint,
                    prefix,
                    None,
                    &mut plan,
                    alloc,
                )?;
            }
        }
    }

    Ok(plan)
}

/// POSIX-quote-aware command-line splitter used for Nushell's `--line $context` dynamic protocol.
///
/// Preserves an empty trailing token whenever `line` ends in unescaped whitespace so the final
/// index points at the new word being completed (for example `"blaze run "` -> `["blaze", "run", ""]`).
pub fn split_command_line_in<A: Allocator + Copy>(
    line: &str,
    alloc: A,
) -> Result<Vec<String<A>, A>, AllocFailure> {
    let mut out = Vec::new_in(alloc);
    if line.is_empty() {
        return Ok(out);
    }

    let mut cur = String::new_in(alloc);
    let mut in_token = false;
    let mut in_single = false;
    let mut in_double = false;
    let mut escaped = false;
    let mut trailing_ws = false;

    for ch in line.chars() {
        if escaped {
            cur.try_push(ch)?;
            in_token = true;
            escaped = false;
            trailing_ws = false;
            continue;
        }
        if in_single {
            if ch == '\'' {
                in_single = false;
            } else {
                cur.try_push(ch)?;
            }
            in_token = true;
            trailing_ws = false;
            continue;
        }
        if in_double {
            match ch {
                '"' => in_double = false,
                '\\' => escaped = true,
                _ => cur.try_push(ch)?,
            }
            in_token = true;
            trailing_ws = false;
            continue;
        }
        match ch {
            '\'' => {
                in_single = true;
                in_token = true;
                trailing_ws = false;
            }
            '"' => {
                in_double = true;
                in_token = true;
                trailing_ws = false;
            }
            '\\' => {
                escaped = true;
                in_token = true;
                trailing_ws = false;
            }
            c if c.is_ascii_whitespace() => {
                if in_token {
                    let finished = core::mem::replace(&mut cur, String::new_in(alloc));
                    out.try_push(finished).map_err(|r| r.why)?;
                    in_token = false;
                }
                trailing_ws = true;
            }
            other => {
                cur.try_push(other)?;
                in_token = true;
                trailing_ws = false;
            }
        }
    }

    if in_token {
        out.try_push(cur).map_err(|r| r.why)?;
    } else if trailing_ws && !out.is_empty() {
        out.try_push(String::new_in(alloc)).map_err(|r| r.why)?;
    }

    Ok(out)
}

fn write_sanitized_field<W: fmt::Write>(text: &str, out: &mut W) -> fmt::Result {
    for ch in text.chars() {
        match ch {
            '\t' | '\r' | '\n' => out.write_char(' ')?,
            _ => out.write_char(ch)?,
        }
    }
    Ok(())
}

/// Format completion candidates for `<bin> __complete --shell <shell>` output into `out`.
///
/// - [`Shell::Bash`]: one value per line (`value\n`).
/// - [`Shell::Fish`], [`Shell::Nushell`], [`Shell::Zsh`]: `value\tdescription\n` (or `value\n`
///   when `description` is empty), matching the generated scripts' parsers.
pub fn format_candidates_into<A: Allocator, W: fmt::Write>(
    shell: Shell,
    candidates: &[Candidate<A>],
    out: &mut W,
) -> fmt::Result {
    for cand in candidates {
        write_sanitized_field(cand.value.as_str(), out)?;
        match shell {
            Shell::Bash => {}
            Shell::Fish | Shell::Nushell | Shell::Zsh => {
                if !cand.description.is_empty() {
                    out.write_char('\t')?;
                    write_sanitized_field(cand.description.as_str(), out)?;
                }
            }
        }
        out.write_char('\n')?;
    }
    Ok(())
}

/// Format completion candidates into a freshly allocated [`String`] in `alloc`.
pub fn format_candidates_in<A: Allocator + Copy>(
    shell: Shell,
    candidates: &[Candidate<A>],
    alloc: A,
) -> Result<String<A>, AllocFailure> {
    let mut buf = String::new_in(alloc);
    let mut writer = TryStringWriter { buf: &mut buf, err: None };
    if format_candidates_into(shell, candidates, &mut writer).is_err() {
        let len = writer.buf.len();
        return Err(writer.err.unwrap_or(AllocFailure::CapacityOverflow {
            what: "bstd::cli::complete::format_candidates_in",
            len,
            additional: 1,
        }));
    }
    Ok(buf)
}

// ---------------------------------------------------------------------------
// Shell completion script generators (zero-alloc fmt::Write)
// ---------------------------------------------------------------------------

/// Render a full completion script for `root` targeting `shell` directly into `out`.
pub fn render_completions_into<W: fmt::Write>(
    root: &CommandSpec<'_>,
    shell: Shell,
    out: &mut W,
) -> fmt::Result {
    match shell {
        Shell::Fish => render_fish(root, out),
        Shell::Nushell => render_nushell(root, out),
        Shell::Bash => render_bash(root, out),
        Shell::Zsh => render_zsh(root, out),
    }
}

/// Render a full completion script for `root` targeting `shell` into a [`String`] in `alloc`.
pub fn render_completions_in<A: Allocator + Copy>(
    root: &CommandSpec<'_>,
    shell: Shell,
    alloc: A,
) -> Result<String<A>, AllocFailure> {
    let mut buf = String::new_in(alloc);
    let mut writer = TryStringWriter { buf: &mut buf, err: None };
    if render_completions_into(root, shell, &mut writer).is_err() {
        let len = writer.buf.len();
        return Err(writer.err.unwrap_or(AllocFailure::CapacityOverflow {
            what: "bstd::cli::complete::render_completions_in",
            len,
            additional: 1,
        }));
    }
    Ok(buf)
}

fn write_ident<W: fmt::Write>(text: &str, out: &mut W) -> fmt::Result {
    for ch in text.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.write_char(ch)?;
        } else {
            out.write_char('_')?;
        }
    }
    Ok(())
}

fn write_lower_param<W: fmt::Write>(text: &str, out: &mut W) -> fmt::Result {
    for ch in text.chars() {
        if ch.is_ascii_alphanumeric() {
            out.write_char(ch.to_ascii_lowercase())?;
        } else {
            out.write_char('_')?;
        }
    }
    Ok(())
}

fn write_fish_sq<W: fmt::Write>(text: &str, out: &mut W) -> fmt::Result {
    for ch in text.chars() {
        match ch {
            '\\' => out.write_str("\\\\")?,
            '\'' => out.write_str("\\'")?,
            '\r' | '\n' => out.write_char(' ')?,
            _ => out.write_char(ch)?,
        }
    }
    Ok(())
}

fn write_nu_dq<W: fmt::Write>(text: &str, out: &mut W) -> fmt::Result {
    for ch in text.chars() {
        match ch {
            '\\' => out.write_str("\\\\")?,
            '"' => out.write_str("\\\"")?,
            '\t' => out.write_str("\\t")?,
            '\r' | '\n' => out.write_char(' ')?,
            _ => out.write_char(ch)?,
        }
    }
    Ok(())
}

fn write_bash_sq<W: fmt::Write>(text: &str, out: &mut W) -> fmt::Result {
    for ch in text.chars() {
        match ch {
            '\'' => out.write_str("'\\''")?,
            '\r' | '\n' => out.write_char(' ')?,
            _ => out.write_char(ch)?,
        }
    }
    Ok(())
}

fn write_zsh_sq_desc<W: fmt::Write>(text: &str, out: &mut W) -> fmt::Result {
    for ch in text.chars() {
        match ch {
            '\'' => out.write_str("'\\''")?,
            '[' => out.write_str("\\[")?,
            ']' => out.write_str("\\]")?,
            ':' => out.write_str("\\:")?,
            '\r' | '\n' => out.write_char(' ')?,
            _ => out.write_char(ch)?,
        }
    }
    Ok(())
}

fn has_visible_subcommands(spec: &CommandSpec<'_>) -> bool {
    spec.subcommands.iter().any(|s| !s.hidden)
}

fn has_dynamic_completer(completers: &[ValueCompleter<'_>]) -> bool {
    completers.iter().any(|c| matches!(c, ValueCompleter::Dynamic { .. }))
}

fn first_completer_kind<'a>(completers: &'a [ValueCompleter<'a>]) -> Option<&'a str> {
    completers.first().map(|c| match *c {
        ValueCompleter::Dynamic { kind } | ValueCompleter::Prefixed { kind, .. } => kind,
    })
}

fn is_path_hint(hint: ValueHint) -> bool {
    matches!(hint, ValueHint::FilePath | ValueHint::DirPath | ValueHint::AnyPath | ValueHint::ExecutablePath)
}

// ---------------------------------------------------------------------------
// Fish generator
// ---------------------------------------------------------------------------

fn write_fish_condition<W: fmt::Write>(
    path_subs: &[&SubcommandSpec<'_>],
    cmd: &CommandSpec<'_>,
    out: &mut W,
) -> fmt::Result {
    let cmd_has_subs = has_visible_subcommands(cmd);
    if path_subs.is_empty() {
        if cmd_has_subs {
            out.write_str(" -n '__fish_use_subcommand'")?;
        }
        return Ok(());
    }

    out.write_str(" -n '")?;
    for (idx, sub) in path_subs.iter().enumerate() {
        if idx > 0 {
            out.write_str("; and ")?;
        }
        out.write_str("__fish_seen_subcommand_from ")?;
        write_fish_sq(sub.name, out)?;
        for alias in sub.aliases {
            out.write_char(' ')?;
            write_fish_sq(alias, out)?;
        }
    }
    if cmd_has_subs {
        out.write_str("; and not __fish_seen_subcommand_from")?;
        for child in cmd.subcommands {
            if child.hidden {
                continue;
            }
            out.write_char(' ')?;
            write_fish_sq(child.name, out)?;
            for alias in child.aliases {
                out.write_char(' ')?;
                write_fish_sq(alias, out)?;
            }
        }
    }
    out.write_char('\'')
}

fn write_fish_possible_values<W: fmt::Write>(
    values: &[PossibleValue<'_>],
    out: &mut W,
) -> fmt::Result {
    out.write_str(" -a '")?;
    let mut first = true;
    for pv in values {
        if pv.hidden {
            continue;
        }
        if !first {
            out.write_char(' ')?;
        }
        first = false;
        write_fish_sq(pv.name, out)?;
    }
    out.write_char('\'')
}

fn render_fish_command<W: fmt::Write>(
    bin: &str,
    path_subs: &[&SubcommandSpec<'_>],
    cmd: &CommandSpec<'_>,
    out: &mut W,
) -> fmt::Result {
    // Subcommands of this node.
    for sub in cmd.subcommands {
        if sub.hidden {
            continue;
        }
        out.write_str("complete -c ")?;
        out.write_str(bin)?;
        write_fish_condition(path_subs, cmd, out)?;
        out.write_str(" -f -a '")?;
        write_fish_sq(sub.name, out)?;
        out.write_char('\'')?;
        if !sub.about.is_empty() {
            out.write_str(" -d '")?;
            write_fish_sq(sub.about, out)?;
            out.write_char('\'')?;
        }
        out.write_char('\n')?;

        for alias in sub.aliases {
            out.write_str("complete -c ")?;
            out.write_str(bin)?;
            write_fish_condition(path_subs, cmd, out)?;
            out.write_str(" -f -a '")?;
            write_fish_sq(alias, out)?;
            out.write_char('\'')?;
            if !sub.about.is_empty() {
                out.write_str(" -d '")?;
                write_fish_sq(sub.about, out)?;
                out.write_char('\'')?;
            }
            out.write_char('\n')?;
        }
    }

    // Flags.
    for f in cmd.flags {
        if f.hidden {
            continue;
        }
        out.write_str("complete -c ")?;
        out.write_str(bin)?;
        write_fish_condition(path_subs, cmd, out)?;
        if let Some(ch) = f.short {
            write!(out, " -s {ch}")?;
        }
        out.write_str(" -l ")?;
        out.write_str(f.long)?;
        if !f.help.is_empty() {
            out.write_str(" -d '")?;
            write_fish_sq(f.help, out)?;
            out.write_char('\'')?;
        }
        out.write_char('\n')?;
    }

    // Built-in help / version flags.
    if !has_long(cmd, "help") {
        out.write_str("complete -c ")?;
        out.write_str(bin)?;
        write_fish_condition(path_subs, cmd, out)?;
        if !has_short(cmd, 'h') {
            out.write_str(" -s h")?;
        }
        out.write_str(" -l help -d 'Print help'\n")?;
    }
    if cmd.version.is_some() && !has_long(cmd, "version") {
        out.write_str("complete -c ")?;
        out.write_str(bin)?;
        write_fish_condition(path_subs, cmd, out)?;
        if !has_short(cmd, 'V') {
            out.write_str(" -s V")?;
        }
        out.write_str(" -l version -d 'Print version'\n")?;
    }

    // Options.
    for o in cmd.opts {
        if o.hidden {
            continue;
        }
        out.write_str("complete -c ")?;
        out.write_str(bin)?;
        write_fish_condition(path_subs, cmd, out)?;
        if let Some(ch) = o.short {
            write!(out, " -s {ch}")?;
        }
        out.write_str(" -l ")?;
        out.write_str(o.long)?;
        if !o.completers.is_empty() {
            if has_dynamic_completer(o.completers) && !is_path_hint(o.value_hint) {
                out.write_str(" -x")?;
            } else {
                out.write_str(" -r")?;
            }
            out.write_str(" -a '(__")?;
            write_ident(bin, out)?;
            out.write_str("_dynamic_complete)'")?;
        } else if has_visible_possible_values(o.possible_values) {
            out.write_str(" -x")?;
            write_fish_possible_values(o.possible_values, out)?;
        } else {
            match o.value_hint {
                ValueHint::DirPath => out.write_str(" -x -a '(__fish_complete_directories)'")?,
                ValueHint::FilePath | ValueHint::AnyPath | ValueHint::ExecutablePath => {
                    out.write_str(" -r -F")?;
                }
                ValueHint::CommandName => out.write_str(" -x -a '(__fish_complete_command)'")?,
                ValueHint::Username => out.write_str(" -x -a '(__fish_complete_users)'")?,
                ValueHint::Host => out.write_str(" -x -a '(__fish_print_hostnames)'")?,
                ValueHint::Any | ValueHint::Url | ValueHint::Email => out.write_str(" -r")?,
            }
        }
        if !o.help.is_empty() {
            out.write_str(" -d '")?;
            write_fish_sq(o.help, out)?;
            out.write_char('\'')?;
        }
        out.write_char('\n')?;
    }

    // Positionals.
    for pos in cmd.positionals {
        if !pos.completers.is_empty() {
            out.write_str("complete -c ")?;
            out.write_str(bin)?;
            write_fish_condition(path_subs, cmd, out)?;
            if has_dynamic_completer(pos.completers) && !is_path_hint(pos.value_hint) {
                out.write_str(" -f")?;
            }
            out.write_str(" -a '(__")?;
            write_ident(bin, out)?;
            out.write_str("_dynamic_complete)'\n")?;
        }
        if has_visible_possible_values(pos.possible_values) {
            out.write_str("complete -c ")?;
            out.write_str(bin)?;
            write_fish_condition(path_subs, cmd, out)?;
            out.write_str(" -f")?;
            write_fish_possible_values(pos.possible_values, out)?;
            out.write_char('\n')?;
        } else {
            match pos.value_hint {
                ValueHint::DirPath => {
                    out.write_str("complete -c ")?;
                    out.write_str(bin)?;
                    write_fish_condition(path_subs, cmd, out)?;
                    out.write_str(" -f -a '(__fish_complete_directories)'\n")?;
                }
                ValueHint::FilePath | ValueHint::AnyPath | ValueHint::ExecutablePath => {
                    out.write_str("complete -c ")?;
                    out.write_str(bin)?;
                    write_fish_condition(path_subs, cmd, out)?;
                    out.write_str(" -F\n")?;
                }
                ValueHint::Any
                | ValueHint::CommandName
                | ValueHint::Url
                | ValueHint::Email
                | ValueHint::Host
                | ValueHint::Username => {}
            }
        }
    }

    Ok(())
}

fn render_fish<W: fmt::Write>(root: &CommandSpec<'_>, out: &mut W) -> fmt::Result {
    let bin = root.name;
    writeln!(out, "# Fish completions for {bin} (generated by bstd::cli)")?;
    out.write_str("function __")?;
    write_ident(bin, out)?;
    out.write_str("_dynamic_complete\n")?;
    out.write_str("    set -l tokens (commandline -opc)\n")?;
    out.write_str("    set -l current (commandline -ct)\n")?;
    out.write_str("    set -l idx (count $tokens)\n")?;
    writeln!(
        out,
        "    command {bin} __complete --shell fish --index $idx -- $tokens $current 2>/dev/null"
    )?;
    out.write_str("end\n\n")?;

    let mut stack: [Option<(&CommandSpec<'_>, usize)>; TREE_STACK_CAP] = [None; TREE_STACK_CAP];
    let mut path_buf: [&SubcommandSpec<'_>; TREE_STACK_CAP] = {
        // Placeholder array overwritten before slicing to `path_len`.
        const DUMMY_CMD: CommandSpec<'static> = CommandSpec { name: "", .. };
        const DUMMY_SUB: SubcommandSpec<'static> =
            SubcommandSpec { name: "", spec: &DUMMY_CMD, .. };
        [&DUMMY_SUB; TREE_STACK_CAP]
    };

    render_fish_command(bin, &[], root, out)?;
    let mut sp = 0usize;
    let mut path_len = 0usize;
    if let Some(slot) = stack.get_mut(sp) {
        *slot = Some((root, 0));
        sp += 1;
    }

    while sp > 0 {
        sp -= 1;
        let Some((cmd, next_idx)) = stack.get_mut(sp).and_then(Option::take) else {
            break;
        };
        if next_idx >= cmd.subcommands.len() {
            path_len = path_len.saturating_sub(1);
            continue;
        }
        if let Some(slot) = stack.get_mut(sp) {
            *slot = Some((cmd, next_idx + 1));
            sp += 1;
        }
        let Some(sub) = cmd.subcommands.get(next_idx) else {
            continue;
        };
        if sub.hidden || path_len >= MAX_SUBCOMMAND_DEPTH || sp >= TREE_STACK_CAP {
            continue;
        }
        if let Some(b) = path_buf.get_mut(path_len) {
            *b = sub;
        }
        path_len += 1;
        let active_path = path_buf.get(..path_len).unwrap_or(&[]);
        render_fish_command(bin, active_path, sub.spec, out)?;
        if let Some(slot) = stack.get_mut(sp) {
            *slot = Some((sub.spec, 0));
            sp += 1;
        }
    }

    Ok(())
}

// ---------------------------------------------------------------------------
// Nushell generator
// ---------------------------------------------------------------------------

fn record_kind<'a>(kinds: &mut [Option<&'a str>; MAX_DYNAMIC_KINDS], count: &mut usize, kind: &'a str) {
    for idx in 0..*count {
        if kinds.get(idx).and_then(|k| *k) == Some(kind) {
            return;
        }
    }
    if let Some(slot) = kinds.get_mut(*count) {
        *slot = Some(kind);
        *count += 1;
    }
}

fn collect_dynamic_kinds<'r, 'a: 'r>(
    root: &'r CommandSpec<'a>,
    kinds: &mut [Option<&'a str>; MAX_DYNAMIC_KINDS],
) -> usize {
    let mut count = 0usize;
    let mut stack: [Option<(&'r CommandSpec<'a>, usize)>; TREE_STACK_CAP] = [None; TREE_STACK_CAP];
    let mut sp = 0usize;

    let collect_cmd = |cmd: &CommandSpec<'a>,
                       ks: &mut [Option<&'a str>; MAX_DYNAMIC_KINDS],
                       n: &mut usize| {
        for o in cmd.opts {
            if o.hidden {
                continue;
            }
            for &c in o.completers {
                match c {
                    ValueCompleter::Dynamic { kind } | ValueCompleter::Prefixed { kind, .. } => {
                        record_kind(ks, n, kind);
                    }
                }
            }
        }
        for p in cmd.positionals {
            for &c in p.completers {
                match c {
                    ValueCompleter::Dynamic { kind } | ValueCompleter::Prefixed { kind, .. } => {
                        record_kind(ks, n, kind);
                    }
                }
            }
        }
    };

    collect_cmd(root, kinds, &mut count);
    if let Some(slot) = stack.get_mut(sp) {
        *slot = Some((root, 0));
        sp += 1;
    }

    while sp > 0 {
        sp -= 1;
        let Some((cmd, next_idx)) = stack.get_mut(sp).and_then(Option::take) else {
            break;
        };
        if next_idx >= cmd.subcommands.len() {
            continue;
        }
        if let Some(slot) = stack.get_mut(sp) {
            *slot = Some((cmd, next_idx + 1));
            sp += 1;
        }
        let Some(sub) = cmd.subcommands.get(next_idx) else {
            continue;
        };
        if sub.hidden || sp >= TREE_STACK_CAP {
            continue;
        }
        collect_cmd(sub.spec, kinds, &mut count);
        if let Some(slot) = stack.get_mut(sp) {
            *slot = Some((sub.spec, 0));
            sp += 1;
        }
    }

    count
}

fn write_nu_path<W: fmt::Write>(path: &[&str], out: &mut W) -> fmt::Result {
    for (idx, seg) in path.iter().enumerate() {
        if idx > 0 {
            out.write_char(' ')?;
        }
        write_nu_dq(seg, out)?;
    }
    Ok(())
}

fn write_nu_static_completer<W: fmt::Write>(
    path: &[&str],
    arg_name: &str,
    values: &[PossibleValue<'_>],
    out: &mut W,
) -> fmt::Result {
    out.write_str("def \"nu-complete ")?;
    write_nu_path(path, out)?;
    out.write_char(' ')?;
    write_nu_dq(arg_name, out)?;
    out.write_str("\" [] {\n    [\n")?;
    for pv in values {
        if pv.hidden {
            continue;
        }
        out.write_str("        { value: \"")?;
        write_nu_dq(pv.name, out)?;
        out.write_str("\", description: \"")?;
        write_nu_dq(pv.help, out)?;
        out.write_str("\" }\n")?;
    }
    out.write_str("    ]\n}\n\n")
}

fn write_nu_type<W: fmt::Write>(
    bin: &str,
    path: &[&str],
    arg_name: &str,
    completers: &[ValueCompleter<'_>],
    possible_values: &[PossibleValue<'_>],
    value_hint: ValueHint,
    out: &mut W,
) -> fmt::Result {
    if let Some(kind) = first_completer_kind(completers) {
        out.write_str("string@\"nu-complete ")?;
        write_nu_dq(bin, out)?;
        out.write_char(' ')?;
        write_nu_dq(kind, out)?;
        out.write_char('"')
    } else if has_visible_possible_values(possible_values) {
        out.write_str("string@\"nu-complete ")?;
        write_nu_path(path, out)?;
        out.write_char(' ')?;
        write_nu_dq(arg_name, out)?;
        out.write_char('"')
    } else {
        match value_hint {
            ValueHint::DirPath => out.write_str("directory"),
            ValueHint::FilePath | ValueHint::AnyPath | ValueHint::ExecutablePath => {
                out.write_str("path")
            }
            ValueHint::Any
            | ValueHint::CommandName
            | ValueHint::Url
            | ValueHint::Email
            | ValueHint::Host
            | ValueHint::Username => out.write_str("string"),
        }
    }
}

fn write_nu_extern<W: fmt::Write>(
    bin: &str,
    canonical_path: &[&str],
    extern_path: &[&str],
    cmd: &CommandSpec<'_>,
    out: &mut W,
) -> fmt::Result {
    if !cmd.about.is_empty() {
        out.write_str("# ")?;
        write_sanitized_field(cmd.about, out)?;
        out.write_char('\n')?;
    }
    out.write_str("export extern \"")?;
    write_nu_path(extern_path, out)?;
    out.write_str("\" [\n")?;

    for f in cmd.flags {
        if f.hidden {
            continue;
        }
        out.write_str("    --")?;
        out.write_str(f.long)?;
        if let Some(ch) = f.short {
            write!(out, "(-{ch})")?;
        }
        if !f.help.is_empty() {
            out.write_str(" # ")?;
            write_sanitized_field(f.help, out)?;
        }
        out.write_char('\n')?;
    }

    for o in cmd.opts {
        if o.hidden {
            continue;
        }
        out.write_str("    --")?;
        out.write_str(o.long)?;
        if let Some(ch) = o.short {
            write!(out, "(-{ch})")?;
        }
        out.write_str(": ")?;
        write_nu_type(
            bin,
            canonical_path,
            o.long,
            o.completers,
            o.possible_values,
            o.value_hint,
            out,
        )?;
        if !o.help.is_empty() {
            out.write_str(" # ")?;
            write_sanitized_field(o.help, out)?;
        }
        out.write_char('\n')?;
    }

    if !has_long(cmd, "help") {
        out.write_str("    --help")?;
        if !has_short(cmd, 'h') {
            out.write_str("(-h)")?;
        }
        out.write_str(" # Print help\n")?;
    }
    if cmd.version.is_some() && !has_long(cmd, "version") {
        out.write_str("    --version")?;
        if !has_short(cmd, 'V') {
            out.write_str("(-V)")?;
        }
        out.write_str(" # Print version\n")?;
    }

    for pos in cmd.positionals {
        out.write_str("    ")?;
        if pos.multiple {
            out.write_str("...")?;
        }
        write_lower_param(pos.name, out)?;
        if !pos.multiple && !pos.required {
            out.write_char('?')?;
        }
        out.write_str(": ")?;
        write_nu_type(
            bin,
            canonical_path,
            pos.name,
            pos.completers,
            pos.possible_values,
            pos.value_hint,
            out,
        )?;
        if !pos.help.is_empty() {
            out.write_str(" # ")?;
            write_sanitized_field(pos.help, out)?;
        }
        out.write_char('\n')?;
    }

    out.write_str("]\n\n")
}

fn render_nushell_command<W: fmt::Write>(
    bin: &str,
    path: &[&str],
    aliases: &[&str],
    cmd: &CommandSpec<'_>,
    out: &mut W,
) -> fmt::Result {
    // Emit static possible_values helpers for this command.
    for o in cmd.opts {
        if !o.hidden && o.completers.is_empty() && has_visible_possible_values(o.possible_values) {
            write_nu_static_completer(path, o.long, o.possible_values, out)?;
        }
    }
    for pos in cmd.positionals {
        if pos.completers.is_empty() && has_visible_possible_values(pos.possible_values) {
            write_nu_static_completer(path, pos.name, pos.possible_values, out)?;
        }
    }

    write_nu_extern(bin, path, path, cmd, out)?;

    if !aliases.is_empty() && path.len() > 1 {
        let mut alias_path = [""; TREE_STACK_CAP];
        let parent_len = path.len() - 1;
        for i in 0..parent_len {
            if let (Some(dst), Some(&src)) = (alias_path.get_mut(i), path.get(i)) {
                *dst = src;
            }
        }
        for &alias in aliases {
            if let Some(last) = alias_path.get_mut(parent_len) {
                *last = alias;
            }
            let slice = alias_path.get(..path.len()).unwrap_or(&[]);
            write_nu_extern(bin, path, slice, cmd, out)?;
        }
    }

    Ok(())
}

fn render_nushell<W: fmt::Write>(root: &CommandSpec<'_>, out: &mut W) -> fmt::Result {
    let bin = root.name;
    writeln!(out, "# Nushell completions for {bin} (generated by bstd::cli)\n")?;

    let mut kinds: [Option<&str>; MAX_DYNAMIC_KINDS] = [None; MAX_DYNAMIC_KINDS];
    let kind_count = collect_dynamic_kinds(root, &mut kinds);
    for idx in 0..kind_count {
        let Some(kind) = kinds.get(idx).and_then(|k| *k) else {
            continue;
        };
        out.write_str("def \"nu-complete ")?;
        write_nu_dq(bin, out)?;
        out.write_char(' ')?;
        write_nu_dq(kind, out)?;
        out.write_str("\" [context: string] {\n")?;
        writeln!(out, "    ^{bin} __complete --shell nushell --line $context")?;
        out.write_str("    | lines\n")?;
        out.write_str("    | each { |row|\n")?;
        out.write_str("        let p = ($row | split row \"\\t\")\n")?;
        out.write_str("        { value: ($p | get 0), description: ($p | get -o 1 | default \"\") }\n")?;
        out.write_str("    }\n")?;
        out.write_str("}\n\n")?;
    }

    let mut stack: [Option<(&CommandSpec<'_>, usize)>; TREE_STACK_CAP] = [None; TREE_STACK_CAP];
    let mut path_names = [""; TREE_STACK_CAP];
    let mut path_len = 0usize;
    let mut sp = 0usize;

    if let Some(slot) = path_names.get_mut(0) {
        *slot = bin;
        path_len = 1;
    }
    render_nushell_command(bin, path_names.get(..path_len).unwrap_or(&[]), &[], root, out)?;
    if let Some(slot) = stack.get_mut(sp) {
        *slot = Some((root, 0));
        sp += 1;
    }

    while sp > 0 {
        sp -= 1;
        let Some((cmd, next_idx)) = stack.get_mut(sp).and_then(Option::take) else {
            break;
        };
        if next_idx >= cmd.subcommands.len() {
            if path_len > 1 {
                path_len -= 1;
            }
            continue;
        }
        if let Some(slot) = stack.get_mut(sp) {
            *slot = Some((cmd, next_idx + 1));
            sp += 1;
        }
        let Some(sub) = cmd.subcommands.get(next_idx) else {
            continue;
        };
        if sub.hidden || path_len >= TREE_STACK_CAP || sp >= TREE_STACK_CAP {
            continue;
        }
        if let Some(slot) = path_names.get_mut(path_len) {
            *slot = sub.name;
            path_len += 1;
        }
        let slice = path_names.get(..path_len).unwrap_or(&[]);
        render_nushell_command(bin, slice, sub.aliases, sub.spec, out)?;
        if let Some(slot) = stack.get_mut(sp) {
            *slot = Some((sub.spec, 0));
            sp += 1;
        }
    }

    Ok(())
}

// ---------------------------------------------------------------------------
// Bash generator
// ---------------------------------------------------------------------------

fn write_cmd_key<W: fmt::Write>(path: &[&str], out: &mut W) -> fmt::Result {
    out.write_str("root")?;
    for seg in path.get(1..).unwrap_or(&[]) {
        out.write_str("__")?;
        write_ident(seg, out)?;
    }
    Ok(())
}

fn write_bash_value_action<W: fmt::Write>(
    bin: &str,
    possible_values: &[PossibleValue<'_>],
    completers: &[ValueCompleter<'_>],
    value_hint: ValueHint,
    val_var: &str,
    prefix_expr: Option<&str>,
    out: &mut W,
) -> fmt::Result {
    let mut emitted_prefix_check = false;
    for &c in completers {
        if let ValueCompleter::Prefixed { prefix, .. } = c {
            if emitted_prefix_check {
                out.write_str("                elif ")?;
            } else {
                out.write_str("                if ")?;
                emitted_prefix_check = true;
            }
            out.write_str("[[ \"$")?;
            out.write_str(val_var)?;
            out.write_str("\" == '")?;
            write_bash_sq(prefix, out)?;
            out.write_str("'* ]]; then\n")?;
            out.write_str("                    _")?;
            write_ident(bin, out)?;
            out.write_str("_bash_dynamic\n")?;
        }
    }

    if emitted_prefix_check {
        out.write_str("                else\n")?;
    }

    let indent = if emitted_prefix_check { "                    " } else { "                " };

    if has_dynamic_completer(completers) {
        out.write_str(indent)?;
        out.write_char('_')?;
        write_ident(bin, out)?;
        out.write_str("_bash_dynamic\n")?;
    } else if has_visible_possible_values(possible_values) {
        out.write_str(indent)?;
        if let Some(pfx) = prefix_expr {
            out.write_str("COMPREPLY=( $(compgen -P \"")?;
            out.write_str(pfx)?;
            out.write_str("\" -W '")?;
        } else {
            out.write_str("COMPREPLY=( $(compgen -W '")?;
        }
        let mut first = true;
        for pv in possible_values {
            if pv.hidden {
                continue;
            }
            if !first {
                out.write_char(' ')?;
            }
            first = false;
            write_bash_sq(pv.name, out)?;
        }
        writeln!(out, "' -- \"${val_var}\") )")?;
    } else {
        match value_hint {
            ValueHint::DirPath => {
                writeln!(out, "{indent}COMPREPLY=( $(compgen -d -- \"${val_var}\") )")?;
            }
            ValueHint::FilePath | ValueHint::AnyPath | ValueHint::ExecutablePath => {
                writeln!(out, "{indent}COMPREPLY=( $(compgen -f -- \"${val_var}\") )")?;
            }
            ValueHint::Any
            | ValueHint::CommandName
            | ValueHint::Url
            | ValueHint::Email
            | ValueHint::Host
            | ValueHint::Username => {}
        }
    }

    if emitted_prefix_check {
        out.write_str("                fi\n")?;
    }

    Ok(())
}

fn render_bash_command_branch<W: fmt::Write>(
    bin: &str,
    path: &[&str],
    cmd: &CommandSpec<'_>,
    out: &mut W,
) -> fmt::Result {
    out.write_str("        ")?;
    write_cmd_key(path, out)?;
    out.write_str(")\n")?;

    // 1. Inline --opt=val
    let has_visible_opts = cmd.opts.iter().any(|o| !o.hidden);
    if has_visible_opts {
        out.write_str("            if [[ \"$cur\" == --*=* ]]; then\n")?;
        out.write_str("                local opt_name=\"${cur%%=*}\"\n")?;
        out.write_str("                local opt_val=\"${cur#*=}\"\n")?;
        out.write_str("                case \"$opt_name\" in\n")?;
        for o in cmd.opts {
            if o.hidden {
                continue;
            }
            writeln!(out, "                    --{})", o.long)?;
            write_bash_value_action(
                bin,
                o.possible_values,
                o.completers,
                o.value_hint,
                "opt_val",
                Some("${opt_name}="),
                out,
            )?;
            out.write_str("                        ;;\n")?;
        }
        out.write_str("                esac\n")?;
        out.write_str("                _")?;
        write_ident(bin, out)?;
        out.write_str("_trim_colon_prefix\n")?;
        out.write_str("                COMP_WORDBREAKS=\"$saved_wb\"\n")?;
        out.write_str("                return 0\n")?;
        out.write_str("            fi\n")?;

        // 2. Previous token is a value-taking option.
        out.write_str("            case \"$prev\" in\n")?;
        for o in cmd.opts {
            if o.hidden || o.default_missing_value.is_some() {
                continue;
            }
            out.write_str("                ")?;
            if let Some(ch) = o.short {
                write!(out, "-{ch}|")?;
            }
            writeln!(out, "--{})", o.long)?;
            write_bash_value_action(
                bin,
                o.possible_values,
                o.completers,
                o.value_hint,
                "cur",
                None,
                out,
            )?;
            out.write_str("                    _")?;
            write_ident(bin, out)?;
            out.write_str("_trim_colon_prefix\n")?;
            out.write_str("                    COMP_WORDBREAKS=\"$saved_wb\"\n")?;
            out.write_str("                    return 0\n")?;
            out.write_str("                    ;;\n")?;
        }
        out.write_str("            esac\n")?;
    }

    // 3. Flag names when cur starts with '-'.
    out.write_str("            if [[ \"$cur\" == -* ]]; then\n")?;
    out.write_str("                COMPREPLY=( $(compgen -W '")?;
    let mut first = true;
    for f in cmd.flags {
        if f.hidden {
            continue;
        }
        if !first {
            out.write_char(' ')?;
        }
        first = false;
        write!(out, "--{}", f.long)?;
        if let Some(ch) = f.short {
            write!(out, " -{ch}")?;
        }
    }
    for o in cmd.opts {
        if o.hidden {
            continue;
        }
        if !first {
            out.write_char(' ')?;
        }
        first = false;
        write!(out, "--{}", o.long)?;
        if let Some(ch) = o.short {
            write!(out, " -{ch}")?;
        }
    }
    if !has_long(cmd, "help") {
        if !first {
            out.write_char(' ')?;
        }
        first = false;
        out.write_str("--help")?;
        if !has_short(cmd, 'h') {
            out.write_str(" -h")?;
        }
    }
    if cmd.version.is_some() && !has_long(cmd, "version") {
        if !first {
            out.write_char(' ')?;
        }
        out.write_str("--version")?;
        if !has_short(cmd, 'V') {
            out.write_str(" -V")?;
        }
    }
    out.write_str("' -- \"$cur\") )\n")?;
    out.write_str("            else\n")?;

    // 4. Prefixed/dynamic positional completers, subcommands, static positionals, or file hints.
    let mut has_pos_prefixed = false;
    let mut has_pos_dynamic = false;
    let mut pos_hint = ValueHint::Any;
    for pos in cmd.positionals {
        if has_dynamic_completer(pos.completers) {
            has_pos_dynamic = true;
        }
        for &c in pos.completers {
            if let ValueCompleter::Prefixed { prefix, .. } = c {
                if has_pos_prefixed {
                    out.write_str("                elif ")?;
                } else {
                    out.write_str("                if ")?;
                    has_pos_prefixed = true;
                }
                out.write_str("[[ \"$cur\" == '")?;
                write_bash_sq(prefix, out)?;
                out.write_str("'* ]]; then\n")?;
                out.write_str("                    _")?;
                write_ident(bin, out)?;
                out.write_str("_bash_dynamic\n")?;
            }
        }
        if pos_hint == ValueHint::Any && pos.value_hint != ValueHint::Any {
            pos_hint = pos.value_hint;
        }
    }

    let inner_indent = if has_pos_prefixed {
        out.write_str("                else\n")?;
        "                    "
    } else {
        "                "
    };

    if has_pos_dynamic {
        out.write_str(inner_indent)?;
        out.write_char('_')?;
        write_ident(bin, out)?;
        out.write_str("_bash_dynamic\n")?;
    } else if has_visible_subcommands(cmd)
        || cmd.positionals.iter().any(|p| has_visible_possible_values(p.possible_values))
    {
        out.write_str(inner_indent)?;
        out.write_str("COMPREPLY=( $(compgen -W '")?;
        let mut f_item = true;
        for sub in cmd.subcommands {
            if sub.hidden {
                continue;
            }
            if !f_item {
                out.write_char(' ')?;
            }
            f_item = false;
            write_bash_sq(sub.name, out)?;
        }
        for pos in cmd.positionals {
            for pv in pos.possible_values {
                if pv.hidden {
                    continue;
                }
                if !f_item {
                    out.write_char(' ')?;
                }
                f_item = false;
                write_bash_sq(pv.name, out)?;
            }
        }
        out.write_str("' -- \"$cur\") )\n")?;
    } else {
        match pos_hint {
            ValueHint::DirPath => {
                writeln!(out, "{inner_indent}COMPREPLY=( $(compgen -d -- \"$cur\") )")?;
            }
            ValueHint::FilePath | ValueHint::AnyPath | ValueHint::ExecutablePath => {
                writeln!(out, "{inner_indent}COMPREPLY=( $(compgen -f -- \"$cur\") )")?;
            }
            ValueHint::Any
            | ValueHint::CommandName
            | ValueHint::Url
            | ValueHint::Email
            | ValueHint::Host
            | ValueHint::Username => {}
        }
    }

    if has_pos_prefixed {
        out.write_str("                fi\n")?;
    }

    out.write_str("            fi\n")?;
    out.write_str("            ;;\n")
}

fn render_bash<W: fmt::Write>(root: &CommandSpec<'_>, out: &mut W) -> fmt::Result {
    let bin = root.name;
    writeln!(out, "# Bash completions for {bin} (generated by bstd::cli)")?;

    // Helper: invoke dynamic __complete and fill COMPREPLY (Bash 3.2+ compatible).
    out.write_char('_')?;
    write_ident(bin, out)?;
    out.write_str("_bash_dynamic() {\n")?;
    out.write_str("    local line\n")?;
    out.write_str("    COMPREPLY=()\n")?;
    writeln!(
        out,
        "    while IFS= read -r line; do\n        [[ -n \"$line\" ]] && COMPREPLY+=(\"$line\")\n    done < <(command {bin} __complete --shell bash --index \"$cword\" -- \"${{words[@]}}\" 2>/dev/null)"
    )?;
    out.write_str("}\n\n")?;

    // Helper: strip prefix up to last ':' when Bash's COMP_WORDBREAKS contains ':'.
    out.write_char('_')?;
    write_ident(bin, out)?;
    out.write_str("_trim_colon_prefix() {\n")?;
    out.write_str("    if [[ \"$saved_wb\" == *:* && \"$cur\" == *:* ]]; then\n")?;
    out.write_str("        local colon_prefix=\"${cur%:*}:\"\n")?;
    out.write_str("        local i\n")?;
    out.write_str("        for i in \"${!COMPREPLY[@]}\"; do\n")?;
    out.write_str("            COMPREPLY[$i]=\"${COMPREPLY[$i]#\"$colon_prefix\"}\"\n")?;
    out.write_str("        done\n")?;
    out.write_str("    fi\n")?;
    out.write_str("}\n\n")?;

    // Main completion entry point.
    out.write_char('_')?;
    write_ident(bin, out)?;
    out.write_str("_complete() {\n")?;
    out.write_str("    local cur prev cword saved_wb cmd i word skip_next\n")?;
    out.write_str("    local -a words\n")?;
    out.write_str("    COMPREPLY=()\n")?;
    out.write_str("    saved_wb=\"$COMP_WORDBREAKS\"\n")?;
    out.write_str("    COMP_WORDBREAKS=\"${COMP_WORDBREAKS//:}\"\n")?;
    out.write_str("    words=()\n")?;
    out.write_str("    cword=0\n")?;
    out.write_str("    # Reassemble words split across ':' by Bash's COMP_WORDBREAKS (e.g. github:owner/repo).\n")?;
    out.write_str("    for (( i=0; i<${#COMP_WORDS[@]}; i++ )); do\n")?;
    out.write_str("        local w=\"${COMP_WORDS[i]}\"\n")?;
    out.write_str("        if [[ \"$w\" == \":\" && ${#words[@]} -gt 0 ]]; then\n")?;
    out.write_str("            words[${#words[@]}-1]+=\":\"\n")?;
    out.write_str("            if (( i + 1 < ${#COMP_WORDS[@]} )) && [[ \"${COMP_WORDS[i+1]}\" != -* && -n \"${COMP_WORDS[i+1]}\" ]]; then\n")?;
    out.write_str("                if (( i + 1 == COMP_CWORD )); then cword=$(( ${#words[@]} - 1 )); fi\n")?;
    out.write_str("                words[${#words[@]}-1]+=\"${COMP_WORDS[i+1]}\"\n")?;
    out.write_str("                (( i++ ))\n")?;
    out.write_str("            elif (( i == COMP_CWORD )); then\n")?;
    out.write_str("                cword=$(( ${#words[@]} - 1 ))\n")?;
    out.write_str("            fi\n")?;
    out.write_str("        else\n")?;
    out.write_str("            if (( i == COMP_CWORD )); then cword=${#words[@]}; fi\n")?;
    out.write_str("            words+=(\"$w\")\n")?;
    out.write_str("        fi\n")?;
    out.write_str("    done\n")?;
    out.write_str("    cur=\"${words[cword]:-}\"\n")?;
    out.write_str("    prev=\"\"\n")?;
    out.write_str("    if (( cword > 0 )); then prev=\"${words[cword-1]}\"; fi\n\n")?;

    // Resolve active subcommand path.
    out.write_str("    cmd=\"root\"\n")?;
    out.write_str("    skip_next=0\n")?;
    out.write_str("    for (( i=1; i<cword; i++ )); do\n")?;
    out.write_str("        word=\"${words[i]}\"\n")?;
    out.write_str("        if (( skip_next )); then skip_next=0; continue; fi\n")?;
    out.write_str("        if [[ \"$word\" == \"--\" ]]; then break; fi\n")?;
    out.write_str("        if [[ \"$word\" == -* ]]; then continue; fi\n")?;
    out.write_str("        case \"$cmd:$word\" in\n")?;

    // Emit subcommand transition table iteratively.
    let mut stack: [Option<(&CommandSpec<'_>, usize)>; TREE_STACK_CAP] = [None; TREE_STACK_CAP];
    let mut path_names = [""; TREE_STACK_CAP];
    let mut path_len = 1usize;
    let mut sp = 0usize;
    if let Some(slot) = path_names.get_mut(0) {
        *slot = bin;
    }
    if let Some(slot) = stack.get_mut(sp) {
        *slot = Some((root, 0));
        sp += 1;
    }

    while sp > 0 {
        sp -= 1;
        let Some((cmd, next_idx)) = stack.get_mut(sp).and_then(Option::take) else {
            break;
        };
        if next_idx >= cmd.subcommands.len() {
            if path_len > 1 {
                path_len -= 1;
            }
            continue;
        }
        if let Some(slot) = stack.get_mut(sp) {
            *slot = Some((cmd, next_idx + 1));
            sp += 1;
        }
        let Some(sub) = cmd.subcommands.get(next_idx) else {
            continue;
        };
        if sub.hidden || path_len >= TREE_STACK_CAP || sp >= TREE_STACK_CAP {
            continue;
        }
        let parent_slice = path_names.get(..path_len).unwrap_or(&[]);
        out.write_str("            ")?;
        write_cmd_key(parent_slice, out)?;
        out.write_char(':')?;
        out.write_str(sub.name)?;
        for alias in sub.aliases {
            out.write_char('|')?;
            write_cmd_key(parent_slice, out)?;
            out.write_char(':')?;
            out.write_str(alias)?;
        }
        out.write_str(") cmd=\"")?;
        if let Some(slot) = path_names.get_mut(path_len) {
            *slot = sub.name;
            path_len += 1;
        }
        write_cmd_key(path_names.get(..path_len).unwrap_or(&[]), out)?;
        out.write_str("\" ;;\n")?;
        if let Some(slot) = stack.get_mut(sp) {
            *slot = Some((sub.spec, 0));
            sp += 1;
        }
    }

    out.write_str("        esac\n")?;
    out.write_str("    done\n\n")?;

    // Per-command completion branches.
    out.write_str("    case \"$cmd\" in\n")?;
    path_len = 1;
    sp = 0;
    if let Some(slot) = path_names.get_mut(0) {
        *slot = bin;
    }
    render_bash_command_branch(bin, path_names.get(..path_len).unwrap_or(&[]), root, out)?;
    if let Some(slot) = stack.get_mut(sp) {
        *slot = Some((root, 0));
        sp += 1;
    }

    while sp > 0 {
        sp -= 1;
        let Some((cmd, next_idx)) = stack.get_mut(sp).and_then(Option::take) else {
            break;
        };
        if next_idx >= cmd.subcommands.len() {
            if path_len > 1 {
                path_len -= 1;
            }
            continue;
        }
        if let Some(slot) = stack.get_mut(sp) {
            *slot = Some((cmd, next_idx + 1));
            sp += 1;
        }
        let Some(sub) = cmd.subcommands.get(next_idx) else {
            continue;
        };
        if sub.hidden || path_len >= TREE_STACK_CAP || sp >= TREE_STACK_CAP {
            continue;
        }
        if let Some(slot) = path_names.get_mut(path_len) {
            *slot = sub.name;
            path_len += 1;
        }
        render_bash_command_branch(bin, path_names.get(..path_len).unwrap_or(&[]), sub.spec, out)?;
        if let Some(slot) = stack.get_mut(sp) {
            *slot = Some((sub.spec, 0));
            sp += 1;
        }
    }

    out.write_str("    esac\n")?;
    out.write_str("    _")?;
    write_ident(bin, out)?;
    out.write_str("_trim_colon_prefix\n")?;
    out.write_str("    COMP_WORDBREAKS=\"$saved_wb\"\n")?;
    out.write_str("}\n\n")?;

    out.write_str("complete -F _")?;
    write_ident(bin, out)?;
    writeln!(out, "_complete -o bashdefault -o default {bin}")
}

// ---------------------------------------------------------------------------
// Zsh generator
// ---------------------------------------------------------------------------

fn write_zsh_fn_name<W: fmt::Write>(path: &[&str], out: &mut W) -> fmt::Result {
    out.write_char('_')?;
    for (idx, seg) in path.iter().enumerate() {
        if idx > 0 {
            out.write_char('_')?;
        }
        write_ident(seg, out)?;
    }
    Ok(())
}

fn write_zsh_action<W: fmt::Write>(
    bin: &str,
    label: &str,
    possible_values: &[PossibleValue<'_>],
    completers: &[ValueCompleter<'_>],
    value_hint: ValueHint,
    out: &mut W,
) -> fmt::Result {
    if !completers.is_empty() {
        out.write_str(":_")?;
        write_ident(bin, out)?;
        out.write_str("_dynamic")
    } else if has_visible_possible_values(possible_values) {
        out.write_str(":{_values '")?;
        write_zsh_sq_desc(label, out)?;
        out.write_char('\'')?;
        for pv in possible_values {
            if pv.hidden {
                continue;
            }
            out.write_str(" '")?;
            write_zsh_sq_desc(pv.name, out)?;
            if !pv.help.is_empty() {
                out.write_char('[')?;
                write_zsh_sq_desc(pv.help, out)?;
                out.write_char(']')?;
            }
            out.write_char('\'')?;
        }
        out.write_char('}')
    } else {
        match value_hint {
            ValueHint::DirPath => out.write_str(":_path_files -/"),
            ValueHint::FilePath | ValueHint::AnyPath | ValueHint::ExecutablePath => {
                out.write_str(":_files")
            }
            ValueHint::CommandName => out.write_str(":_command_names"),
            ValueHint::Host => out.write_str(":_hosts"),
            ValueHint::Username => out.write_str(":_users"),
            ValueHint::Url => out.write_str(":_urls"),
            ValueHint::Any | ValueHint::Email => out.write_str(": "),
        }
    }
}

fn render_zsh_command_fn<W: fmt::Write>(
    bin: &str,
    path: &[&str],
    cmd: &CommandSpec<'_>,
    out: &mut W,
) -> fmt::Result {
    write_zsh_fn_name(path, out)?;
    out.write_str("() {\n")?;
    let has_subs = has_visible_subcommands(cmd);
    if has_subs {
        out.write_str("    local context state state_descr line\n")?;
        out.write_str("    typeset -A opt_args\n")?;
    }
    out.write_str("    _arguments -C -s \\\n")?;

    for f in cmd.flags {
        if f.hidden {
            continue;
        }
        out.write_str("        ")?;
        if let Some(ch) = f.short {
            write!(out, "'(-{ch} --{})'{{-{ch},--{}}}'[", f.long, f.long)?;
        } else {
            write!(out, "'--{}[", f.long)?;
        }
        write_zsh_sq_desc(f.help, out)?;
        out.write_str("]' \\\n")?;
    }

    for o in cmd.opts {
        if o.hidden {
            continue;
        }
        out.write_str("        ")?;
        let mult = if o.multiple { "*" } else { "" };
        if let Some(ch) = o.short {
            if o.multiple {
                write!(out, "'*'{{-{ch},--{}}}'[", o.long)?;
            } else {
                write!(out, "'(-{ch} --{})'{{-{ch},--{}}}'[", o.long, o.long)?;
            }
        } else {
            write!(out, "'{mult}--{}[", o.long)?;
        }
        write_zsh_sq_desc(o.help, out)?;
        out.write_str("]:")?;
        write_zsh_sq_desc(o.value_name, out)?;
        write_zsh_action(bin, o.value_name, o.possible_values, o.completers, o.value_hint, out)?;
        out.write_str("' \\\n")?;
    }

    if !has_long(cmd, "help") {
        if !has_short(cmd, 'h') {
            out.write_str("        '(-h --help)'{-h,--help}'[Print help]' \\\n")?;
        } else {
            out.write_str("        '--help[Print help]' \\\n")?;
        }
    }
    if cmd.version.is_some() && !has_long(cmd, "version") {
        if !has_short(cmd, 'V') {
            out.write_str("        '(-V --version)'{-V,--version}'[Print version]' \\\n")?;
        } else {
            out.write_str("        '--version[Print version]' \\\n")?;
        }
    }

    if has_subs {
        out.write_str("        '1:command:->cmds' \\\n")?;
        out.write_str("        '*::arg:->args'\n")?;
        out.write_str("    case \"$state\" in\n")?;
        out.write_str("        cmds)\n")?;
        out.write_str("            local -a commands\n")?;
        out.write_str("            commands=(\n")?;
        for sub in cmd.subcommands {
            if sub.hidden {
                continue;
            }
            out.write_str("                '")?;
            write_zsh_sq_desc(sub.name, out)?;
            out.write_char(':')?;
            write_zsh_sq_desc(sub.about, out)?;
            out.write_str("'\n")?;
        }
        out.write_str("            )\n")?;
        out.write_str("            _describe -t commands '")?;
        write_zsh_sq_desc(cmd.name, out)?;
        out.write_str(" commands' commands\n")?;
        out.write_str("            ;;\n")?;
        out.write_str("        args)\n")?;
        out.write_str("            case \"${line[1]}\" in\n")?;
        for sub in cmd.subcommands {
            if sub.hidden {
                continue;
            }
            out.write_str("                ")?;
            out.write_str(sub.name)?;
            for alias in sub.aliases {
                out.write_char('|')?;
                out.write_str(alias)?;
            }
            out.write_str(")\n                    ")?;
            write_zsh_fn_name(path, out)?;
            out.write_char('_')?;
            write_ident(sub.name, out)?;
            out.write_str("\n                    ;;\n")?;
        }
        out.write_str("            esac\n")?;
        out.write_str("            ;;\n")?;
        out.write_str("    esac\n")?;
    } else {
        for (idx, pos) in cmd.positionals.iter().enumerate() {
            out.write_str("        '")?;
            if pos.multiple {
                out.write_char('*')?;
            } else {
                write!(out, "{}", idx + 1)?;
            }
            out.write_char(':')?;
            write_zsh_sq_desc(pos.name, out)?;
            write_zsh_action(
                bin,
                pos.name,
                pos.possible_values,
                pos.completers,
                pos.value_hint,
                out,
            )?;
            out.write_str("' \\\n")?;
        }
        out.write_str("        && return 0\n")?;
    }

    out.write_str("}\n\n")
}

fn render_zsh<W: fmt::Write>(root: &CommandSpec<'_>, out: &mut W) -> fmt::Result {
    let bin = root.name;
    writeln!(out, "#compdef {bin}")?;
    writeln!(out, "# Zsh completions for {bin} (generated by bstd::cli)\n")?;

    // Dynamic completion helper (splits tab-separated lines and escapes ':' for _describe).
    out.write_char('_')?;
    write_ident(bin, out)?;
    out.write_str("_dynamic() {\n")?;
    out.write_str("    local -a lines entries\n")?;
    out.write_str("    local line val desc\n")?;
    writeln!(
        out,
        "    lines=(\"${{(@f)$(command {bin} __complete --shell zsh --index \"$((CURRENT - 1))\" -- \"${{words[@]}}\" 2>/dev/null)}}\")"
    )?;
    out.write_str("    entries=()\n")?;
    out.write_str("    for line in \"${lines[@]}\"; do\n")?;
    out.write_str("        [[ -z \"$line\" ]] && continue\n")?;
    out.write_str("        if [[ \"$line\" == *$'\\t'* ]]; then\n")?;
    out.write_str("            val=\"${line%%$'\\t'*}\"\n")?;
    out.write_str("            desc=\"${line#*$'\\t'}\"\n")?;
    out.write_str("            val=\"${val//:/\\\\:}\"\n")?;
    out.write_str("            entries+=(\"${val}:${desc}\")\n")?;
    out.write_str("        else\n")?;
    out.write_str("            val=\"${line//:/\\\\:}\"\n")?;
    out.write_str("            entries+=(\"${val}\")\n")?;
    out.write_str("        fi\n")?;
    out.write_str("    done\n")?;
    out.write_str("    if (( ${#entries[@]} > 0 )); then\n")?;
    out.write_str("        _describe -t dynamic 'completions' entries\n")?;
    out.write_str("    fi\n")?;
    out.write_str("}\n\n")?;

    let mut stack: [Option<(&CommandSpec<'_>, usize)>; TREE_STACK_CAP] = [None; TREE_STACK_CAP];
    let mut path_names = [""; TREE_STACK_CAP];
    let mut path_len = 1usize;
    let mut sp = 0usize;
    if let Some(slot) = path_names.get_mut(0) {
        *slot = bin;
    }

    render_zsh_command_fn(bin, path_names.get(..path_len).unwrap_or(&[]), root, out)?;
    if let Some(slot) = stack.get_mut(sp) {
        *slot = Some((root, 0));
        sp += 1;
    }

    while sp > 0 {
        sp -= 1;
        let Some((cmd, next_idx)) = stack.get_mut(sp).and_then(Option::take) else {
            break;
        };
        if next_idx >= cmd.subcommands.len() {
            if path_len > 1 {
                path_len -= 1;
            }
            continue;
        }
        if let Some(slot) = stack.get_mut(sp) {
            *slot = Some((cmd, next_idx + 1));
            sp += 1;
        }
        let Some(sub) = cmd.subcommands.get(next_idx) else {
            continue;
        };
        if sub.hidden || path_len >= TREE_STACK_CAP || sp >= TREE_STACK_CAP {
            continue;
        }
        if let Some(slot) = path_names.get_mut(path_len) {
            *slot = sub.name;
            path_len += 1;
        }
        render_zsh_command_fn(bin, path_names.get(..path_len).unwrap_or(&[]), sub.spec, out)?;
        if let Some(slot) = stack.get_mut(sp) {
            *slot = Some((sub.spec, 0));
            sp += 1;
        }
    }

    out.write_str("if [[ \"${funcstack[1]:-}\" == \"_")?;
    write_ident(bin, out)?;
    out.write_str("\" ]]; then\n    _")?;
    write_ident(bin, out)?;
    out.write_str(" \"$@\"\nfi\n")
}

#[cfg(test)]
mod tests {
    use core::str::FromStr;

    use blaze_own::testing::heap;

    use super::{
        Candidate, CompleteTarget, DynamicNeed, Shell, format_candidates_in, plan_completions_in,
        render_completions_in, resolve_complete_target, split_command_line_in,
    };
    use crate::cli::{
        CommandSpec, FlagSpec, OptSpec, PositionalSpec, PossibleValue, SubcommandSpec,
        ValueCompleter, ValueHint,
    };

    const RUN_SPEC: CommandSpec<'static> = CommandSpec {
        name: "run",
        about: "Run a local binary or github:owner/repo",
        flags: &[FlagSpec { long: "release", short: Some('r'), help: "Build in release mode", .. }],
        opts: &[
            OptSpec {
                long: "package",
                short: Some('p'),
                value_name: "PKG",
                completers: &[ValueCompleter::Dynamic { kind: "workspace-package" }],
                help: "Workspace package to run",
                ..
            },
            OptSpec {
                long: "color",
                value_name: "WHEN",
                possible_values: &[
                    PossibleValue { name: "auto", help: "Detect TTY", .. },
                    PossibleValue { name: "always", help: "Force ANSI", .. },
                    PossibleValue { name: "never", help: "Disable ANSI", .. },
                ],
                help: "Color policy",
                ..
            },
            OptSpec {
                long: "manifest-dir",
                value_name: "DIR",
                value_hint: ValueHint::DirPath,
                help: "Workspace directory",
                ..
            },
        ],
        positionals: &[PositionalSpec {
            name: "TARGET",
            value_hint: ValueHint::FilePath,
            completers: &[ValueCompleter::Prefixed { prefix: "github:", kind: "github-repo" }],
            help: "Binary name, script path, or github:owner/repo",
            ..
        }],
        ..
    };

    const APP_SPEC: CommandSpec<'static> = CommandSpec {
        name: "blaze",
        about: "Blaze Rust toolchain",
        version: Some("0.2.0"),
        flags: &[FlagSpec { long: "verbose", short: Some('v'), help: "Verbose logs", .. }],
        subcommands: &[SubcommandSpec {
            name: "run",
            aliases: &["r"],
            about: "Run a target",
            spec: &RUN_SPEC,
            ..
        }],
        ..
    };

    #[test]
    fn shell_from_str_and_default_filenames() {
        let h = heap();
        assert_eq!(Shell::from_str("fish"), Ok(Shell::Fish));
        assert_eq!(Shell::from_str("nu"), Ok(Shell::Nushell));
        assert_eq!(Shell::from_str("nushell"), Ok(Shell::Nushell));
        assert_eq!(Shell::from_str("BASH"), Ok(Shell::Bash));
        assert_eq!(Shell::from_str("zsh"), Ok(Shell::Zsh));
        assert!(Shell::from_str("cmd").is_err());

        assert_eq!(Shell::Fish.default_filename_in("blaze", h.alloc()).expect("f").as_str(), "blaze.fish");
        assert_eq!(Shell::Nushell.default_filename_in("blaze", h.alloc()).expect("n").as_str(), "blaze.nu");
        assert_eq!(Shell::Bash.default_filename_in("blaze", h.alloc()).expect("b").as_str(), "blaze.bash");
        assert_eq!(Shell::Zsh.default_filename_in("blaze", h.alloc()).expect("z").as_str(), "_blaze");
    }

    #[test]
    fn generates_all_four_shell_scripts_with_static_and_dynamic_wiring() {
        let h = heap();

        let fish = render_completions_in(&APP_SPEC, Shell::Fish, h.alloc()).expect("fish");
        assert!(fish.as_str().contains("function __blaze_dynamic_complete"));
        assert!(fish.as_str().contains("blaze __complete --shell fish --index"));
        assert!(fish.as_str().contains("__fish_use_subcommand"));
        assert!(fish.as_str().contains("__fish_seen_subcommand_from run r"));
        assert!(fish.as_str().contains("-a 'auto always never'"));
        assert!(fish.as_str().contains("__fish_complete_directories"));
        assert!(fish.as_str().contains("(__blaze_dynamic_complete)"));

        let nu = render_completions_in(&APP_SPEC, Shell::Nushell, h.alloc()).expect("nu");
        assert!(nu.as_str().contains("def \"nu-complete blaze workspace-package\" [context: string]"));
        assert!(nu.as_str().contains("def \"nu-complete blaze github-repo\" [context: string]"));
        assert!(nu.as_str().contains("^blaze __complete --shell nushell --line $context"));
        assert!(nu.as_str().contains("export extern \"blaze\" ["));
        assert!(nu.as_str().contains("export extern \"blaze run\" ["));
        assert!(nu.as_str().contains("export extern \"blaze r\" ["));
        assert!(nu.as_str().contains("string@\"nu-complete blaze workspace-package\""));
        assert!(nu.as_str().contains("string@\"nu-complete blaze run color\""));
        assert!(nu.as_str().contains("--manifest-dir: directory"));

        let bash = render_completions_in(&APP_SPEC, Shell::Bash, h.alloc()).expect("bash");
        assert!(bash.as_str().contains("_blaze_complete()"));
        assert!(bash.as_str().contains("COMP_WORDBREAKS=\"${COMP_WORDBREAKS//:}\""));
        assert!(bash.as_str().contains("blaze __complete --shell bash --index"));
        assert!(bash.as_str().contains("root:run|root:r) cmd=\"root__run\" ;;"));
        assert!(bash.as_str().contains("[[ \"$cur\" == 'github:'* ]]"));
        assert!(bash.as_str().contains("compgen -W 'auto always never'"));
        assert!(bash.as_str().contains("compgen -d"));
        assert!(bash.as_str().contains("complete -F _blaze_complete -o bashdefault -o default blaze"));

        let zsh = render_completions_in(&APP_SPEC, Shell::Zsh, h.alloc()).expect("zsh");
        assert!(zsh.as_str().starts_with("#compdef blaze\n"));
        assert!(zsh.as_str().contains("_blaze_dynamic()"));
        assert!(zsh.as_str().contains("blaze __complete --shell zsh --index \"$((CURRENT - 1))\""));
        assert!(zsh.as_str().contains("_arguments -C -s"));
        assert!(zsh.as_str().contains("_describe -t commands"));
        assert!(zsh.as_str().contains("_values 'WHEN'"));
        assert!(zsh.as_str().contains("_path_files -/"));
        assert!(zsh.as_str().contains("_blaze_run"));
    }

    #[test]
    fn plan_completions_handles_flags_subcommands_possible_values_dynamic_and_prefixed() {
        let h = heap();

        // Subcommand completion.
        let sub_plan = plan_completions_in(&APP_SPEC, &["blaze", "ru"], 1, h.alloc()).expect("sub");
        assert!(sub_plan.static_candidates.iter().any(|c| c.value.as_str() == "run"));

        // Flag completion on subcommand via alias.
        let flag_plan =
            plan_completions_in(&APP_SPEC, &["blaze", "r", "--"], 2, h.alloc()).expect("flags");
        assert!(flag_plan.static_candidates.iter().any(|c| c.value.as_str() == "--release"));
        assert!(flag_plan.static_candidates.iter().any(|c| c.value.as_str() == "--package"));
        assert!(flag_plan.static_candidates.iter().any(|c| c.value.as_str() == "--help"));

        // Inline --color=a static possible values.
        let pv_plan =
            plan_completions_in(&APP_SPEC, &["blaze", "run", "--color=a"], 2, h.alloc()).expect("pv");
        assert_eq!(pv_plan.static_candidates.len(), 2);
        assert_eq!(pv_plan.static_candidates[0].value.as_str(), "--color=auto");
        assert_eq!(pv_plan.static_candidates[1].value.as_str(), "--color=always");

        // Dynamic option completer (-p).
        let dyn_plan =
            plan_completions_in(&APP_SPEC, &["blaze", "run", "-p", "bl"], 3, h.alloc()).expect("dyn");
        assert_eq!(
            dyn_plan.dynamic.as_slice(),
            &[DynamicNeed { kind: "workspace-package", query: "bl", trigger_prefix: None }]
        );

        // Prefixed completer: typing "git" suggests "github:" static candidate!
        let hint_plan =
            plan_completions_in(&APP_SPEC, &["blaze", "run", "git"], 2, h.alloc()).expect("hint");
        assert!(hint_plan.dynamic.is_empty());
        assert_eq!(hint_plan.static_candidates.len(), 1);
        assert_eq!(hint_plan.static_candidates[0].value.as_str(), "github:");
        assert_eq!(hint_plan.value_hint, ValueHint::FilePath);

        // Prefixed completer: typing "github:Burnt" emits DynamicNeed with stripped query!
        let gh_plan = plan_completions_in(&APP_SPEC, &["blaze", "run", "github:Burnt"], 2, h.alloc())
            .expect("gh");
        assert_eq!(
            gh_plan.dynamic.as_slice(),
            &[DynamicNeed {
                kind: "github-repo",
                query: "Burnt",
                trigger_prefix: Some("github:"),
            }]
        );
        assert_eq!(gh_plan.value_hint, ValueHint::Any);

        // Target resolution sanity check.
        assert!(matches!(
            resolve_complete_target(&APP_SPEC, &["blaze", "run", "github:Burnt"], 2),
            CompleteTarget::Positional { positional_index: 0, prefix: "github:Burnt", .. }
        ));
    }

    #[test]
    fn split_command_line_and_candidate_formatting() {
        let h = heap();
        let toks =
            split_command_line_in("blaze run 'my arg' \"two\\ words\" ", h.alloc()).expect("split");
        assert!(toks.iter().map(|s| s.as_str()).eq(["blaze", "run", "my arg", "two words", ""]));

        let cands = [
            Candidate::new_in("github:BurntSushi/ripgrep", "Fast search\ttool", h.alloc()).expect("c1"),
            Candidate::new_in("plain", "", h.alloc()).expect("c2"),
        ];
        let fish_out = format_candidates_in(Shell::Fish, &cands, h.alloc()).expect("fish");
        assert_eq!(fish_out.as_str(), "github:BurntSushi/ripgrep\tFast search tool\nplain\n");
        let bash_out = format_candidates_in(Shell::Bash, &cands, h.alloc()).expect("bash");
        assert_eq!(bash_out.as_str(), "github:BurntSushi/ripgrep\nplain\n");
        let zsh_out = format_candidates_in(Shell::Zsh, &cands, h.alloc()).expect("zsh");
        assert_eq!(zsh_out.as_str(), "github:BurntSushi/ripgrep\tFast search tool\nplain\n");
    }

    #[test]
    fn property_split_and_plan_never_panic_on_arbitrary_command_lines() {
        let h = heap();
        const TOKENS: &[&str] = &[
            "blaze", "run", "r", "-p", "--package", "--color=a", "--color", "-r", "--",
            "git", "github:", "github:foo/bar", "'quoted arg'", "\"esc\\\"q\"", " ",
        ];
        blaze_sim::check(blaze_sim::Config::cases(128), |tape| {
            const MAX_TOKENS: usize = 8;
            let n = tape.int_in(0usize..=MAX_TOKENS, "n");
            let mut line = blaze_own::String::new_in(h.alloc());
            for i in 0..n {
                if i > 0 {
                    line.push(' ');
                }
                line.push_str(TOKENS[tape.index(TOKENS.len(), "tok")]);
            }
            let parts = split_command_line_in(line.as_str(), h.alloc()).expect("split");
            // Each fragment has at most one internal space, plus a possible trailing empty word.
            let mut words = [""; 2 * MAX_TOKENS + 1];
            let refs = &mut words[..parts.len()];
            for (word, part) in refs.iter_mut().zip(parts.as_slice()) {
                *word = part.as_str();
            }
            let cursor = tape.int_in(0usize..=refs.len(), "cursor");
            let _ = plan_completions_in(&APP_SPEC, refs, cursor, h.alloc()).expect("plan");
        });
    }
}
