//! Source parser and static pre-flight validator for `.orc` swarm plans.
#![blaze::sans_io]

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
};

use blaze_script::json;

use super::decision::{
    DEFAULT_BELLMAN_GAMMA, DEFAULT_SPRT_ALPHA, DEFAULT_SPRT_BETA, FixOptionKind, FixOptionSpec,
    FixSpec, ParallelEvSpec, PriorSpec, ProbeSource, ProbeSpec, Provenance, SiblingProvenance,
    StopAction, StopRuleSpec,
};

#[derive(Clone, Debug)]
pub(super) struct SwarmPlan {
    pub(super) name: String,
    pub(super) budget_wall_ms: u64,
    pub(super) budget_cpu: usize,
    pub(super) nodes: Vec<NodeSpec>,
    pub(super) races: Vec<Race>,
    pub(super) rules: Vec<FactRule>,
    pub(super) fixes: Vec<FixSpec>,
    pub(super) notices: Vec<PlanNotice>,
    pub(super) topo_order: Vec<usize>,
}

#[derive(Clone, Debug)]
pub(super) struct NodeSpec {
    pub(super) id: String,
    pub(super) engine: Engine,
    pub(super) model: Option<ModelLadder>,
    pub(super) lease: Vec<String>,
    pub(super) reads: Vec<String>,
    pub(super) writes: Vec<String>,
    pub(super) uses: Option<Resource>,
    pub(super) after: Option<Dependency>,
    pub(super) on_demand: bool,
    pub(super) prompt: Option<String>,
    pub(super) cmd: Option<String>,
    pub(super) done_when: Option<String>,
    pub(super) checkpoints: Vec<Checkpoint>,
    pub(super) prior: Option<PriorSpec>,
    pub(super) probe: Option<ProbeSpec>,
    pub(super) stop_when: Option<StopRuleSpec>,
    pub(super) parallel_when: Option<ParallelEvSpec>,
    pub(super) auto_worktree: bool,
    line: usize,
}

impl NodeSpec {
    pub(super) fn write_patterns(&self) -> impl Iterator<Item = &str> {
        self.lease.iter().chain(&self.writes).map(String::as_str)
    }

    pub(super) fn prior_spec(&self) -> &PriorSpec {
        self.prior.as_ref().expect("validated plan requires prior on every node")
    }

    pub(super) fn probe_spec(&self) -> &ProbeSpec {
        self.probe.as_ref().expect("validated plan requires probe on every node")
    }

    pub(super) fn stop_rule(&self) -> &StopRuleSpec {
        self.stop_when.as_ref().expect("validated plan requires stop_when on every node")
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Engine {
    Codex,
    Claude,
    Gemini,
    Neon,
    Shell,
}

impl Engine {
    pub(super) fn as_str(self) -> &'static str {
        match self {
            Self::Codex => "codex",
            Self::Claude => "claude",
            Self::Gemini => "gemini",
            Self::Neon => "neon",
            Self::Shell => "shell",
        }
    }

    fn parse(value: &str) -> Result<Self, String> {
        match value {
            "codex" => Ok(Self::Codex),
            "claude" => Ok(Self::Claude),
            "gemini" => Ok(Self::Gemini),
            "neon" => Ok(Self::Neon),
            "shell" => Ok(Self::Shell),
            _ => Err(format!("unknown engine {value:?}")),
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct ModelLadder {
    pub(super) initial: String,
    pub(super) upgrade: Option<(String, u64)>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Resource {
    Cpu,
    Net,
    Store,
}

impl Resource {
    pub(super) fn as_str(self) -> &'static str {
        match self {
            Self::Cpu => "cpu",
            Self::Net => "net",
            Self::Store => "store",
        }
    }

    fn parse(value: &str) -> Result<Self, String> {
        match value {
            "cpu" => Ok(Self::Cpu),
            "net" => Ok(Self::Net),
            "store" => Ok(Self::Store),
            _ => Err(format!("unknown resource {value:?}")),
        }
    }
}

#[derive(Clone, Debug)]
pub(super) enum Dependency {
    Node(String),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
}

impl Dependency {
    pub(super) fn satisfied(&self, succeeded: &impl Fn(&str) -> bool) -> bool {
        match self {
            Self::Node(id) => succeeded(id),
            Self::And(left, right) => left.satisfied(succeeded) && right.satisfied(succeeded),
            Self::Or(left, right) => left.satisfied(succeeded) || right.satisfied(succeeded),
        }
    }

    pub(super) fn references<'a>(&'a self, references: &mut Vec<&'a str>) {
        match self {
            Self::Node(id) => references.push(id),
            Self::And(left, right) | Self::Or(left, right) => {
                left.references(references);
                right.references(references);
            }
        }
    }
}

impl fmt::Display for Dependency {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Node(id) => out.write_str(id),
            Self::And(left, right) => write!(out, "({left} & {right})"),
            Self::Or(left, right) => write!(out, "({left} | {right})"),
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Checkpoint {
    pub(super) at_ms: u64,
    pub(super) condition: Option<Condition>,
    pub(super) action: Action,
    line: usize,
}

#[derive(Clone, Debug)]
pub(super) enum Condition {
    RateLess(f64),
    StageNot(String),
}

impl Condition {
    pub(super) fn label(&self) -> String {
        match self {
            Self::RateLess(rate) => format!("rate < {rate}"),
            Self::StageNot(stage) => format!("stage != {stage}"),
        }
    }
}

#[derive(Clone, Debug)]
pub(super) enum Action {
    Spawn(String),
    SampleProfile,
    Escalate,
    Steer(String),
    Pivot(String),
    Abort,
}

impl Action {
    pub(super) fn label(&self) -> String {
        match self {
            Self::Spawn(id) => format!("spawn {id}"),
            Self::SampleProfile => String::from("sample_profile"),
            Self::Escalate => String::from("escalate"),
            Self::Steer(message) => format!("steer({message:?})"),
            Self::Pivot(id) => format!("pivot({id})"),
            Self::Abort => String::from("abort"),
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Race {
    pub(super) name: Option<String>,
    pub(super) members: Vec<String>,
    line: usize,
}

#[derive(Clone, Debug)]
pub(super) struct FactRule {
    pub(super) kind: String,
    pub(super) args: Vec<FactPatternArg>,
    pub(super) action: FactAction,
    line: usize,
}

#[derive(Clone, Debug)]
pub(super) enum FactPatternArg {
    Capture(String),
    Literal(String),
}

#[derive(Clone, Debug)]
pub(super) enum FactAction {
    CancelMatching(FactPatternArg, FactPatternArg),
    Steer(String, String),
    Spawn(String),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ErrorKind {
    Syntax,
    MissingTimeLadder,
    MissingPrior,
    MissingProbe,
    MissingStopRule,
    BareMagicNumber,
    InvalidDecisionSpec,
    InvalidFixSpec,
    DuplicateNodeId,
    UnknownNodeRef,
    DependencyCycle,
    InvalidRace,
}

#[derive(Clone, Debug)]
pub(super) struct ValidationError {
    pub(super) kind: ErrorKind,
    pub(super) line: usize,
    pub(super) message: String,
}

impl fmt::Display for ValidationError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "line {} [{:?}] {}", self.line, self.kind, self.message)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum PlanNotice {
    AutoWorktree(String, String),
    SerializedLease(String, String),
}

impl fmt::Display for PlanNotice {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AutoWorktree(left, right) => {
                write!(out, "isolated worktrees for overlapping race nodes {left} and {right}")
            }
            Self::SerializedLease(left, right) => {
                write!(out, "linear leases serialize overlapping nodes {left} and {right}")
            }
        }
    }
}

fn duration(input: &str) -> Result<u64, String> {
    let invalid = || format!("invalid duration {input:?}");
    let mut remaining = input.trim();
    let mut total = 0_u64;
    let mut upper_limit = u64::MAX;
    while !remaining.is_empty() {
        let digits =
            remaining.find(|character: char| !character.is_ascii_digit()).ok_or_else(invalid)?;
        let (amount, suffix) = remaining.split_at(digits);
        let count = amount.parse::<u64>().map_err(|_| invalid())?;
        let (unit, multiplier) = [("ms", 1_u64), ("s", 1_000), ("m", 60_000), ("h", 3_600_000)]
            .into_iter()
            .find(|(unit, _)| suffix.starts_with(unit))
            .ok_or_else(invalid)?;
        if multiplier >= upper_limit {
            return Err(invalid());
        }
        upper_limit = multiplier;
        total = count
            .checked_mul(multiplier)
            .and_then(|part| total.checked_add(part))
            .ok_or_else(invalid)?;
        remaining = &suffix[unit.len()..];
    }
    if total == 0 { Err(invalid()) } else { Ok(total) }
}

fn identifier(input: &str) -> Result<&str, String> {
    let mut chars = input.chars();
    if chars.next().is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-'))
    {
        Ok(input)
    } else {
        Err(format!("invalid identifier {input:?}"))
    }
}

fn quoted(input: &str) -> Result<String, String> {
    if let Ok(value) = json::parse(input.trim())
        && let Some(text) = value.as_str()
    {
        Ok(text.to_owned())
    } else {
        Err(format!("expected a double-quoted string, got {input:?}"))
    }
}

/// Visits separators only outside double quotes, including escaped quotes.
fn unquoted_chars(input: &str) -> impl Iterator<Item = (usize, char)> + '_ {
    let mut quoted = false;
    let mut escaped = false;
    input.char_indices().filter(move |&(_, character)| {
        if escaped {
            escaped = false;
        } else if quoted && character == '\\' {
            escaped = true;
        } else if character == '"' {
            quoted = !quoted;
        } else {
            return !quoted;
        }
        false
    })
}

fn without_comment(input: &str) -> &str {
    unquoted_chars(input)
        .find(|&(_, character)| character == '#')
        .map_or(input, |(position, _)| &input[..position])
}

fn split_list(input: &str) -> Result<Vec<&str>, String> {
    if input.trim().is_empty() {
        return Ok(Vec::new());
    }
    let mut depth = 0_usize;
    let mut start = 0;
    let mut values = Vec::new();
    for (position, character) in unquoted_chars(input) {
        match character {
            '(' => depth += 1,
            ')' => {
                depth = depth
                    .checked_sub(1)
                    .ok_or_else(|| String::from("unmatched closing parenthesis"))?;
            }
            ',' if depth == 0 => {
                values.push(input[start..position].trim());
                start = position + 1;
            }
            _ => {}
        }
    }
    if depth != 0 {
        return Err(String::from("unclosed parenthesis"));
    }
    values.push(input[start..].trim());
    if values.contains(&"") {
        return Err(String::from("empty list item"));
    }
    Ok(values)
}

fn bracket_header(input: &str) -> Result<(&str, Vec<&str>), String> {
    let (name, rest) = input.split_once('[').ok_or_else(|| String::from("expected [fields]:"))?;
    let fields = rest
        .trim_end()
        .strip_suffix(':')
        .and_then(|rest| rest.trim_end().strip_suffix(']'))
        .ok_or_else(|| String::from("expected closing ]:"))?;
    Ok((identifier(name.trim())?, split_list(fields)?))
}

fn header(input: &str) -> Result<SwarmPlan, String> {
    let declaration =
        input.strip_prefix("swarm ").ok_or_else(|| String::from("expected a swarm declaration"))?;
    let (name, fields) = bracket_header(declaration)?;
    let [wall, cpu] = fields.as_slice() else {
        return Err(String::from("expected [budget: wall <duration>, cpu <slots>]"));
    };
    let wall = wall
        .strip_prefix("budget:")
        .and_then(|value| value.trim_start().strip_prefix("wall "))
        .ok_or_else(|| String::from("expected budget: wall <duration>"))?;
    let budget_cpu = cpu
        .strip_prefix("cpu ")
        .and_then(|slots| slots.trim().parse::<usize>().ok())
        .filter(|&slots| slots > 0)
        .ok_or_else(|| String::from("expected a positive CPU slot count"))?;
    Ok(SwarmPlan {
        name: String::from(name),
        budget_wall_ms: duration(wall)?,
        budget_cpu,
        nodes: Vec::new(),
        races: Vec::new(),
        rules: Vec::new(),
        fixes: Vec::new(),
        notices: Vec::new(),
        topo_order: Vec::new(),
    })
}

fn model(input: &str) -> Result<ModelLadder, String> {
    let tier = |value: &str| {
        let value = value.trim();
        if value.is_empty()
            || value.contains("->")
            || value.contains(|c: char| c.is_whitespace() || matches!(c, '@' | '"'))
        {
            Err(format!("invalid model tier {value:?}"))
        } else {
            Ok(String::from(value))
        }
    };
    if let Some((initial, rest)) = input.split_once("->") {
        let (next, limit) = rest
            .split_once('@')
            .ok_or_else(|| String::from("expected <model> -> <model> @ <duration>"))?;
        Ok(ModelLadder { initial: tier(initial)?, upgrade: Some((tier(next)?, duration(limit)?)) })
    } else {
        Ok(ModelLadder { initial: tier(input)?, upgrade: None })
    }
}

fn glob(input: &str) -> Result<String, String> {
    let pattern = if input.starts_with('"') { quoted(input)? } else { String::from(input) };
    if pattern.is_empty()
        || pattern.starts_with('/')
        || pattern.contains(['\n', '\r', '\0', '\\'])
        || pattern.split('/').any(|component| component == "..")
    {
        return Err(format!("expected a workspace-relative glob, got {pattern:?}"));
    }
    Ok(pattern)
}

fn node(input: &str, agent: bool, line: usize) -> Result<NodeSpec, String> {
    let (id, fields) = bracket_header(input)?;
    let mut spec = NodeSpec {
        id: String::from(id),
        engine: Engine::Shell,
        model: None,
        lease: Vec::new(),
        reads: Vec::new(),
        writes: Vec::new(),
        uses: None,
        after: None,
        on_demand: false,
        prompt: None,
        cmd: None,
        done_when: None,
        checkpoints: Vec::new(),
        prior: None,
        probe: None,
        stop_when: None,
        parallel_when: None,
        auto_worktree: false,
        line,
    };
    let mut seen = BTreeSet::new();
    for field in fields {
        let (key, value) = field
            .split_once(':')
            .map(|(key, value)| (key.trim(), value.trim()))
            .ok_or_else(|| format!("expected a field name and value, got {field:?}"))?;
        if !seen.insert(key) {
            return Err(format!("duplicate field {key:?}"));
        }
        match key {
            "engine" if agent => spec.engine = Engine::parse(value)?,
            "model" if agent => spec.model = Some(model(value)?),
            "lease" => spec.lease.push(glob(value)?),
            "reads" => spec.reads.push(glob(value)?),
            "writes" => spec.writes.push(glob(value)?),
            "uses" => spec.uses = Some(Resource::parse(value)?),
            "after" => spec.after = Some(dependency(value, 0)?),
            "on_demand" => {
                spec.on_demand =
                    value.parse().map_err(|_| String::from("on_demand expects true or false"))?;
            }
            "cmd" if !agent => spec.cmd = Some(quoted(value)?),
            _ => return Err(format!("unknown node field {key:?}")),
        }
    }
    if agent && !seen.contains("engine") {
        return Err(String::from("agent requires an engine"));
    }
    Ok(spec)
}

fn dependency(input: &str, nesting: usize) -> Result<Dependency, String> {
    if nesting == 128 {
        return Err(String::from("dependency expression is too deeply nested"));
    }
    let text = input.trim();
    let mut depth = 0_usize;
    let mut or = None;
    let mut and = None;
    for (index, character) in text.char_indices() {
        match character {
            '(' => depth += 1,
            ')' => {
                depth = depth
                    .checked_sub(1)
                    .ok_or_else(|| String::from("unmatched closing parenthesis in dependency"))?;
            }
            '|' if depth == 0 => or = Some(index),
            '&' if depth == 0 => and = Some(index),
            _ => {}
        }
    }
    if depth != 0 {
        return Err(String::from("unclosed parenthesis in dependency"));
    }
    if let Some(index) = or.or(and) {
        let left = Box::new(dependency(&text[..index], nesting + 1)?);
        let right = Box::new(dependency(&text[index + 1..], nesting + 1)?);
        return Ok(if or.is_some() {
            Dependency::Or(left, right)
        } else {
            Dependency::And(left, right)
        });
    }
    if let Some(inner) = text.strip_prefix('(').and_then(|rest| rest.strip_suffix(')')) {
        dependency(inner, nesting + 1)
    } else {
        identifier(text).map(|id| Dependency::Node(String::from(id)))
    }
}

fn call(input: &str) -> Result<(&str, &str), String> {
    let (name, rest) =
        input.split_once('(').ok_or_else(|| format!("expected a call, got {input:?}"))?;
    let args = rest
        .strip_suffix(')')
        .ok_or_else(|| format!("expected closing parenthesis in {input:?}"))?;
    Ok((name.trim(), args))
}

fn node_action(text: &str) -> Result<Action, String> {
    match text {
        "sample_profile" => Ok(Action::SampleProfile),
        "escalate" => Ok(Action::Escalate),
        "abort" => Ok(Action::Abort),
        _ => {
            if let Some(id) = text.strip_prefix("spawn ") {
                return identifier(id.trim()).map(|id| Action::Spawn(String::from(id)));
            }
            let (action, arg) = call(text)?;
            match action {
                "steer" => quoted(arg).map(Action::Steer),
                "pivot" => identifier(arg.trim()).map(|id| Action::Pivot(String::from(id))),
                _ => Err(format!("unknown checkpoint action {action:?}")),
            }
        }
    }
}

fn checkpoint(input: &str, line: usize) -> Result<Checkpoint, String> {
    let (when, action) =
        input.split_once("=>").ok_or_else(|| String::from("checkpoint requires => <action>"))?;
    let mut words = when.split_whitespace();
    let at = words.next().ok_or_else(|| String::from("checkpoint requires a duration"))?;
    let condition = match (words.next(), words.next(), words.next(), words.next(), words.next()) {
        (None, None, None, None, None) => None,
        (Some("if"), Some("rate"), Some("<"), Some(value), None) => {
            let threshold = value
                .parse::<f64>()
                .ok()
                .filter(|rate| rate.is_finite() && *rate >= 0.0)
                .ok_or_else(|| {
                    String::from("rate condition requires a finite nonnegative threshold")
                })?;
            Some(Condition::RateLess(threshold))
        }
        (Some("if"), Some("stage"), Some("!="), Some(stage), None) => {
            Some(Condition::StageNot(String::from(identifier(stage)?)))
        }
        _ => return Err(String::from("expected if rate < <number> or if stage != <stage>")),
    };
    Ok(Checkpoint { at_ms: duration(at)?, condition, action: node_action(action.trim())?, line })
}

fn split_kv(input: &str) -> Result<(&str, &str), String> {
    let mut depth = 0_usize;
    for (position, character) in unquoted_chars(input) {
        match character {
            '(' => depth += 1,
            ')' => {
                depth = depth
                    .checked_sub(1)
                    .ok_or_else(|| String::from("unmatched closing parenthesis"))?;
            }
            '=' | ':' if depth == 0 => {
                return Ok((input[..position].trim(), input[position + 1..].trim()));
            }
            _ => {}
        }
    }
    Err(format!("expected key = value or key: value, got {input:?}"))
}

fn split_top_level(input: &str, sep: char) -> Result<Vec<&str>, String> {
    let mut depth = 0_usize;
    let mut start = 0;
    let mut parts = Vec::new();
    for (position, character) in unquoted_chars(input) {
        match character {
            '(' => depth += 1,
            ')' => {
                depth = depth
                    .checked_sub(1)
                    .ok_or_else(|| String::from("unmatched closing parenthesis"))?;
            }
            c if c == sep && depth == 0 => {
                parts.push(input[start..position].trim());
                start = position + 1;
            }
            _ => {}
        }
    }
    if depth != 0 {
        return Err(String::from("unclosed parenthesis"));
    }
    parts.push(input[start..].trim());
    Ok(parts)
}

fn parse_from_history(input: &str, field: &str) -> Result<String, (ErrorKind, String)> {
    let (name, args) = call(input).map_err(|msg| (ErrorKind::Syntax, msg))?;
    if name != "from_history" {
        return Err((ErrorKind::Syntax, format!("{field}: expected from_history(\"key\")")));
    }
    let key = quoted(args).map_err(|msg| (ErrorKind::Syntax, format!("{field}: {msg}")))?;
    if key.trim().is_empty() {
        return Err((
            ErrorKind::InvalidDecisionSpec,
            format!("{field}: from_history key must not be empty"),
        ));
    }
    Ok(key)
}

fn parse_provenance<T>(
    input: &str,
    field: &str,
    parse_val: impl Fn(&str) -> Result<T, String>,
) -> Result<Provenance<T>, (ErrorKind, String)> {
    let trimmed = input.trim();
    if trimmed.starts_with("from_history")
        && trimmed["from_history".len()..].trim_start().starts_with('(')
    {
        return Ok(Provenance::FromHistory { key: parse_from_history(trimmed, field)? });
    }
    if trimmed.starts_with("guess") && trimmed["guess".len()..].trim_start().starts_with('(') {
        let (_, args) = call(trimmed).map_err(|msg| (ErrorKind::Syntax, msg))?;
        let parts = split_list(args).map_err(|msg| (ErrorKind::Syntax, msg))?;
        if parts.len() != 2 {
            return Err((
                ErrorKind::BareMagicNumber,
                format!(
                    "{field}: guess(...) requires (<value>, because: \"<non-empty reason>\")"
                ),
            ));
        }
        let value =
            parse_val(parts[0]).map_err(|msg| (ErrorKind::InvalidDecisionSpec, format!("{field}: {msg}")))?;
        let (k, v) = split_kv(parts[1]).map_err(|_| {
            (
                ErrorKind::BareMagicNumber,
                format!("{field}: guess(...) second argument must be because: \"<reason>\""),
            )
        })?;
        if k != "because" {
            return Err((
                ErrorKind::BareMagicNumber,
                format!("{field}: guess(...) requires because: \"<reason>\", got {k:?}"),
            ));
        }
        let because = quoted(v).map_err(|msg| (ErrorKind::BareMagicNumber, format!("{field}: {msg}")))?;
        if because.trim().is_empty() {
            return Err((
                ErrorKind::BareMagicNumber,
                format!("{field}: guess(...) because: rationale must not be empty"),
            ));
        }
        return Ok(Provenance::Guess { value, because });
    }
    Err((
        ErrorKind::BareMagicNumber,
        format!(
            "bare magic number {trimmed:?} for {field} is forbidden; use from_history(\"job_key\") or guess({trimmed}, because: \"...\")"
        ),
    ))
}

fn parse_prob_value(raw: &str) -> Result<f64, String> {
    let val = raw
        .trim()
        .parse::<f64>()
        .map_err(|_| format!("expected probability in (0, 1), got {raw:?}"))?;
    if !val.is_finite() || val <= 0.0 || val >= 1.0 {
        return Err(format!("probability must be strictly between 0 and 1, got {raw:?}"));
    }
    Ok(val)
}

fn parse_sigma_value(raw: &str) -> Result<f64, String> {
    let val = raw
        .trim()
        .parse::<f64>()
        .map_err(|_| format!("expected positive sigma float, got {raw:?}"))?;
    if !val.is_finite() || val <= 0.0 || val > 5.0 {
        return Err(format!("sigma must be finite and in (0, 5], got {raw:?}"));
    }
    Ok(val)
}

fn parse_prior(input: &str) -> Result<PriorSpec, (ErrorKind, String)> {
    let trimmed = input.trim();
    if trimmed.is_empty() {
        return Err((ErrorKind::InvalidDecisionSpec, String::from("prior cannot be empty")));
    }
    if trimmed.starts_with("from_history")
        && trimmed["from_history".len()..].trim_start().starts_with('(')
        && split_list(trimmed).is_ok_and(|items| items.len() == 1)
    {
        let key = parse_from_history(trimmed, "prior")?;
        return Ok(PriorSpec {
            expected: Provenance::FromHistory { key: key.clone() },
            sigma: Some(Provenance::FromHistory { key: key.clone() }),
            p_hang: Provenance::FromHistory { key },
        });
    }
    let items = split_list(trimmed).map_err(|msg| (ErrorKind::Syntax, msg))?;
    let mut expected = None;
    let mut sigma = None;
    let mut p_hang = None;
    let mut seen = BTreeSet::new();
    for item in items {
        let (key, val) = split_kv(item).map_err(|msg| (ErrorKind::Syntax, msg))?;
        if !seen.insert(key) {
            return Err((ErrorKind::Syntax, format!("duplicate prior field {key:?}")));
        }
        match key {
            "expected" => expected = Some(parse_provenance(val, "prior.expected", duration)?),
            "sigma" => sigma = Some(parse_provenance(val, "prior.sigma", parse_sigma_value)?),
            "p_hang" => p_hang = Some(parse_provenance(val, "prior.p_hang", parse_prob_value)?),
            _ => return Err((ErrorKind::Syntax, format!("unknown prior field {key:?}"))),
        }
    }
    let expected = expected.ok_or_else(|| {
        (ErrorKind::InvalidDecisionSpec, String::from("prior requires expected = ..."))
    })?;
    let p_hang = p_hang.ok_or_else(|| {
        (ErrorKind::InvalidDecisionSpec, String::from("prior requires p_hang = ..."))
    })?;
    Ok(PriorSpec { expected, sigma, p_hang })
}

fn parse_probe(rest: &str) -> Result<ProbeSpec, (ErrorKind, String)> {
    let (dur_str, body) = rest
        .split_once(':')
        .ok_or_else(|| (ErrorKind::Syntax, String::from("probe every <dur>: <fields>")))?;
    let every_ms = duration(dur_str.trim()).map_err(|msg| (ErrorKind::Syntax, msg))?;
    let items = split_list(body.trim()).map_err(|msg| (ErrorKind::Syntax, msg))?;
    let mut source = None;
    let mut stall_after = None;
    let mut alpha = DEFAULT_SPRT_ALPHA;
    let mut beta = DEFAULT_SPRT_BETA;
    let mut seen = BTreeSet::new();
    for item in items {
        let (key, val) = split_kv(item).map_err(|msg| (ErrorKind::Syntax, msg))?;
        if !seen.insert(key) {
            return Err((ErrorKind::Syntax, format!("duplicate probe field {key:?}")));
        }
        match key {
            "source" => {
                if source.is_some() {
                    return Err((
                        ErrorKind::InvalidDecisionSpec,
                        String::from("probe cannot set both source and cmd"),
                    ));
                }
                source = Some(match val {
                    "stdout_delta" => ProbeSource::StdoutDelta,
                    "blaze_start" => ProbeSource::BlazeStart,
                    "blaze_profile" => ProbeSource::BlazeProfile,
                    _ => ProbeSource::File(
                        glob(val).map_err(|msg| (ErrorKind::InvalidDecisionSpec, msg))?,
                    ),
                });
            }
            "cmd" | "progress_cmd" => {
                if source.is_some() {
                    return Err((
                        ErrorKind::InvalidDecisionSpec,
                        String::from("probe cannot set both source and cmd"),
                    ));
                }
                let cmd = quoted(val).map_err(|msg| (ErrorKind::Syntax, msg))?;
                if cmd.trim().is_empty() {
                    return Err((
                        ErrorKind::InvalidDecisionSpec,
                        String::from("probe cmd cannot be empty"),
                    ));
                }
                source = Some(ProbeSource::Cmd(cmd));
            }
            "stall_after" => {
                let count = val
                    .parse::<usize>()
                    .ok()
                    .filter(|&n| n > 0)
                    .ok_or_else(|| {
                        (
                            ErrorKind::InvalidDecisionSpec,
                            format!("probe stall_after must be a positive integer, got {val:?}"),
                        )
                    })?;
                stall_after = Some(count);
            }
            "alpha" => {
                let a = parse_prob_value(val)
                    .ok()
                    .filter(|&a| a < 0.5)
                    .ok_or_else(|| {
                        (
                            ErrorKind::InvalidDecisionSpec,
                            format!("probe alpha must be in (0, 0.5), got {val:?}"),
                        )
                    })?;
                alpha = a;
            }
            "beta" => {
                let b = parse_prob_value(val)
                    .ok()
                    .filter(|&b| b < 0.5)
                    .ok_or_else(|| {
                        (
                            ErrorKind::InvalidDecisionSpec,
                            format!("probe beta must be in (0, 0.5), got {val:?}"),
                        )
                    })?;
                beta = b;
            }
            _ => return Err((ErrorKind::Syntax, format!("unknown probe field {key:?}"))),
        }
    }
    let source = source.ok_or_else(|| {
        (ErrorKind::InvalidDecisionSpec, String::from("probe requires source = ... or cmd = ..."))
    })?;
    let stall_after = stall_after.ok_or_else(|| {
        (ErrorKind::InvalidDecisionSpec, String::from("probe requires stall_after = <N>"))
    })?;
    Ok(ProbeSpec { every_ms, source, stall_after, alpha, beta })
}

fn parse_stop_when(input: &str) -> Result<StopRuleSpec, (ErrorKind, String)> {
    let arrow = unquoted_chars(input)
        .find(|&(index, character)| character == '=' && input[index..].starts_with("=>"))
        .map(|(index, _)| index);
    let (expr, action) = if let Some(index) = arrow {
        let act = match input[index + 2..].trim() {
            "abort_and_probe" => StopAction::AbortAndProbe,
            "abort" => StopAction::Abort,
            "escalate" => StopAction::Escalate,
            "sample_profile" => StopAction::SampleProfile,
            other => {
                return Err((ErrorKind::Syntax, format!("unknown stop_when action {other:?}")));
            }
        };
        (input[..index].trim(), act)
    } else {
        (input.trim(), StopAction::AbortAndProbe)
    };
    if expr.is_empty() {
        return Err((
            ErrorKind::InvalidDecisionSpec,
            String::from("stop_when requires at least one stopping predicate"),
        ));
    }
    let clauses = split_top_level(expr, '|').map_err(|msg| (ErrorKind::Syntax, msg))?;
    let mut p_hang_threshold = None;
    let mut alt_cost = None;
    let mut sprt_stall = false;
    for clause in clauses {
        if clause.is_empty() {
            return Err((ErrorKind::Syntax, String::from("empty stop_when clause")));
        }
        if clause == "sprt_stall" {
            sprt_stall = true;
        } else if let Some(rhs) = clause.strip_prefix("p_hang_post") {
            let rhs = rhs.trim_start().strip_prefix(">=").ok_or_else(|| {
                (ErrorKind::Syntax, format!("expected p_hang_post >= <prob>, got {clause:?}"))
            })?;
            let threshold =
                parse_prob_value(rhs).map_err(|msg| (ErrorKind::InvalidDecisionSpec, msg))?;
            if p_hang_threshold.replace(threshold).is_some() {
                return Err((ErrorKind::Syntax, String::from("duplicate p_hang_post predicate")));
            }
        } else if let Some(rhs) = clause.strip_prefix("e_rem") {
            let rhs = rhs.trim_start().strip_prefix('>').ok_or_else(|| {
                (
                    ErrorKind::Syntax,
                    format!("expected e_rem > alt_cost(...) or e_rem > guess(...), got {clause:?}"),
                )
            })?;
            let rhs = rhs.trim();
            let inner = if rhs.starts_with("alt_cost")
                && rhs["alt_cost".len()..].trim_start().starts_with('(')
            {
                let (_, inner) = call(rhs).map_err(|msg| (ErrorKind::Syntax, msg))?;
                inner.trim()
            } else {
                rhs
            };
            let prov = parse_provenance(inner, "stop_when.alt_cost", duration)?;
            if alt_cost.replace(prov).is_some() {
                return Err((ErrorKind::Syntax, String::from("duplicate e_rem predicate")));
            }
        } else {
            return Err((
                ErrorKind::Syntax,
                format!(
                    "unknown stop_when predicate {clause:?}; expected p_hang_post >= <prob>, e_rem > <prov_dur>, or sprt_stall"
                ),
            ));
        }
    }
    Ok(StopRuleSpec { p_hang_threshold, alt_cost, sprt_stall, action })
}

fn parse_parallel_when(input: &str) -> Result<ParallelEvSpec, (ErrorKind, String)> {
    let items = split_list(input.trim()).map_err(|msg| (ErrorKind::Syntax, msg))?;
    let mut p_catch = None;
    let mut t_saved = None;
    let mut c_contention = None;
    let mut cores = None;
    let mut seen = BTreeSet::new();
    for item in items {
        let (key, val) = split_kv(item).map_err(|msg| (ErrorKind::Syntax, msg))?;
        if !seen.insert(key) {
            return Err((ErrorKind::Syntax, format!("duplicate parallel_when field {key:?}")));
        }
        match key {
            "p_catch" => {
                p_catch = Some(parse_provenance(val, "parallel_when.p_catch", parse_prob_value)?);
            }
            "t_saved" => {
                t_saved = Some(parse_provenance(val, "parallel_when.t_saved", duration)?);
            }
            "c_contention" => {
                c_contention = Some(parse_provenance(val, "parallel_when.c_contention", duration)?);
            }
            "cores" => {
                let count = val
                    .parse::<usize>()
                    .ok()
                    .filter(|&n| n > 0)
                    .ok_or_else(|| {
                        (
                            ErrorKind::InvalidDecisionSpec,
                            format!("parallel_when cores must be a positive integer, got {val:?}"),
                        )
                    })?;
                cores = Some(count);
            }
            _ => return Err((ErrorKind::Syntax, format!("unknown parallel_when field {key:?}"))),
        }
    }
    let p_catch = p_catch.ok_or_else(|| {
        (ErrorKind::InvalidDecisionSpec, String::from("parallel_when requires p_catch = ..."))
    })?;
    let t_saved = t_saved.ok_or_else(|| {
        (ErrorKind::InvalidDecisionSpec, String::from("parallel_when requires t_saved = ..."))
    })?;
    let c_contention = c_contention.ok_or_else(|| {
        (ErrorKind::InvalidDecisionSpec, String::from("parallel_when requires c_contention = ..."))
    })?;
    let cores = cores.ok_or_else(|| {
        (ErrorKind::InvalidDecisionSpec, String::from("parallel_when requires cores = <N>"))
    })?;
    Ok(ParallelEvSpec { p_catch, t_saved, c_contention, cores })
}

fn node_body(spec: &mut NodeSpec, input: &str, line: usize) -> Result<(), (ErrorKind, String)> {
    if let Some(rest) = input.strip_prefix("at ") {
        spec.checkpoints
            .push(checkpoint(rest, line).map_err(|msg| (ErrorKind::Syntax, msg))?);
        return Ok(());
    }
    if let Some(rest) = input.strip_prefix("probe every ") {
        if spec.probe.is_some() {
            return Err((ErrorKind::Syntax, String::from("duplicate field \"probe every\"")));
        }
        spec.probe = Some(parse_probe(rest)?);
        return Ok(());
    }
    let (field, value) = input
        .split_once(':')
        .map(|(key, value)| (key.trim(), value.trim()))
        .ok_or_else(|| {
            (
                ErrorKind::Syntax,
                format!("expected a node body field or checkpoint, got {input:?}"),
            )
        })?;
    match field {
        "prior" => {
            if spec.prior.is_some() {
                return Err((ErrorKind::Syntax, String::from("duplicate field \"prior\"")));
            }
            spec.prior = Some(parse_prior(value)?);
            return Ok(());
        }
        "stop_when" => {
            if spec.stop_when.is_some() {
                return Err((ErrorKind::Syntax, String::from("duplicate field \"stop_when\"")));
            }
            spec.stop_when = Some(parse_stop_when(value)?);
            return Ok(());
        }
        "parallel_when" => {
            if spec.parallel_when.is_some() {
                return Err((ErrorKind::Syntax, String::from("duplicate field \"parallel_when\"")));
            }
            spec.parallel_when = Some(parse_parallel_when(value)?);
            return Ok(());
        }
        "expected" | "sigma" | "p_hang" => {
            return Err((
                ErrorKind::BareMagicNumber,
                format!(
                    "{field}: {value} must be declared inside prior: with from_history(\"key\") or guess(..., because: \"...\")"
                ),
            ));
        }
        _ => {}
    }
    let slot = match field {
        "prompt" => &mut spec.prompt,
        "cmd" => &mut spec.cmd,
        "done when" => &mut spec.done_when,
        _ => return Err((ErrorKind::Syntax, format!("unknown node body field {field:?}"))),
    };
    if slot.is_some() {
        return Err((ErrorKind::Syntax, format!("duplicate field {field:?}")));
    }
    if value.is_empty() {
        return Err((ErrorKind::Syntax, format!("expected a value for {field:?}")));
    }
    *slot = Some(if field == "done when" && !value.starts_with('"') {
        String::from(value)
    } else {
        quoted(value).map_err(|msg| (ErrorKind::Syntax, msg))?
    });
    Ok(())
}

fn race(input: &str, line: usize) -> Result<Race, String> {
    let (name, body) = call(input)?;
    let name = if name.is_empty() { None } else { Some(String::from(identifier(name)?)) };
    let members = split_list(body)?
        .into_iter()
        .map(|member| identifier(member).map(String::from))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Race { name, members, line })
}

fn fact_rule(input: &str, line: usize) -> Result<FactRule, String> {
    let arrow = unquoted_chars(input)
        .find(|&(index, character)| character == '=' && input[index..].starts_with("=>"))
        .map(|(index, _)| index)
        .ok_or_else(|| String::from("fact rule requires => <action>"))?;
    let (trigger, action) = (&input[..arrow], input[arrow + 2..].trim());
    let (trigger_name, body) = call(trigger.trim_end())?;
    if trigger_name != "fact" {
        return Err(String::from("expected fact(<kind>(...))"));
    }
    let (kind, pattern) = call(body.trim())?;
    let args = split_list(pattern)?
        .into_iter()
        .map(|arg| {
            if arg.starts_with('"') {
                quoted(arg).map(FactPatternArg::Literal)
            } else {
                identifier(arg).map(|name| FactPatternArg::Capture(String::from(name)))
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    let action_arg = |arg: &str| {
        if arg.starts_with('"') {
            quoted(arg).map(FactPatternArg::Literal)
        } else if args
            .iter()
            .any(|pattern| matches!(pattern, FactPatternArg::Capture(name) if name == arg))
        {
            Ok(FactPatternArg::Capture(String::from(arg)))
        } else {
            Ok(FactPatternArg::Literal(String::from(arg)))
        }
    };
    let action = if let Some(id) = action.strip_prefix("spawn ") {
        FactAction::Spawn(String::from(identifier(id.trim())?))
    } else {
        let (action, body) = call(action)?;
        let values = split_list(body)?;
        let [first, second] = values.as_slice() else {
            return Err(format!("{action} expects two arguments"));
        };
        match action {
            "cancel_matching" => {
                FactAction::CancelMatching(action_arg(first)?, action_arg(second)?)
            }
            "steer" => FactAction::Steer(String::from(identifier(first)?), quoted(second)?),
            _ => return Err(format!("unknown fact action {action:?}")),
        }
    };
    Ok(FactRule { kind: String::from(identifier(kind)?), args, action, line })
}

struct RawFix {
    name: String,
    line: usize,
    symptom: Option<String>,
    five_whys: Option<Vec<String>>,
    sibling_sites: Option<SiblingProvenance>,
    t_recur: Option<Provenance<u64>>,
    gamma: f64,
    options: Vec<FixOptionSpec>,
}

impl RawFix {
    fn new(name: String, line: usize) -> Self {
        Self {
            name,
            line,
            symptom: None,
            five_whys: None,
            sibling_sites: None,
            t_recur: None,
            gamma: DEFAULT_BELLMAN_GAMMA,
            options: Vec::new(),
        }
    }

    fn finalize(self) -> Result<FixSpec, Vec<ValidationError>> {
        let mut errs = Vec::new();
        let symptom = match self.symptom {
            Some(s) if !s.trim().is_empty() => s,
            _ => {
                errs.push(error(
                    ErrorKind::InvalidFixSpec,
                    self.line,
                    format!("fix {:?} requires a non-empty symptom:", self.name),
                ));
                String::new()
            }
        };
        let five_whys = match self.five_whys {
            Some(list) if !list.is_empty() => list,
            _ => {
                errs.push(error(
                    ErrorKind::InvalidFixSpec,
                    self.line,
                    format!("fix {:?} requires a non-empty five_whys: [\"...\"] chain", self.name),
                ));
                Vec::new()
            }
        };
        let sibling_sites = match self.sibling_sites {
            Some(s) => s,
            None => {
                errs.push(error(
                    ErrorKind::BareMagicNumber,
                    self.line,
                    format!(
                        "fix {:?} requires sibling_sites: measured(N, from: \"...\")",
                        self.name
                    ),
                ));
                SiblingProvenance { count: 0, from: String::new() }
            }
        };
        let t_recur = match self.t_recur {
            Some(t) => t,
            None => {
                errs.push(error(
                    ErrorKind::InvalidFixSpec,
                    self.line,
                    format!(
                        "fix {:?} requires t_recur: from_history(\"...\") or guess(..., because: \"...\")",
                        self.name
                    ),
                ));
                Provenance::FromHistory { key: String::new() }
            }
        };
        if self.options.is_empty() {
            errs.push(error(
                ErrorKind::InvalidFixSpec,
                self.line,
                format!("fix {:?} requires at least one candidate option", self.name),
            ));
        }
        if errs.is_empty() {
            Ok(FixSpec {
                name: self.name,
                symptom,
                five_whys,
                sibling_sites,
                t_recur,
                gamma: self.gamma,
                options: self.options,
            })
        } else {
            Err(errs)
        }
    }
}

fn split_list_brackets(input: &str) -> Result<Vec<&str>, String> {
    if input.trim().is_empty() {
        return Ok(Vec::new());
    }
    let mut paren = 0_usize;
    let mut bracket = 0_usize;
    let mut start = 0;
    let mut values = Vec::new();
    for (position, character) in unquoted_chars(input) {
        match character {
            '(' => paren += 1,
            ')' => {
                paren = paren
                    .checked_sub(1)
                    .ok_or_else(|| String::from("unmatched closing parenthesis"))?;
            }
            '[' => bracket += 1,
            ']' => {
                bracket = bracket
                    .checked_sub(1)
                    .ok_or_else(|| String::from("unmatched closing bracket"))?;
            }
            ',' if paren == 0 && bracket == 0 => {
                let item = input[start..position].trim();
                if !item.is_empty() {
                    values.push(item);
                }
                start = position + 1;
            }
            _ => {}
        }
    }
    if paren != 0 || bracket != 0 {
        return Err(String::from("unclosed parenthesis or bracket"));
    }
    let tail = input[start..].trim();
    if !tail.is_empty() {
        values.push(tail);
    }
    Ok(values)
}

fn parse_measured_siblings(input: &str) -> Result<SiblingProvenance, (ErrorKind, String)> {
    let trimmed = input.trim();
    if trimmed.starts_with("measured")
        && trimmed["measured".len()..].trim_start().starts_with('(')
    {
        let (_, args) = call(trimmed).map_err(|msg| (ErrorKind::Syntax, msg))?;
        let parts = split_list(args).map_err(|msg| (ErrorKind::Syntax, msg))?;
        if parts.len() != 2 {
            return Err((
                ErrorKind::BareMagicNumber,
                String::from("sibling_sites: measured(N, from: \"<non-empty source>\") required"),
            ));
        }
        let count = parts[0].trim().parse::<usize>().map_err(|_| {
            (
                ErrorKind::InvalidFixSpec,
                format!("sibling_sites count must be a non-negative integer, got {:?}", parts[0]),
            )
        })?;
        let (k, v) = split_kv(parts[1]).map_err(|_| {
            (
                ErrorKind::BareMagicNumber,
                String::from("sibling_sites: measured second argument must be from: \"<source>\""),
            )
        })?;
        if k != "from" {
            return Err((
                ErrorKind::BareMagicNumber,
                format!("sibling_sites: measured requires from: \"<source>\", got {k:?}"),
            ));
        }
        let from = quoted(v).map_err(|msg| (ErrorKind::BareMagicNumber, msg))?;
        if from.trim().is_empty() {
            return Err((
                ErrorKind::BareMagicNumber,
                String::from("sibling_sites: measured from: provenance must not be empty"),
            ));
        }
        return Ok(SiblingProvenance { count, from });
    }
    Err((
        ErrorKind::BareMagicNumber,
        format!(
            "bare sibling_sites {trimmed:?} is forbidden; use measured(N, from: \"blaze query ...\")"
        ),
    ))
}

fn parse_fix_option_fields(
    name: String,
    fields: &[&str],
) -> Result<FixOptionSpec, (ErrorKind, String)> {
    let mut kind = None;
    let mut t_now = None;
    let mut eliminates_class = None;
    let mut remaining_siblings_override = None;
    let mut seen = BTreeSet::new();
    for &field in fields {
        let (k, v) = split_kv(field).map_err(|msg| (ErrorKind::Syntax, msg))?;
        if !seen.insert(k) {
            return Err((ErrorKind::Syntax, format!("duplicate option field {k:?}")));
        }
        match k {
            "kind" => {
                kind = Some(
                    FixOptionKind::parse(v).map_err(|msg| (ErrorKind::InvalidFixSpec, msg))?,
                );
            }
            "t_now" => {
                t_now = Some(parse_provenance(v, "fix.option.t_now", duration)?);
            }
            "eliminates_class" => {
                let flag = v.trim().parse::<bool>().map_err(|_| {
                    (
                        ErrorKind::InvalidFixSpec,
                        format!("eliminates_class expects true or false, got {v:?}"),
                    )
                })?;
                eliminates_class = Some(flag);
            }
            "remaining_siblings" => {
                let rem = v.trim().parse::<usize>().map_err(|_| {
                    (
                        ErrorKind::InvalidFixSpec,
                        format!("remaining_siblings expects a non-negative integer, got {v:?}"),
                    )
                })?;
                remaining_siblings_override = Some(rem);
            }
            _ => return Err((ErrorKind::Syntax, format!("unknown fix option field {k:?}"))),
        }
    }
    let kind = kind.ok_or_else(|| {
        (ErrorKind::InvalidFixSpec, format!("fix option {name:?} requires kind: ..."))
    })?;
    let t_now = t_now.ok_or_else(|| {
        (ErrorKind::InvalidFixSpec, format!("fix option {name:?} requires t_now: ..."))
    })?;
    let eliminates_class = eliminates_class.ok_or_else(|| {
        (
            ErrorKind::InvalidFixSpec,
            format!("fix option {name:?} requires eliminates_class: true|false"),
        )
    })?;
    Ok(FixOptionSpec { name, kind, t_now, eliminates_class, remaining_siblings_override })
}

fn parse_fix_option_call(item: &str) -> Result<FixOptionSpec, (ErrorKind, String)> {
    let (fn_name, body) = call(item.trim()).map_err(|msg| (ErrorKind::Syntax, msg))?;
    if fn_name != "option" {
        return Err((ErrorKind::Syntax, format!("expected option(...), got {item:?}")));
    }
    let parts = split_list(body).map_err(|msg| (ErrorKind::Syntax, msg))?;
    let Some((first, rest)) = parts.split_first() else {
        return Err((ErrorKind::InvalidFixSpec, String::from("option(...) cannot be empty")));
    };
    let name = if first.starts_with('"') {
        quoted(first).map_err(|msg| (ErrorKind::Syntax, msg))?
    } else {
        String::from(identifier(first).map_err(|msg| (ErrorKind::Syntax, msg))?)
    };
    parse_fix_option_fields(name, rest)
}

fn fix_body(fix: &mut RawFix, input: &str) -> Result<(), (ErrorKind, String)> {
    let stmt = input.trim().trim_end_matches(',');
    if stmt.is_empty() {
        return Ok(());
    }
    if let Some(rest) = stmt.strip_prefix("option ") {
        let (name_raw, bracket_part) = rest.split_once('[').ok_or_else(|| {
            (ErrorKind::Syntax, String::from("expected option <name> [fields]"))
        })?;
        let inner = bracket_part.trim_end().strip_suffix(']').ok_or_else(|| {
            (ErrorKind::Syntax, String::from("expected closing ] in option"))
        })?;
        let name = String::from(identifier(name_raw.trim()).map_err(|m| (ErrorKind::Syntax, m))?);
        let fields = split_list(inner).map_err(|msg| (ErrorKind::Syntax, msg))?;
        fix.options.push(parse_fix_option_fields(name, &fields)?);
        return Ok(());
    }
    let (key, val) = split_kv(stmt).map_err(|msg| (ErrorKind::Syntax, msg))?;
    match key {
        "symptom" => {
            let text = quoted(val).map_err(|msg| (ErrorKind::Syntax, msg))?;
            if text.trim().is_empty() {
                return Err((ErrorKind::InvalidFixSpec, String::from("symptom cannot be empty")));
            }
            fix.symptom = Some(text);
        }
        "five_whys" => {
            let inner = val
                .strip_prefix('[')
                .and_then(|s| s.strip_suffix(']'))
                .ok_or_else(|| {
                    (ErrorKind::Syntax, String::from("five_whys expects [\"why1\", \"why2\"]"))
                })?;
            let items = split_list_brackets(inner).map_err(|msg| (ErrorKind::Syntax, msg))?;
            let mut whys = Vec::with_capacity(items.len());
            for item in items {
                let text = quoted(item).map_err(|msg| (ErrorKind::Syntax, msg))?;
                if text.trim().is_empty() {
                    return Err((
                        ErrorKind::InvalidFixSpec,
                        String::from("five_whys entries must not be empty"),
                    ));
                }
                whys.push(text);
            }
            if whys.is_empty() {
                return Err((
                    ErrorKind::InvalidFixSpec,
                    String::from("five_whys must contain at least one root-cause step"),
                ));
            }
            fix.five_whys = Some(whys);
        }
        "sibling_sites" => {
            fix.sibling_sites = Some(parse_measured_siblings(val)?);
        }
        "t_recur" => {
            fix.t_recur = Some(parse_provenance(val, "fix.t_recur", duration)?);
        }
        "gamma" => {
            let g = val.trim().parse::<f64>().map_err(|_| {
                (ErrorKind::InvalidFixSpec, format!("gamma must be a float in [0, 1], got {val:?}"))
            })?;
            if !g.is_finite() || !(0.0..=1.0).contains(&g) {
                return Err((
                    ErrorKind::InvalidFixSpec,
                    format!("gamma must be in [0, 1], got {val:?}"),
                ));
            }
            fix.gamma = g;
        }
        "options" => {
            let inner = val
                .strip_prefix('[')
                .and_then(|s| s.strip_suffix(']'))
                .ok_or_else(|| {
                    (ErrorKind::Syntax, String::from("options expects [option(...), ...]"))
                })?;
            let items = split_list_brackets(inner).map_err(|msg| (ErrorKind::Syntax, msg))?;
            for item in items {
                fix.options.push(parse_fix_option_call(item)?);
            }
        }
        _ => return Err((ErrorKind::Syntax, format!("unknown fix field {key:?}"))),
    }
    Ok(())
}

fn parse_fix_header(rest: &str, line: usize) -> Result<(RawFix, Option<String>, bool), String> {
    let trimmed = rest.trim();
    if let Some((name_part, after_brace)) = trimmed.split_once('{') {
        let name = if name_part.trim().starts_with('"') {
            quoted(name_part.trim())?
        } else {
            String::from(identifier(name_part.trim())?)
        };
        if let Some(inline) = after_brace.trim_end().strip_suffix('}') {
            return Ok((RawFix::new(name, line), Some(inline.to_owned()), false));
        }
        return Ok((RawFix::new(name, line), Some(after_brace.to_owned()), true));
    }
    let name_part = trimmed
        .strip_suffix(':')
        .ok_or_else(|| String::from("fix declaration expects fix \"<name>\": or fix \"<name>\" { ... }"))?
        .trim();
    let name = if name_part.starts_with('"') {
        quoted(name_part)?
    } else {
        String::from(identifier(name_part)?)
    };
    Ok((RawFix::new(name, line), None, false))
}

fn error(kind: ErrorKind, line: usize, message: impl Into<String>) -> ValidationError {
    ValidationError { kind, line, message: message.into() }
}

pub(super) fn parse_and_validate(src: &str) -> Result<SwarmPlan, Vec<ValidationError>> {
    let mut lines = src.lines().enumerate().map(|(line, text)| (line + 1, without_comment(text)));
    let Some((line, first)) = lines.find(|(_, text)| !text.trim().is_empty()) else {
        return Err(vec![error(ErrorKind::Syntax, 1, "expected a swarm declaration")]);
    };
    let mut plan =
        header(first.trim()).map_err(|message| vec![error(ErrorKind::Syntax, line, message)])?;
    let mut errors = Vec::new();
    let mut active_node = None::<usize>;
    let mut active_fix = None::<RawFix>;
    let mut brace_fix_buf: Option<(RawFix, String)> = None;
    let mut declaration_indent = None;

    let finalize_fix = |raw: RawFix, plan: &mut SwarmPlan, errors: &mut Vec<ValidationError>| {
        match raw.finalize() {
            Ok(spec) => plan.fixes.push(spec),
            Err(mut errs) => errors.append(&mut errs),
        }
    };

    for (line, raw) in lines {
        let statement = raw.trim();
        if let Some((mut raw_fix, mut buf)) = brace_fix_buf.take() {
            if let Some(before) = statement.strip_suffix('}') {
                if !before.trim().is_empty() {
                    if !buf.is_empty() {
                        buf.push(',');
                    }
                    buf.push_str(before.trim());
                }
                match split_list_brackets(&buf) {
                    Ok(items) => {
                        for item in items {
                            if let Err((kind, msg)) = fix_body(&mut raw_fix, item) {
                                errors.push(error(kind, line, msg));
                            }
                        }
                    }
                    Err(msg) => errors.push(error(ErrorKind::Syntax, line, msg)),
                }
                finalize_fix(raw_fix, &mut plan, &mut errors);
            } else {
                if !statement.is_empty() {
                    if !buf.is_empty() && !buf.trim_end().ends_with(',') && !buf.trim_end().ends_with('[') {
                        buf.push(',');
                    }
                    buf.push_str(statement);
                }
                brace_fix_buf = Some((raw_fix, buf));
            }
            continue;
        }
        if statement.is_empty() {
            continue;
        }
        let indent = raw.len() - raw.trim_start().len();
        let base_indent = *declaration_indent.get_or_insert(indent);
        if indent > base_indent {
            if let Some(index) = active_node {
                if let Err((kind, message)) = node_body(&mut plan.nodes[index], statement, line) {
                    errors.push(error(kind, line, message));
                }
            } else if let Some(raw_fix) = active_fix.as_mut() {
                if let Err((kind, message)) = fix_body(raw_fix, statement) {
                    errors.push(error(kind, line, message));
                }
            } else {
                errors.push(error(ErrorKind::Syntax, line, "indented statement outside a node"));
            }
            continue;
        }
        active_node = None;
        if let Some(raw_fix) = active_fix.take() {
            finalize_fix(raw_fix, &mut plan, &mut errors);
        }
        if indent < base_indent {
            errors.push(error(ErrorKind::Syntax, line, "inconsistent declaration indentation"));
            continue;
        }
        let result = if let Some(rest) = statement.strip_prefix("agent ") {
            node(rest, true, line).map(|spec| {
                active_node = Some(plan.nodes.len());
                plan.nodes.push(spec);
            })
        } else if let Some(rest) = statement.strip_prefix("run ") {
            node(rest, false, line).map(|spec| {
                active_node = Some(plan.nodes.len());
                plan.nodes.push(spec);
            })
        } else if let Some(rest) = statement.strip_prefix("fix ") {
            parse_fix_header(rest, line).map(|(mut raw_fix, inline, open_brace)| {
                if open_brace {
                    brace_fix_buf = Some((raw_fix, inline.unwrap_or_default()));
                } else if let Some(inline_body) = inline {
                    match split_list_brackets(&inline_body) {
                        Ok(items) => {
                            for item in items {
                                if let Err((kind, msg)) = fix_body(&mut raw_fix, item) {
                                    errors.push(error(kind, line, msg));
                                }
                            }
                        }
                        Err(msg) => errors.push(error(ErrorKind::Syntax, line, msg)),
                    }
                    finalize_fix(raw_fix, &mut plan, &mut errors);
                } else {
                    active_fix = Some(raw_fix);
                }
            })
        } else if let Some(rest) = statement
            .strip_prefix("race")
            .filter(|rest| rest.starts_with('(') || rest.starts_with(char::is_whitespace))
        {
            race(rest, line).map(|spec| plan.races.push(spec))
        } else if let Some(rest) = statement.strip_prefix("on ") {
            fact_rule(rest, line).map(|rule| plan.rules.push(rule))
        } else {
            Err(format!("unknown declaration {statement:?}"))
        };
        if let Err(message) = result {
            errors.push(error(ErrorKind::Syntax, line, message));
        }
    }
    if let Some(raw_fix) = active_fix.take() {
        finalize_fix(raw_fix, &mut plan, &mut errors);
    }
    if let Some((raw_fix, _)) = brace_fix_buf.take() {
        errors.push(error(ErrorKind::Syntax, raw_fix.line, "unclosed fix { ... } block"));
    }
    validate(&mut plan, &mut errors);
    if errors.is_empty() { Ok(plan) } else { Err(errors) }
}

fn validate(plan: &mut SwarmPlan, errors: &mut Vec<ValidationError>) {
    for node in &mut plan.nodes {
        node.checkpoints.sort_by_key(|check| check.at_ms);
    }
    let mut ids = BTreeMap::new();
    for (index, node) in plan.nodes.iter().enumerate() {
        if node.checkpoints.is_empty() {
            errors.push(error(
                ErrorKind::MissingTimeLadder,
                node.line,
                format!("{} requires at least one at checkpoint", node.id),
            ));
        }
        if node.prior.is_none() {
            errors.push(error(
                ErrorKind::MissingPrior,
                node.line,
                format!(
                    "{} requires a prior: declaration (expected + p_hang with from_history or guess(..., because: ...))",
                    node.id
                ),
            ));
        }
        if node.probe.is_none() {
            errors.push(error(
                ErrorKind::MissingProbe,
                node.line,
                format!(
                    "{} requires a probe every <dur>: declaration (source/cmd + stall_after)",
                    node.id
                ),
            ));
        }
        if node.stop_when.is_none() {
            errors.push(error(
                ErrorKind::MissingStopRule,
                node.line,
                format!("{} requires a stop_when: optimal-stopping rule", node.id),
            ));
        }
        if let Some(ev) = &node.parallel_when
            && ev.cores > plan.budget_cpu
        {
            errors.push(error(
                ErrorKind::InvalidDecisionSpec,
                node.line,
                format!(
                    "{} parallel_when cores={} exceeds swarm budget cpu={}",
                    node.id, ev.cores, plan.budget_cpu
                ),
            ));
        }
        if ids.insert(node.id.as_str(), index).is_some() {
            errors.push(error(
                ErrorKind::DuplicateNodeId,
                node.line,
                format!("duplicate node {}", node.id),
            ));
        }
    }
    let mut check_ref = |id: &str, line| {
        if !ids.contains_key(id) {
            errors.push(error(ErrorKind::UnknownNodeRef, line, format!("unknown node {id}")));
        }
    };
    let mut edges = Vec::with_capacity(plan.nodes.len());
    for node in &plan.nodes {
        let mut references = Vec::new();
        if let Some(after) = &node.after {
            after.references(&mut references);
        }
        for id in &references {
            check_ref(id, node.line);
        }
        edges.push(references.into_iter().filter_map(|id| ids.get(id).copied()).collect());
        for checkpoint in &node.checkpoints {
            if let Action::Spawn(id) | Action::Pivot(id) = &checkpoint.action {
                check_ref(id, checkpoint.line);
            }
        }
    }
    for race in &plan.races {
        for id in &race.members {
            check_ref(id, race.line);
        }
    }
    for rule in &plan.rules {
        if let FactAction::Spawn(id) | FactAction::Steer(id, _) = &rule.action {
            check_ref(id, rule.line);
        }
    }

    let mut race_names = BTreeSet::new();
    for race in &plan.races {
        let distinct = race.members.iter().collect::<BTreeSet<_>>().len();
        if distinct < 2 || distinct != race.members.len() {
            errors.push(error(
                ErrorKind::InvalidRace,
                race.line,
                "a race requires at least two distinct members with no repeats",
            ));
        }
        if let Some(name) = &race.name
            && !race_names.insert(name)
        {
            errors.push(error(
                ErrorKind::InvalidRace,
                race.line,
                format!("duplicate named race {name}"),
            ));
        }
    }
    let order = match dependency_order(&edges) {
        Ok(order) => order,
        Err(cycle) => {
            let chain = cycle
                .iter()
                .map(|&index| plan.nodes[index].id.as_str())
                .collect::<Vec<_>>()
                .join(" -> ");
            errors.push(error(ErrorKind::DependencyCycle, plan.nodes[cycle[0]].line, chain));
            return;
        }
    };
    if errors.is_empty() {
        annotate_overlaps(plan, &order);
        plan.topo_order = order;
    }
}

/// Iterative DFS gives both an ordered walk and a concrete cycle if a back edge closes.
fn dependency_order(edges: &[Vec<usize>]) -> Result<Vec<usize>, Vec<usize>> {
    let mut visiting = vec![false; edges.len()];
    let mut visited = vec![false; edges.len()];
    let mut order = Vec::with_capacity(edges.len());
    let mut stack = Vec::<(usize, usize)>::new();
    for start in 0..edges.len() {
        if visited[start] {
            continue;
        }
        visiting[start] = true;
        stack.push((start, 0));
        while let Some((index, next)) = stack.last_mut() {
            match edges[*index].get(*next).copied() {
                Some(target) => {
                    *next += 1;
                    if visiting[target] {
                        let cycle = stack
                            .iter()
                            .skip_while(|(node, _)| *node != target)
                            .map(|(node, _)| *node)
                            .chain(std::iter::once(target))
                            .collect();
                        return Err(cycle);
                    }
                    if !visited[target] {
                        visiting[target] = true;
                        stack.push((target, 0));
                    }
                }
                None => {
                    visited[*index] = true;
                    visiting[*index] = false;
                    order.push(*index);
                    stack.truncate(stack.len() - 1);
                }
            }
        }
    }
    Ok(order)
}

fn mandatory_dependencies(
    dependency: &Dependency,
    ids: &BTreeMap<&str, usize>,
    predecessors: &[BTreeSet<usize>],
) -> BTreeSet<usize> {
    match dependency {
        Dependency::Node(id) => {
            let index = ids[id.as_str()];
            let mut required = predecessors[index].clone();
            required.insert(index);
            required
        }
        Dependency::And(left, right) => {
            let mut required = mandatory_dependencies(left, ids, predecessors);
            required.extend(mandatory_dependencies(right, ids, predecessors));
            required
        }
        Dependency::Or(left, right) => {
            let mut required = mandatory_dependencies(left, ids, predecessors);
            let alternative = mandatory_dependencies(right, ids, predecessors);
            required.retain(|node| alternative.contains(node));
            required
        }
    }
}

fn annotate_overlaps(plan: &mut SwarmPlan, order: &[usize]) {
    let mut predecessors = vec![BTreeSet::new(); plan.nodes.len()];
    let ids =
        plan.nodes.iter().enumerate().map(|(index, node)| (node.id.as_str(), index)).collect();
    for &index in order {
        if let Some(after) = &plan.nodes[index].after {
            predecessors[index] = mandatory_dependencies(after, &ids, &predecessors);
        }
    }
    for left_index in 0..plan.nodes.len() {
        let (first, rest) = plan.nodes.split_at_mut(left_index + 1);
        let left = &mut first[left_index];
        for (offset, right) in rest.iter_mut().enumerate() {
            let right_index = left_index + offset + 1;
            if !left.write_patterns().any(|a| right.write_patterns().any(|b| globs_overlap(a, b))) {
                continue;
            }
            let race = plan
                .races
                .iter()
                .any(|race| race.members.contains(&left.id) && race.members.contains(&right.id));
            if race {
                left.auto_worktree = true;
                right.auto_worktree = true;
                plan.notices.push(PlanNotice::AutoWorktree(left.id.clone(), right.id.clone()));
            } else if !predecessors[left_index].contains(&right_index)
                && !predecessors[right_index].contains(&left_index)
            {
                plan.notices.push(PlanNotice::SerializedLease(left.id.clone(), right.id.clone()));
            }
        }
    }
}

fn glob_components(pattern: &str) -> Vec<&str> {
    let mut components =
        pattern.split('/').filter(|part| !matches!(*part, "" | ".")).collect::<Vec<_>>();
    if pattern.ends_with('/') || components.is_empty() {
        components.push("**");
    }
    components
}

/// Intersect the two path languages. A whole globstar component can consume zero or more
/// components. Other stars consume characters inside a component, which must be nonempty.
pub(super) fn globs_overlap(a: &str, b: &str) -> bool {
    let left = glob_components(a);
    let right = glob_components(b);
    let mut seen = BTreeSet::new();
    let mut pending = vec![(0, 0)];
    while let Some((i, j)) = pending.pop() {
        if !seen.insert((i, j)) {
            continue;
        }
        match (left.get(i), right.get(j)) {
            (None, None) => return true,
            (Some(&"**"), None) => pending.push((i + 1, j)),
            (None, Some(&"**")) => pending.push((i, j + 1)),
            (Some(&"**"), Some(_)) | (Some(_), Some(&"**")) => {
                pending.extend([(i + 1, j), (i, j + 1)]);
            }
            (Some(a), Some(b)) if components_overlap(a, b) => pending.push((i + 1, j + 1)),
            _ => {}
        }
    }
    false
}

fn components_overlap(left: &str, right: &str) -> bool {
    if left == right {
        return true;
    }
    if !left.contains('*') && !right.contains('*') {
        return false;
    }
    let left = left.as_bytes();
    let right = right.as_bytes();
    let mut pending = vec![(0, 0, false)];
    let mut seen = BTreeSet::new();
    while let Some((i, j, consumed)) = pending.pop() {
        if !seen.insert((i, j, consumed)) {
            continue;
        }
        let a = left.get(i);
        let b = right.get(j);
        if a.is_none() && b.is_none() && consumed {
            return true;
        }
        if a == Some(&b'*') {
            pending.push((i + 1, j, consumed));
        }
        if b == Some(&b'*') {
            pending.push((i, j + 1, consumed));
        }
        match (a, b) {
            (Some(b'*'), Some(b'*')) => pending.push((i, j, true)),
            (Some(b'*'), Some(_)) => pending.push((i, j + 1, true)),
            (Some(_), Some(b'*')) => pending.push((i + 1, j, true)),
            (Some(a), Some(b)) if a == b => pending.push((i + 1, j + 1, true)),
            _ => {}
        }
    }
    false
}
