//! Source parser and static pre-flight validator for `.orc` swarm plans.
#![blaze::sans_io]

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
};

use blaze_script::json;

#[derive(Clone, Debug)]
pub(super) struct SwarmPlan {
    pub(super) name: String,
    pub(super) budget_wall_ms: u64,
    pub(super) budget_cpu: usize,
    pub(super) nodes: Vec<NodeSpec>,
    pub(super) races: Vec<Race>,
    pub(super) rules: Vec<FactRule>,
    pub(super) notices: Vec<PlanNotice>,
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
    pub(super) auto_worktree: bool,
    line: usize,
}

impl NodeSpec {
    pub(super) fn write_patterns(&self) -> impl Iterator<Item = &str> {
        self.lease.iter().chain(&self.writes).map(String::as_str)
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
        notices: Vec::new(),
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

fn node_body(spec: &mut NodeSpec, input: &str, line: usize) -> Result<(), String> {
    if let Some(rest) = input.strip_prefix("at ") {
        spec.checkpoints.push(checkpoint(rest, line)?);
        return Ok(());
    }
    let (field, input) = input
        .split_once(':')
        .map(|(key, value)| (key.trim(), value.trim()))
        .ok_or_else(|| format!("expected a node body field or checkpoint, got {input:?}"))?;
    let slot = match field {
        "prompt" => &mut spec.prompt,
        "cmd" => &mut spec.cmd,
        "done when" => &mut spec.done_when,
        _ => return Err(format!("unknown node body field {field:?}")),
    };
    if slot.is_some() {
        return Err(format!("duplicate field {field:?}"));
    }
    if input.is_empty() {
        return Err(format!("expected a value for {field:?}"));
    }
    *slot = Some(if field == "done when" && !input.starts_with('"') {
        String::from(input)
    } else {
        quoted(input)?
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
    let mut declaration_indent = None;
    for (line, raw) in lines {
        let statement = raw.trim();
        if statement.is_empty() {
            continue;
        }
        let indent = raw.len() - raw.trim_start().len();
        let base_indent = *declaration_indent.get_or_insert(indent);
        if indent > base_indent {
            if let Some(index) = active_node {
                if let Err(message) = node_body(&mut plan.nodes[index], statement, line) {
                    errors.push(error(ErrorKind::Syntax, line, message));
                }
            } else {
                errors.push(error(ErrorKind::Syntax, line, "indented statement outside a node"));
            }
            continue;
        }
        active_node = None;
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
