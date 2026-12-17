//! Bounded interpreter for the pure subset of a single build script. No ambient IO.
//! All tentative stdout and host reads belong to one attempt and are discarded on bail.

mod lex;
mod parse;

use std::{path::Path, rc::Rc};

#[derive(Debug)]
pub enum InprocOutcome<T> {
    Done(T),
    Bail(BailReason),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BailReason {
    Syntax,
    Unsupported,
    BuildDependencies,
    Command,
    Host,
    Output,
    OutDir,
    Panic,
    Recursion,
    Limit,
}

pub(crate) trait Host {
    fn var(&mut self, key: &str) -> Result<Option<String>, BailReason>;
    fn cwd(&mut self) -> Result<String, BailReason>;
    fn output(&mut self, program: &str, args: &[String], cwd: Option<&str>) -> Result<(i32, Vec<u8>), BailReason>;
}

struct Program {
    functions: Vec<Function>,
    globals: Vec<(String, Expr)>,
    checks: usize,
}

struct Function {
    name: String,
    params: Vec<String>,
    body: Expr,
}

enum Pattern {
    Bind(String),
    Variant(String, String),
    Literal(String),
}

enum Expr {
    Checked(usize, Box<Expr>),
    Literal(String),
    Name(String),
    Call(String, Vec<Expr>),
    Method(Box<Expr>, String, Vec<Expr>),
    Array(Vec<Expr>),
    Not(Box<Expr>),
    Binary(Box<Expr>, String, Box<Expr>),
    Block(Vec<Expr>),
    Let(Pattern, Box<Expr>, Option<Box<Expr>>),
    If(Option<Pattern>, Box<Expr>, Box<Expr>, Option<Box<Expr>>),
    Match(Box<Expr>, Vec<(Pattern, Expr)>),
    Return(Option<Box<Expr>>),
    Unit,
}

// Share aggregates across bindings. Repeated references to an array must never
// turn a linear script into an exponentially large clone.
#[derive(Clone)]
enum Value {
    Unit,
    MissingEnv,
    Bool(bool),
    Int(u64),
    Text(Rc<str>),
    Path(Rc<str>),
    Bytes(Rc<[u8]>),
    Array(Rc<[Value]>),
    Variant(&'static str, Rc<Value>),
    Command { program: String, args: Vec<String>, cwd: Option<String> },
    Output(i32, Rc<[u8]>),
    Status(i32),
}

use BailReason::{Limit, Unsupported};
use Value as V;

impl Value {
    fn text(s: impl Into<Rc<str>>) -> Self { Self::Text(s.into()) }

    fn string(&self) -> Result<&str, BailReason> {
        match self {
            V::Text(s) | V::Path(s) => Ok(s),
            V::Bytes(_) | V::Array(_) | V::Variant(..) | V::Command { .. } | V::Output(..)
            | V::Status(_) | V::Unit | V::MissingEnv | V::Bool(_) | V::Int(_) => Err(Unsupported),
        }
    }

    fn boolean(&self) -> Result<bool, BailReason> {
        if let V::Bool(b) = self { Ok(*b) } else { Err(Unsupported) }
    }

    fn display(&self) -> Result<String, BailReason> {
        match self {
            V::Text(s) => Ok(s.to_string()),
            V::Int(i) => Ok(i.to_string()),
            V::Bool(b) => Ok(b.to_string()),
            V::Bytes(_) | V::Array(_) | V::Variant(..) | V::Command { .. }
            | V::Output(..) | V::Status(_) | V::Unit | V::MissingEnv | V::Path(_) => Err(Unsupported),
        }
    }

    fn variant(tag: &'static str, value: Self) -> Self {
        V::Variant(tag, Rc::new(value))
    }

    fn literal(token: &str) -> Result<Self, BailReason> {
        if token == "true" || token == "false" { return Ok(V::Bool(token == "true")); }
        if token.starts_with(|c: char| c.is_ascii_digit()) {
            return token.parse().map(V::Int).map_err(|_| Unsupported);
        }
        let bytes = lex::literal(token)?;
        if token.starts_with("b'") {
            let [byte] = bytes.as_slice() else { return Err(Unsupported) };
            Ok(V::Int(u64::from(*byte)))
        } else if token.starts_with('b') {
            Ok(V::Bytes(bytes.into()))
        } else {
            Ok(V::text(String::from_utf8(bytes).map_err(|_| Unsupported)?))
        }
    }

    fn equal(&self, other: &Self) -> Result<bool, BailReason> {
        match self {
            V::Bool(b) => Ok(*b == other.boolean()?),
            V::Int(i) => {
                let V::Int(j) = other else { return Err(Unsupported) };
                Ok(i == j)
            }
            V::Text(s) => Ok(&**s == other.string()?),
            V::Bytes(s) => {
                let V::Bytes(t) = other else { return Err(Unsupported) };
                Ok(s == t)
            }
            V::Path(_) | V::Unit | V::MissingEnv | V::Array(_) | V::Variant(..) | V::Command { .. }
            | V::Output(..) | V::Status(_) => Err(Unsupported),
        }
    }
}

enum Stop {
    Bail(BailReason),
    Return(Value),
}

impl From<BailReason> for Stop {
    fn from(reason: BailReason) -> Self { Self::Bail(reason) }
}

type Eval = Result<Value, Stop>;
type Scope = Vec<(String, Value)>;

struct Machine<'a, H> {
    program: &'a Program,
    host: &'a mut H,
    globals: Scope,
    stack: Vec<&'a str>,
    stdout: String,
    fuel: usize,
    depth: usize,
    bytes: usize,
    checked: Vec<bool>,
}

pub(crate) fn interpret(source: &str, host: &mut impl Host) -> Result<String, BailReason> {
    let program = parse::parse(&lex::tokens(source)?)?;
    let mut vm = Machine {
        program: &program, host, globals: Vec::new(), stack: Vec::new(),
        stdout: String::new(), fuel: 4096, depth: 0, bytes: 1024 * 1024,
        checked: vec![false; program.checks],
    };
    let run = (|| -> Eval {
        for (name, expr) in &program.globals {
            let value = vm.eval(expr, &mut Vec::new())?;
            vm.globals.push((name.clone(), value));
        }
        vm.local("main", Vec::new())
    })();
    match run {
        Ok(V::Unit) => {
            if vm.checked.iter().all(|done| *done) { Ok(vm.stdout) } else { Err(Unsupported) }
        }
        Ok(V::MissingEnv | V::Bool(_) | V::Int(_) | V::Text(_) | V::Path(_) | V::Bytes(_)
            | V::Array(_) | V::Variant(..) | V::Command { .. } | V::Output(..) | V::Status(_)) => Err(Unsupported),
        Err(Stop::Bail(reason)) => Err(reason),
        Err(Stop::Return(_)) => Err(BailReason::Syntax),
    }
}

impl<'a, H: Host> Machine<'a, H> {
    fn charge(&mut self, bytes: usize) -> Result<(), BailReason> {
        self.bytes = self.bytes.checked_sub(bytes).ok_or(Limit)?;
        Ok(())
    }

    fn lookup(&self, name: &str, scope: &Scope) -> Result<Value, BailReason> {
        let value = scope.iter().rev()
            .chain(self.globals.iter().rev()).find(|(key, _)| key == name).ok_or(Unsupported)?;
        Ok(value.1.clone())
    }

    fn bind(&self, pattern: &Pattern, value: Value, scope: &mut Scope) -> Result<bool, BailReason> {
        let (name, value) = match pattern {
            Pattern::Bind(name) => (name, value),
            Pattern::Literal(lit) => return value.equal(&V::literal(lit)?),
            Pattern::Variant(want, name) => {
                let V::Variant(tag, inner) = value else { return Err(Unsupported) };
                if tag != want.as_str() { return Ok(false); }
                (name, (*inner).clone())
            }
        };
        if !name.is_empty() && name != "_" {
            if matches!(value, V::Command { .. }) { return Err(Unsupported); }
            scope.push((name.clone(), value));
        }
        Ok(true)
    }

    fn local(&mut self, name: &str, args: Vec<Value>) -> Eval {
        let function = self.program.functions.iter().find(|f| f.name == name).ok_or(Unsupported)?;
        if self.stack.contains(&function.name.as_str()) { return Err(BailReason::Recursion.into()); }
        if self.stack.len() >= 16 { return Err(Limit.into()); }
        if args.len() != function.params.len() { return Err(Unsupported.into()); }
        let mut locals = function.params.iter().cloned().zip(args).collect();
        self.stack.push(&function.name);
        let result = self.eval(&function.body, &mut locals);
        self.stack.pop();
        match result {
            Ok(v) | Err(Stop::Return(v)) => Ok(v),
            Err(Stop::Bail(reason)) => Err(reason.into()),
        }
    }

    fn eval(&mut self, expr: &Expr, scope: &mut Scope) -> Eval {
        self.fuel = self.fuel.checked_sub(1).ok_or(Limit)?;
        if self.depth >= 64 { return Err(Limit.into()); }
        self.depth += 1;
        let result = self.step(expr, scope);
        self.depth -= 1;
        if let Ok(V::Text(s) | V::Path(s)) = &result { self.charge(s.len())?; }
        result
    }

    fn step(&mut self, expr: &Expr, scope: &mut Scope) -> Eval {
        match expr {
            Expr::Checked(index, inner) => {
                let value = self.eval(inner, scope)?;
                *self.checked.get_mut(*index).ok_or(BailReason::Syntax)? = true;
                Ok(value)
            }
            Expr::Unit => Ok(V::Unit),
            Expr::Literal(token) => Ok(V::literal(token)?),
            Expr::Name(name) if name == "None" => Ok(V::variant("None", V::Unit)),
            Expr::Name(name) => Ok(self.lookup(name, scope)?),
            Expr::Array(items) => Ok(V::Array(self.args(items, scope)?.into())),
            Expr::Not(inner) => Ok(V::Bool(!self.eval(inner, scope)?.boolean()?)),
            Expr::Binary(left, op, right) => {
                let left = self.eval(left, scope)?;
                Ok(V::Bool(match op.as_str() {
                    "&&" => left.boolean()? && self.eval(right, scope)?.boolean()?,
                    "||" => left.boolean()? || self.eval(right, scope)?.boolean()?,
                    "==" | "!=" => left.equal(&self.eval(right, scope)?)? == (op == "=="),
                    _unknown => return Err(Unsupported.into()),
                }))
            }
            Expr::Block(body) => {
                let start = scope.len();
                let mut value = V::Unit;
                for stmt in body { value = self.eval(stmt, scope)?; }
                scope.truncate(start);
                Ok(value)
            }
            Expr::Let(pattern, rhs, otherwise) => {
                let value = self.eval(rhs, scope)?;
                if !self.bind(pattern, value, scope)? {
                    self.eval(otherwise.as_deref().ok_or(Unsupported)?, scope)?;
                    return Err(Unsupported.into());
                }
                Ok(V::Unit)
            }
            Expr::If(pattern, condition, yes, no) => {
                let start = scope.len();
                let test = self.eval(condition, scope)?;
                let matched = match pattern {
                    None => test.boolean()?,
                    Some(pat) => self.bind(pat, test, scope)?,
                };
                let result = if matched { self.eval(yes, scope) }
                    else if let Some(no) = no { self.eval(no, scope) }
                    else { Ok(V::Unit) };
                scope.truncate(start);
                result
            }
            Expr::Match(test, arms) => {
                let value = self.eval(test, scope)?;
                let start = scope.len();
                for (pat, arm) in arms {
                    if self.bind(pat, value.clone(), scope)? {
                        let result = self.eval(arm, scope);
                        scope.truncate(start);
                        return result;
                    }
                }
                Err(Unsupported.into())
            }
            Expr::Return(expr) => Err(Stop::Return(match expr {
                Some(expr) => self.eval(expr, scope)?,
                None => V::Unit,
            })),
            Expr::Call(name, items) => {
                let args = self.args(items, scope)?;
                self.call(name, args, scope)
            }
            Expr::Method(receiver, name, items) => {
                let value = self.eval(receiver, scope)?;
                let args = self.args(items, scope)?;
                if name == "push" {
                    let (Expr::Name(id), V::Path(path), [part]) = (&**receiver, &value, args.as_slice())
                        else { return Err(Unsupported.into()) };
                    let binding = scope.iter_mut().rev().find(|(key, _)| key == id).ok_or(Unsupported)?;
                    binding.1 = join(path, part.string()?)?;
                    return Ok(V::Unit);
                }
                Ok(self.method(value, name, &args)?)
            }
        }
    }

    fn args(&mut self, items: &[Expr], scope: &mut Scope) -> Result<Vec<Value>, Stop> {
        items.iter().map(|item| self.eval(item, scope)).collect()
    }

    fn call(&mut self, name: &str, args: Vec<Value>, scope: &Scope) -> Eval {
        let args_ref = args.as_slice();
        let value = match name {
            "format!" | "println!" => {
                let (fmt, rest) = args_ref.split_first().ok_or(Unsupported)?;
                let line = self.format(fmt.string()?, rest, scope)?;
                if name == "format!" { return Ok(V::text(line)); }
                if !line.starts_with("cargo:") { return Err(BailReason::Output.into()); }
                self.charge(1)?; // trailing newline
                self.stdout.push_str(&line);
                self.stdout.push('\n');
                return Ok(V::Unit);
            }
            "std::env::current_dir" if args.is_empty() => {
                let path = self.host.cwd()?;
                self.charge(path.len())?;
                V::variant("Ok", V::Path(path.into()))
            }
            "std::env::var" | "std::env::var_os" => {
                let [key] = args_ref else { return Err(Unsupported.into()) };
                let key = key.string()?;
                if key.eq_ignore_ascii_case("OUT_DIR") { return Err(BailReason::OutDir.into()); }
                let os = name.ends_with("_os");
                match self.host.var(key)? {
                    Some(value) => {
                        // A retained Result or Option may never be unwrapped,
                        // so eval's direct text charge would miss this copy.
                        self.charge(value.len())?;
                        V::variant(if os { "Some" } else { "Ok" }, V::text(value))
                    }
                    None => V::variant(if os { "None" } else { "Err" }, V::MissingEnv),
                }
            }
            "std::process::Command::new" => {
                let [program] = args_ref else { return Err(Unsupported.into()) };
                let program = program.string()?;
                if !matches!(program, "git" | "rustc") {
                    return Err(BailReason::Command.into());
                }
                V::Command { program: program.to_owned(), args: Vec::new(), cwd: None }
            }
            "std::path::Path::new" | "std::path::PathBuf::from" | "String::from" => {
                let [arg] = args_ref else { return Err(Unsupported.into()) };
                if name == "String::from" { V::text(arg.string()?) } else { V::Path(arg.string()?.into()) }
            }
            "String::from_utf8_lossy" => {
                let [V::Bytes(bytes)] = args_ref else { return Err(Unsupported.into()) };
                V::text(String::from_utf8_lossy(bytes).into_owned())
            }
            "Some" | "Ok" | "Err" => {
                let [arg] = args_ref else { return Err(Unsupported.into()) };
                let tag = if name == "Some" { "Some" } else if name == "Ok" { "Ok" } else { "Err" };
                V::variant(tag, arg.clone())
            }
            _unknown => return self.local(name, args),
        };
        Ok(value)
    }

    fn method(&mut self, value: Value, name: &str, args: &[Value]) -> Result<Value, BailReason> {
        if let V::Command { program, args: mut words, mut cwd } = value {
            match (name, args) {
                ("arg", [word]) => words.push(word.string()?.to_owned()),
                ("args", [V::Array(items)]) => {
                    for item in items.iter() {
                        let s = item.string()?;
                        self.charge(s.len() + 1)?;
                        words.push(s.to_owned());
                    }
                }
                ("current_dir", [dir]) => cwd = Some(dir.string()?.to_owned()),
                ("output", []) => {
                    let (code, bytes) = self.host.output(&program, &words, cwd.as_deref())?;
                    self.charge(bytes.len())?;
                    return Ok(V::variant("Ok", V::Output(code, bytes.into())));
                }
                _unsupported => return Err(BailReason::Command),
            }
            return Ok(V::Command { program, args: words, cwd });
        }
        if let V::Variant(tag, inner) = value {
            let good = matches!(tag, "Ok" | "Some");
            let result = matches!(tag, "Ok" | "Err");
            return Ok(match (name, args) {
                ("is_ok", []) if result => V::Bool(good),
                ("is_err", []) if result => V::Bool(!good),
                ("is_some", []) if !result => V::Bool(good),
                ("is_none", []) if !result => V::Bool(!good),
                ("ok", []) if result => V::Variant(if good { "Some" } else { "None" }, inner),
                ("unwrap", []) if !good => return Err(BailReason::Panic),
                ("unwrap" | "unwrap_or_default", []) | ("unwrap_or", [_]) if good => (*inner).clone(),
                ("unwrap_or", [default]) => default.clone(),
                ("unwrap_or_default", []) if matches!(inner.as_ref(), V::MissingEnv) => V::text(""),
                _unsupported => return Err(Unsupported),
            });
        }
        if let [arg] = args {
            if name == "join" {
                let V::Path(path) = value else { return Err(Unsupported) };
                return join(&path, arg.string()?);
            }
            if let (V::Array(items), "contains") = (&value, name) {
                for item in items.iter() {
                    if item.equal(arg)? { return Ok(V::Bool(true)); }
                }
                return Ok(V::Bool(false));
            }
            if let V::Bytes(bytes) = &value {
                if let (V::Int(byte), "contains") = (arg, name) {
                    return Ok(V::Bool(bytes.contains(&u8::try_from(*byte).map_err(|_| Unsupported)?)));
                }
                let V::Bytes(part) = arg else { return Err(Unsupported) };
                return Ok(V::Bool(match name {
                    "starts_with" => bytes.starts_with(part),
                    "ends_with" => bytes.ends_with(part),
                    _unknown => return Err(Unsupported),
                }));
            }
            let V::Text(s) = value else { return Err(Unsupported) };
            let needle = arg.string()?;
            return Ok(V::Bool(match name {
                "contains" => s.contains(needle),
                "starts_with" => s.starts_with(needle),
                "ends_with" => s.ends_with(needle),
                _unknown => return Err(Unsupported),
            }));
        }
        if !args.is_empty() { return Err(Unsupported); }
        Ok(match name {
            "stdout" => {
                let V::Output(_, bytes) = value else { return Err(Unsupported) };
                V::Bytes(bytes)
            }
            "status" => {
                let V::Output(code, _) = value else { return Err(Unsupported) };
                V::Status(code)
            }
            "success" => {
                let V::Status(code) = value else { return Err(Unsupported) };
                V::Bool(code == 0)
            }
            "is_empty" => V::Bool(match &value {
                V::Array(items) => items.is_empty(),
                V::Bytes(bytes) => bytes.is_empty(),
                V::Text(s) => s.is_empty(),
                V::Path(_) | V::Unit | V::MissingEnv | V::Int(_) | V::Bool(_) | V::Command { .. }
                | V::Variant(..) | V::Status(_) | V::Output(..) => return Err(Unsupported),
            }),
            "to_str" => V::variant("Some", V::text(value.string()?)),
            "display" | "as_str" | "to_string_lossy" => V::text(value.string()?),
            "as_bytes" => V::Bytes(value.string()?.as_bytes().into()),
            "trim" => V::text(value.string()?.trim()),
            "to_lowercase" => V::text(value.string()?.to_lowercase()),
            "to_string" => V::text(value.display()?),
            "into" if matches!(value, V::Text(_)) => value,
            _unknown => return Err(Unsupported),
        })
    }

    fn format(&mut self, fmt: &str, args: &[Value], scope: &Scope) -> Result<String, BailReason> {
        let mut out = String::new();
        let mut args = args.iter();
        let mut chars = fmt.chars().peekable();
        while let Some(ch) = chars.next() {
            if !matches!(ch, '{' | '}') || chars.next_if_eq(&ch).is_some() {
                self.charge(ch.len_utf8())?;
                out.push(ch);
            } else if ch == '{' {
                let mut key = String::new();
                loop {
                    let c = chars.next().ok_or(Unsupported)?;
                    if c == '}' { break; }
                    if !c.is_ascii_alphanumeric() && c != '_' { return Err(Unsupported); }
                    key.push(c);
                }
                let named;
                let value = if key.is_empty() {
                    args.next().ok_or(Unsupported)?
                } else {
                    named = self.lookup(&key, scope)?;
                    &named
                };
                // Borrow text until both the substitution and output fit.
                let scalar;
                let part = if let V::Text(text) = value {
                    text.as_ref()
                } else {
                    scalar = value.display()?;
                    scalar.as_str()
                };
                self.charge(part.len().checked_mul(2).ok_or(Limit)?)?;
                out.push_str(part);
            } else {
                return Err(Unsupported);
            }
        }
        if args.next().is_some() { return Err(Unsupported); }
        Ok(out)
    }
}

fn join(base: &str, part: &str) -> Result<Value, BailReason> {
    let path = Path::new(base).join(part);
    Ok(V::Path(path.to_str().ok_or(Unsupported)?.into()))
}

#[cfg(test)]
mod tests {
    use std::{sync::Arc, time::Duration};

    use blaze_build_script::{
        Env, git, guarded::GuardedVec, instr::LinkTo, key::{CMode, RunLimits},
    };
    use blaze_comptime::Fuel;
    use blaze_ids::ContentId;
    use blaze_own::Alloc;

    use super::{BailReason, Host, InprocOutcome, interpret};
    use crate::{
        comptime_script::{TracedScript, evaluate_source},
        script_sandbox::{ScriptRoot, Tree, answer_now, dep_mount::DepViews},
    };

    // ripgrep 16.0.0, build.rs, including the trailing newline.
    const RIPGREP: &str = r##"fn main() {
    set_git_revision_hash();
    set_windows_exe_options();
}

/// Embed a Windows manifest and set some linker options.
///
/// The main reason for this is to enable long path support on Windows. This
/// still, I believe, requires enabling long path support in the registry. But
/// if that's enabled, then this will let ripgrep use C:\... style paths that
/// are longer than 260 characters.
fn set_windows_exe_options() {
    static MANIFEST: &str = "pkg/windows/Manifest.xml";

    let Ok(target_os) = std::env::var("CARGO_CFG_TARGET_OS") else { return };
    let Ok(target_env) = std::env::var("CARGO_CFG_TARGET_ENV") else { return };
    if !(target_os == "windows" && target_env == "msvc") {
        return;
    }

    let Ok(mut manifest) = std::env::current_dir() else { return };
    manifest.push(MANIFEST);
    let Some(manifest) = manifest.to_str() else { return };

    println!("cargo:rerun-if-changed={MANIFEST}");
    // Embed the Windows application manifest file.
    println!("cargo:rustc-link-arg-bin=rg=/MANIFEST:EMBED");
    println!("cargo:rustc-link-arg-bin=rg=/MANIFESTINPUT:{manifest}");
}

/// Make the current git hash available to the build as the environment
/// variable `RIPGREP_BUILD_GIT_HASH`.
fn set_git_revision_hash() {
    use std::process::Command;

    let args = &["rev-parse", "--short=10", "HEAD"];
    let output = Command::new("git").args(args).output();
    match output {
        Ok(output) => {
            let rev =
                String::from_utf8_lossy(&output.stdout).trim().to_string();
            if rev.is_empty() {
                println!(
                    "cargo:warning=output from `git rev-parse` is empty, \
                     so skipping embedding of commit hash"
                );
                return;
            }
            println!("cargo:rustc-env=RIPGREP_BUILD_GIT_HASH={rev}");
        }
        Err(e) => {
            println!(
                "cargo:warning=failed to run `git rev-parse`, \
                 so skipping embedding of commit hash: {e}"
            );
        }
    }
}
"##;

    fn with_script(os: &str, abi: &str, target: &str, check: impl FnOnce(&TracedScript<'_>, Alloc<'static>)) {
        let alloc = blaze_own::testing::heap().alloc();
        let mut env = Env { vars: GuardedVec::with_capacity_in(6, alloc) };
        for (key, value) in [
            ("CARGO_CFG_TARGET_OS", os),
            ("CARGO_CFG_TARGET_ENV", abi),
            ("CARGO_MANIFEST_DIR", "/package"),
            ("OUT_DIR", "/out"),
            ("TARGET", target),
            ("HOST", "aarch64-apple-darwin"),
        ] {
            env.give_native(key, value, alloc).expect("unique test variable");
        }
        let mut encoded = GuardedVec::new_in(alloc);
        env.encode(&mut encoded);
        let tree = Tree::Mem {
            files: Arc::new(vec![("build.rs".to_owned(), RIPGREP.as_bytes().to_vec())]),
            submodules: Arc::from([]),
            git: Some(git::Oid([0xab; 20])),
        };
        let script = TracedScript {
            key: ContentId::of("inproc test env", encoded.as_slice()),
            package: "ripgrep 16.0.0",
            program: "/unused",
            tree: &tree,
            root: &ScriptRoot::package(),
            env: &env,
            deps: &DepViews::none(),
            target,
            host: "aarch64-apple-darwin",
            c_mode: CMode::Built,
            pins: None,
            table: &[],
            probes: None,
            limits: RunLimits::STANDARD,
            deadline: Duration::from_secs(10),
            fuel: Fuel::SCRIPT,
        };
        check(&script, alloc);
    }

    #[test]
    fn ripgrep_uses_the_host_git_answer_and_keyed_target_env() {
        assert!(blaze_hex::is_encoding(
            "d604018f5df02141ee44fe2a8e42aba55f3cd9833d0cfc4c1ac9c88321eecb48",
            &blaze_sha256::digest(RIPGREP.as_bytes()),
        ));
        for (os, abi, target) in [
            ("macos", "", "aarch64-apple-darwin"),
            ("linux", "gnu", "x86_64-unknown-linux-gnu"),
            ("windows", "msvc", "x86_64-pc-windows-msvc"),
            ("windows", "gnu", "x86_64-pc-windows-gnu"),
        ] {
            with_script(os, abi, target, |script, alloc| {
                let attempt = crate::comptime_script::evaluate_source_observed(RIPGREP, false, script, alloc, |facts| {
                    use blaze_comptime::FactKind;
                    for name in ["CARGO_CFG_TARGET_OS", "CARGO_CFG_TARGET_ENV"] {
                        assert!(facts.iter().any(|f| f.kind == FactKind::Env && f.name == name.as_bytes() && f.value.is_some()));
                    }
                    assert_eq!(facts.iter().filter(|f| f.kind == FactKind::Spawn && f.value.is_some()).count(), 1);
                });
                let run = match attempt {
                    InprocOutcome::Done(run) => run,
                    InprocOutcome::Bail(why) => panic!("ripgrep on {target}: {why:?}"),
                };
                // Env and cwd are already keyed. Only git needs a replayable Read.
                assert_eq!(run.base, script.key);
                assert_eq!(run.reads.len(), 1);
                let read = &run.reads[0];
                assert_eq!(read.subject, "git:\nrev-parse --short=10 HEAD");
                assert!(read.digest.is_some());
                assert_eq!(read.digest, answer_now(script.tree, &read.subject).expect("git replay"));
                let out = &run.outputs;
                assert!(out.warnings.is_empty() && out.errors.is_empty() && out.notes.is_empty());
                assert_eq!(out.env.len(), 1);
                assert_eq!(out.env[0].0.as_str(), "RIPGREP_BUILD_GIT_HASH");
                assert_eq!(out.env[0].1.as_str(), "ababababab");
                if abi == "msvc" {
                    assert_eq!(out.link_args.len(), 2);
                    for arg in out.link_args.iter() {
                        assert_eq!(arg.to, LinkTo::Bin("rg").code());
                        assert_eq!(arg.bin.as_str(), "rg");
                    }
                    assert_eq!(out.link_args[0].arg.as_str(), "/MANIFEST:EMBED");
                    let manifest = std::path::Path::new("/package").join("pkg/windows/Manifest.xml");
                    assert_eq!(out.link_args[1].arg.as_str(), format!("/MANIFESTINPUT:{}", manifest.display()));
                } else {
                    assert!(out.link_args.is_empty());
                }
            });
        }
    }

    // Observe the advice before Outputs::read consumes it, and check the host queries.
    #[derive(Default)]
    struct RecordingHost {
        vars: Vec<String>,
        cwd_reads: usize,
        git_reads: usize,
    }

    impl Host for RecordingHost {
        fn var(&mut self, key: &str) -> Result<Option<String>, BailReason> {
            self.vars.push(key.to_owned());
            let value = match key {
                "CARGO_CFG_TARGET_OS" => "windows",
                "CARGO_CFG_TARGET_ENV" => "msvc",
                other => panic!("unexpected env read {other}"),
            };
            Ok(Some(value.to_owned()))
        }

        fn cwd(&mut self) -> Result<String, BailReason> {
            self.cwd_reads += 1;
            Ok("/package".to_owned())
        }

        fn output(&mut self, program: &str, args: &[String], cwd: Option<&str>) -> Result<(i32, Vec<u8>), BailReason> {
            self.git_reads += 1;
            assert_eq!(program, "git");
            assert_eq!(args, ["rev-parse", "--short=10", "HEAD"]);
            assert_eq!(cwd, None);
            Ok((128, Vec::new()))
        }
    }

    #[test]
    fn ripgrep_without_a_checkout_emits_warning_and_rerun_advice() {
        let mut host = RecordingHost::default();
        let stdout = interpret(RIPGREP, &mut host).expect("nonzero git status is still Ok(output)");
        assert_eq!(host.vars, ["CARGO_CFG_TARGET_OS", "CARGO_CFG_TARGET_ENV"]);
        assert_eq!((host.git_reads, host.cwd_reads), (1, 1));
        let manifest = std::path::Path::new("/package").join("pkg/windows/Manifest.xml");
        assert_eq!(stdout, format!(concat!(
            "cargo:warning=output from `git rev-parse` is empty, so skipping embedding of commit hash\n",
            "cargo:rerun-if-changed=pkg/windows/Manifest.xml\n",
            "cargo:rustc-link-arg-bin=rg=/MANIFEST:EMBED\n",
            "cargo:rustc-link-arg-bin=rg=/MANIFESTINPUT:{}\n",
        ), manifest.display()));
        with_script("windows", "msvc", "x86_64-pc-windows-msvc", |script, alloc| {
            let tree = Tree::Mem {
                files: Arc::new(vec![("build.rs".to_owned(), RIPGREP.as_bytes().to_vec())]),
                submodules: Arc::from([]),
                git: None,
            };
            let package = TracedScript { tree: &tree, ..*script };
            let InprocOutcome::Done(run) = evaluate_source(RIPGREP, false, &package, alloc)
                else { panic!("refused registry source without a checkout") };
            assert_eq!(run.outputs.warnings.len(), 1);
            assert!(run.outputs.env.is_empty());
            assert_eq!(run.outputs.link_args.len(), 2);
            assert_eq!(run.reads.len(), 1);
            let read = &run.reads[0];
            assert_eq!(read.digest, answer_now(&tree, &read.subject).expect("git replay"));
        });
    }

    #[test]
    fn ripgrep_source_admission_needs_no_native_runner_or_probe_table() {
        use crate::native_unit::{SourceInputs, source_outputs, tests::{unit, unit_graph, unit_text}};
        use blaze_unit_graph::{CfgAtom, Resolver, UnitId, UnitKind};
        let target = "aarch64-apple-darwin";
        with_script("macos", "", target, |script, alloc| {
            let mut build = unit("ripgrep", UnitKind::BuildScript, &[], None);
            let mut served = unit("ripgrep", UnitKind::Lib, &[], Some(0));
            build.version = unit_text("16.0.0");
            served.version = unit_text("16.0.0");
            served.cfg.push(CfgAtom::pair("target_env", "", alloc));
            served.cfg.push(CfgAtom::pair("target_os", "macos", alloc));
            let graph = unit_graph(Resolver::V2, [build, served]);
            let spawn = crate::spawn_route::SpawnSetting::off();
            let attempt = |tree: &Tree| source_outputs(
                SourceInputs { host: target, target, c_mode: CMode::Deferred, spawn: &spawn, deadline: script.deadline },
                &graph, UnitId(0), None, tree, script.root, alloc,
            );
            let mut samples = [std::time::Duration::ZERO; 7];
            for sample in &mut samples {
                let start = std::time::Instant::now();
                let InprocOutcome::Done(run) = attempt(script.tree) else { panic!("ripgrep requested native compilation") };
                *sample = start.elapsed();
                assert_eq!(run.outputs.env[0].1.as_str(), "ababababab");
                assert_eq!(run.reads[0].subject, "git:\nrev-parse --short=10 HEAD");
            }
            samples.sort_unstable();
            if !cfg!(debug_assertions) {
                assert!(samples[3].as_micros() < 1000, "ripgrep median {:?}", samples[3]);
            }
            for edited in [
                RIPGREP.replace("Command::new(\"git\")", "Command::new(\"custom\")"),
                RIPGREP.replace("set_windows_exe_options();", r#"std::fs::write("a", "b").unwrap();"#),
                RIPGREP.replace("set_windows_exe_options();", "std::env::vars();"),
                RIPGREP.replace("set_windows_exe_options();", r#"std::env::var("PATH");"#),
                RIPGREP.replace("set_windows_exe_options();", r#"std::env::var_os("OUT_DIR");"#),
            ] {
                let tree = crate::script_sandbox::mem_tree([("build.rs", edited.as_bytes())], "", None);
                assert!(matches!(attempt(&tree), InprocOutcome::Bail(_)), "{edited}");
            }
        });
    }

    #[test]
    fn resolved_build_edges_prevent_source_execution() {
        use crate::native_unit::tests::unit;
        use blaze_unit_graph::UnitKind;
        with_script("linux", "gnu", "x86_64-unknown-linux-gnu", |script, alloc| {
            for deps in [&[][..], &[1_u32][..]] {
                let build = unit("ripgrep", UnitKind::BuildScript, deps, None);
                let attempt = crate::script::source_run(
                    &build, &build, build.cfg.as_slice(), &[], false, TracedScript { program: "build.rs", ..*script }, alloc,
                );
                if deps.is_empty() {
                    let InprocOutcome::Done(run) = attempt else { panic!("dependency-free script refused") };
                    assert_eq!(run.outputs.env[0].1.as_str(), "ababababab");
                    assert_ne!(run.base, script.key);
                    let changed = TracedScript {
                        limits: RunLimits { line: 1024, ..script.limits },
                        ..*script
                    };
                    let InprocOutcome::Done(other) = crate::script::source_run(
                        &build, &build, build.cfg.as_slice(), &[], false, changed, alloc,
                    ) else { panic!("refused a sufficient line limit") };
                    assert_ne!(run.base, other.base);
                } else {
                    assert!(matches!(attempt, InprocOutcome::Bail(BailReason::BuildDependencies)));
                }
            }
        });
    }

    #[test]
    fn version_probes_use_pinned_host_answers() {
        with_script("linux", "gnu", "x86_64-unknown-linux-gnu", |script, alloc| {
            for flag in ["--version", "-vV"] {
                let source = r#"use std::process::Command;
                    fn main() {
                        let out = Command::new("rustc").arg("FLAG").output().unwrap();
                        if out.status.success() && out.stdout.starts_with(b"rustc ") {
                            println!("cargo::rustc-cfg=pinned");
                        }
                    }"#.replace("FLAG", flag);
                let InprocOutcome::Done(run) = evaluate_source(&source, false, script, alloc)
                    else { panic!("refused {flag}") };
                assert_eq!(run.outputs.cfgs[0].0.as_str(), "pinned");
                assert_eq!(run.spawns, 1);
                assert!(run.reads.is_empty());
            }
        });
    }

    #[test]
    fn helper_arguments_patterns_and_short_circuiting() {
        let source = r##"
            use std::env;
            const PREFIX: &str = r#"cargo::rustc-env="#;
            fn label(value: &str) -> String {
                match value {
                    "windows" => format!("{{{}}}", value.to_lowercase()),
                    _other => String::from("other"),
                }
            }
            fn main() {
                if let Some(os) = env::var("CARGO_CFG_TARGET_OS").ok() {
                    if os.ends_with("ows") || env::var("UNREAD").is_ok() {
                        println!("{PREFIX}OS={}", label(os.as_str()));
                    }
                }
            }
        "##;
        let mut host = RecordingHost::default();
        assert_eq!(interpret(source, &mut host).expect("pure script"), "cargo::rustc-env=OS={windows}\n");
        assert_eq!(host.vars, ["CARGO_CFG_TARGET_OS"]);
    }

    #[test]
    fn operators_apply_to_the_whole_if_chain() {
        let source = r#"fn main() {
            let label = if true { " a " } else if false { " b " } else { " c " }.trim();
            let enabled = if true { true } else if false { true } else { false } && false;
            println!("cargo:warning={label}-{enabled}");
        }"#;
        assert_eq!(interpret(source, &mut RecordingHost::default()).expect("if chain"),
            "cargo:warning=a-false\n");
    }

    #[test]
    fn unsupported_scripts_never_publish_partial_outputs() {
        with_script("linux", "gnu", "x86_64-unknown-linux-gnu", |script, alloc| {
            for source in [
                r#"fn main() { println!("cargo:rustc-cfg=partial"); std::fs::write("a", "b").unwrap(); }"#,
                r#"fn main() { let out = std::env::var_os("OUT_DIR"); }"#,
                r#"use std::env; fn main() { let out = env::var("OUT_DIR"); }"#,
                r#"fn main() { let key = "OUT_DIR"; let out = std::env::var(key); }"#,
                r#"fn main() { if false { std::env::var_os("OUT\x5fDIR"); } }"#,
                r#"fn main() { std::env::var("CARGO_MAKEFLAGS"); }"#,
                r#"fn main() { std::env::var_os("PATH"); }"#,
                r#"fn main() { if false { std::process::Command::new("git").arg("push").output(); } }"#,
                r#"fn main() { std::process::Command::new("git").arg("push"); }"#,
                r#"fn a() {} fn b() { println!("cargo:rustc-cfg=b"); } fn main() { let a = b; a(); }"#,
                r#"fn main() { std::process::Command::new("cc").output().unwrap(); }"#,
                r#"fn main() { std::process::Command::new("/custom/rustc").arg("-vV").output(); }"#,
                r#"fn main() { std::process::Command::new("git").arg("push").output().unwrap(); }"#,
                r#"fn main() { eprintln!("warning"); }"#,
                r#"fn main() { panic!("stop"); }"#,
                r#"fn main() { let x = std::env::var("ABSENT").unwrap(); }"#,
                "mod other; fn main() {}",
                "extern crate helper; fn main() {}",
                "use helper::foo; fn main() {}",
                "#[cfg(unix)] fn main() {}",
            ] {
                assert!(matches!(evaluate_source(source, false, script, alloc), InprocOutcome::Bail(_)), "{source}");
            }
            assert!(matches!(evaluate_source("fn main() {}", true, script, alloc), InprocOutcome::Bail(_)));
        });
    }

    #[test]
    fn rejected_output_never_publishes_host_facts() {
        with_script("linux", "gnu", "x86_64-unknown-linux-gnu", |script, alloc| {
            let limited = TracedScript {
                limits: RunLimits { line: 1, ..script.limits },
                ..*script
            };
            let attempt = crate::comptime_script::evaluate_source_observed(
                RIPGREP, false, &limited, alloc, |_| panic!("published facts before validating stdout"),
            );
            assert!(matches!(attempt, InprocOutcome::Bail(BailReason::Output)));
        });
    }

    #[test]
    fn recursion_and_exponential_call_trees_are_bounded() {
        with_script("linux", "gnu", "x86_64-unknown-linux-gnu", |script, alloc| {
            for source in ["fn main() { main(); }", "fn main() { a(); } fn a() { b(); } fn b() { a(); }"] {
                assert!(matches!(evaluate_source(source, false, script, alloc), InprocOutcome::Bail(_)));
            }
            let mut source = "fn main() { f0(); }".to_owned();
            for i in 0..12 {
                let next = i + 1;
                source.push_str(&format!("fn f{i}() {{ f{next}(); f{next}(); }}"));
            }
            source.push_str("fn f12() {}");
            assert!(matches!(evaluate_source(&source, false, script, alloc), InprocOutcome::Bail(BailReason::Limit)));
        });
    }
}
