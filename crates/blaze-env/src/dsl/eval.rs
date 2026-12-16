//! Scoped block evaluation, builder method dispatch, and canonical source evaluation.

#![blaze::sans_io]

use blaze_lex::TokenKind;
use blaze_own::Arena;

use super::{
    BareMetalSpec, BuildRule, DarwinDefaultSpec, DotfileSpec, FirewallPortSpec, HomeSpec,
    PureBlazeEval, PureEvalBudget, RepoEnv, RuleAction, ServiceSpec, SysctlSpec, SystemSpec,
};
use crate::ArenaGuard;
use crate::types::{CapProfile, Digest32, EnvError, FileMode, ShellKind, Target};

#[derive(Clone, Copy)]
struct EvalScope<'a> {
    bindings: usize,
    builder: Option<&'a str>,
    skip_else: bool,
}

impl<'a> PureBlazeEval<'a> {
    /// Consume every top-level item. A second entrypoint or malformed trailing
    /// source must not silently change which configuration is selected.
    fn eval_entry_fn(
        &mut self,
        fn_name: &'static str,
        arena: Arena<'a>,
        mut evaluate: impl FnMut(&mut Self) -> Result<(), EnvError>,
    ) -> Result<(), EnvError> {
        let mut found = false;
        while self.peek().is_some() {
            self.tick()?;
            self.skip_attributes()?;
            if self.peek().is_some_and(|t| t.text == "pub") {
                self.bump();
            }
            let tok = self.peek().ok_or(EnvError::PureEvalSyntax {
                line: self.current_line(),
                what: "expected top-level item",
            })?;
            if tok.text == "use" {
                self.bump();
                loop {
                    self.tick()?;
                    let part = self.bump().ok_or(EnvError::PureEvalSyntax {
                        line: tok.line,
                        what: "missing `;` after import",
                    })?;
                    if part.kind == TokenKind::Semi {
                        break;
                    }
                    if part.text == "fn" || part.text == "const" || part.text == "pub" {
                        return Err(EnvError::PureEvalSyntax { line: part.line, what: "unterminated import" });
                    }
                }
                continue;
            }
            if tok.text == "const" {
                let name = self.binding_name()?;
                self.bind_value(arena, name)?;
                continue;
            }
            self.expect_ident("fn")?;
            let name = self.expect_kind(TokenKind::Ident, "expected function name")?;
            self.skip_balanced(TokenKind::OpenParen, TokenKind::CloseParen)?;
            if self.peek().is_some_and(|t| t.kind == TokenKind::Minus) {
                self.bump();
                self.expect_kind(TokenKind::Gt, "expected `->`")?;
                self.expect_kind(TokenKind::Ident, "expected function return type")?;
            }
            if name.text == fn_name {
                if found {
                    return Err(EnvError::PureEvalSyntax { line: name.line, what: "duplicate entrypoint" });
                }
                found = true;
                self.expect_kind(TokenKind::OpenBrace, "expected `{` opening function body")?;
                let outer = self.bindings.len();
                evaluate(self)?;
                self.bindings.rows.as_mut().expect("live bindings").truncate(outer);
            } else {
                self.skip_balanced(TokenKind::OpenBrace, TokenKind::CloseBrace)?;
            }
        }
        if !found {
            return Err(EnvError::PureEvalSyntax {
                line: 1,
                what: "missing required `#[blaze::pure]` entrypoint function",
            });
        }
        Ok(())
    }

    fn apply_env_chain(&mut self, env: &mut RepoEnv<'a>, arena: Arena<'a>) -> Result<(), EnvError> {
        while self.peek().is_some_and(|t| t.kind == TokenKind::Dot) {
            self.tick()?;
            self.bump();
            let method = self.expect_kind(TokenKind::Ident, "expected `Env` method name")?;
            self.expect_kind(TokenKind::OpenParen, "expected `(`")?;
            match method.text {
                "blaze" => {
                    env.blaze_version = self.parse_str_value(arena)?;
                }
                "pkg" => {
                    let pkg = self.parse_pkg_arg(arena)?;
                    with alloc = arena.alloc() { env.packages.append_package(pkg) }?;
                }
                "var" => {
                    let key = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,` in `.var(k, v)`")?;
                    let value = self.parse_str_value(arena)?;
                    let updated = core::mem::take(env).with_var(arena, key, value)?;
                    *env = updated;
                }
                "rule" => {
                    let name = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,` in `.rule(name, program)`")?;
                    let program = self.parse_str_value(arena)?;
                    let rule = BuildRule {
                        name,
                        inputs: &[],
                        outputs: &[],
                        action: RuleAction {
                            program,
                            args: &[],
                            deterministic: true,
                        },
                    };
                    with alloc = arena.alloc() { env.rules.append(rule) }?;
                }
                _ => {
                    return Err(EnvError::PureEvalSyntax {
                        line: method.line,
                        what: "unknown `Env` builder method",
                    });
                }
            }
            if self.peek().is_some_and(|t| t.kind == TokenKind::Comma) {
                self.bump();
            }
            self.expect_kind(TokenKind::CloseParen, "expected `)`")?;
        }
        Ok(())
    }

    /// Process active blocks iteratively. Each frame saves the enclosing lexical scope
    /// and whether closing this block also needs to skip the remaining alternatives.
    fn eval_block<T>(
        &mut self,
        spec: &mut T,
        arena: Arena<'a>,
        ctor: &'static str,
        apply: fn(&mut Self, &mut T, Arena<'a>) -> Result<(), EnvError>,
    ) -> Result<(), EnvError> {
        let mut scopes: ArenaGuard<'a, EvalScope<'a>> = ArenaGuard::new();
        let mut builder: Option<&'a str> = None;
        let mut initialized = false;
        while let Some(tok) = self.peek() {
            self.tick()?;
            if tok.kind == TokenKind::CloseBrace {
                self.bump();
                let Some(scope) = scopes.rows.as_mut().expect("live scopes").pop() else {
                    if !initialized {
                        return Err(EnvError::PureEvalSyntax { line: tok.line, what: "missing builder constructor" });
                    }
                    return Ok(());
                };
                self.bindings.rows.as_mut().expect("live bindings").truncate(scope.bindings);
                builder = scope.builder;
                if scope.skip_else && self.peek().is_some_and(|t| t.text == "else") {
                    self.bump();
                    self.skip_else_if_chain()?;
                }
                continue;
            }
            if tok.kind == TokenKind::Semi {
                self.bump();
                continue;
            }
            if tok.text == "if" {
                self.bump();
                let cond = self.parse_bool_expr()?;
                if !cond {
                    self.skip_balanced(TokenKind::OpenBrace, TokenKind::CloseBrace)?;
                    if !self.peek().is_some_and(|t| t.text == "else") {
                        continue;
                    }
                    self.bump();
                    if self.peek().is_some_and(|t| t.text == "if") {
                        continue;
                    }
                }
                self.expect_kind(TokenKind::OpenBrace, "expected conditional block")?;
                let scope = EvalScope { bindings: self.bindings.len(), builder, skip_else: cond };
                with alloc = arena.alloc() { scopes.append(scope) }?;
                continue;
            }
            let returning = tok.text == "return";
            let tok = if returning {
                self.bump();
                self.peek().ok_or(EnvError::PureEvalSyntax {
                    line: tok.line,
                    what: "expected builder after return",
                })?
            } else {
                tok
            };
            if !returning && (tok.text == "let" || tok.text == "const") {
                let name = self.binding_name()?;
                if Some(name) == builder || name == "host" {
                    return Err(EnvError::PureEvalSyntax { line: tok.line, what: "shadowed builder or target" });
                }
                if !self.peek().is_some_and(|t| t.text == ctor) {
                    self.bind_value(arena, name)?;
                    continue;
                }
                builder = Some(name);
            }
            if self.peek().is_some_and(|t| t.text == ctor) {
                if initialized {
                    return Err(EnvError::PureEvalSyntax { line: tok.line, what: "multiple builders in one configuration" });
                }
                self.bump();
                self.expect_kind(TokenKind::Colon, "expected `::`")?;
                self.expect_kind(TokenKind::Colon, "expected `::`")?;
                self.expect_ident("new")?;
                self.expect_kind(TokenKind::OpenParen, "expected `(`")?;
                if ctor == "System" && self.peek().is_some_and(|t| t.text == "host") {
                    self.bump();
                }
                self.expect_kind(TokenKind::CloseParen, "expected `)`")?;
                initialized = true;
            } else if Some(tok.text) == builder {
                self.bump();
                if !returning && self.peek().is_some_and(|t| t.kind == TokenKind::Eq) {
                    self.bump();
                    let rhs = self.expect_kind(TokenKind::Ident, "expected builder name")?;
                    if Some(rhs.text) != builder {
                        return Err(EnvError::PureEvalUnknownBinding { line: rhs.line });
                    }
                }
            } else {
                return Err(EnvError::PureEvalSyntax { line: tok.line, what: "expected builder expression" });
            }
            apply(self, spec, arena)?;
            if returning {
                if self.peek().is_some_and(|t| t.kind == TokenKind::Semi) {
                    self.bump();
                }
                if !scopes.is_empty() || !self.peek().is_some_and(|t| t.kind == TokenKind::CloseBrace) {
                    return Err(EnvError::PureEvalSyntax { line: tok.line, what: "expected terminal return" });
                }
            }
            if !self.peek().is_some_and(|t| matches!(t.kind, TokenKind::Semi | TokenKind::CloseBrace)) {
                return Err(EnvError::PureEvalSyntax { line: self.current_line(), what: "expected `;` or `}`" });
            }
        }
        Err(EnvError::PureEvalSyntax { line: self.current_line(), what: "unclosed builder block" })
    }

    fn skip_else_if_chain(&mut self) -> Result<(), EnvError> {
        loop {
            self.tick()?;
            if self.peek().is_some_and(|t| t.kind == TokenKind::Ident && t.text == "if") {
                self.bump();
                let _ = self.parse_bool_expr()?;
                self.skip_balanced(TokenKind::OpenBrace, TokenKind::CloseBrace)?;
                if self.peek().is_some_and(|t| t.kind == TokenKind::Ident && t.text == "else") {
                    self.bump();
                    continue;
                }
                break;
            } else if self.peek().is_some_and(|t| t.kind == TokenKind::OpenBrace) {
                self.skip_balanced(TokenKind::OpenBrace, TokenKind::CloseBrace)?;
                break;
            } else {
                return Err(EnvError::PureEvalSyntax { line: self.current_line(), what: "expected block or if after else" });
            }
        }
        Ok(())
    }

    fn apply_home_chain(&mut self, home: &mut HomeSpec<'a>, arena: Arena<'a>) -> Result<(), EnvError> {
        while self.peek().is_some_and(|t| t.kind == TokenKind::Dot) {
            self.tick()?;
            self.bump();
            let method = self.expect_kind(TokenKind::Ident, "expected `Home` method name")?;
            self.expect_kind(TokenKind::OpenParen, "expected `(`")?;
            match method.text {
                "blaze" => {
                    home.blaze_version = self.parse_str_value(arena)?;
                }
                "pkg" => {
                    let pkg = self.parse_pkg_arg(arena)?;
                    with alloc = arena.alloc() { home.packages.append_package(pkg) }?;
                }
                "var" => {
                    let key = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,` in `.var(k, v)`")?;
                    let value = self.parse_str_value(arena)?;
                    let updated = core::mem::take(home).with_var(arena, key, value)?;
                    *home = updated;
                }
                "dotfile" => {
                    let rel_path = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,` in `.dotfile(path, content)`")?;
                    let content = self.parse_str_value(arena)?;
                    let mode = if self.peek().is_some_and(|t| t.kind == TokenKind::Comma) {
                        self.bump();
                        let bits = self.parse_u16_value()?;
                        FileMode::new(bits).ok_or(EnvError::PureEvalSyntax {
                            line: method.line,
                            what: "invalid POSIX file mode in `.dotfile`",
                        })?
                    } else {
                        FileMode::FILE_644
                    };
                    let dot = DotfileSpec {
                        rel_path,
                        content_blake3: Digest32::from_bytes(blaze_blake3::hash(content.as_bytes())),
                        mode,
                    };
                    let updated = core::mem::take(home).with_dotfile(arena, dot)?;
                    *home = updated;
                }
                "shell" => {
                    let raw = self.parse_str_value(arena)?;
                    let shell = ShellKind::parse(raw).ok_or(EnvError::PureEvalSyntax {
                        line: method.line,
                        what: "unknown shell in `.shell(..)` (expected bash, zsh, or fish)",
                    })?;
                    let updated = core::mem::take(home).with_shell(arena, shell)?;
                    *home = updated;
                }
                "service" => {
                    let name = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,` in `.service(name, exec)`")?;
                    let exec_path = self.parse_str_value(arena)?;
                    let svc = ServiceSpec {
                        name,
                        exec_path,
                        args_hash: Digest32::from_bytes(blaze_blake3::hash(exec_path.as_bytes())),
                        cap_profile: CapProfile::Workspace,
                        auto_start: true,
                    };
                    let updated = core::mem::take(home).with_service(arena, svc)?;
                    *home = updated;
                }
                _ => {
                    return Err(EnvError::PureEvalSyntax {
                        line: method.line,
                        what: "unknown `Home` builder method",
                    });
                }
            }
            if self.peek().is_some_and(|t| t.kind == TokenKind::Comma) {
                self.bump();
            }
            self.expect_kind(TokenKind::CloseParen, "expected `)`")?;
        }
        Ok(())
    }

    fn apply_system_chain(
        &mut self,
        sys: &mut SystemSpec<'a>,
        arena: Arena<'a>,
    ) -> Result<(), EnvError> {
        while self.peek().is_some_and(|t| t.kind == TokenKind::Dot) {
            self.tick()?;
            self.bump();
            let method = self.expect_kind(TokenKind::Ident, "expected `System` method name")?;
            self.expect_kind(TokenKind::OpenParen, "expected `(`")?;
            match method.text {
                "hostname" => {
                    sys.hostname = self.parse_str_value(arena)?;
                }
                "blaze" => {
                    sys.blaze_version = self.parse_str_value(arena)?;
                }
                "pkg" => {
                    let pkg = self.parse_pkg_arg(arena)?;
                    with alloc = arena.alloc() { sys.packages.append_package(pkg) }?;
                }
                "service" => {
                    let name = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,` in `.service(name, exec)`")?;
                    let exec_path = self.parse_str_value(arena)?;
                    let svc = ServiceSpec {
                        name,
                        exec_path,
                        args_hash: Digest32::from_bytes(blaze_blake3::hash(exec_path.as_bytes())),
                        cap_profile: CapProfile::Full,
                        auto_start: true,
                    };
                    let placeholder = SystemSpec::new(sys.platform);
                    let prev = core::mem::replace(sys, placeholder);
                    *sys = prev.with_service(arena, svc)?;
                }
                "darwin_default" => {
                    let domain = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,`")?;
                    let key = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,`")?;
                    let value = self.parse_str_value(arena)?;
                    let placeholder = SystemSpec::new(sys.platform);
                    let prev = core::mem::replace(sys, placeholder);
                    *sys = prev.with_darwin_default(arena, DarwinDefaultSpec { domain, key, value })?;
                }
                "sysctl" => {
                    let key = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,`")?;
                    let value = self.parse_str_value(arena)?;
                    let placeholder = SystemSpec::new(sys.platform);
                    let prev = core::mem::replace(sys, placeholder);
                    *sys = prev.with_sysctl(arena, SysctlSpec { key, value })?;
                }
                "firewall_port" => {
                    let port = self.parse_u16_value()?;
                    let (proto_udp, allow_ixtp) = if self.peek().is_some_and(|t| t.kind == TokenKind::Comma) {
                        self.bump();
                        let proto = self.parse_str_value(arena)?;
                        match proto {
                            "udp" => (true, false),
                            "ixtp" => (true, true),
                            "tcp" => (false, false),
                            _ => {
                                return Err(EnvError::PureEvalSyntax {
                                    line: method.line,
                                    what: "unknown protocol in `.firewall_port` (expected tcp, udp, or ixtp)",
                                });
                            }
                        }
                    } else {
                        (false, false)
                    };
                    let placeholder = SystemSpec::new(sys.platform);
                    let prev = core::mem::replace(sys, placeholder);
                    *sys = prev.with_firewall_port(
                        arena,
                        FirewallPortSpec { port, proto_udp, allow_ixtp },
                    )?;
                }
                "bare_metal" => {
                    let nic_driver = self.parse_str_value(arena)?;
                    self.expect_kind(TokenKind::Comma, "expected `,`")?;
                    let nvme_cas_mount = self.parse_str_value(arena)?;
                    sys.bare_metal = Some(BareMetalSpec {
                        nic_driver,
                        nvme_cas_mount,
                        cap_root_policy: CapProfile::ReadOnly,
                    });
                }
                "home" => {
                    // Embed `Home::new()...` inline inside `System`.
                    self.expect_ident("Home")?;
                    self.expect_kind(TokenKind::Colon, "expected `::`")?;
                    self.expect_kind(TokenKind::Colon, "expected `::`")?;
                    self.expect_ident("new")?;
                    self.expect_kind(TokenKind::OpenParen, "expected `(`")?;
                    self.expect_kind(TokenKind::CloseParen, "expected `)`")?;
                    let mut embedded = HomeSpec::new();
                    self.apply_home_chain(&mut embedded, arena)?;
                    sys.embedded_home = Some(embedded);
                }
                _ => {
                    return Err(EnvError::PureEvalSyntax {
                        line: method.line,
                        what: "unknown `System` builder method",
                    });
                }
            }
            if self.peek().is_some_and(|t| t.kind == TokenKind::Comma) {
                self.bump();
            }
            self.expect_kind(TokenKind::CloseParen, "expected `)`")?;
        }
        Ok(())
    }
}

/// Evaluates a pure deterministic `<repo>/blaze.rs` file into a canonical [`RepoEnv`].
pub fn eval_env_source<'a>(
    source: &'a str,
    host: Target,
    budget: PureEvalBudget,
    arena: Arena<'a>,
) -> Result<RepoEnv<'a>, EnvError> {
    let mut eval = PureBlazeEval::new(source, host, budget, arena)?;
    let mut env = RepoEnv::new();
    eval.eval_entry_fn("env", arena, |parser| {
        parser.eval_block(&mut env, arena, "Env", PureBlazeEval::apply_env_chain)
    })?;
    env.canonicalize();
    Ok(env)
}

/// Evaluates a pure deterministic `~/.blaze/home.rs` file into a canonical [`HomeSpec`].
pub fn eval_home_source<'a>(
    source: &'a str,
    host: Target,
    budget: PureEvalBudget,
    arena: Arena<'a>,
) -> Result<HomeSpec<'a>, EnvError> {
    let mut eval = PureBlazeEval::new(source, host, budget, arena)?;
    let mut home = HomeSpec::new();
    eval.eval_entry_fn("home", arena, |parser| {
        parser.eval_block(&mut home, arena, "Home", PureBlazeEval::apply_home_chain)
    })?;
    home.canonicalize();
    Ok(home)
}

/// Evaluates a pure deterministic `system.rs` file into a canonical [`SystemSpec`].
pub fn eval_system_source<'a>(
    source: &'a str,
    host: Target,
    budget: PureEvalBudget,
    arena: Arena<'a>,
) -> Result<SystemSpec<'a>, EnvError> {
    let mut eval = PureBlazeEval::new(source, host, budget, arena)?;
    let mut sys = SystemSpec::new(host.platform);
    eval.eval_entry_fn("system", arena, |parser| {
        parser.eval_block(&mut sys, arena, "System", PureBlazeEval::apply_system_chain)
    })?;
    sys.canonicalize();
    Ok(sys)
}
