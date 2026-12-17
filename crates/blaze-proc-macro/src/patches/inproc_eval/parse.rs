//! Parse the entire file before allowing host queries, including untaken arms.
//! Only names on the import list below can denote library operations.

use super::{Alloc, BailReason, Expr, Function, GuardedVec, Pattern, Program};
use BailReason::{Limit, Syntax, Unsupported};

type Parsed<T> = Result<T, BailReason>;

struct Parser<'a, 'm> {
    rest: &'a [&'a str],
    functions: GuardedVec<'m, &'a str>,
    constants: GuardedVec<'m, &'a str>,
    imports: GuardedVec<'m, (&'a str, String)>,
    depth: usize,
    // Iterative postfix and infix parsing adds AST depth without parser recursion.
    links: usize,
    checks: usize,
}

pub(super) fn parse<'m>(tokens: &[&str]) -> Parsed<Program<'m>> using alloc: Alloc<'m> {
    let mut p = Parser {
        rest: tokens, functions: GuardedVec::new(), constants: GuardedVec::new(),
        imports: GuardedVec::new(), depth: 0, links: 0, checks: 0,
    };
    // Functions can call later definitions. Also exclude constant patterns from
    // the set of names that can be parsed as fresh bindings.
    for pair in tokens.windows(2) {
        let &[keyword, name] = pair else { return Err(Syntax) };
        if keyword == "fn" {
            if p.functions.contains(&name) || matches!(name, "Some" | "None" | "Ok" | "Err") {
                return Err(Unsupported);
            }
            p.functions.push(name);
        } else if matches!(keyword, "const" | "static") {
            if p.constants.contains(&name) || matches!(name, "Some" | "None" | "Ok" | "Err") {
                return Err(Unsupported);
            }
            p.constants.push(name);
        }
    }
    if p.constants.iter().any(|name| p.functions.contains(name)) {
        return Err(Unsupported);
    }
    let mut program = Program { functions: GuardedVec::new(), globals: GuardedVec::new(), checks: 0 };
    while !p.rest.is_empty() {
        if p.eat("use") {
            p.import("")?;
            p.require_token(";")?;
        } else if p.eat("fn") {
            let name = p.ident()?.to_owned();
            p.require_token("(")?;
            let mut params = GuardedVec::new();
            while !p.eat(")") {
                let param = p.binding()?;
                p.require_token(":")?;
                p.ty(0)?;
                params.push(param);
                if !p.eat(",") {
                    p.require_token(")")?;
                    break;
                }
            }
            if p.eat("->") {
                p.ty(0)?;
            }
            let body = p.block()?;
            program.functions.push(Function { name, params, body });
        } else if p.eat("const") || p.eat("static") {
            program.globals.push(p.constant()?);
        } else {
            return Err(Unsupported);
        }
    }
    program.checks = p.checks;
    Ok(program)
}

fn literal(s: &str) -> bool {
    matches!(s, "true" | "false") || s.contains('"') || s.starts_with("b'")
        || (!s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
}

impl<'a, 'm> Parser<'a, 'm> {
    fn peek(&self) -> Parsed<&'a str> {
        self.rest.first().copied().ok_or(Syntax)
    }

    fn eat(&mut self, token: &str) -> bool {
        let Some((&first, rest)) = self.rest.split_first() else { return false };
        if first != token {
            return false;
        }
        self.rest = rest;
        true
    }

    fn consumed(&self, start: &'a [&'a str]) -> Parsed<&'a [&'a str]> {
        let count = start.len().checked_sub(self.rest.len()).ok_or(Syntax)?;
        start.get(..count).ok_or(Syntax)
    }

    fn require_token(&mut self, token: &str) -> Parsed<()> {
        if self.eat(token) { Ok(()) } else { Err(Syntax) }
    }

    fn ident(&mut self) -> Parsed<&'a str> {
        let s = self.peek()?;
        if !s.starts_with(|c: char| c == '_' || c.is_ascii_alphabetic())
            || !s.bytes().all(|b| b == b'_' || b.is_ascii_alphanumeric())
        {
            return Err(Syntax);
        }
        self.rest = self.rest.get(1..).ok_or(Syntax)?;
        Ok(s)
    }

    fn binding(&mut self) -> Parsed<String> {
        self.eat("mut");
        let name = self.ident()?;
        if self.constants.contains(&name) || self.functions.contains(&name)
            || matches!(name, "Some" | "None" | "Ok" | "Err") {
            return Err(Unsupported);
        }
        Ok(name.to_owned())
    }

    fn import(&mut self, prefix: &str) -> Parsed<()> {
        let mut path = prefix.to_owned();
        let mut name = self.ident()?;
        path.push_str(name);
        while self.eat("::") {
            path.push_str("::");
            if self.eat("{") {
                if self.peek()? == "}" {
                    return Err(Unsupported);
                }
                while !self.eat("}") {
                    self.import(&path)?;
                    if !self.eat(",") {
                        self.require_token("}")?;
                        break;
                    }
                }
                return Ok(());
            }
            name = self.ident()?;
            path.push_str(name);
        }
        if name == "self" {
            path = path.strip_suffix("::self").ok_or(Syntax)?.to_owned();
            name = match path.as_str() {
                "std::env" => "env",
                "std::process" => "process",
                "std::path" => "path",
                _unknown => return Err(Unsupported),
            };
        }
        if !matches!(path.as_str(),
            "std::env" | "std::env::var" | "std::env::var_os" | "std::env::current_dir"
            | "std::process" | "std::process::Command" | "std::path" | "std::path::Path"
            | "std::path::PathBuf" | "std::string::String" | "std::option::Option"
            | "core::option::Option" | "std::result::Result" | "core::result::Result"
            | "std::str" | "core::str"
        ) || self.functions.contains(&name) || self.imports.iter().any(|(n, _)| *n == name) {
            return Err(Unsupported);
        }
        self.imports.push((name, path));
        Ok(())
    }

    fn path(&mut self) -> Parsed<String> {
        let first = self.ident()?;
        let mut path = if let Some((_, full)) = self.imports.iter().rev().find(|(name, _)| *name == first) {
            full.clone()
        } else {
            first.to_owned()
        };
        while self.eat("::") {
            path.push_str("::");
            path.push_str(self.ident()?);
        }
        Ok(match path.as_str() {
            "Option::Some" | "std::option::Option::Some" | "core::option::Option::Some" => "Some".to_owned(),
            "Option::None" | "std::option::Option::None" | "core::option::Option::None" => "None".to_owned(),
            "Result::Ok" | "std::result::Result::Ok" | "core::result::Result::Ok" => "Ok".to_owned(),
            "Result::Err" | "std::result::Result::Err" | "core::result::Result::Err" => "Err".to_owned(),
            "std::string::String::from" => "String::from".to_owned(),
            "std::string::String::from_utf8_lossy" => "String::from_utf8_lossy".to_owned(),
            spelling => spelling.to_owned(),
        })
    }

    fn ty(&mut self, depth: usize) -> Parsed<()> {
        if depth > 16 {
            return Err(Limit);
        }
        if self.eat("&") {
            self.eat("'static");
            return self.ty(depth + 1);
        }
        if self.eat("(") {
            return self.require_token(")");
        }
        if self.eat("[") {
            self.ty(depth + 1)?;
            if self.eat(";") {
                let count = self.peek()?;
                count.parse::<usize>().map_err(BailReason::Integer)?;
                self.require_token(count)?;
            }
            return self.require_token("]");
        }
        let name = self.path()?;
        match name.as_str() {
            "Option" | "core::option::Option" | "std::option::Option"
            | "Result" | "core::result::Result" | "std::result::Result" => {
                self.require_token("<")?;
                self.ty(depth + 1)?;
                if name.ends_with("Result") {
                    self.require_token(",")?;
                    self.ty(depth + 1)?;
                }
                self.require_token(">")
            }
            "str" | "bool" | "String" | "std::string::String" | "std::path::PathBuf"
            | "std::path::Path" | "usize" | "isize" | "u8" | "u16" | "u32" | "u64"
            | "i8" | "i16" | "i32" | "i64" => Ok(()),
            _unknown => Err(Unsupported),
        }
    }

    fn constant(&mut self) -> Parsed<(String, Expr<'m>)> using alloc: Alloc<'m> {
        let name = self.ident()?;
        self.require_token(":")?;
        self.ty(0)?;
        self.require_token("=")?;
        let start = self.rest;
        let value = self.expr(0)?;
        // Do not execute a runtime expression as a const initializer.
        if self.consumed(start)?.iter().any(|s| {
            !literal(s) && !matches!(*s, "&" | "[" | "]" | ",")
        }) {
            return Err(Unsupported);
        }
        self.require_token(";")?;
        Ok((name.to_owned(), value))
    }

    fn pattern(&mut self) -> Parsed<Pattern> {
        let token = self.peek()?;
        if literal(token) {
            self.require_token(token)?;
            return Ok(Pattern::Literal(token.to_owned()));
        }
        let mutable = self.eat("mut");
        let name = self.path()?;
        if !mutable && matches!(name.as_str(), "Some" | "Ok" | "Err") {
            self.require_token("(")?;
            let binding = self.binding()?;
            self.require_token(")")?;
            return Ok(Pattern::Variant(name, binding));
        }
        if name == "None" {
            return Ok(Pattern::Variant(name, String::new()));
        }
        if name.contains("::") || self.constants.contains(&name.as_str()) || self.functions.contains(&name.as_str()) {
            return Err(Unsupported);
        }
        Ok(Pattern::Bind(name))
    }

    fn block(&mut self) -> Parsed<Expr<'m>> using alloc: Alloc<'m> {
        self.require_token("{")?;
        let scope = self.imports.len();
        let mut body = GuardedVec::new();
        let mut constants = GuardedVec::new();
        while !self.eat("}") {
            if self.eat("use") {
                self.import("")?;
                self.require_token(";")?;
            } else if self.eat("const") || self.eat("static") {
                let (name, value) = self.constant()?;
                constants.push(Expr::Let(Pattern::Bind(name), Box::new(value), None));
            } else if self.eat("let") {
                let pattern = self.pattern()?;
                let mut path_buf = false;
                if self.eat(":") {
                    let start = self.rest;
                    self.ty(0)?;
                    path_buf = matches!(self.consumed(start)?,
                        ["PathBuf"] | ["std", "::", "path", "::", "PathBuf"]);
                }
                self.require_token("=")?;
                let mut value = self.expr(0)?;
                if path_buf && matches!(&value, Expr::Method(_, method, _) if method == "into") {
                    let mut args = GuardedVec::new();
                    args.push(value);
                    value = Expr::Call("std::path::PathBuf::from".to_owned(), args);
                }
                let other = if self.eat("else") { Some(Box::new(self.block()?)) } else { None };
                self.require_token(";")?;
                body.push(Expr::Let(pattern, Box::new(value), other));
            } else {
                let value = self.expr(0)?;
                let block_like = matches!(&value, Expr::If(..) | Expr::Match(..) | Expr::Block(..));
                body.push(value);
                if self.eat(";") {
                    if self.peek()? == "}" {
                        body.push(Expr::Unit);
                    }
                } else if !block_like && self.peek()? != "}" {
                    return Err(Syntax);
                }
            }
        }
        self.imports.truncate(scope);
        if constants.is_empty() { return Ok(Expr::Block(body)); }
        constants.extend_from_iter(body);
        Ok(Expr::Block(constants))
    }

    fn link(&mut self) -> Parsed<()> {
        self.links += 1;
        if self.links > 96 { Err(Limit) } else { Ok(()) }
    }

    fn expr(&mut self, min: u8) -> Parsed<Expr<'m>> using alloc: Alloc<'m> {
        self.depth += 1;
        if self.depth > 40 {
            return Err(Limit);
        }
        let mut left = self.primary()?;
        while self.eat(".") {
            self.link()?;
            let name = self.ident()?;
            let args = match name {
                "stdout" | "status" => GuardedVec::new(),
                "is_empty" | "trim" | "to_string" | "to_str" | "as_str" | "as_bytes"
                | "contains" | "starts_with" | "ends_with" | "to_lowercase" | "unwrap_or"
                | "unwrap_or_default" | "ok" | "is_ok" | "is_err" | "is_some" | "is_none"
                | "unwrap" | "into" | "push" | "join" | "display" | "to_string_lossy"
                | "success" => {
                    self.require_token("(")?;
                    self.args(")")?
                }
                _unknown => return Err(Unsupported),
            };
            left = Expr::Method(Box::new(left), name.to_owned(), args);
        }
        while let Some(&op) = self.rest.first() {
            let prec = match op {
                "||" => 1,
                "&&" => 2,
                "==" | "!=" => 3,
                _end => break,
            };
            if prec < min {
                break;
            }
            self.link()?;
            self.require_token(op)?;
            let rhs = self.expr(prec + 1)?;
            left = Expr::Binary(Box::new(left), op.to_owned(), Box::new(rhs));
        }
        self.depth -= 1;
        Ok(left)
    }

    fn args(&mut self, end: &str) -> Parsed<GuardedVec<'m, Expr<'m>>> using alloc: Alloc<'m> {
        let mut args = GuardedVec::new();
        while !self.eat(end) {
            args.push(self.expr(0)?);
            if !self.eat(",") {
                self.require_token(end)?;
                break;
            }
        }
        Ok(args)
    }

    // A skipped command or computed key cannot be validated by the host. Require
    // every such site to finish at least once before accepting the transcript.
    fn checked(&mut self, expr: Expr<'m>) -> Expr<'m> {
        let index = self.checks;
        self.checks += 1;
        Expr::Checked(index, Box::new(expr))
    }

    fn command(&mut self, mut receiver: Expr<'m>) -> Parsed<Expr<'m>> using alloc: Alloc<'m> {
        loop {
            self.link()?;
            self.require_token(".")?;
            let method = self.ident()?;
            self.require_token("(")?;
            let args = self.args(")")?;
            if !matches!((method, args.len()), ("arg" | "args" | "current_dir", 1) | ("output", 0)) {
                return Err(BailReason::Command);
            }
            receiver = Expr::Method(Box::new(receiver), method.to_owned(), args);
            if method == "output" {
                return Ok(self.checked(receiver));
            }
        }
    }

    fn primary(&mut self) -> Parsed<Expr<'m>> using alloc: Alloc<'m> {
        let token = self.peek()?;
        if literal(token) {
            self.require_token(token)?;
            return Ok(Expr::Literal(token.to_owned()));
        }
        if self.eat("!") {
            return Ok(Expr::Not(Box::new(self.expr(4)?)));
        }
        if self.eat("&") {
            let mutable = self.eat("mut");
            let value = self.expr(4)?;
            // Aliasing a mutable place cannot be modeled by copying a value.
            if mutable && !matches!(&value, Expr::Array(..) | Expr::Literal(..) | Expr::Call(..))
                && !(matches!(&value, Expr::Name(..)) && self.rest.starts_with(&[")", ".", "push", "("]))
            {
                return Err(Unsupported);
            }
            return Ok(value);
        }
        if self.eat("(") {
            if self.eat(")") {
                return Ok(Expr::Unit);
            }
            let value = self.expr(0)?;
            self.require_token(")")?;
            return Ok(value);
        }
        if self.eat("[") {
            return Ok(Expr::Array(self.args("]")?));
        }
        if self.eat("return") {
            let result = if matches!(self.peek()?, ";" | "}" | ",") {
                None
            } else {
                Some(Box::new(self.expr(0)?))
            };
            return Ok(Expr::Return(result));
        }
        if token == "{" {
            return self.block();
        }
        if self.eat("if") {
            let pattern = if self.eat("let") {
                let pattern = self.pattern()?;
                self.require_token("=")?;
                Some(pattern)
            } else {
                None
            };
            // In a let chain, && starts a separate condition. Never absorb
            // it into the scrutinee and then match the resulting boolean.
            let cond = self.expr(if pattern.is_some() { 3 } else { 0 })?;
            let yes = self.block()?;
            let no = if self.eat("else") {
                if self.peek()? == "if" {
                    // Postfix and binary operators apply to the entire if
                    // expression, even when the first branch is taken.
                    self.depth += 1;
                    if self.depth > 40 {
                        return Err(Limit);
                    }
                    let nested = self.primary()?;
                    self.depth -= 1;
                    Some(Box::new(nested))
                } else {
                    Some(Box::new(self.block()?))
                }
            } else {
                None
            };
            return Ok(Expr::If(pattern, Box::new(cond), Box::new(yes), no));
        }
        if self.eat("match") {
            let value = self.expr(0)?;
            self.require_token("{")?;
            let mut arms = GuardedVec::new();
            while !self.eat("}") {
                let pattern = self.pattern()?;
                self.require_token("=>")?;
                let arm = self.expr(0)?;
                if !self.eat(",") && self.peek()? != "}"
                    && !matches!(&arm, Expr::Block(..) | Expr::If(..) | Expr::Match(..))
                {
                    return Err(Syntax);
                }
                arms.push((pattern, arm));
            }
            return Ok(Expr::Match(Box::new(value), arms));
        }
        let mut name = self.path()?;
        if self.eat("!") {
            if let Some(short) = name.strip_prefix("std::") {
                name = short.to_owned();
            }
            if !matches!(name.as_str(), "println" | "format") {
                return Err(Unsupported);
            }
            name.push('!');
        }
        if self.eat("(") {
            if !matches!(name.as_str(),
                "std::env::var" | "std::env::var_os" | "std::env::current_dir"
                | "std::process::Command::new" | "std::path::Path::new" | "std::path::PathBuf::from"
                | "String::from" | "String::from_utf8_lossy" | "Some" | "Ok" | "Err"
                | "println!" | "format!"
            ) && !self.functions.contains(&name.as_str()) {
                return Err(Unsupported);
            }
            let args = self.args(")")?;
            if name == "std::process::Command::new" {
                return self.command(Expr::Call(name, args));
            }
            if matches!(name.as_str(), "std::env::var" | "std::env::var_os") {
                match args.as_slice() {
                    [Expr::Literal(key)] => {
                        if super::lex::literal(key)?.eq_ignore_ascii_case(b"OUT_DIR") {
                            return Err(BailReason::OutDir);
                        }
                    }
                    [_] => return Ok(self.checked(Expr::Call(name, args))),
                    [] | [_, _, ..] => return Err(Syntax),
                }
            }
            if name.ends_with('!') && !matches!(args.first(), Some(Expr::Literal(s)) if s.contains('"') && !s.starts_with('b')) {
                return Err(Unsupported);
            }
            return Ok(Expr::Call(name, args));
        }
        if name.contains("::") || name.ends_with('!') {
            return Err(Unsupported);
        }
        Ok(Expr::Name(name))
    }
}
