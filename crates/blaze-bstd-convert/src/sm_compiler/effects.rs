//! Recognize suspension sites and validate that the graph accounts for every effect.

use alloc::{
    borrow::ToOwned,
    collections::BTreeSet,
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use syntax::{AstNode, Edition, LexedStr, SyntaxKind, ast::{self, HasArgList}};

use crate::{
    analyze::{LineIndex, compact_path},
    catalog::{EffectKind, classify_call_effect, classify_macro_effect},
};
use super::{EffectCall, SmCfg, Terminator, UnwrapMode};

fn effect_path(node: &syntax::SyntaxNode) -> Option<String> {
    let call = ast::CallExpr::cast(node.clone())?;
    let ast::Expr::PathExpr(path) = call.expr()? else { return None };
    let compact = compact_path(path.syntax());
    let normalized = compact.strip_prefix("::").filter(|s| s.starts_with("std::")).unwrap_or(&compact);
    classify_call_effect(normalized)?;
    Some(normalized.strip_prefix("std::").unwrap_or(normalized).to_owned())
}

fn macro_effect(node: &syntax::SyntaxNode) -> Option<String> {
    let path = compact_path(ast::MacroCall::cast(node.clone())?.path()?.syntax());
    let leaf = path.rsplit("::").next()?.trim();
    classify_macro_effect(leaf)?;
    Some(leaf.to_owned())
}

pub(super) fn contains_effect(node: &syntax::SyntaxNode) -> bool {
    node.descendants().any(|d| d.kind() == SyntaxKind::AWAIT_EXPR
        || effect_path(&d).is_some() || macro_effect(&d).is_some())
}

/// Broad catalog classifications are useful for analysis but cannot license
/// execution. In particular, never turn copy/create into a write or a deferred
/// closure into an unconditional effect. Account for every recognized site.
pub(super) fn supported_effects(body: &ast::BlockExpr, cfg: &SmCfg) -> bool {
    let mut count = 0usize;
    for node in body.syntax().descendants() {
        if matches!(node.kind(), SyntaxKind::AWAIT_EXPR | SyntaxKind::BREAK_EXPR | SyntaxKind::CONTINUE_EXPR) {
            // Labeled jumps, value breaks and jumps embedded in a pure
            // statement cannot be forwarded into a generated loop.
            return false;
        }
        if let Some(stmt) = ast::LetStmt::cast(node.clone()) {
            let pat = stmt.pat().map(|p| p.syntax().text().to_string()).unwrap_or_default();
            if stmt.let_else().is_some() || (pat != "_" && extract_simple_ident(&pat).is_none()) {
                return false;
            }
        }
        if let Some(for_expr) = ast::ForExpr::cast(node.clone()) {
            if contains_effect(&node) {
                // This lowering materializes a Vec<String>. Never eagerly
                // collect an arbitrary (possibly infinite) iterator.
                let iter = for_expr.iterable().map(|e| e.syntax().text().to_string()).unwrap_or_default();
                if cfg.local_types.get(&iter).map(String::as_str) != Some("Vec<String>") {
                    return false;
                }
            }
        }
        if let Some(path) = effect_path(&node) {
            let arity = match path.as_str() {
                "fs::read_to_string" | "fs::read" | "env::var" | "thread::sleep" => 1,
                "fs::write" => 2,
                "time::Instant::now" | "Instant::now" | "time::SystemTime::now" | "SystemTime::now" => 0,
                _ => return false,
            };
            let Some(args) = ast::CallExpr::cast(node).and_then(|call| call.arg_list()) else { return false };
            if args.args().count() != arity {
                return false;
            }
            if path == "fs::write" {
                // WriteFile carries text. Formatting an arbitrary AsRef<[u8]>
                // could change its bytes or require a nonexistent Display impl.
                let Some(mut data) = args.args().nth(1) else { return false };
                while let ast::Expr::RefExpr(reference) = &data {
                    let Some(inner) = reference.expr() else { return false };
                    data = inner;
                }
                let text = matches!(&data, ast::Expr::Literal(lit)
                    if lit.syntax().first_token().is_some_and(|t| t.kind() == SyntaxKind::STRING))
                    || matches!(&data, ast::Expr::PathExpr(local)
                        if matches!(cfg.local_types.get(&compact_path(local.syntax())).map(String::as_str),
                            Some("String" | "&str" | "&String")))
                    || matches!(&data, ast::Expr::MacroExpr(m)
                        if m.macro_call().and_then(|call| call.path())
                            .is_some_and(|p| compact_path(p.syntax()) == "format"));
                if !text {
                    return false;
                }
            }
            let Some(next) = count.checked_add(1) else { return false };
            count = next;
        } else if let Some(name) = macro_effect(&node) {
            if name != "println" && name != "eprintln" {
                return false;
            }
            let Some(next) = count.checked_add(1) else { return false };
            count = next;
        }
    }
    if count == 0 || cfg.suspend_count != count {
        return false;
    }
    let mut names: BTreeSet<&str> = cfg.params.iter().map(|(name, _)| name.as_str()).collect();
    // A return or ? left inside copied text would exit step() with the
    // source function's value, bypassing Step::Done.
    let has_exit = |text: &str| {
        if !crate::source_fits(text) {
            return true;
        }
        let lex = LexedStr::new(Edition::CURRENT, text);
        (0..lex.len()).any(|idx| matches!(lex.text(idx), "return" | "?"))
    };
    for bb in &cfg.blocks {
        if bb.stmts.iter().any(|stmt| has_exit(&stmt.code)) {
            return false;
        }
        let residual_exit = match &bb.term {
            Terminator::Branch { cond, .. } => has_exit(cond),
            Terminator::Match { scrutinee, arms } => has_exit(scrutinee) || arms.iter().any(|(pat, _)| has_exit(pat)),
            Terminator::Suspend { effect, .. } => effect.args.iter().any(|arg| has_exit(arg)),
            Terminator::Return(value) => has_exit(value),
            Terminator::Goto(_) | Terminator::Open => false,
        };
        if residual_exit {
            return false;
        }
        for name in bb.stmts.iter().filter_map(|s| s.defined_var.as_deref()) {
            if !names.insert(name) {
                return false;
            }
        }
        if let Terminator::Suspend { bind, unwrap_mode, .. } = &bb.term {
            if *unwrap_mode == UnwrapMode::TryPropagate && !cfg.returns_result {
                return false;
            }
            if let Some(name) = bind {
                if !names.insert(name.as_str()) {
                    return false;
                }
            }
        }
    }
    true
}

pub(super) fn extract_effect_expr(source: &LineIndex, expr: &ast::Expr) -> Option<(EffectCall, UnwrapMode)> {
    let mut mode = UnwrapMode::Raw;
    let mut owned: Option<ast::Expr> = None;

    for _ in 0..8 {
        let cur = owned.as_ref().unwrap_or(expr);
        match cur {
            ast::Expr::TryExpr(t) => {
                if mode != UnwrapMode::Raw {
                    return None;
                }
                mode = UnwrapMode::TryPropagate;
                owned = Some(t.expr()?);
            }
            ast::Expr::AwaitExpr(a) => {
                let inner_txt = a
                    .expr()
                    .map(|e| e.syntax().text().to_string().trim().to_owned())
                    .unwrap_or_default();
                let off: usize = a.syntax().text_range().start().into();
                return Some((
                    EffectCall {
                        kind: EffectKind::AwaitFuture,
                        args: vec![inner_txt],
                        raw_expr: expr.syntax().text().to_string().trim().to_owned(),
                        line: source.at(off),
                    },
                    mode,
                ));
            }
            ast::Expr::MethodCallExpr(mc) => {
                let mname = mc.name_ref().map(|n| n.text().to_string()).unwrap_or_default();
                match mname.as_str() {
                    "unwrap" if mode == UnwrapMode::Raw => {
                        mode = UnwrapMode::UnwrapOrPanic;
                        owned = Some(mc.receiver()?);
                    }
                    "unwrap_or_default" if mode == UnwrapMode::Raw => {
                        mode = UnwrapMode::UnwrapOrDefault;
                        owned = Some(mc.receiver()?);
                    }
                    _ => break,
                }
            }
            ast::Expr::CallExpr(call) => {
                if let Some(ast::Expr::PathExpr(callee)) = call.expr() {
                    let callee_txt = compact_path(callee.syntax());
                    if let Some(kind) = classify_call_effect(&callee_txt) {
                        let args: Vec<String> = call
                            .arg_list()
                            .map(|al| {
                                al.args()
                                    .map(|a| a.syntax().text().to_string().trim().to_owned())
                                    .collect()
                            })
                            .unwrap_or_default();
                        let off: usize = call.syntax().text_range().start().into();
                        return Some((
                            EffectCall {
                                kind,
                                args,
                                raw_expr: expr.syntax().text().to_string().trim().to_owned(),
                                line: source.at(off),
                            },
                            mode,
                        ));
                    }
                }
                break;
            }
            ast::Expr::MacroExpr(me) => {
                if let Some(mc) = me.macro_call() {
                    let mname = compact_path(mc.path()?.syntax());
                    let leaf = mname.strip_prefix("::std::").or_else(|| mname.strip_prefix("std::")).unwrap_or(&mname);
                    if let Some(kind) = classify_macro_effect(leaf) {
                        let args_txt = mc
                            .token_tree()
                            .map(|tt| {
                                let t = tt.syntax().text().to_string();
                                t.strip_prefix('(').and_then(|s| s.strip_suffix(')'))
                                    .or_else(|| t.strip_prefix('[').and_then(|s| s.strip_suffix(']')))
                                    .or_else(|| t.strip_prefix('{').and_then(|s| s.strip_suffix('}')))
                                    .unwrap_or(&t)
                                    .trim()
                                    .to_owned()
                            })
                            .unwrap_or_default();
                        let off: usize = mc.syntax().text_range().start().into();
                        return Some((
                            EffectCall {
                                kind,
                                args: vec![if args_txt.is_empty() {
                                    "format!(\"\")".to_owned()
                                } else {
                                    format!("format!({args_txt}\n)")
                                }],
                                raw_expr: expr.syntax().text().to_string().trim().to_owned(),
                                line: source.at(off),
                            },
                            mode,
                        ));
                    }
                }
                break;
            }
            ast::Expr::ParenExpr(p) => {
                owned = Some(p.expr()?);
            }
            ast::Expr::ClosureExpr(_)
            | ast::Expr::BreakExpr(_)
            | ast::Expr::BecomeExpr(_)
            | ast::Expr::ReturnExpr(_)
            | ast::Expr::YeetExpr(_)
            | ast::Expr::YieldExpr(_)
            | ast::Expr::ContinueExpr(_)
            | ast::Expr::RangeExpr(_)
            | ast::Expr::BinExpr(_)
            | ast::Expr::CastExpr(_)
            | ast::Expr::LetExpr(_)
            | ast::Expr::PrefixExpr(_)
            | ast::Expr::RefExpr(_)
            | ast::Expr::FieldExpr(_)
            | ast::Expr::IndexExpr(_)
            | ast::Expr::ArrayExpr(_)
            | ast::Expr::AsmExpr(_)
            | ast::Expr::BlockExpr(_)
            | ast::Expr::ForExpr(_)
            | ast::Expr::FormatArgsExpr(_)
            | ast::Expr::IfExpr(_)
            | ast::Expr::Literal(_)
            | ast::Expr::LoopExpr(_)
            | ast::Expr::MatchExpr(_)
            | ast::Expr::OffsetOfExpr(_)
            | ast::Expr::PathExpr(_)
            | ast::Expr::RecordExpr(_)
            | ast::Expr::TupleExpr(_)
            | ast::Expr::UnderscoreExpr(_)
            | ast::Expr::WhileExpr(_)
            | ast::Expr::IncludeBytesExpr(_)
            | ast::Expr::CfgPredExpr(_)
            | ast::Expr::UnsafeBinderCastExpr(_) => break,
        }
    }
    None
}

pub(super) fn find_nested_effect(
    source: &LineIndex,
    root: &ast::Expr,
) -> Option<(syntax::TextRange, EffectCall, UnwrapMode)> {
    // Only a direct argument to a path call can move here without crossing
    // a conditional, short circuit, deferred closure or earlier argument.
    let ast::Expr::CallExpr(call) = root else { return None };
    let ast::Expr::PathExpr(_) = call.expr()? else { return None };
    let arg = call.arg_list()?.args().next()?;
    let (effect, mode) = extract_effect_expr(source, &arg)?;
    Some((arg.syntax().text_range(), effect, mode))
}

pub(super) fn extract_simple_ident(pat: &str) -> Option<String> {
    let trimmed = pat.trim().strip_prefix("mut ").unwrap_or(pat.trim()).trim();
    if !trimmed.is_empty()
        && trimmed != "_"
        && trimmed.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && trimmed.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
    {
        Some(trimmed.to_owned())
    } else {
        None
    }
}
