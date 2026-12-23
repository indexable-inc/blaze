//! Lower Rust statements and expressions into basic blocks and infer local types.

use alloc::{
    borrow::ToOwned,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use syntax::{AstNode, Edition, LexedStr, SyntaxKind, ast::{self, HasGenericArgs, HasLoopBody, HasName, HasVisibility}};

use crate::analyze::LineIndex;
use super::{
    BasicBlock, BlockId, PureStmt, SmCfg, Terminator, UnwrapMode, to_pascal_case,
    effects::{contains_effect, extract_effect_expr, extract_simple_ident, find_nested_effect},
};

struct CfgBuilder<'a> {
    source: &'a LineIndex,
    fn_sigs: &'a BTreeMap<String, ast::Type>,
    blocks: Vec<BasicBlock>,
    cur: BlockId,
    local_types: BTreeMap<String, String>,
    mut_vars: BTreeSet<String>,
    suspend_count: usize,
    iter_counter: usize,
    remaining_type_bytes: usize,
    loop_stack: Vec<(BlockId, BlockId)>,
}

impl<'a> CfgBuilder<'a> {
    fn new(source: &'a LineIndex, fn_sigs: &'a BTreeMap<String, ast::Type>) -> Self {
        let entry = BasicBlock { id: BlockId(0), stmts: Vec::new(), term: Terminator::Open };
        Self {
            source,
            fn_sigs,
            blocks: vec![entry],
            cur: BlockId(0),
            local_types: BTreeMap::new(),
            mut_vars: BTreeSet::new(),
            suspend_count: 0,
            iter_counter: 0,
            remaining_type_bytes: crate::MAX_SOURCE_BYTES,
            loop_stack: Vec::new(),
        }
    }

    fn new_block(&mut self) -> BlockId {
        let id = BlockId(self.blocks.len());
        self.blocks.push(BasicBlock { id, stmts: Vec::new(), term: Terminator::Open });
        id
    }

    fn push_stmt(&mut self, stmt: PureStmt) -> Option<()> {
        // Repeated calls can copy one long inferred signature into many locals.
        if let Some(ty) = &stmt.var_type {
            self.remaining_type_bytes = self.remaining_type_bytes.checked_sub(ty.len())?;
        }
        if let Some(v) = &stmt.defined_var {
            if stmt.is_mut {
                self.mut_vars.insert(v.clone());
            }
            if let Some(ty) = &stmt.var_type {
                self.local_types.entry(v.clone()).or_insert_with(|| ty.clone());
            }
        }
        detect_mutations_in_code(&stmt.code, &mut self.mut_vars)?;
        self.blocks.get_mut(self.cur.0)?.stmts.push(stmt);
        Some(())
    }

    fn finish_with(&mut self, term: Terminator) -> Option<()> {
        if let Terminator::Suspend { bind: Some(b), bind_mut, bind_type, .. } = &term {
            if *bind_mut {
                self.mut_vars.insert(b.clone());
            }
            if let Some(ty) = bind_type {
                self.local_types.insert(b.clone(), ty.clone());
            }
        }
        self.blocks.get_mut(self.cur.0)?.term = term;
        Some(())
    }

    fn lower_block(&mut self, block: &ast::BlockExpr) -> Option<Option<String>> {
        let stmt_list = block.stmt_list()?;
        for stmt in stmt_list.statements() {
            self.lower_stmt(&stmt)?;
        }
        if let Some(tail) = stmt_list.tail_expr() {
            self.lower_tail_expr(&tail)
        } else {
            Some(None)
        }
    }

    /// Lower a block whose result is discarded (`if`/`else` stmt branch, `while`/`loop`/`for` body):
    /// any pure tail expression (such as `if cond { total += 1; }` without a trailing semicolon)
    /// MUST be emitted as a statement rather than dropped!
    fn lower_unit_block(&mut self, block: &ast::BlockExpr) -> Option<()> {
        if let Some(tail) = self.lower_block(block)? {
            if !tail.is_empty() && tail != "()" {
                let code = if tail.ends_with('}') || tail.ends_with(';') {
                    tail
                } else {
                    format!("{tail};")
                };
                self.push_stmt(PureStmt { code, defined_var: None, is_mut: false, var_type: None })?;
            }
        }
        Some(())
    }

    fn lower_stmt(&mut self, stmt: &ast::Stmt) -> Option<()> {
        match stmt {
            ast::Stmt::LetStmt(let_stmt) => {
                let pat_txt = let_stmt
                    .pat()
                    .map(|p| p.syntax().text().to_string())
                    .unwrap_or_else(|| "_".to_owned());
                let is_mut = pat_txt.trim_start().starts_with("mut ");
                let simple_var = extract_simple_ident(&pat_txt);
                let explicit_ty = let_stmt.ty().map(|t| t.syntax().text().to_string().trim().to_owned());

                if let Some(init) = let_stmt.initializer() {
                    if let Some((effect, unwrap_mode)) = extract_effect_expr(self.source, &init) {
                        let inferred_ty = explicit_ty.unwrap_or_else(|| match unwrap_mode {
                            UnwrapMode::Raw => effect.kind.event_payload_type().to_owned(),
                            UnwrapMode::TryPropagate | UnwrapMode::UnwrapOrPanic | UnwrapMode::UnwrapOrDefault => {
                                effect.kind.ok_payload_type().to_owned()
                            }
                        });
                        let resume = self.new_block();
                        let sidx = self.suspend_count;
                        self.suspend_count = sidx.checked_add(1)?;
                        self.finish_with(Terminator::Suspend {
                            suspend_index: sidx,
                            effect,
                            bind: simple_var,
                            bind_mut: is_mut,
                            bind_type: Some(inferred_ty),
                            unwrap_mode,
                            resume,
                        })?;
                        self.cur = resume;
                        return Some(());
                    }

                    // Nested effect sub-expression hoisting (`PathBuf::from(env::var(...)?)`, etc.)!
                    if let Some((inner_range, effect, unwrap_mode)) = find_nested_effect(self.source, &init) {
                        let tmp = format!("__eff_{}", self.suspend_count);
                        let tmp_ty = match unwrap_mode {
                            UnwrapMode::Raw => effect.kind.event_payload_type().to_owned(),
                            UnwrapMode::TryPropagate | UnwrapMode::UnwrapOrPanic | UnwrapMode::UnwrapOrDefault => {
                                effect.kind.ok_payload_type().to_owned()
                            }
                        };
                        let spliced = splice_effect(stmt.syntax(), inner_range, &tmp)?;

                        let resume = self.new_block();
                        let sidx = self.suspend_count;
                        self.suspend_count = sidx.checked_add(1)?;
                        self.finish_with(Terminator::Suspend {
                            suspend_index: sidx,
                            effect,
                            bind: Some(tmp),
                            bind_mut: false,
                            bind_type: Some(tmp_ty),
                            unwrap_mode,
                            resume,
                        })?;
                        self.cur = resume;
                        let ty = explicit_ty.or_else(|| infer_expr_type(&init, &self.local_types, self.fn_sigs));
                        self.push_stmt(PureStmt {
                            code: spliced.trim().to_owned(),
                            defined_var: simple_var,
                            is_mut,
                            var_type: ty,
                        })?;
                        return Some(());
                    }

                    let ty = explicit_ty.or_else(|| infer_expr_type(&init, &self.local_types, self.fn_sigs));
                    let code = stmt.syntax().text().to_string().trim().to_owned();
                    self.push_stmt(PureStmt { code, defined_var: simple_var, is_mut, var_type: ty })?;
                } else {
                    let code = stmt.syntax().text().to_string().trim().to_owned();
                    self.push_stmt(PureStmt { code, defined_var: simple_var, is_mut, var_type: explicit_ty })?;
                }
            }
            ast::Stmt::ExprStmt(expr_stmt) => {
                let expr = expr_stmt.expr()?;
                if !contains_effect(expr.syntax()) {
                    if let ast::Expr::ReturnExpr(ret) = &expr {
                        let val = ret
                            .expr()
                            .map(|e| e.syntax().text().to_string().trim().to_owned())
                            .unwrap_or_else(|| "()".to_owned());
                        self.finish_with(Terminator::Return(val))?;
                        self.cur = self.new_block();
                        return Some(());
                    }
                    if matches!(expr, ast::Expr::BreakExpr(_)) {
                        if let Some(&(_, break_bb)) = self.loop_stack.last() {
                            self.finish_with(Terminator::Goto(break_bb))?;
                            self.cur = self.new_block();
                            return Some(());
                        }
                    }
                    if matches!(expr, ast::Expr::ContinueExpr(_)) {
                        if let Some(&(cont_bb, _)) = self.loop_stack.last() {
                            self.finish_with(Terminator::Goto(cont_bb))?;
                            self.cur = self.new_block();
                            return Some(());
                        }
                    }
                    let code = stmt.syntax().text().to_string().trim().to_owned();
                    self.push_stmt(PureStmt { code, defined_var: None, is_mut: false, var_type: None })?;
                    return Some(());
                }
                self.lower_effectful_expr_stmt(&expr)?;
            }
            ast::Stmt::Item(_) => {
                let code = stmt.syntax().text().to_string().trim().to_owned();
                self.push_stmt(PureStmt { code, defined_var: None, is_mut: false, var_type: None })?;
            }
        }
        Some(())
    }

    fn lower_effectful_expr_stmt(&mut self, expr: &ast::Expr) -> Option<()> {
        if let Some((effect, unwrap_mode)) = extract_effect_expr(self.source, expr) {
            let resume = self.new_block();
            let sidx = self.suspend_count;
            self.suspend_count = sidx.checked_add(1)?;
            self.finish_with(Terminator::Suspend {
                suspend_index: sidx,
                effect,
                bind: None,
                bind_mut: false,
                bind_type: None,
                unwrap_mode,
                resume,
            })?;
            self.cur = resume;
            return Some(());
        }

        match expr {
            ast::Expr::IfExpr(if_expr) => {
                // Support `if let Ok(x) = fs::read_to_string(p) { ... }` by hoisting the scrutinee!
                let cond = if let Some(cond_expr) = if_expr.condition() {
                    if let ast::Expr::LetExpr(let_expr) = &cond_expr {
                        if let Some(scrut) = let_expr.expr() {
                            if let Some((effect, unwrap_mode)) = extract_effect_expr(self.source, &scrut) {
                                let tmp = format!("__iflet_{}", self.suspend_count);
                                let tmp_ty = match unwrap_mode {
                                    UnwrapMode::Raw => effect.kind.event_payload_type().to_owned(),
                                    UnwrapMode::TryPropagate | UnwrapMode::UnwrapOrPanic | UnwrapMode::UnwrapOrDefault => effect.kind.ok_payload_type().to_owned(),
                                };
                                let pat = let_expr
                                    .pat()
                                    .map(|p| p.syntax().text().to_string().trim().to_owned())
                                    .unwrap_or_else(|| "_".to_owned());
                                let cond_txt = format!("let {pat} = {tmp}");
                                let resume = self.new_block();
                                let sidx = self.suspend_count;
                                self.suspend_count = sidx.checked_add(1)?;
                                self.finish_with(Terminator::Suspend {
                                    suspend_index: sidx,
                                    effect,
                                    bind: Some(tmp),
                                    bind_mut: false,
                                    bind_type: Some(tmp_ty),
                                    unwrap_mode,
                                    resume,
                                })?;
                                self.cur = resume;
                                cond_txt
                            } else {
                                cond_expr.syntax().text().to_string().trim().to_owned()
                            }
                        } else {
                            cond_expr.syntax().text().to_string().trim().to_owned()
                        }
                    } else {
                        cond_expr.syntax().text().to_string().trim().to_owned()
                    }
                } else {
                    "true".to_owned()
                };

                let then_bb = self.new_block();
                let else_bb = self.new_block();
                let join_bb = self.new_block();

                self.finish_with(Terminator::Branch { cond, then_bb, else_bb })?;

                self.cur = then_bb;
                if let Some(then_blk) = if_expr.then_branch() {
                    self.lower_unit_block(&then_blk)?;
                }
                if !block_has_explicit_exit(self.blocks.get(self.cur.0)?) {
                    self.finish_with(Terminator::Goto(join_bb))?;
                }

                self.cur = else_bb;
                if let Some(else_br) = if_expr.else_branch() {
                    match else_br {
                        ast::ElseBranch::Block(b) => {
                            self.lower_unit_block(&b)?;
                        }
                        ast::ElseBranch::IfExpr(nested) => {
                            self.lower_effectful_expr_stmt(&ast::Expr::IfExpr(nested))?;
                        }
                    }
                }
                if !block_has_explicit_exit(self.blocks.get(self.cur.0)?) {
                    self.finish_with(Terminator::Goto(join_bb))?;
                }

                self.cur = join_bb;
            }
            ast::Expr::MatchExpr(match_expr) => {
                // Support `match TcpStream::connect(addr) { Ok(s) => ..., Err(e) => ... }` AND
                // `match x { A => { io(); }, B => { io2(); } }`!
                let scrutinee = if let Some(scrut) = match_expr.expr() {
                    if let Some((effect, unwrap_mode)) = extract_effect_expr(self.source, &scrut) {
                        let tmp = format!("__match_{}", self.suspend_count);
                        let tmp_ty = match unwrap_mode {
                            UnwrapMode::Raw => effect.kind.event_payload_type().to_owned(),
                            UnwrapMode::TryPropagate | UnwrapMode::UnwrapOrPanic | UnwrapMode::UnwrapOrDefault => effect.kind.ok_payload_type().to_owned(),
                        };
                        let resume = self.new_block();
                        let sidx = self.suspend_count;
                        self.suspend_count = sidx.checked_add(1)?;
                        self.finish_with(Terminator::Suspend {
                            suspend_index: sidx,
                            effect,
                            bind: Some(tmp.clone()),
                            bind_mut: false,
                            bind_type: Some(tmp_ty),
                            unwrap_mode,
                            resume,
                        })?;
                        self.cur = resume;
                        tmp
                    } else {
                        scrut.syntax().text().to_string().trim().to_owned()
                    }
                } else {
                    "()".to_owned()
                };

                let match_bb = self.cur;
                let join_bb = self.new_block();
                let mut arms = Vec::new();
                if let Some(arm_list) = match_expr.match_arm_list() {
                    for arm in arm_list.arms() {
                        let pat = arm
                            .pat()
                            .map(|p| p.syntax().text().to_string().trim().to_owned())
                            .unwrap_or_else(|| "_".to_owned());
                        let full_pat = if let Some(guard) = arm.guard() {
                            format!("{pat} {}", guard.syntax().text().to_string().trim())
                        } else {
                            pat
                        };
                        let arm_bb = self.new_block();
                        self.cur = arm_bb;
                        if let Some(body) = arm.expr() {
                            if contains_effect(body.syntax()) {
                                self.lower_effectful_expr_stmt(&body)?;
                            } else if let ast::Expr::ReturnExpr(ret) = &body {
                                let val = ret
                                    .expr()
                                    .map(|e| e.syntax().text().to_string().trim().to_owned())
                                    .unwrap_or_else(|| "()".to_owned());
                                self.finish_with(Terminator::Return(val))?;
                            } else if matches!(body, ast::Expr::BreakExpr(_)) {
                                if let Some(&(_, break_bb)) = self.loop_stack.last() {
                                    self.finish_with(Terminator::Goto(break_bb))?;
                                }
                            } else if matches!(body, ast::Expr::ContinueExpr(_)) {
                                if let Some(&(cont_bb, _)) = self.loop_stack.last() {
                                    self.finish_with(Terminator::Goto(cont_bb))?;
                                }
                            } else {
                                let code = format!("{};", body.syntax().text().to_string().trim());
                                self.push_stmt(PureStmt { code, defined_var: None, is_mut: false, var_type: None })?;
                            }
                        }
                        if !block_has_explicit_exit(self.blocks.get(self.cur.0)?) {
                            self.finish_with(Terminator::Goto(join_bb))?;
                        }
                        arms.push((full_pat, arm_bb));
                    }
                }
                self.blocks.get_mut(match_bb.0)?.term = Terminator::Match { scrutinee, arms };
                self.cur = join_bb;
            }
            ast::Expr::WhileExpr(while_expr) => {
                let cond = while_expr
                    .condition()
                    .map(|c| c.syntax().text().to_string().trim().to_owned())
                    .unwrap_or_else(|| "true".to_owned());
                let header_bb = self.new_block();
                let body_bb = self.new_block();
                let exit_bb = self.new_block();

                self.finish_with(Terminator::Goto(header_bb))?;
                self.cur = header_bb;
                self.finish_with(Terminator::Branch { cond, then_bb: body_bb, else_bb: exit_bb })?;

                self.loop_stack.push((header_bb, exit_bb));
                self.cur = body_bb;
                if let Some(body) = while_expr.loop_body() {
                    self.lower_unit_block(&body)?;
                }
                if !block_has_explicit_exit(self.blocks.get(self.cur.0)?) {
                    self.finish_with(Terminator::Goto(header_bb))?;
                }
                self.loop_stack.pop();

                self.cur = exit_bb;
            }
            ast::Expr::LoopExpr(loop_expr) => {
                let header_bb = self.new_block();
                let exit_bb = self.new_block();

                self.finish_with(Terminator::Goto(header_bb))?;
                self.loop_stack.push((header_bb, exit_bb));
                self.cur = header_bb;
                if let Some(body) = loop_expr.loop_body() {
                    self.lower_unit_block(&body)?;
                }
                if !block_has_explicit_exit(self.blocks.get(self.cur.0)?) {
                    self.finish_with(Terminator::Goto(header_bb))?;
                }
                self.loop_stack.pop();

                self.cur = exit_bb;
            }
            ast::Expr::ForExpr(for_expr) => {
                let pat = for_expr
                    .pat()
                    .map(|p| p.syntax().text().to_string().trim().to_owned())
                    .unwrap_or_else(|| "_item".to_owned());
                let iter_expr = for_expr
                    .iterable()
                    .map(|e| e.syntax().text().to_string().trim().to_owned())
                    .unwrap_or_else(|| "Vec::new()".to_owned());
                let idx = self.iter_counter;
                self.iter_counter = idx.checked_add(1)?;
                let items_var = format!("__for_items_{idx}");
                let item_var = format!("__for_item_{idx}");
                // Only an owned Vec<String> is admitted. Reverse once, then move
                // each element out in source order without a clone or index.
                let items_init = format!("let mut {items_var} = {iter_expr};");
                let reverse = format!("{items_var}.reverse();");
                let loop_cond = format!("let Some({item_var}) = {items_var}.pop()");
                let elem_bind = format!("let {pat} = {item_var};");

                self.push_stmt(PureStmt {
                    code: items_init,
                    defined_var: Some(items_var),
                    is_mut: true,
                    var_type: Some("Vec<String>".to_owned()),
                })?;
                self.push_stmt(PureStmt {
                    code: reverse,
                    defined_var: None,
                    is_mut: false,
                    var_type: None,
                })?;

                let header_bb = self.new_block();
                let body_bb = self.new_block();
                let exit_bb = self.new_block();

                self.finish_with(Terminator::Goto(header_bb))?;
                self.cur = header_bb;
                self.finish_with(Terminator::Branch {
                    cond: loop_cond,
                    then_bb: body_bb,
                    else_bb: exit_bb,
                })?;

                self.loop_stack.push((header_bb, exit_bb));
                self.cur = body_bb;
                let simple_pat = extract_simple_ident(&pat);
                self.push_stmt(PureStmt {
                    code: elem_bind,
                    defined_var: simple_pat,
                    is_mut: false,
                    var_type: Some("String".to_owned()),
                })?;
                if let Some(body) = for_expr.loop_body() {
                    self.lower_unit_block(&body)?;
                }
                if !block_has_explicit_exit(self.blocks.get(self.cur.0)?) {
                    self.finish_with(Terminator::Goto(header_bb))?;
                }
                self.loop_stack.pop();

                self.cur = exit_bb;
            }
            ast::Expr::BlockExpr(blk) => {
                self.lower_unit_block(blk)?;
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
            | ast::Expr::AwaitExpr(_)
            | ast::Expr::CallExpr(_)
            | ast::Expr::FieldExpr(_)
            | ast::Expr::IndexExpr(_)
            | ast::Expr::MethodCallExpr(_)
            | ast::Expr::TryExpr(_)
            | ast::Expr::ArrayExpr(_)
            | ast::Expr::AsmExpr(_)
            | ast::Expr::FormatArgsExpr(_)
            | ast::Expr::Literal(_)
            | ast::Expr::MacroExpr(_)
            | ast::Expr::OffsetOfExpr(_)
            | ast::Expr::ParenExpr(_)
            | ast::Expr::PathExpr(_)
            | ast::Expr::RecordExpr(_)
            | ast::Expr::TupleExpr(_)
            | ast::Expr::UnderscoreExpr(_)
            | ast::Expr::IncludeBytesExpr(_)
            | ast::Expr::CfgPredExpr(_)
            | ast::Expr::UnsafeBinderCastExpr(_) => {
                // Sub-expression hoist any nested effect inside an expression statement (e.g. `foo(fs::read_to_string(p)?)`).
                if let Some((inner_range, effect, unwrap_mode)) = find_nested_effect(self.source, expr) {
                    let tmp = format!("__eff_{}", self.suspend_count);
                    let tmp_ty = match unwrap_mode {
                        UnwrapMode::Raw => effect.kind.event_payload_type().to_owned(),
                        UnwrapMode::TryPropagate | UnwrapMode::UnwrapOrPanic | UnwrapMode::UnwrapOrDefault => effect.kind.ok_payload_type().to_owned(),
                    };
                    let mut spliced = splice_effect(expr.syntax(), inner_range, &tmp)?;
                    spliced.push(';');

                    let resume = self.new_block();
                    let sidx = self.suspend_count;
                    self.suspend_count = sidx.checked_add(1)?;
                    self.finish_with(Terminator::Suspend {
                        suspend_index: sidx,
                        effect,
                        bind: Some(tmp),
                        bind_mut: false,
                        bind_type: Some(tmp_ty),
                        unwrap_mode,
                        resume,
                    })?;
                    self.cur = resume;
                    self.push_stmt(PureStmt { code: spliced, defined_var: None, is_mut: false, var_type: None })?;
                } else {
                    let code = format!("{};", expr.syntax().text().to_string().trim());
                    self.push_stmt(PureStmt { code, defined_var: None, is_mut: false, var_type: None })?;
                }
            }
        }
        Some(())
    }

    fn lower_tail_expr(&mut self, tail: &ast::Expr) -> Option<Option<String>> {
        if let Some((effect, unwrap_mode)) = extract_effect_expr(self.source, tail) {
            let tmp = format!("__tail_{}", self.suspend_count);
            let ty = match unwrap_mode {
                UnwrapMode::Raw => effect.kind.event_payload_type().to_owned(),
                UnwrapMode::TryPropagate | UnwrapMode::UnwrapOrPanic | UnwrapMode::UnwrapOrDefault => effect.kind.ok_payload_type().to_owned(),
            };
            let resume = self.new_block();
            let sidx = self.suspend_count;
            self.suspend_count = sidx.checked_add(1)?;
            self.finish_with(Terminator::Suspend {
                suspend_index: sidx,
                effect,
                bind: Some(tmp.clone()),
                bind_mut: false,
                bind_type: Some(ty),
                unwrap_mode,
                resume,
            })?;
            self.cur = resume;
            return Some(Some(tmp));
        }
        if matches!(
            tail,
            ast::Expr::IfExpr(_)
                | ast::Expr::WhileExpr(_)
                | ast::Expr::LoopExpr(_)
                | ast::Expr::ForExpr(_)
                | ast::Expr::MatchExpr(_)
        ) && contains_effect(tail.syntax())
        {
            self.lower_effectful_expr_stmt(tail)?;
            return Some(None);
        }
        Some(Some(tail.syntax().text().to_string().trim().to_owned()))
    }
}

fn splice_effect(node: &syntax::SyntaxNode, range: syntax::TextRange, tmp: &str) -> Option<String> {
    let base = usize::from(node.text_range().start());
    let start = usize::from(range.start()).checked_sub(base)?;
    let end = usize::from(range.end()).checked_sub(base)?;
    let text = node.text().to_string();
    Some(format!("{}{}{}", text.get(..start)?, tmp, text.get(end..)?))
}

fn block_has_explicit_exit(bb: &BasicBlock) -> bool {
    !matches!(bb.term, Terminator::Open)
}

fn detect_mutations_in_code(code: &str, mut_vars: &mut BTreeSet<String>) -> Option<()> {
    if !crate::source_fits(code) {
        return None;
    }
    let lex = LexedStr::new(Edition::CURRENT, code);
    let mut tokens = (0..lex.len()).filter(|&i| !lex.kind(i).is_trivia());
    let (mut before, mut prev) = ("", "");
    while let Some(i) = tokens.next() {
        let ident = lex.text(i);
        if lex.kind(i) == SyntaxKind::IDENT && prev != "." && prev != "let" {
            let mut lookahead = tokens.clone().map(|j| lex.text(j));
            let next = lookahead.next().unwrap_or("");
            let second = lookahead.next().unwrap_or("");
            let assigned = (next == "=" && !matches!(second, "=" | ">"))
                || (matches!(next, "+" | "-" | "*" | "/" | "%" | "|" | "&" | "^") && second == "=")
                || (matches!(next, "<" | ">") && second == next && lookahead.next() == Some("="));
            let mutated = next == "." && matches!(second,
                "push" | "push_str" | "insert" | "remove" | "clear" | "extend" | "sort"
                | "sort_by" | "sort_by_key" | "sort_unstable" | "sort_unstable_by"
                | "sort_unstable_by_key" | "get_mut" | "poll" | "next" | "gen" | "gen_range"
                | "gen_bool" | "gen_ratio")
                && lookahead.next() == Some("(");
            if assigned || mutated || (prev == "mut" && matches!(before, "&" | "let")) {
                mut_vars.insert(ident.to_owned());
            }
        }
        before = prev;
        prev = ident;
    }
    Some(())
}

pub(super) fn lower_fn_to_cfg(
    source: &LineIndex,
    func: &ast::Fn,
    body: &ast::BlockExpr,
    fn_sigs: &BTreeMap<String, ast::Type>,
    name_prefix: Option<&str>,
) -> Option<SmCfg> {
    let fn_name = func.name()?.text().to_string();
    let pascal_name = match name_prefix {
        Some(pfx) if !pfx.is_empty() => format!("{}{}", to_pascal_case(pfx), to_pascal_case(&fn_name)),
        None | Some(_) => to_pascal_case(&fn_name),
    };
    let is_pub = func.visibility().is_some();
    let is_async = func.async_token().is_some();

    let mut params = Vec::new();
    let mut builder = CfgBuilder::new(source, fn_sigs);
    if let Some(plist) = func.param_list() {
        for param in plist.params() {
            let pname = param
                .pat()
                .map(|p| p.syntax().text().to_string().trim().to_owned())
                .unwrap_or_else(|| "arg".to_owned());
            let is_mut = pname.starts_with("mut ");
            let pty_raw = param
                .ty()
                .map(|t| t.syntax().text().to_string().trim().to_owned())
                .unwrap_or_else(|| "String".to_owned());
            let owned_ty = own_param_type(&pty_raw);
            if let Some(ident) = extract_simple_ident(&pname) {
                if is_mut {
                    builder.mut_vars.insert(ident.clone());
                }
                builder.local_types.insert(ident.clone(), owned_ty.clone());
                params.push((ident, owned_ty));
            }
        }
    }

    let return_type = func
        .ret_type()
        .and_then(|r| r.ty())
        .map(|t| t.syntax().text().to_string().trim().to_owned())
        .unwrap_or_else(|| "()".to_owned());
    let returns_result = return_type.starts_with("Result<") || return_type.starts_with("core::result::Result<");

    // A body with no tail value returns `()` only for a function of `()`. For any other return
    // type the end stays `Open`: unreached (past a `return`) it is never emitted, and reached it is
    // refused by name ([`SmRefusal`]); never an invented `Ok(())`.
    match builder.lower_block(body)? {
        Some(tail) => builder.finish_with(Terminator::Return(tail))?,
        None if return_type == "()" => builder.finish_with(Terminator::Return("()".to_owned()))?,
        None => {}
    }

    // Also scan terminator expressions for mutations (e.g. `poll.poll(&mut events, ...)`).
    let mut extra_muts = BTreeSet::new();
    for bb in &builder.blocks {
        match &bb.term {
            Terminator::Branch { cond, .. } => detect_mutations_in_code(cond, &mut extra_muts)?,
            Terminator::Match { scrutinee, .. } => detect_mutations_in_code(scrutinee, &mut extra_muts)?,
            Terminator::Suspend { effect, .. } => {
                for a in &effect.args {
                    detect_mutations_in_code(a, &mut extra_muts)?;
                }
            }
            Terminator::Return(r) => detect_mutations_in_code(r, &mut extra_muts)?,
            Terminator::Goto(_) | Terminator::Open => {}
        }
    }
    builder.mut_vars.extend(extra_muts);

    Some(SmCfg {
        fn_name,
        pascal_name,
        is_pub,
        is_async,
        params,
        return_type,
        returns_result,
        entry: BlockId(0),
        blocks: builder.blocks,
        local_types: builder.local_types,
        mut_vars: builder.mut_vars,
        suspend_count: builder.suspend_count,
    })
}

fn own_param_type(ty: &str) -> String {
    let t = ty.trim();
    if t == "&str" || t == "&Path" || t == "&std::path::Path" || t == "&PathBuf" {
        return "String".to_owned();
    }
    if t == "&[u8]" {
        return "Vec<u8>".to_owned();
    }
    // Strip optional leading `&`, lifetime `'a`, and `mut `.
    if let Some(after_amp) = t.strip_prefix('&') {
        let mut inner = after_amp.trim_start();
        if let Some(after_tick) = inner.strip_prefix('\'') {
            inner = after_tick.trim_start_matches(|c: char| c.is_ascii_alphanumeric() || c == '_').trim_start();
        }
        if let Some(after_mut) = inner.strip_prefix("mut ") {
            inner = after_mut.trim_start();
        }
        if inner == "str" || inner == "Path" || inner == "std::path::Path" {
            return "String".to_owned();
        }
        if let Some(arr_or_slice) = inner.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
            if arr_or_slice.contains(';') {
                // Fixed-size array `&[u8; 16]` -> owned `[u8; 16]`.
                return format!("[{arr_or_slice}]");
            }
            return format!("Vec<{arr_or_slice}>");
        }
        if inner.starts_with("dyn ") {
            // Keep trait-object references as `'static` (or original) rather than emitting invalid bare `dyn T`.
            return t.to_owned();
        }
        return inner.to_owned();
    }
    t.to_owned()
}

/// Infer local variable type from RHS syntax, intra-file function signatures, constructors,
/// typed `vec![elem; len]`, and `Result`/`Option` unwraps!
fn infer_expr_type(
    expr: &ast::Expr,
    env: &BTreeMap<String, String>,
    fn_sigs: &BTreeMap<String, ast::Type>,
) -> Option<String> {
    let txt = expr.syntax().text().to_string();
    let t = txt.trim();

    if t == "true"
        || t == "false"
        || t.ends_with(".is_empty()")
        || t.ends_with(".is_ok()")
        || t.ends_with(".is_some()")
    {
        return Some("bool".to_owned());
    }
    if let Some(ty) = env.get(t) {
        return Some(ty.clone());
    }
    let method = match ast::MethodCallExpr::cast(expr.syntax().clone()) {
        Some(call) => Some(call.name_ref()?.text().to_string()),
        None => None,
    };
    if method.as_deref() == Some("len") {
        return Some("usize".to_owned());
    }
    if t.starts_with("PathBuf::") || method.as_deref() == Some("join") {
        return Some("PathBuf".to_owned());
    }
    // WriteFile relies on this fact to format text. The receiver of a chain
    // can be a string even when its result is bytes (e.g. "x".as_bytes()).
    if matches!(expr, ast::Expr::Literal(lit)
        if lit.syntax().first_token().is_some_and(|tok| tok.kind() == SyntaxKind::STRING))
        || (matches!(expr, ast::Expr::MacroExpr(_)) && t.starts_with("format!"))
        || method.as_deref() == Some("to_string")
    {
        return Some("String".to_owned());
    }
    if t.starts_with("vec![") {
        let lex = LexedStr::new(Edition::CURRENT, t);
        let mut after_as = false;
        let mut element = None;
        let mut depth = 0usize;
        for i in 0..lex.len() {
            if lex.kind(i).is_trivia() {
                continue;
            }
            let token = lex.text(i);
            if matches!(token, "[" | "(" | "{") {
                depth = depth.checked_add(1)?;
            } else if matches!(token, "]" | ")" | "}") {
                depth = depth.checked_sub(1)?;
            }
            if depth == 1 && token == ";" {
                break;
            }
            if after_as && matches!(token, "u8" | "u32" | "u64" | "usize" | "i32" | "bool") {
                element = Some(token);
            }
            after_as = depth == 1 && token == "as";
            if element.is_some() {
                continue;
            }
            if lex.kind(i) == SyntaxKind::INT_NUMBER {
                for suffix in ["u8", "u32", "u64", "usize", "i32"] {
                    if token.ends_with(suffix) {
                        element = Some(suffix);
                        break;
                    }
                }
            } else if matches!(token, "false" | "true") {
                element = Some("bool");
            }
        }
        return Some(format!("Vec<{}>", element.unwrap_or("String")));
    }
    if t.starts_with("Vec::") {
        return Some("Vec<u8>".to_owned());
    }
    let prefixed_literal = matches!(expr, ast::Expr::PrefixExpr(prefix)
        if matches!(prefix.expr(), Some(ast::Expr::Literal(_))));
    if prefixed_literal || matches!(expr, ast::Expr::Literal(_) | ast::Expr::CastExpr(_)) {
        for suffix in ["usize", "u64", "u32", "i32"] {
            if t.ends_with(suffix) {
                return Some(suffix.to_owned());
            }
        }
        if t.chars().all(|c| c.is_ascii_digit() || c == '_') && !t.is_empty() {
            return Some("usize".to_owned());
        }
    }

    // Check intra-file function calls: `foo(...)`, `foo(...)?`, `foo(...).unwrap_or_else(...)`!
    let unwraps = matches!(expr, ast::Expr::TryExpr(inner) if matches!(inner.expr(), Some(ast::Expr::CallExpr(_))))
        || matches!(expr, ast::Expr::MethodCallExpr(call)
            if matches!(method.as_deref(), Some("unwrap" | "expect" | "unwrap_or_else" | "unwrap_or_default"))
                && matches!(call.receiver(), Some(ast::Expr::CallExpr(_))));
    if !unwraps && !matches!(expr, ast::Expr::CallExpr(_)) {
        return None;
    }
    if let Some(callee) = t.split('(').next() {
        let callee = callee.trim();
        let is_clean_path = !callee.is_empty()
            && callee
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == ':');
        // Type constructor `Poll::new(...)`, `Events::with_capacity(...)`, `Duration::from_millis(...)`!
        if is_clean_path {
            if let Some((ty_name, ctor)) = callee.rsplit_once("::") {
                if matches!(
                    ctor,
                    "new" | "with_capacity" | "default" | "from" | "from_millis" | "from_secs" | "from_nanos"
                ) && ty_name
                    .rsplit("::")
                    .next()
                    .is_some_and(|s| s.chars().next().is_some_and(|c| c.is_ascii_uppercase()))
                {
                    return Some(ty_name.to_owned());
                }
            }
            // Local function call return type from `fn_sigs`!
            let fn_leaf = callee.rsplit("::").next().unwrap_or(callee);
            if let Some(sig_ret) = fn_sigs.get(fn_leaf) {
                if unwraps {
                    return unwrap_result_or_option(sig_ret);
                }
                return Some(sig_ret.syntax().text().to_string());
            }
        }
    }

    None
}

// Commas and angle brackets inside comments, const arguments or function
// pointers do not delimit the payload. Use the original parsed argument.
fn unwrap_result_or_option(ty: &ast::Type) -> Option<String> {
    let ast::Type::PathType(output) = ty else { return None };
    let path = output.path()?;
    let segment = path.segment()?;
    let name = segment.name_ref()?.text().to_string();
    let owner = path.qualifier().map(|p| crate::analyze::compact_path(p.syntax()));
    let owner = owner.as_deref().map(|p| p.strip_prefix("::").unwrap_or(p));
    if !matches!((owner, name.as_str()),
        (None | Some("core::result" | "std::result"), "Result")
        | (None | Some("core::option" | "std::option"), "Option"))
    {
        return None;
    }
    let args = segment.generic_arg_list()?;
    let ast::GenericArg::TypeArg(arg) = args.generic_args().next()? else { return None };
    Some(arg.ty()?.syntax().text().to_string())
}

#[test]
fn signature_payload_ignores_punctuation_in_trivia_and_nested_types() {
    let source = "fn make() -> ::core::result::Result</* , > */ (fn() -> u8, u16), String> { loop {} }";
    let parsed = syntax::SourceFile::parse(source, Edition::CURRENT);
    let file = syntax::SourceFile::cast(parsed.syntax_node()).expect("file");
    let signatures = super::collect_file_fn_signatures(&file);
    let ty = signatures.get("make").expect("make");
    assert_eq!(unwrap_result_or_option(ty).as_deref(), Some("(fn() -> u8, u16)"));
}
