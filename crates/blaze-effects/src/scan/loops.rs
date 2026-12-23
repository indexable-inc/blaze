//! Iterative Tarjan decomposition. Removing one proved header per component
//! exposes precisely the cycles that can run forever without visiting it.
#![blaze::sans_io]

use blaze_air::{AirBodyView, Span, StmtKind, air_stmt_succs};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith};

use super::air::LocalSummary;
use super::{EffectFacts, Exit, Reachable, Step, append, idx, termination};
use crate::guard;

#[blaze::linear]
pub(super) struct Graph {
    pub(super) succs: Vec<Vec<usize>>,
    pub(super) preds: Vec<Vec<usize>>,
}

impl DropWith<Alloc<'_>> for Graph {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.succs.drop_with_alloc_elems(alloc);
        self.preds.drop_with_alloc_elems(alloc);
    }
}

impl Graph {
    fn edge<N, E>(&mut self, from: usize, to: usize) -> Result<(), Exit<N, E>>
    using alloc: Alloc<'_> {
        append(self.succs.get_mut(from).ok_or(Exit::LIMIT)?, to)?;
        append(self.preds.get_mut(to).ok_or(Exit::LIMIT)?, from)
    }

    fn populate<F: EffectFacts>(&mut self, body: AirBodyView<'_>, cfg: &Reachable) -> Step<(), F>
    using alloc: Alloc<'_> {
        let n = body.blocks.len();
        if self.succs.try_reserve(n).is_err() || self.preds.try_reserve(n).is_err() {
            return Err(Exit::LIMIT);
        }
        for _ in 0..n {
            self.succs.push(Vec::new());
            self.preds.push(Vec::new());
        }
        for (b, block) in body.blocks.iter().enumerate() {
            if !*cfg.reachable.get(b).ok_or(Exit::LIMIT)? {
                continue;
            }
            let rows = body.statements.get(block.stmts.range()).ok_or(Exit::LIMIT)?;
            if let Some(chosen) = *cfg.selected.get(b).ok_or(Exit::LIMIT)? {
                self.edge(b, chosen.index())?;
            } else {
                let term = rows.last().ok_or(Exit::LIMIT)?.kind;
                let mut status: Step<(), F> = Ok(());
                air_stmt_succs(body.cases, term, |id, _| {
                    if status.is_ok() {
                        status = self.edge(b, idx(id));
                    }
                });
                status?;
            }
            for row in rows {
                if let StmtKind::Defer(to) = row.kind {
                    self.edge(b, to.index())?;
                }
            }
        }
        Ok(())
    }

    // Keep original incoming edges even after peeling a parent header. Block
    // zero also has an implicit entry from outside the function.
    fn header(&self, body: AirBodyView<'_>, members: &[usize], inside: &[bool]) -> Option<usize> {
        let mut header = None;
        for &b in members {
            if b == 0 || self.preds.get(b)?.iter().any(|&p| inside.get(p) != Some(&true)) {
                if header.replace(b).is_some() {
                    return None;
                }
            }
            let rows = body.statements.get(body.blocks.get(b)?.stmts.range())?;
            for row in rows {
                if let StmtKind::Defer(to) = row.kind {
                    if *inside.get(to.index())? {
                        return None;
                    }
                }
            }
        }
        header
    }
}

#[derive(Clone, Copy)]
enum Visit {
    Fresh,
    Active { index: usize, low: usize },
    Done,
}

pub(super) fn unproved_cycle<F: EffectFacts>(
    body: AirBodyView<'_>,
    facts: &F,
    cfg: &Reachable,
    safe: &mut [bool],
    summary: &[LocalSummary],
) -> Step<Option<Span>, F> using alloc: Alloc<'_> {
    let n = body.blocks.len();
    if n == 0 || facts.has_termination_measure() {
        return Ok(None);
    }
    let mut graph = guard(Graph { succs: Vec::new(), preds: Vec::new() }, alloc);
    graph.populate::<F>(body, cfg)?;
    let Ok(visits) = Vec::try_from_elem(Visit::Fresh, n) else { return Err(Exit::LIMIT) };
    let mut visits = guard(visits, alloc);
    let Ok(inside) = Vec::try_from_elem(false, n) else { return Err(Exit::LIMIT) };
    let mut inside = guard(inside, alloc);
    let mut incoming = guard(Vec::new(), alloc);
    let mut active = guard(Vec::<usize>::new(), alloc);
    let mut dfs = guard(Vec::<(usize, usize)>::new(), alloc);
    let mut roots = guard(Vec::new(), alloc);
    let mut nested = guard(Vec::new(), alloc);
    append(&mut nested, 0usize)?;
    // Components are disjoint in each round. Bound repeated visits to a
    // nested component, leaving any deeper cycle unproved.
    const MAX_LOOP_DEPTH: usize = 32;
    let mut depth = 0usize;
    while !nested.is_empty() {
        core::mem::swap(&mut roots, &mut nested);
        for &root in roots.iter() {
            *visits.get_mut(root).ok_or(Exit::LIMIT)? = Visit::Fresh;
        }
        while let Some(root) = roots.pop() {
            if matches!(visits.get(root), Some(Visit::Fresh)) {
                append(&mut dfs, (root, 0))?;
            }
            while let Some((block, cursor)) = dfs.last_mut() {
                let b = *block;
                let visit = visits.get_mut(b).ok_or(Exit::LIMIT)?;
                if matches!(visit, Visit::Fresh) {
                    // Live discovery order is stack order. Popped indices can
                    // be reused because no live low-link points into that suffix.
                    let index = active.len();
                    *visit = Visit::Active { index, low: index };
                    append(&mut active, b)?;
                }
                let edges = graph.succs.get(b).ok_or(Exit::LIMIT)?;
                if let Some(&to) = edges.get(*cursor) {
                    *cursor = cursor.checked_add(1).ok_or(Exit::LIMIT)?;
                    match *visits.get(to).ok_or(Exit::LIMIT)? {
                        Visit::Fresh => append(&mut dfs, (to, 0))?,
                        Visit::Active { index, .. } => {
                            let Visit::Active { low, .. } = visits.get_mut(b).ok_or(Exit::LIMIT)?
                                else { return Err(Exit::LIMIT) };
                            *low = (*low).min(index);
                        }
                        Visit::Done => {}
                    }
                    continue;
                }
                dfs.pop().ok_or(Exit::LIMIT)?;
                let Visit::Active { index, low } = *visits.get(b).ok_or(Exit::LIMIT)?
                    else { return Err(Exit::LIMIT) };
                if low != index {
                    let &(parent, _) = dfs.last().ok_or(Exit::LIMIT)?;
                    let Visit::Active { low: parent_low, .. } = visits.get_mut(parent).ok_or(Exit::LIMIT)?
                        else { return Err(Exit::LIMIT) };
                    *parent_low = (*parent_low).min(low);
                    continue;
                }
                let members = active.get(index..).ok_or(Exit::LIMIT)?;
                for &m in members {
                    *visits.get_mut(m).ok_or(Exit::LIMIT)? = Visit::Done;
                    *inside.get_mut(m).ok_or(Exit::LIMIT)? = true;
                }
                if members.len() > 1 || edges.contains(&b) {
                    let header = graph.header(body, members, &inside);
                    let h = header.unwrap_or(b);
                    if incoming.is_empty() {
                        if incoming.try_reserve(n).is_err() {
                            return Err(Exit::LIMIT);
                        }
                        for _ in 0..n {
                            incoming.push([false; 2]);
                        }
                    }
                    if depth == MAX_LOOP_DEPTH || header.is_none()
                        || !termination::bounded(
                            body, facts, h, members, &inside, &graph, &mut incoming, safe, summary,
                        )?
                    {
                        let block = body.blocks.get(h).ok_or(Exit::LIMIT)?;
                        let rows = body.statements.get(block.stmts.range()).ok_or(Exit::LIMIT)?;
                        return Ok(Some(rows.first().ok_or(Exit::LIMIT)?.span));
                    }
                    for &m in members {
                        if m != h {
                            append(&mut nested, m)?;
                        }
                    }
                }
                for &m in members {
                    *inside.get_mut(m).ok_or(Exit::LIMIT)? = false;
                }
                active.truncate(index);
            }
        }
        depth = depth.checked_add(1).ok_or(Exit::LIMIT)?;
    }
    Ok(None)
}
