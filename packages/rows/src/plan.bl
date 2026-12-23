//! Assign conjuncts in written order, carrying constraints across calls to where.
use crate::code::{self, Code, Kind, LIMIT, NONE, eq};
use crate::query::{Checks, Source};
use core::marker::PhantomData;

pub trait Program {
    type Words;
    const TEXT: &'static str;
}
#[rustc_intrinsic]
fn blaze_code_run<F, P: Program, A, R>(f: &F, args: A) -> R;

#[derive(Clone, Copy)]
pub enum Field {
    Entry(usize),
    Path,
    Size,
    Row,
}

pub const ENTRY: u8 = 0;
pub const SIZE: u8 = 1;
pub const ROW: u8 = 2;
const ALLOC: u16 = 2;
const QUIET: u16 = ALLOC | 1 | (1 << 3) | (1 << 7);

#[derive(Clone, Copy)]
pub struct History {
    latest: u8,
    barrier: u16,
    pub prune: bool,
    pub path: bool,
}
pub const START: History = History { latest: ENTRY, barrier: 0, prune: true, path: false };

#[derive(Clone, Copy)]
struct Part {
    id: usize,
    stage: u8,
    effects: u16,
    reason: u16,
    path: bool,
}
const EMPTY: Part = Part { id: NONE, stage: ENTRY, effects: 0, reason: 0, path: false };

struct Plan {
    parts: [Part; LIMIT],
    count: usize,
    history: History,
    original: bool,
}

const fn column(c: &Code, id: usize) -> Option<usize> {
    let n = c.node(id);
    if let Kind::Field(_, i) = n.kind {
        if let Kind::Arg(0) = c.node(n.first).kind {
            return Some(i);
        }
    }
    None
}

const fn inspect(c: &Code, fields: &[Field], id: usize, p: &mut Part) {
    let n = c.node(id);
    p.effects |= n.effects;
    if let Some(i) = column(c, id) {
        let stage = if i >= fields.len() {
            ROW
        } else {
            match fields[i] {
                Field::Entry(_) => ENTRY,
                Field::Path => {
                    p.path = true;
                    ENTRY
                }
                Field::Size => SIZE,
                Field::Row => ROW,
            }
        };
        if stage > p.stage {
            p.stage = stage
        }
        return;
    }
    if let Kind::Arg(_) = n.kind {
        p.stage = ROW
    }
    let mut child = n.first;
    while child != NONE {
        inspect(c, fields, child, p);
        child = c.node(child).next;
    }
}

impl Plan {
    const fn make(c: &Code, fields: &[Field], history: History) -> Self {
        let mut plan = Self { parts: [EMPTY; LIMIT], count: 0, history, original: false };
        let mut i = 0;
        while i < c.len() {
            if let Kind::Opaque(_) = c.node(i).kind {
                plan.original = true
            }
            i += 1;
        }
        plan.split(c, fields, c.root);
        plan
    }

    const fn split(&mut self, c: &Code, fields: &[Field], id: usize) {
        let n = c.node(id);
        if !self.original && matches!(n.kind, Kind::And) {
            self.split(c, fields, n.first);
            self.split(c, fields, c.node(n.first).next);
            return;
        }
        let mut p = Part { id, ..EMPTY };
        inspect(c, fields, id, &mut p);
        if fields.is_empty() {
            p.stage = ROW;
        }
        self.place(p);
    }

    const fn place(&mut self, mut p: Part) {
        let h = &mut self.history;
        let barrier = p.effects & !QUIET;
        if self.original || barrier != 0 || h.barrier != 0 {
            p.stage = ROW;
            p.reason = if barrier != 0 { barrier } else { h.barrier };
        } else if p.stage < h.latest && p.effects & !ALLOC != 0 {
            p.stage = h.latest;
            p.reason = p.effects & !ALLOC;
        }
        if p.stage > h.latest {
            h.latest = p.stage
        }
        h.barrier |= barrier;
        h.path |= p.path && p.stage != ROW;
        if self.original || (p.stage == ROW && p.effects & !ALLOC != 0) {
            h.prune = false
        }
        self.parts[self.count] = p;
        self.count += 1;
    }

    const fn emit(&self, c: &Code, fields: &[Field], stage: u8) -> Text {
        let mut out = Text { bytes: [0; 16384], len: 0 };
        out.push(match stage {
            ENTRY => "(code 2 2 ",
            SIZE => "(code 2 3 ",
            ROW => "(code 2 1 ",
            _ => panic!("rows_bad_stage"),
        });
        let mut i = 0;
        let mut close = 0;
        while !self.original && i < self.count {
            let p = self.parts[i];
            if p.stage == stage {
                out.push("(and ");
                out.expr(c, fields, p.id, stage);
                out.push(" ");
                close += 1;
            }
            i += 1;
        }
        out.push("(bool true)");
        while close > 0 {
            out.push(")");
            close -= 1;
        }
        out.push(")");
        out
    }
}

struct Text {
    bytes: [u8; 16384],
    len: usize,
}
impl Text {
    const fn byte(&mut self, b: u8) {
        assert!(self.len < self.bytes.len(), "rows_program_too_long");
        self.bytes[self.len] = b;
        self.len += 1;
    }
    const fn push(&mut self, s: &str) {
        self.span(s, 0, s.len());
    }
    const fn span(&mut self, s: &str, mut i: usize, end: usize) {
        while i < end {
            self.byte(s.as_bytes()[i]);
            i += 1;
        }
    }
    const fn number(&mut self, n: usize) {
        if n >= 10 {
            self.number(n / 10);
        }
        self.byte(b'0' + (n % 10) as u8);
    }
    const fn expr(&mut self, c: &Code, fields: &[Field], id: usize, stage: u8) {
        let n = c.node(id);
        if stage == ROW {
            return self.span(c.text, n.start, n.end);
        }
        if let Some(i) = column(c, id) {
            match fields[i] {
                Field::Entry(index) => {
                    let Kind::Field(name, _) = n.kind else { panic!("rows_bad_field") };
                    self.push("(field (arg 0) \"");
                    self.push(name);
                    self.push("\" ");
                    self.number(index);
                    self.push(")");
                }
                Field::Path => self.push("(arg 1)"),
                Field::Size => self.push("(arg 2)"),
                Field::Row => panic!("rows_unavailable_field"),
            }
            return;
        }
        let mut pos = n.start;
        let mut child = n.first;
        while child != NONE {
            let inner = c.node(child);
            self.span(c.text, pos, inner.start);
            self.expr(c, fields, child, stage);
            pos = inner.end;
            child = inner.next;
        }
        self.span(c.text, pos, n.end);
    }
    const fn text(&'static self) -> &'static str {
        match core::str::from_utf8(self.bytes.split_at(self.len).0) {
            Ok(s) => s,
            Err(_) => panic!("rows_invalid_utf8"),
        }
    }
}

pub struct Predicate<S, P, F, const STAGE: u8>(PhantomData<(S, P, F)>);
impl<S: Source, P: Checks<S>, F, const STAGE: u8> Predicate<S, P, F, STAGE> {
    const CODE: Code = code::of::<F>();
    const PLAN: Plan = Plan::make(&Self::CODE, S::FIELDS, P::HISTORY);
    const BODY: Text = Self::PLAN.emit(&Self::CODE, S::FIELDS, STAGE);
    const ORIGINAL: bool = Self::PLAN.original;
    pub const HISTORY: History = Self::PLAN.history;
    pub fn run<A>(f: &F, args: A) -> bool {
        blaze_code_run::<F, Self, A, bool>(f, args)
    }
    pub fn row(f: &F, row: &S::Row) -> bool
    where
        F: Fn(&S::Row) -> bool,
    {
        if Self::ORIGINAL { f(row) } else { Self::run(f, (row,)) }
    }
    pub fn explain(out: &mut String, stage: u8) {
        let plan = &Self::PLAN;
        for p in &plan.parts[..plan.count] {
            if p.stage != stage {
                continue;
            }
            out.push_str(if stage == ROW || p.reason != 0 { "\ncheck " } else { "\nkeep " });
            out.push_str(&crate::explain::expression(&Self::CODE, p.id));
            if S::STAT && (stage == ROW || p.reason != 0) {
                out.push_str(" after size")
            }
            if p.reason != 0 {
                out.push_str(if p.effects & p.reason == 0 {
                    ": an earlier check may "
                } else {
                    ": it may "
                });
                if p.reason & 16 != 0 {
                    out.push_str("do io")
                } else {
                    let reason = code::EFFECTS[p.reason.trailing_zeros() as usize];
                    out.push_str(match reason {
                        "state" => "change state",
                        "positions" => "observe positions",
                        "unbounded" => "run without a bound",
                        word => word,
                    });
                }
            } else if plan.original {
                out.push_str(": opaque closure")
            } else if stage == ROW {
                out.push_str(": needs the row")
            }
        }
    }
}
impl<S: Source, P: Checks<S>, F, const STAGE: u8> Program for Predicate<S, P, F, STAGE> {
    type Words = ();
    const TEXT: &'static str = Self::BODY.text();
}

pub struct Key<F>(PhantomData<F>);
impl<F> Key<F> {
    pub const CODE: Code = code::of::<F>();
    pub const COLUMN: Option<usize> = {
        let c = &Self::CODE;
        let n = c.node(c.root);
        if let Kind::Call(path) = n.kind {
            // `column` takes only our own fields, so this is the clone of a type that we know.
            if eq(path, "core::clone::Clone::clone") {
                column(c, n.first)
            } else {
                None
            }
        } else {
            column(c, c.root)
        }
    };
    pub const DESC: Option<usize> = {
        let c = &Self::CODE;
        let n = c.node(c.root);
        if let Kind::Call(path) = n.kind {
            if (eq(path, "core::ops::arith::Neg::neg") || eq(path, "core::ops::Neg::neg"))
                && n.effects & !ALLOC == 0
            {
                column(c, n.first)
            } else {
                None
            }
        } else {
            None
        }
    };
}

#[cfg(test)]
mod tests {
    use super::*;

    const FIELDS: &[Field] = &[Field::Entry(0), Field::Path, Field::Size, Field::Entry(1)];

    #[test]
    fn preserve_call_identity_when_projecting_arguments() {
        const C: Code = code::parse(
            r#"(code 2 1 (and (call 0 "larger" (panic) (field (arg 0) "size" 2) (capture 0 8 ref "u64")) (call 1 "check" (alloc) (field (arg 0) "path" 1) (field (arg 0) "is_dir" 3))))"#,
        );
        const P: Plan = Plan::make(&C, FIELDS, START);
        const EARLY: Text = P.emit(&C, FIELDS, ENTRY);
        const LATE: Text = P.emit(&C, FIELDS, SIZE);
        assert!(
            EARLY.text().contains(r#"(call 1 "check" (alloc) (arg 1) (field (arg 0) "is_dir" 1))"#)
        );
        assert!(
            LATE.text().contains(r#"(call 0 "larger" (panic) (arg 2) (capture 0 8 ref "u64"))"#)
        );
        assert!(P.history.path && P.history.prune);
    }

    #[test]
    fn every_effect_pair_obeys_both_sides_of_the_rule() {
        let mut effects = [0u16; 10];
        for i in 0..9 {
            effects[i + 1] = 1 << i;
        }
        for before in effects {
            for after in effects {
                let mut p =
                    Plan { parts: [EMPTY; LIMIT], count: 0, history: START, original: false };
                p.place(Part { stage: SIZE, effects: before, ..EMPTY });
                p.place(Part { stage: ENTRY, effects: after, ..EMPTY });
                let moves = matches!(before, 0 | 1 | 2 | 8 | 128) && matches!(after, 0 | 2);
                assert_eq!(p.parts[1].stage == ENTRY, moves);
            }
        }
    }
}
