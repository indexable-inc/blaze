//! Only the initial, uninterrupted sequence of understood conjuncts can move.
use crate::code::{Code, Id, Value, capture};
use alloc::{boxed::Box, collections::BinaryHeap, string::{String, ToString}, vec::Vec};
use bstd::cx::Cx;
pub use bstd::fs::FsError as Error;
use core::cmp::Ordering;

pub trait Source {
    type Row;

    /// Store an equivalent, effect-free filter and return true, or leave the plan unchanged.
    fn accept(&mut self, code: &Code, id: Id, captured: &dyn Fn(Id) -> Option<Value>) -> bool;
    fn explain(&self) -> String;
    fn rows(self, cx: Cx) -> impl Iterator<Item = Result<Self::Row, Error>>;
}

type Rows<'a, R> = Box<dyn Iterator<Item = Result<R, Error>> + 'a>;
type Sort<'a, R> = Box<dyn FnOnce(Rows<'a, R>, Option<usize>) -> Result<Rows<'a, R>, Error> + 'a>;

enum Step<'a, R> {
    Filter(Box<dyn Fn(&R) -> bool + 'a>, Option<Code>),
    Sort(Sort<'a, R>),
    Take(usize),
}

pub struct Query<'a, S: Source> {
    source: S,
    prefix: bool,
    steps: Vec<Step<'a, S::Row>>,
}

impl<'a, S: Source + 'a> Query<'a, S>
where
    S::Row: 'a,
{
    pub fn new(source: S) -> Self {
        Self { source, prefix: true, steps: Vec::new() }
    }

    fn offer(&mut self, code: &Code, captured: &dyn Fn(Id) -> Option<Value>) {
        if self.prefix {
            for id in code.conjuncts() {
                if !self.source.accept(code, id, captured) {
                    self.prefix = false;
                    break;
                }
            }
        }
    }

    pub fn r#where<F: Fn(&S::Row) -> bool + 'a>(mut self, predicate: F) -> Self {
        let code = Code::of(&predicate);
        self.offer(&code, &|id| capture(&predicate, code.node(id)));
        let check = if self.prefix { None } else { Some(code) };
        self.steps.push(Step::Filter(Box::new(predicate), check));
        self
    }

    pub fn sort<K: Ord + 'a>(mut self, key: impl Fn(&S::Row) -> K + 'a) -> Self {
        self.prefix = false;
        self.steps.push(Step::Sort(Box::new(move |rows, limit| {
            let mut heap: BinaryHeap<Ranked<K, S::Row>> = BinaryHeap::new();
            if limit != Some(0) {
                for (index, result) in rows.enumerate() {
                    let row = result?;
                    let item = Ranked { rank: (key(&row), index), row };
                    if Some(heap.len()) == limit {
                        if let Some(mut last) = heap.peek_mut() {
                            if item < *last {
                                *last = item;
                            }
                        }
                    } else {
                        heap.push(item);
                    }
                }
            }
            Ok(Box::new(heap.into_sorted_vec().into_iter().map(|item| Ok(item.row))))
        })));
        self
    }

    pub fn take(mut self, n: usize) -> Self {
        self.prefix = false;
        self.steps.push(Step::Take(n));
        self
    }

    pub fn explain(&self) -> String {
        let mut plan = self.source.explain();
        for step in &self.steps {
            match step {
                Step::Filter(_, Some(code)) => {
                    plan.push_str("\ncheck ");
                    plan.push_str(&code.to_string());
                }
                Step::Filter(_, None) => {}
                Step::Sort(_) => plan.push_str("\nsort"),
                Step::Take(n) => {
                    plan.push_str("\ntake ");
                    plan.push_str(&n.to_string());
                }
            }
        }
        plan
    }

    fn rows(self, cx: &Cx) -> Result<Rows<'a, S::Row>, Error> {
        let mut rows: Rows<'a, S::Row> = Box::new(self.source.rows(cx.span("blaze-rows")));
        let mut steps = self.steps.into_iter().peekable();
        while let Some(step) = steps.next() {
            rows = match step {
                Step::Filter(predicate, _) => Box::new(rows.filter(move |result| match result {
                    Ok(row) => predicate(row),
                    Err(_) => true,
                })),
                Step::Sort(sort) => {
                    let limit = if let Some(Step::Take(n)) = steps.peek() { Some(*n) } else { None };
                    sort(rows, limit)?
                }
                Step::Take(n) => Box::new(rows.take(n)),
            };
        }
        Ok(rows)
    }

    pub fn run(self) -> Result<Vec<S::Row>, Error> using cx: &Cx {
        self.rows(cx)?.collect()
    }

    pub fn count(self) -> Result<usize, Error> using cx: &Cx {
        self.rows(cx)?.try_fold(0, |n, row| row.map(|_| n + 1))
    }
}

// The input index breaks every tie. Rows themselves need no ordering.
struct Ranked<K, R> {
    rank: (K, usize),
    row: R,
}

impl<K: Ord, R> Ord for Ranked<K, R> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.rank.cmp(&other.rank)
    }
}

impl<K: Ord, R> PartialOrd for Ranked<K, R> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<K: Ord, R> PartialEq for Ranked<K, R> {
    fn eq(&self, other: &Self) -> bool {
        self.rank == other.rank
    }
}

impl<K: Ord, R> Eq for Ranked<K, R> {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::files::{Files, Listing};
    use bstd::{io::Io, path::Path};

    fn listing() -> Query<'static, Files> {
        Io::sim(1).need_fs().unwrap().root().ls(&Path::new("src").unwrap())
    }

    fn parse(text: &str) -> Code {
        Code::parse(text).ok().expect("invalid test code")
    }

    #[test]
    fn refusal_closes_this_and_every_later_offer() {
        let mut query = listing();
        let first = parse(r#"(code 1 1 (and (field (arg 0) "is_dir" 3) (and (opaque "effect") (gt (field (arg 0) "size" 2) (int 1 u64)))))"#);
        let next = parse(r#"(code 1 1 (not (field (arg 0) "is_dir" 3)))"#);
        query.offer(&first, &|_| None);
        query.offer(&next, &|_| None);
        (query.explain() == "list src with sizes\nkeep is_dir").then_some(()).unwrap();
    }

    #[test]
    fn only_the_declared_field_and_method_can_move() {
        for text in [
            r#"(code 1 1 (field (arg 0) "is_dir" 0))"#,
            r#"(code 1 1 (call "other::contains" (field (arg 0) "name" 0) (str "a")))"#,
            r#"(code 1 1 (or (field (arg 0) "is_dir" 3) (bool true)))"#,
        ] {
            let mut query = listing();
            query.offer(&parse(text), &|_| None);
            (!query.prefix).then_some(()).unwrap();
            (query.explain() == "list src with sizes").then_some(()).unwrap();
        }
    }

    #[test]
    fn comparison_directions_and_captured_path() {
        for (op, symbol) in [
            ("lt", ">"), ("le", ">="), ("gt", "<"), ("ge", "<="), ("eq", "=="), ("ne", "!="),
        ] {
            let mut query = listing();
            let size = String::from("(code 1 1 (") + op + r#" (int 20 u64) (field (arg 0) "size" 2)))"#;
            query.offer(&parse(&size), &|_| None);
            let path = parse(r#"(code 1 1 (call "core::cmp::PartialEq::ne" (field (arg 0) "path" 1) (capture 0 0 ref "alloc::string::String")))"#);
            query.offer(&path, &|_| Some(Value::Str(String::from("src/a"))));
            let expected = String::from("list src with sizes\nkeep path != \"src/a\"\nkeep size ") + symbol + " 20";
            (query.explain() == expected).then_some(()).unwrap();
        }
    }
}
