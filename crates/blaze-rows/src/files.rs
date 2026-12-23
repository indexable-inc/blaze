//! Listings supply sorted names, kinds and sizes together.
use crate::code::{Code, Id, Node, Op, Value};
use crate::query::{Error, Query, Source};
use alloc::{string::{String, ToString}, vec, vec::Vec};
use bstd::cx::Cx;
use bstd::fs::{Dir, Entries, EntryKind, Flat, FsKind, FsOp, ReadOnly, Rights, Scope};
use bstd::path::Path;
use core::borrow::Borrow;
use core::cmp::{Ordering, Reverse};
use core::fmt;
use core::ops::Neg;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Size(pub u64);

impl PartialEq<u64> for Size {
    fn eq(&self, other: &u64) -> bool {
        self.0 == *other
    }
}

impl PartialOrd<u64> for Size {
    fn partial_cmp(&self, other: &u64) -> Option<Ordering> {
        Some(self.0.cmp(other))
    }
}

impl PartialEq<Size> for u64 {
    fn eq(&self, other: &Size) -> bool {
        *self == other.0
    }
}

impl PartialOrd<Size> for u64 {
    fn partial_cmp(&self, other: &Size) -> Option<Ordering> {
        Some(self.cmp(&other.0))
    }
}

impl Neg for Size {
    type Output = Reverse<Self>;

    fn neg(self) -> Self::Output {
        Reverse(self)
    }
}

impl fmt::Display for Size {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut unit = "B";
        let mut scale = 1u64;
        for next in ["kB", "MB", "GB", "TB", "PB", "EB"] {
            if self.0 / scale < 1000 {
                break;
            }
            scale *= 1000;
            unit = next;
        }
        if scale == 1 {
            fmt::Display::fmt(&self.0, f)?;
        } else {
            let tenths = (u128::from(self.0) * 10 + u128::from(scale / 2)) / u128::from(scale);
            fmt::Display::fmt(&(tenths / 10), f)?;
            f.write_str(".")?;
            fmt::Display::fmt(&(tenths % 10), f)?;
        }
        f.write_str(" ")?;
        f.write_str(unit)
    }
}

#[derive(Debug)]
pub struct File {
    pub name: String,
    pub path: Path,
    pub size: Size,
    pub is_dir: bool,
}

/// Only a subtree handle borrows as `Dir<P>`. Flat handles list their own entries.
pub trait Listing<P: Rights> {
    fn ls_all<'a>(&self) -> Query<'a, Files>;

    fn ls<'a>(&self, path: &Path) -> Query<'a, Files>
    where
        Self: Borrow<Dir<P>>,
    {
        let dir: &Dir<P> = self.borrow();
        Files::query(Root::Named(dir.read_only(), path.clone()), false)
    }

    fn walk<'a>(&self, path: &Path) -> Query<'a, Files>
    where
        Self: Borrow<Dir<P>>,
    {
        let dir: &Dir<P> = self.borrow();
        Files::query(Root::Named(dir.read_only(), path.clone()), true)
    }
}

impl<P: Rights, S: Scope> Listing<P> for Dir<P, S> {
    fn ls_all<'a>(&self) -> Query<'a, Files> {
        Files::query(Root::Own(self.read_only().flat()), false)
    }
}

pub fn ls_all<'a>() -> Query<'a, Files> using dir: &Dir<ReadOnly> {
    dir.ls_all()
}

pub fn ls<'a>(path: &Path) -> Query<'a, Files> using dir: &Dir<ReadOnly> {
    dir.ls(path)
}

pub fn walk<'a>(path: &Path) -> Query<'a, Files> using dir: &Dir<ReadOnly> {
    Listing::walk(dir, path)
}

enum Root {
    Own(Dir<ReadOnly, Flat>),
    Named(Dir<ReadOnly>, Path),
}

impl Root {
    fn error(&self, kind: FsKind) -> Error {
        let path = match self {
            Self::Own(dir) => dir.name().clone(),
            Self::Named(dir, path) => dir.subdir(path).name().clone(),
        };
        Error { op: FsOp::Entries, path, kind }
    }

    fn list(&self, cx: &Cx) -> Result<Entries, Error> {
        match self {
            Self::Own(dir) => dir.own_entries(cx),
            Self::Named(dir, path) => dir.entries_confined(cx, path)?
                .ok_or_else(|| self.error(FsKind::NotFound)),
        }
    }
}

pub struct Files {
    root: Root,
    recursive: bool,
    early: Vec<Filter>,
    sizes: Vec<(Comparison, i128)>,
}

impl Files {
    fn query<'a>(root: Root, recursive: bool) -> Query<'a, Self> {
        Query::new(Self { root, recursive, early: Vec::new(), sizes: Vec::new() })
    }
}

enum Filter {
    Directory(bool),
    Text(TextField, TextTest, String),
}

enum TextField {
    Name,
    Path,
}

enum TextTest {
    Contains,
    Starts,
    Ends,
    Eq,
    Ne,
}

impl Filter {
    fn matches(&self, name: &str, is_dir: bool, path: &str) -> bool {
        match self {
            Self::Directory(want) => is_dir == *want,
            Self::Text(field, test, value) => {
                let text = match field {
                    TextField::Name => name,
                    TextField::Path => path,
                };
                match test {
                    TextTest::Contains => text.contains(value.as_str()),
                    TextTest::Starts => text.starts_with(value.as_str()),
                    TextTest::Ends => text.ends_with(value.as_str()),
                    TextTest::Eq => text == value.as_str(),
                    TextTest::Ne => text != value.as_str(),
                }
            }
        }
    }

    fn describe(&self, plan: &mut String) {
        match self {
            Self::Directory(want) => plan.push_str(if *want { "is_dir" } else { "!is_dir" }),
            Self::Text(field, test, value) => {
                plan.push_str(match field {
                    TextField::Name => "name",
                    TextField::Path => "path",
                });
                plan.push_str(match test {
                    TextTest::Contains => " contains ",
                    TextTest::Starts => " starts with ",
                    TextTest::Ends => " ends with ",
                    TextTest::Eq => " == ",
                    TextTest::Ne => " != ",
                });
                plan.push('"');
                plan.extend(value.escape_debug());
                plan.push('"');
            }
        }
    }
}

enum Comparison {
    Eq, Ne, Lt, Le, Gt, Ge,
}

impl Comparison {
    fn reversed(self) -> Self {
        match self {
            Self::Eq => Self::Eq,
            Self::Ne => Self::Ne,
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
        }
    }

    fn matches(&self, left: i128, right: i128) -> bool {
        match self {
            Self::Eq => left == right,
            Self::Ne => left != right,
            Self::Lt => left < right,
            Self::Le => left <= right,
            Self::Gt => left > right,
            Self::Ge => left >= right,
        }
    }

    fn symbol(&self) -> &'static str {
        match self {
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
        }
    }
}

fn field(code: &Code, id: Id) -> Option<&str> {
    if let Node::Field { of, name, index } = code.node(id) {
        if let Node::Arg(0) = code.node(*of) {
            return match (name.as_str(), *index) {
                ("name", 0) | ("path", 1) | ("size", 2) | ("is_dir", 3) => Some(name.as_str()),
                _ => None,
            };
        }
    }
    None
}

fn text_operand(code: &Code, id: Id) -> Id {
    if let Node::Deref(inner) = code.node(id) { *inner } else { id }
}

fn text_field(code: &Code, id: Id) -> Option<TextField> {
    if let Node::Call { path, args } = code.node(id) {
        if path == "bstd::path::Path::as_str" {
            if let [receiver] = args.as_slice() {
                if field(code, *receiver) == Some("path") {
                    return Some(TextField::Path);
                }
            }
        }
        return None;
    }
    match field(code, text_operand(code, id))? {
        "name" => Some(TextField::Name),
        "path" => Some(TextField::Path),
        _ => None,
    }
}

fn constant(code: &Code, id: Id, captured: &dyn Fn(Id) -> Option<Value>) -> Option<Value> {
    let node = code.node(id);
    if let Node::Str(text) = node {
        return Some(Value::Str(text.clone()));
    }
    if let Node::Int { value, .. } = node {
        return Some(Value::Int(*value));
    }
    if let Node::Capture { .. } = node {
        return captured(id);
    }
    None
}

enum Accepted {
    Early(Filter),
    Size(Comparison, i128),
}

fn recognize(code: &Code, id: Id, captured: &dyn Fn(Id) -> Option<Value>) -> Option<Accepted> {
    if code.params != 1 {
        return None;
    }
    let node = code.node(id);
    let (target, want) = if let Node::Not(inner) = node { (*inner, false) } else { (id, true) };
    if field(code, target) == Some("is_dir") {
        return Some(Accepted::Early(Filter::Directory(want)));
    }

    let text = |column, test, value| {
        let field = text_field(code, column)?;
        let Value::Str(s) = constant(code, text_operand(code, value), captured)? else {
            return None;
        };
        Some(Accepted::Early(Filter::Text(field, test, s)))
    };
    use Comparison as C;
    let (cmp, left, right) = if let Node::Call { path, args } = node {
        let [left, right] = args.as_slice() else { return None };
        let cmp = match path.as_str() {
            "core::cmp::PartialEq::eq" => C::Eq,
            "core::cmp::PartialEq::ne" => C::Ne,
            "core::cmp::PartialOrd::lt" => C::Lt,
            "core::cmp::PartialOrd::le" => C::Le,
            "core::cmp::PartialOrd::gt" => C::Gt,
            "core::cmp::PartialOrd::ge" => C::Ge,
            method => {
                let test = match method {
                    "core::str::<impl str>::contains" => TextTest::Contains,
                    "core::str::<impl str>::starts_with" => TextTest::Starts,
                    "core::str::<impl str>::ends_with" => TextTest::Ends,
                    _ => return None,
                };
                return text(*left, test, *right);
            }
        };
        (cmp, *left, *right)
    } else if let Node::Binary { op, left, right } = node {
        let cmp = match op {
            Op::Eq => C::Eq,
            Op::Ne => C::Ne,
            Op::Lt => C::Lt,
            Op::Le => C::Le,
            Op::Gt => C::Gt,
            Op::Ge => C::Ge,
            Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Rem | Op::BitAnd | Op::BitOr
            | Op::BitXor | Op::Shl | Op::Shr => return None,
        };
        (cmp, *left, *right)
    } else {
        return None;
    };
    let (cmp, column, value) = if field(code, right) == Some("size") || text_field(code, right).is_some() {
        (cmp.reversed(), right, left)
    } else {
        (cmp, left, right)
    };
    if field(code, column) == Some("size") {
        let Value::Int(n) = constant(code, value, captured)? else { return None };
        return Some(Accepted::Size(cmp, n));
    }
    let test = match cmp {
        C::Eq => TextTest::Eq,
        C::Ne => TextTest::Ne,
        C::Lt | C::Le | C::Gt | C::Ge => return None,
    };
    text(column, test, value)
}

enum Pending {
    List(Root),
    Visit(Root, Entries, usize),
}

impl Source for Files {
    type Row = File;

    fn accept(&mut self, code: &Code, id: Id, captured: &dyn Fn(Id) -> Option<Value>) -> bool {
        match recognize(code, id, captured) {
            Some(Accepted::Early(test)) => self.early.push(test),
            Some(Accepted::Size(cmp, n)) => self.sizes.push((cmp, n)),
            None => return false,
        }
        true
    }

    fn explain(&self) -> String {
        let mut plan = String::from(if self.recursive { "walk " } else { "list " });
        plan.push_str(match &self.root {
            Root::Own(_) => ".",
            Root::Named(_, path) => path.as_str(),
        });
        plan.push_str(" with sizes");
        for filter in &self.early {
            plan.push_str("\nkeep ");
            filter.describe(&mut plan);
        }
        for (cmp, n) in &self.sizes {
            plan.push_str("\nkeep size ");
            plan.push_str(cmp.symbol());
            plan.push(' ');
            plan.push_str(&n.to_string());
        }
        plan
    }

    fn rows(self, cx: Cx) -> impl Iterator<Item = Result<File, Error>> {
        let mut pending = vec![Pending::List(self.root)];
        core::iter::from_fn(move || loop {
            match pending.pop()? {
                Pending::List(root) => match root.list(&cx) {
                    Ok(entries) => pending.push(Pending::Visit(root, entries, 0)),
                    Err(error) => return Some(Err(error)),
                },
                Pending::Visit(root, entries, i) => {
                    if i == entries.len() {
                        continue;
                    }
                    let path = match entries.path(i) {
                        Ok(path) => path,
                        Err(error) => return Some(Err(root.error(FsKind::Driver(error.to_string())))),
                    };
                    let is_dir = entries.kind(i) == EntryKind::Dir;
                    let size = if is_dir { 0 } else { entries.len_of(i) };
                    let name = path.file_name();
                    let keep = self.early.iter().all(|filter| filter.matches(name, is_dir, path.as_str()))
                        && self.sizes.iter().all(|(cmp, n)| cmp.matches(i128::from(size), *n));
                    // A rejected directory still has children. Open it only on the next pull.
                    let child = match &root {
                        Root::Named(dir, _) if self.recursive && is_dir =>
                            Some(Root::Named(dir.clone(), path.clone())),
                        Root::Own(_) | Root::Named(_, _) => None,
                    };
                    if i + 1 < entries.len() {
                        pending.push(Pending::Visit(root, entries, i + 1));
                    }
                    if let Some(child) = child {
                        pending.push(Pending::List(child));
                    }
                    if keep {
                        return Some(Ok(File { name: name.into(), path, size: Size(size), is_dir }));
                    }
                }
            }
        })
    }
}
