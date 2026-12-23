//! List entries first and read sizes only for survivors.
use crate::code::{Code, Id, Node, Op, Value};
use crate::query::{Error, Query, Source};
use std::cmp::{Ordering, Reverse};
use std::fmt;
use std::fs;
use std::io::ErrorKind;
use std::ops::Neg;
use std::path::{Path, PathBuf};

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
    pub path: String,
    pub size: Size,
    pub is_dir: bool,
}

pub struct Entry {
    pub name: String,
    pub is_dir: bool,
}

pub trait Disk {
    fn list(&self, path: &Path) -> Result<Vec<Entry>, Error>;
    fn stat(&self, path: &Path) -> Result<u64, Error>;
}

pub struct RealDisk;

impl Disk for RealDisk {
    fn list(&self, path: &Path) -> Result<Vec<Entry>, Error> {
        if !fs::symlink_metadata(path)?.is_dir() {
            return Err(Error::new(ErrorKind::NotADirectory, "expected a directory without following links"));
        }
        fs::read_dir(path)?.map(|result| {
            let entry = result?;
            let name = entry.file_name().into_string().map_err(|name| {
                Error::new(ErrorKind::InvalidData, String::from("non-UTF-8 entry ") + &name.to_string_lossy())
            })?;
            let is_dir = entry.file_type().map_err(|error| at(&entry.path(), error))?.is_dir();
            Ok(Entry { name, is_dir })
        }).collect()
    }

    fn stat(&self, path: &Path) -> Result<u64, Error> {
        Ok(fs::symlink_metadata(path)?.len())
    }
}

fn at(path: &Path, error: Error) -> Error {
    Error::new(error.kind(), path.display().to_string() + ": " + &error.to_string())
}

pub fn ls<'a>(path: impl AsRef<Path>) -> Query<'a, Files<RealDisk>> {
    Query::new(Files::new(RealDisk, path, false))
}

pub fn walk<'a>(path: impl AsRef<Path>) -> Query<'a, Files<RealDisk>> {
    Query::new(Files::new(RealDisk, path, true))
}

pub struct Files<D> {
    disk: D,
    root: PathBuf,
    recursive: bool,
    early: Vec<Filter>,
    sizes: Vec<(Comparison, i128)>,
}

impl<D> Files<D> {
    pub fn new(disk: D, path: impl AsRef<Path>, recursive: bool) -> Self {
        Self {
            disk,
            root: path.as_ref().to_owned(),
            recursive,
            early: Vec::new(),
            sizes: Vec::new(),
        }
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
    fn matches(&self, entry: &Entry, path: &str) -> bool {
        match self {
            Self::Directory(want) => entry.is_dir == *want,
            Self::Text(field, test, value) => {
                let text = match field {
                    TextField::Name => entry.name.as_str(),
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
    List(PathBuf),
    Visit(PathBuf, Vec<Entry>),
}

impl<D: Disk> Source for Files<D> {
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
        plan.push_str(&self.root.to_string_lossy());
        for filter in &self.early {
            plan.push_str("\nkeep ");
            filter.describe(&mut plan);
        }
        plan.push_str("\nstat");
        for (cmp, n) in &self.sizes {
            plan.push_str("\nkeep size ");
            plan.push_str(cmp.symbol());
            plan.push(' ');
            plan.push_str(&n.to_string());
        }
        plan
    }

    fn rows(self) -> impl Iterator<Item = Result<File, Error>> {
        let mut pending = Vec::from([Pending::List(self.root)]);
        std::iter::from_fn(move || loop {
            match pending.pop()? {
                Pending::List(dir) => {
                    let mut entries = match self.disk.list(&dir) {
                        Ok(entries) => entries,
                        Err(error) => return Some(Err(at(&dir, error))),
                    };
                    entries.sort_unstable_by(|a, b| b.name.cmp(&a.name));
                    pending.push(Pending::Visit(dir, entries));
                }
                Pending::Visit(dir, mut entries) => {
                    let Some(entry) = entries.pop() else { continue };
                    let path = dir.join(&entry.name);
                    if !entries.is_empty() {
                        pending.push(Pending::Visit(dir, entries));
                    }
                    // Traverse directories even when their own row is filtered out.
                    if self.recursive && entry.is_dir {
                        pending.push(Pending::List(path.clone()));
                    }
                    let Some(text) = path.to_str() else {
                        return Some(Err(at(&path, Error::new(ErrorKind::InvalidData, "non-UTF-8 path"))));
                    };
                    if !self.early.iter().all(|filter| filter.matches(&entry, text)) {
                        continue;
                    }
                    let size = if entry.is_dir {
                        0
                    } else {
                        match self.disk.stat(&path) {
                            Ok(bytes) => bytes,
                            Err(error) => return Some(Err(at(&path, error))),
                        }
                    };
                    if self.sizes.iter().all(|(cmp, n)| cmp.matches(i128::from(size), *n)) {
                        return Some(Ok(File {
                            name: entry.name,
                            path: text.to_owned(),
                            size: Size(size),
                            is_dir: entry.is_dir,
                        }));
                    }
                }
            }
        })
    }
}
