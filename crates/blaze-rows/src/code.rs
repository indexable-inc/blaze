//! Version 1 of the closure text in docs/plan/design/quoted-code.md.
use alloc::{borrow::ToOwned, string::String, vec, vec::Vec};
#[cfg(test)]
use alloc::{format, string::ToString};
use core::fmt;
use core::mem::size_of;

#[rustc_intrinsic]
const fn blaze_code_of<F>() -> &'static str;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Id(u32);

#[derive(Clone, Debug, PartialEq)]
pub struct Code {
    pub params: u32,
    text: String,
    nodes: Vec<Node>,
    root: Id,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Node {
    Int { value: i128, ty: String },
    Float { text: String, ty: String },
    Bool(bool),
    Char(char),
    Str(String),
    Arg(u32),
    Field { of: Id, name: String, index: u32 },
    Capture { index: u32, offset: usize, by_ref: bool, ty: String },
    Not(Id),
    Neg(Id),
    Binary { op: Op, left: Id, right: Id },
    And(Id, Id),
    Or(Id, Id),
    If { test: Id, then: Id, otherwise: Id },
    Deref(Id),
    Call { path: String, args: Vec<Id> },
    Opaque(String),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add, Sub, Mul, Div, Rem, BitAnd, BitOr, BitXor, Shl, Shr, Eq, Ne, Lt, Le, Gt, Ge,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Int(i128),
    Bool(bool),
    Str(String),
}

impl Code {
    pub fn parse(text: &str) -> Result<Code, ParseError> {
        let mut p = Parser { text, pos: 0 };
        p.expect("(code ", "expected code header")?;
        p.expect("1 ", "expected code version 1")?;
        let params = p.number()?;
        p.expect(" ", "expected a single space")?;
        let mut nodes = Vec::new();
        let root = p.expression(params, &mut nodes)?;
        p.expect(")", "expected closing parenthesis")?;
        if p.pos != text.len() {
            return Err(p.error("trailing text"));
        }
        Ok(Code { params, text: text.to_owned(), nodes, root })
    }

    pub fn of<F>(_f: &F) -> Code {
        let text = blaze_code_of::<F>();
        match Self::parse(text) {
            Ok(code) => code,
            Err(error) => panic!("invalid blaze_code_of output at {error}: {text}"),
        }
    }

    pub fn root(&self) -> Id {
        self.root
    }

    pub fn node(&self, id: Id) -> &Node {
        &self.nodes[id.0 as usize]
    }

    pub fn conjuncts(&self) -> Vec<Id> {
        let mut pending = vec![self.root];
        let mut result = Vec::new();
        while let Some(id) = pending.pop() {
            if let Node::And(left, right) = self.node(id) {
                pending.push(*right);
                pending.push(*left);
            } else {
                result.push(id);
            }
        }
        result
    }
}

impl fmt::Display for Code {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text)
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct ParseError {
    pub position: usize,
    pub message: &'static str,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "byte {}: {}", self.position, self.message)
    }
}

impl core::error::Error for ParseError {}

struct Parser<'a> {
    text: &'a str,
    pos: usize,
}

enum Frame {
    Leaf(Node),
    Field,
    Not,
    Neg,
    Deref,
    Binary(Op),
    And,
    Or,
    If,
    Call(String),
}

impl<'a> Parser<'a> {
    fn error(&self, message: &'static str) -> ParseError {
        ParseError { position: self.pos, message }
    }

    fn rest(&self) -> &'a str {
        &self.text[self.pos..]
    }

    fn expect(&mut self, token: &'static str, message: &'static str) -> Result<(), ParseError> {
        if !self.rest().starts_with(token) {
            return Err(self.error(message));
        }
        self.pos += token.len();
        Ok(())
    }

    fn word(&mut self) -> Result<&'a str, ParseError> {
        let start = self.pos;
        for c in self.rest().chars() {
            if c == ' ' || c == ')' {
                break;
            }
            if c == '(' || c == '"' || c.is_ascii_control() {
                return Err(self.error("invalid character in word"));
            }
            self.pos += c.len_utf8();
        }
        if start == self.pos {
            return Err(self.error("expected word"));
        }
        Ok(&self.text[start..self.pos])
    }

    fn number(&mut self) -> Result<u32, ParseError> {
        let error = self.error("expected unsigned 32-bit decimal");
        let word = self.word()?;
        if !word.bytes().all(|b| b.is_ascii_digit()) {
            return Err(error);
        }
        word.parse().map_err(|_| error)
    }

    fn integer(&mut self) -> Result<i128, ParseError> {
        let start = self.pos;
        let word = self.word()?;
        let digits = word.strip_prefix('-').unwrap_or(word);
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err(ParseError { position: start, message: "expected decimal integer" });
        }
        word.parse().map_err(|_| ParseError {
            position: start,
            message: if word.starts_with('-') {
                "integer below i128::MIN"
            } else {
                "unsigned integer exceeds i128::MAX"
            },
        })
    }

    fn string(&mut self) -> Result<String, ParseError> {
        self.expect("\"", "expected quoted string")?;
        let mut value = String::new();
        loop {
            let c = self.rest().chars().next().ok_or(self.error("unterminated string"))?;
            if c.is_ascii_control() {
                return Err(self.error("unescaped control byte"));
            }
            self.pos += c.len_utf8();
            match c {
                '"' => return Ok(value),
                '\\' => {
                    let escape = self.rest().chars().next().ok_or(self.error("missing escape"))?;
                    match escape {
                        '\\' | '"' => value.push(escape),
                        'n' => value.push('\n'),
                        'u' => {
                            self.expect("u{", "expected opening brace in Unicode escape")?;
                            let start = self.pos;
                            for digit in self.rest().chars() {
                                if !digit.is_ascii_hexdigit() {
                                    break;
                                }
                                self.pos += 1;
                            }
                            let hex = &self.text[start..self.pos];
                            let scalar = u32::from_str_radix(hex, 16).ok().and_then(char::from_u32)
                                .ok_or(ParseError { position: start, message: "invalid Unicode escape" })?;
                            self.expect("}", "expected closing brace in Unicode escape")?;
                            value.push(scalar);
                            continue;
                        }
                        _ => return Err(self.error("unknown escape")),
                    }
                    self.pos += 1;
                }
                _ => value.push(c),
            }
        }
    }

    fn numeric_type(&mut self, float: bool) -> Result<String, ParseError> {
        self.expect(" ", "expected a single space")?;
        let error = self.error("unknown numeric type");
        let ty = self.word()?;
        match ty {
            "f16" | "f32" | "f64" | "f128" if float => Ok(ty.to_owned()),
            "i8" | "i16" | "i32" | "i64" | "i128" | "isize" |
            "u8" | "u16" | "u32" | "u64" | "u128" | "usize" if !float => Ok(ty.to_owned()),
            _ => Err(error),
        }
    }

    fn capture_node(&mut self) -> Result<Node, ParseError> {
        let index = self.number()?;
        self.expect(" ", "expected a single space")?;
        let error = self.error("expected byte offset fitting usize");
        let word = self.word()?;
        if !word.bytes().all(|b| b.is_ascii_digit()) {
            return Err(error);
        }
        let offset = word.parse().map_err(|_| error)?;
        self.expect(" ", "expected a single space")?;
        let mode = self.error("expected val or ref");
        let by_ref = match self.word()? {
            "val" => false,
            "ref" => true,
            _ => return Err(mode),
        };
        self.expect(" ", "expected a single space")?;
        Ok(Node::Capture { index, offset, by_ref, ty: self.string()? })
    }

    fn expression(&mut self, params: u32, nodes: &mut Vec<Node>) -> Result<Id, ParseError> {
        use Frame::*;
        // Each open frame owns the suffix of completed child ids since its base.
        let mut stack = Vec::new();
        let mut children = Vec::new();
        loop {
            if stack.len() == 1000 {
                return Err(self.error("expression depth exceeds 1000"));
            }
            self.expect("(", "expected expression")?;
            let unknown = self.error("unknown expression");
            let tag = self.word()?;
            let frame = match tag {
                "field" => Field,
                "not" => Not,
                "neg" => Neg,
                "deref" => Deref,
                "and" => And,
                "or" => Or,
                "if" => If,
                "call" => {
                    self.expect(" ", "expected a single space")?;
                    Call(self.string()?)
                }
                "add" => Binary(Op::Add),
                "sub" => Binary(Op::Sub),
                "mul" => Binary(Op::Mul),
                "div" => Binary(Op::Div),
                "rem" => Binary(Op::Rem),
                "bitand" => Binary(Op::BitAnd),
                "bitor" => Binary(Op::BitOr),
                "bitxor" => Binary(Op::BitXor),
                "shl" => Binary(Op::Shl),
                "shr" => Binary(Op::Shr),
                "eq" => Binary(Op::Eq),
                "ne" => Binary(Op::Ne),
                "lt" => Binary(Op::Lt),
                "le" => Binary(Op::Le),
                "gt" => Binary(Op::Gt),
                "ge" => Binary(Op::Ge),
                _ => {
                    self.expect(" ", "expected a single space")?;
                    let bad_operand = self.error("invalid operand");
                    let leaf = match tag {
                        "int" => Node::Int { value: self.integer()?, ty: self.numeric_type(false)? },
                        "float" => Node::Float { text: self.string()?, ty: self.numeric_type(true)? },
                        "bool" => Node::Bool(match self.word()? {
                            "true" => true,
                            "false" => false,
                            _ => return Err(bad_operand),
                        }),
                        "char" => Node::Char(char::from_u32(self.number()?).ok_or(bad_operand)?),
                        "str" => Node::Str(self.string()?),
                        "opaque" => Node::Opaque(self.string()?),
                        "arg" => {
                            let index = self.number()?;
                            if index >= params {
                                return Err(ParseError { message: "argument outside parameter list", ..bad_operand });
                            }
                            Node::Arg(index)
                        }
                        "capture" => self.capture_node()?,
                        _ => return Err(unknown),
                    };
                    Frame::Leaf(leaf)
                }
            };
            let mut current = (frame, children.len());
            loop {
                let (frame, base) = current;
                if self.rest().starts_with(" (") {
                    self.pos += 1;
                    stack.push((frame, base));
                    break;
                }
                let args = &children[base..];
                let wrong = self.error("wrong operand count");
                let node = match frame {
                    Leaf(node) => {
                        if !args.is_empty() {
                            return Err(wrong);
                        }
                        node
                    }
                    Field => {
                        let &[of] = args else { return Err(wrong) };
                        self.expect(" ", "expected a single space")?;
                        let name = self.string()?;
                        self.expect(" ", "expected a single space")?;
                        Node::Field { of, name, index: self.number()? }
                    }
                    Not => Node::Not(single(args, wrong)?),
                    Neg => Node::Neg(single(args, wrong)?),
                    Deref => Node::Deref(single(args, wrong)?),
                    Binary(op) => {
                        let &[left, right] = args else { return Err(wrong) };
                        Node::Binary { op, left, right }
                    }
                    And => {
                        let &[left, right] = args else { return Err(wrong) };
                        Node::And(left, right)
                    }
                    Or => {
                        let &[left, right] = args else { return Err(wrong) };
                        Node::Or(left, right)
                    }
                    If => {
                        let &[test, then, otherwise] = args else { return Err(wrong) };
                        Node::If { test, then, otherwise }
                    }
                    Call(path) => Node::Call { path, args: args.to_vec() },
                };
                self.expect(")", "expected closing parenthesis")?;
                let id = Id(u32::try_from(nodes.len()).map_err(|_| self.error("too many nodes"))?);
                nodes.push(node);
                let Some(parent) = stack.pop() else { return Ok(id) };
                children.truncate(base);
                children.push(id);
                current = parent;
            }
        }
    }
}

fn single(args: &[Id], wrong: ParseError) -> Result<Id, ParseError> {
    let &[id] = args else { return Err(wrong) };
    Ok(id)
}

pub fn capture<F>(f: &F, node: &Node) -> Option<Value> {
    let Node::Capture { offset, by_ref, ty, .. } = node else { return None };
    // Nodes are public and parse accepts arbitrary text. Authenticate the entire
    // descriptor against this F before trusting even an in-bounds offset.
    if !Code::of(f).nodes.contains(node) {
        return None;
    }

    fn field<F, T>(f: &F, offset: usize, by_ref: bool) -> Option<&T> {
        let size = if by_ref { size_of::<&T>() } else { size_of::<T>() };
        if offset.checked_add(size)? > size_of::<F>() {
            return None;
        }
        let slot = core::ptr::from_ref(f).cast::<u8>().wrapping_add(offset);
        // SAFETY: f is live. The compiler for exactly F identifies this offset
        // as an initialized field of the T selected below, or a reference to
        // that T. In the latter case read the reference first. Both borrows
        // are bounded by f's lifetime. Check alignment before each read.
        unsafe {
            let ptr = if by_ref {
                let reference = slot.cast::<*const T>();
                if !reference.is_aligned() {
                    return None;
                }
                *reference
            } else {
                slot.cast::<T>()
            };
            if !ptr.is_aligned() {
                return None;
            }
            ptr.as_ref()
        }
    }

    let at = *offset;
    let r = *by_ref;
    Some(match ty.as_str() {
        "bool" => Value::Bool(*field::<F, bool>(f, at, r)?),
        "u8" => Value::Int(*field::<F, u8>(f, at, r)? as i128),
        "u16" => Value::Int(*field::<F, u16>(f, at, r)? as i128),
        "u32" => Value::Int(*field::<F, u32>(f, at, r)? as i128),
        "u64" => Value::Int(*field::<F, u64>(f, at, r)? as i128),
        "usize" => Value::Int(*field::<F, usize>(f, at, r)? as i128),
        "i8" => Value::Int(*field::<F, i8>(f, at, r)? as i128),
        "i16" => Value::Int(*field::<F, i16>(f, at, r)? as i128),
        "i32" => Value::Int(*field::<F, i32>(f, at, r)? as i128),
        "i64" => Value::Int(*field::<F, i64>(f, at, r)? as i128),
        "isize" => Value::Int(*field::<F, isize>(f, at, r)? as i128),
        "&str" => Value::Str((*field::<F, &str>(f, at, r)?).to_owned()),
        "alloc::string::String" => Value::Str(field::<F, String>(f, at, r)?.clone()),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn round_trip(text: &str) -> Code {
        let code = Code::parse(text).unwrap();
        assert_eq!(code.to_string(), text);
        assert_eq!(Code::parse(&code.to_string()).unwrap(), code);
        code
    }

    #[test]
    fn nodes_and_escapes() {
        let code = round_trip(concat!(
            r#"(code 1 2 (call "module::f" (int -42 i64) (float "1.0e-3" f32) "#,
            r#"(bool true) (char 955) (str "λ\"\\\n\u{09}") (field (arg 1) "name" 3) "#,
            r#"(capture 2 16 ref "&str") (capture 0 0 val "u32") "#,
            r#"(if (not (bool false)) (neg (arg 0)) (deref (arg 1))) "#,
            r#"(call "empty") (opaque "not a closure")))"#,
        ));
        assert_eq!(code.params, 2);
        assert_eq!(code.root(), Id(18));
        assert_eq!(code.nodes, vec![
            Node::Int { value: -42, ty: "i64".to_owned() },
            Node::Float { text: "1.0e-3".to_owned(), ty: "f32".to_owned() },
            Node::Bool(true),
            Node::Char('λ'),
            Node::Str("λ\"\\\n\t".to_owned()),
            Node::Arg(1),
            Node::Field { of: Id(5), name: "name".to_owned(), index: 3 },
            Node::Capture { index: 2, offset: 16, by_ref: true, ty: "&str".to_owned() },
            Node::Capture { index: 0, offset: 0, by_ref: false, ty: "u32".to_owned() },
            Node::Bool(false),
            Node::Not(Id(9)),
            Node::Arg(0),
            Node::Neg(Id(11)),
            Node::Arg(1),
            Node::Deref(Id(13)),
            Node::If { test: Id(10), then: Id(12), otherwise: Id(14) },
            Node::Call { path: "empty".to_owned(), args: vec![] },
            Node::Opaque("not a closure".to_owned()),
            Node::Call {
                path: "module::f".to_owned(),
                args: vec![Id(0), Id(1), Id(2), Id(3), Id(4), Id(6), Id(7), Id(8), Id(15), Id(16), Id(17)],
            },
        ]);
    }

    #[test]
    fn operators() {
        for (name, op) in [
            ("add", Op::Add), ("sub", Op::Sub), ("mul", Op::Mul), ("div", Op::Div),
            ("rem", Op::Rem), ("bitand", Op::BitAnd), ("bitor", Op::BitOr),
            ("bitxor", Op::BitXor), ("shl", Op::Shl), ("shr", Op::Shr),
            ("eq", Op::Eq), ("ne", Op::Ne), ("lt", Op::Lt), ("le", Op::Le),
            ("gt", Op::Gt), ("ge", Op::Ge),
        ] {
            let code = round_trip(&format!("(code 1 2 ({name} (arg 0) (arg 1)))"));
            assert_eq!(code.node(code.root()), &Node::Binary { op, left: Id(0), right: Id(1) });
        }
    }

    #[test]
    fn conjuncts_stop_at_or() {
        let code = round_trip("(code 1 5 (and (and (arg 0) (arg 1)) (and (or (arg 2) (arg 3)) (arg 4))))");
        assert_eq!(code.conjuncts(), vec![Id(0), Id(1), Id(5), Id(6)]);
        assert_eq!(code.node(Id(5)), &Node::Or(Id(3), Id(4)));
        assert_eq!(code.node(code.root()), &Node::And(Id(2), Id(7)));
    }

    #[test]
    fn refuses_malformed_text_at_byte_positions() {
        for (text, position) in [
            ("", 0),
            ("(code 2 0 (bool true))", 6),
            ("(code 1 -1 (bool true))", 8),
            ("(code 1 4294967296 (bool true))", 8),
            ("(code 1 0 (mystery 1))", 11),
            ("(code 1 0 (arg 0))", 15),
            ("(code 1 0 (bool yes))", 16),
            ("(code 1 0 (char 55296))", 16),
            ("(code 1 0 (int +3 i8))", 15),
            ("(code 1 0 (int 3 foo))", 17),
            ("(code 1 0 (float \"2\" i8))", 21),
            ("(code 1 0 (capture 0 -1 val \"bool\"))", 21),
            ("(code 1 0 (capture 0 0 ptr \"bool\"))", 23),
            (r#"(code 1 0 (str "λ\q"))"#, 19),
            (r#"(code 1 0 (str "\u{D800}"))"#, 19),
            (r#"(code 1 0 (str "\u{}"))"#, 19),
            ("(code 1 0 (str \"\n\"))", 16),
            ("(code 1 0 (str \"abc", 19),
            ("(code 1 0 (bool true))x", 22),
            ("(code 1 0 (bool true)", 21),
            ("(code 1 0  (bool true))", 10),
            ("(code 1 1 (not))", 14),
            ("(code 1 1 (add (arg 0)))", 22),
            ("(code 1 1 (if (arg 0) (arg 0)))", 29),
            ("(code 1 1 (not (arg 0) (arg 0)))", 30),
            ("(code 1 1 (arg 0 1))", 16),
        ] {
            let error = Code::parse(text).unwrap_err();
            assert_eq!(error.position, position, "{text}");
            assert!(error.to_string().contains(&format!("byte {position}:")));
        }
    }

    #[test]
    fn integer_limits() {
        for (value, ty) in [(i128::MIN, "i128"), (i128::MAX, "u128")] {
            let code = round_trip(&format!("(code 1 0 (int {value} {ty}))"));
            assert_eq!(code.node(code.root()), &Node::Int { value, ty: ty.to_owned() });
        }
        let text = "(code 1 0 (int 170141183460469231731687303715884105728 u128))";
        let error = Code::parse(text).unwrap_err();
        assert_eq!(error.position, 15);
        assert!(error.to_string().contains("exceeds i128::MAX"));
    }

    #[test]
    fn reads_only_captures_of_the_given_closure() {
        let n = -17i64;
        let borrowed = || n;
        let moved = move || n;
        let source = Code::of(&borrowed);
        let target = Code::of(&moved);
        let by_ref = source.node(source.root());
        let by_value = target.node(target.root());
        assert_eq!(capture(&borrowed, by_ref), Some(Value::Int(-17)));
        assert_eq!(capture(&moved, by_value), Some(Value::Int(-17)));
        assert_eq!(capture(&moved, by_ref), None);
        let forged = Node::Capture {
            index: 0, offset: 0, by_ref: false, ty: "u64".to_owned(),
        };
        assert_eq!(capture(&moved, &forged), None);
        assert_eq!(capture(&moved, &Node::Arg(0)), None);

        let name = "rows".to_owned();
        let owned = move || name;
        let code = Code::of(&owned);
        assert_eq!(capture(&owned, code.node(code.root())), Some(Value::Str("rows".to_owned())));
        assert_eq!(owned(), "rows");
    }

    #[test]
    fn depth_limit_includes_the_leaf() {
        let nested = |n| format!("(code 1 0 {}(bool true){})", "(not ".repeat(n), ")".repeat(n));
        assert_eq!(round_trip(&nested(999)).nodes.len(), 1000);
        for n in [1000, 50_000] {
            let error = Code::parse(&nested(n)).unwrap_err();
            assert_eq!(error.position, 5010);
            assert!(error.message.contains("1000"));
        }
    }
}
