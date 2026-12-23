//! Index a v2 quote in preorder. Spans preserve literal spelling, captures and call numbers.
#[rustc_intrinsic]
const fn blaze_code_of<F>() -> &'static str;

pub const LIMIT: usize = 256;
pub const NONE: usize = usize::MAX;
pub const EFFECTS: [&str; 9] = [
    "panic", "alloc", "block", "diverge", "io", "suspend", "positions", "unbounded", "state",
];

#[derive(Clone, Copy)]
pub enum Kind {
    Arg(usize),
    Field(&'static str, usize),
    Call(&'static str),
    Word(usize),
    And,
    Neg,
    Deref,
    Opaque(&'static str),
    Other,
}

#[derive(Clone, Copy)]
pub struct Node {
    pub start: usize,
    pub end: usize,
    pub tag: &'static str,
    pub kind: Kind,
    /// Own effects only. The planner unions these over each conjunct.
    pub effects: u16,
    pub first: usize,
    pub next: usize,
}

const EMPTY: Node = Node {
    start: 0, end: 0, tag: "", kind: Kind::Other, effects: 0, first: NONE, next: NONE,
};

#[derive(Clone, Copy)]
pub struct Code {
    pub text: &'static str,
    pub params: usize,
    pub root: usize,
    nodes: [Node; LIMIT],
    len: usize,
}

impl Code {
    pub const fn node(&self, id: usize) -> Node {
        assert!(id < self.len, "rows_bad_node");
        self.nodes[id]
    }

    pub const fn len(&self) -> usize {
        self.len
    }
}

pub const fn of<F>() -> Code {
    parse(blaze_code_of::<F>())
}

pub const fn eq(a: &str, b: &str) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a.as_bytes()[i] != b.as_bytes()[i] {
            return false;
        }
        i += 1;
    }
    true
}

pub const fn parse(text: &'static str) -> Code {
    let mut p = Reader { text, pos: 0 };
    p.expect(b'(');
    assert!(eq(p.atom(), "code"), "rows_bad_header");
    p.space();
    assert!(eq(p.atom(), "2"), "rows_bad_version");
    p.space();
    let params = p.number();
    p.space();
    let mut code = Code { text, params, root: 0, nodes: [EMPTY; LIMIT], len: 0 };
    p.expr(&mut code);
    p.expect(b')');
    assert!(p.pos == text.len(), "rows_trailing_text");
    code
}

struct Reader {
    text: &'static str,
    pos: usize,
}

impl Reader {
    const fn byte(&self) -> u8 {
        assert!(self.pos < self.text.len(), "rows_truncated_code");
        self.text.as_bytes()[self.pos]
    }

    const fn expect(&mut self, b: u8) {
        assert!(self.byte() == b, "rows_bad_separator");
        self.pos += 1;
    }

    const fn space(&mut self) {
        self.expect(b' ');
    }

    const fn span(&self, start: usize) -> &'static str {
        self.text.split_at(self.pos).0.split_at(start).1
    }

    const fn atom(&mut self) -> &'static str {
        let start = self.pos;
        while self.byte() != b' ' && self.byte() != b')' {
            let b = self.byte();
            assert!(b > 32 && b != 127 && b != b'(' && b != b'"', "rows_bad_atom");
            self.pos += 1;
        }
        assert!(self.pos != start, "rows_empty_atom");
        self.span(start)
    }

    const fn number(&mut self) -> usize {
        let bytes = self.atom().as_bytes();
        let mut i = 0;
        let mut n = 0usize;
        while i < bytes.len() {
            assert!(bytes[i].is_ascii_digit(), "rows_bad_number");
            let d = (bytes[i] - b'0') as usize;
            assert!(n <= (usize::MAX - d) / 10, "rows_number_overflow");
            n = n * 10 + d;
            i += 1;
        }
        n
    }

    // Keep escapes intact for re-emission.
    const fn quoted(&mut self) -> &'static str {
        self.expect(b'"');
        let start = self.pos;
        while self.byte() != b'"' {
            assert!(!self.byte().is_ascii_control(), "rows_bad_string");
            if self.byte() == b'\\' {
                self.pos += 1;
                match self.byte() {
                    b'\\' | b'"' | b'n' => {}
                    b'u' => {
                        self.pos += 1;
                        self.expect(b'{');
                        let mut value = 0;
                        assert!(self.byte() != b'}', "rows_empty_escape");
                        while self.byte() != b'}' {
                            let b = self.byte();
                            assert!(b.is_ascii_hexdigit(), "rows_bad_escape");
                            let d = if b <= b'9' { b - b'0' } else { (b | 32) - b'a' + 10 };
                            value = value * 16 + d as usize;
                            assert!(value <= 0x10ffff, "rows_bad_scalar");
                            self.pos += 1;
                        }
                        assert!(value < 0xd800 || value > 0xdfff, "rows_bad_scalar");
                    }
                    _ => panic!("rows_bad_escape"),
                }
            }
            self.pos += 1;
        }
        let content = self.span(start);
        self.pos += 1;
        content
    }

    const fn row(&mut self) -> u16 {
        self.space();
        self.expect(b'(');
        let mut mask = 0;
        let mut i = 0;
        while self.byte() != b')' {
            if mask != 0 {
                self.space();
            }
            let word = self.atom();
            while i < EFFECTS.len() && !eq(word, EFFECTS[i]) {
                i += 1;
            }
            assert!(i < EFFECTS.len(), "rows_bad_effect_order_or_name");
            mask |= 1 << i;
            i += 1;
        }
        self.expect(b')');
        mask
    }

    const fn expr(&mut self, code: &mut Code) -> usize {
        let id = code.len;
        assert!(id < LIMIT, "rows_node_limit");
        code.len += 1;
        let start = self.pos;
        self.expect(b'(');
        let tag = self.atom();
        let mut n = Node { start, tag, ..EMPTY };
        self.space();
        let mut arity = 0;
        if eq(tag, "call") || eq(tag, "word") {
            let index = self.number();
            if eq(tag, "call") {
                self.space();
                n.kind = Kind::Call(self.quoted());
                n.effects = self.row();
            } else {
                n.kind = Kind::Word(index);
                // A word has no row in the wire format.
                n.effects = (1 << EFFECTS.len()) - 1;
            }
            arity = NONE;
        } else if eq(tag, "opaque") {
            n.kind = Kind::Opaque(self.quoted());
            n.effects = self.row();
        } else if eq(tag, "arg") {
            let index = self.number();
            assert!(index < code.params, "rows_bad_argument");
            n.kind = Kind::Arg(index);
        } else if eq(tag, "capture") {
            self.number();
            self.space();
            self.number();
            self.space();
            let mode = self.atom();
            assert!(eq(mode, "ref") || eq(mode, "val"), "rows_bad_capture");
            self.space();
            self.quoted();
        } else if eq(tag, "str") {
            self.quoted();
        } else if eq(tag, "char") {
            let c = self.number();
            assert!(c <= 0x10ffff && (c < 0xd800 || c > 0xdfff), "rows_bad_scalar");
        } else if eq(tag, "bool") {
            let value = self.atom();
            assert!(eq(value, "true") || eq(value, "false"), "rows_bad_bool");
        } else if eq(tag, "int") {
            let value = self.atom().as_bytes();
            let mut i = if value[0] == b'-' { 1 } else { 0 };
            assert!(i < value.len(), "rows_bad_int");
            while i < value.len() {
                assert!(value[i].is_ascii_digit(), "rows_bad_int");
                i += 1;
            }
            self.space();
            self.atom();
        } else if eq(tag, "float") {
            self.quoted();
            self.space();
            self.atom();
        } else if eq(tag, "field") || eq(tag, "not") {
            arity = 1;
        } else if eq(tag, "deref") {
            n.kind = Kind::Deref;
            arity = 1;
        } else if eq(tag, "neg") {
            n.kind = Kind::Neg;
            n.effects = 1;
            arity = 1;
        } else if eq(tag, "if") {
            arity = 3;
        } else if eq(tag, "and") {
            n.kind = Kind::And;
            arity = 2;
        } else if eq(tag, "add") || eq(tag, "sub") || eq(tag, "mul") || eq(tag, "div")
            || eq(tag, "rem") || eq(tag, "shl") || eq(tag, "shr")
        {
            n.effects = 1;
            arity = 2;
        } else if eq(tag, "or") || eq(tag, "bitand") || eq(tag, "bitor") || eq(tag, "bitxor")
            || eq(tag, "eq") || eq(tag, "ne") || eq(tag, "lt") || eq(tag, "le")
            || eq(tag, "gt") || eq(tag, "ge")
        {
            arity = 2;
        } else {
            panic!("rows_unknown_expression");
        }

        let mut last = NONE;
        let mut i = 0;
        while i < arity {
            if arity == NONE && self.byte() == b')' {
                break;
            }
            if i != 0 || arity == NONE {
                self.space();
            }
            let child = self.expr(code);
            if last == NONE {
                n.first = child;
            } else {
                code.nodes[last].next = child;
            }
            last = child;
            i += 1;
        }
        if eq(tag, "field") {
            self.space();
            let name = self.quoted();
            self.space();
            n.kind = Kind::Field(name, self.number());
        }
        self.expect(b')');
        n.end = self.pos;
        code.nodes[id] = n;
        id
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spans_and_instance_rows() {
        const C: Code = parse(r#"(code 2 1 (and (call 0 "m::f" (panic alloc) (field (arg 0) "x" 0) (str "λ\"\u{0}")) (opaque "loop" (diverge io unbounded))))"#);
        let call = C.node(C.node(C.root).first);
        let field = C.node(call.first);
        assert_eq!(call.effects, 3);
        assert_eq!(&C.text[field.start..field.end], r#"(field (arg 0) "x" 0)"#);
        assert_eq!(C.node(field.next).next, NONE);
        assert_eq!(C.node(call.next).effects, 8 | 16 | 128);
    }

    #[test]
    fn generated_words_and_integer_panic() {
        const C: Code = parse("(code 2 0 (word 0 (div (int 1 u64) (call 9 \"g\" ()))))");
        assert_eq!(C.node(1).effects, 1);
        assert_eq!(C.node(3).effects, 0);
        assert_eq!(C.node(3).first, NONE);
    }

    #[test]
    #[should_panic(expected = "rows_bad_effect_order_or_name")]
    fn rejects_unordered_effects() {
        parse("(code 2 0 (opaque \"loop\" (io block)))");
    }

    #[test]
    #[should_panic(expected = "rows_node_limit")]
    fn refuses_excess_nodes() {
        let mut full = Code { len: LIMIT, ..parse("(code 2 0 (bool true))") };
        Reader { text: "(bool true)", pos: 0 }.expr(&mut full);
    }
}
