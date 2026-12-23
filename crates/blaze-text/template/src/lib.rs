/// A cursor over the static template. Literal braces stay doubled until output.
#[derive(Clone, Copy)]
pub struct Parts(&'static str);

impl Parts {
    pub const fn new(template: &'static str) -> Self { Self(template) }
    /// Return the text before the next hole and its options, without the colon.
    pub const fn next(&mut self) -> Option<(&'static str, &'static str)> {
        let text = self.0;
        let bytes = text.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            let byte = bytes[i];
            if byte != b'{' && byte != b'}' {
                i += 1;
                continue;
            }
            if i + 1 < bytes.len() && bytes[i + 1] == byte {
                i += 2;
                continue;
            }
            if byte == b'}' {
                panic!("double a literal closing brace");
            }
            let (before, rest) = text.split_at(i);
            let start = if i + 1 < bytes.len() && bytes[i + 1] == b':' { 2 } else { 1 };
            let mut end = start;
            while end < rest.len() && rest.as_bytes()[end] != b'}' {
                end += 1;
            }
            if end == rest.len() {
                panic!("close the text hole");
            }
            self.0 = rest.split_at(end + 1).1;
            return Some((before, rest.split_at(end).0.split_at(start).1));
        }
        None
    }

    pub const fn remaining(self) -> &'static str {
        self.0
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Field {
    pub(crate) before: &'static str,
    pub(crate) align: u8,
    pub(crate) width: usize,
    pub(crate) debug: bool,
}

const EMPTY: Field = Field { before: "", align: 0, width: 0, debug: false };

// Rendering has the same arity limit as bstd::fmt::FmtArgs. Text itself has none.
pub(crate) struct Layout {
    pub(crate) fields: [Field; 8],
    pub(crate) tail: &'static str,
}

pub(crate) const fn layout(mut parts: Parts, count: usize) -> Layout {
    let mut fields = [EMPTY; 8];
    let mut index = 0;
    while let Some((before, options)) = parts.next() {
        if index >= count {
            panic!("text and holes disagree");
        }
        let mut field = EMPTY;
        field.before = before;
        let mut i = 0;
        let bytes = options.as_bytes();
        if !bytes.is_empty() {
            if i < bytes.len() && (bytes[i] == b'<' || bytes[i] == b'>' || bytes[i] == b'^') {
                field.align = bytes[i];
                i += 1;
                while i < bytes.len() && bytes[i] >= b'0' && bytes[i] <= b'9' {
                    field.width = field.width * 10 + (bytes[i] - b'0') as usize;
                    i += 1;
                }
            }
            if i < bytes.len() && bytes[i] == b'?' {
                field.debug = true;
                i += 1;
            }
        }
        if i != bytes.len() {
            panic!("use plain, debug or explicit alignment and a literal width for output");
        }
        fields[index] = field;
        index += 1;
    }
    if index != count {
        panic!("text and holes disagree");
    }
    Layout { fields, tail: parts.remaining() }
}

#[cfg(test)]
mod tests {
    use super::{Parts, Layout, layout};

    const TWO: Layout = layout(Parts::new("{{λ}} {} has {:>4?}!"), 2);
    const NONE: Layout = layout(Parts::new("{{}}"), 0);

    #[test]
    fn fixed_text_and_options() {
        assert_eq!(TWO.fields[0].before, "{{λ}} ");
        assert_eq!(TWO.fields[1].before, " has ");
        assert_eq!(TWO.fields[1].align, b'>');
        assert_eq!(TWO.fields[1].width, 4);
        assert!(TWO.fields[1].debug);
        assert_eq!(TWO.tail, "!");
        assert_eq!(NONE.tail, "{{}}");
    }

    #[test]
    fn library_can_read_options_without_rendering() {
        let mut p = Parts::new("select {} where id={:08x}");
        assert_eq!(p.next(), Some(("select ", "")));
        assert_eq!(p.next(), Some((" where id=", "08x")));
        assert_eq!(p.next(), None);
        assert_eq!(p.remaining(), "");
    }
}
