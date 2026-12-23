//! Self-delimiting values. A frame must consume its entire payload.
pub trait Codec: Sized {
    /// Include the type name and ordered field names and shapes. Use balanced
    /// delimiters and no top-level commas so a tuple preserves field boundaries.
    fn shape() -> String;
    fn encode(&self, out: &mut Vec<u8>);
    /// Consume one value. Discard the input on failure.
    fn decode(input: &mut &[u8]) -> Option<Self>;
}

macro_rules! integers {
    ($($ty:ty => $wire:ty),*) => {$(
        impl Codec for $ty {
            fn shape() -> String {
                String::from(stringify!($ty))
            }
            fn encode(&self, out: &mut Vec<u8>) {
                out.extend_from_slice(&(*self as $wire).to_le_bytes());
            }
            fn decode(input: &mut &[u8]) -> Option<Self> {
                let (bytes, rest) = input.split_at_checked(core::mem::size_of::<$wire>())?;
                *input = rest;
                Self::try_from(<$wire>::from_le_bytes(bytes.try_into().ok()?)).ok()
            }
        }
    )*};
}

integers!(
    u8 => u8, u16 => u16, u32 => u32, u64 => u64, u128 => u128, usize => u64,
    i8 => i8, i16 => i16, i32 => i32, i64 => i64, i128 => i128, isize => i64
);

impl Codec for bool {
    fn shape() -> String {
        String::from("bool")
    }
    fn encode(&self, out: &mut Vec<u8>) {
        out.push(*self as u8);
    }
    fn decode(input: &mut &[u8]) -> Option<Self> {
        match u8::decode(input)? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }
}

impl Codec for String {
    fn shape() -> String {
        String::from("String")
    }
    fn encode(&self, out: &mut Vec<u8>) {
        self.as_str().write_row(out);
    }
    fn decode(input: &mut &[u8]) -> Option<Self> {
        let len = usize::decode(input)?;
        let (bytes, rest) = input.split_at_checked(len)?;
        *input = rest;
        Some(String::from(core::str::from_utf8(bytes).ok()?))
    }
}

macro_rules! tuple {
    ($($ty:ident $index:tt),+) => {
        impl<$($ty: Codec),+> Codec for ($($ty,)+) {
            fn shape() -> String {
                let mut shape = String::from("(");
                $(shape.push_str(&$ty::shape()); shape.push(',');)+
                shape.push(')');
                shape
            }
            fn encode(&self, out: &mut Vec<u8>) {
                $(self.$index.encode(out);)+
            }
            fn decode(input: &mut &[u8]) -> Option<Self> {
                Some(($($ty::decode(input)?,)+))
            }
        }
    };
}

tuple!(A 0);
tuple!(A 0, B 1);
tuple!(A 0, B 1, C 2);

#[cfg(test)]
mod tests {
    use super::Codec;

    #[test]
    fn nested_fields_preserve_boundaries() {
        type Event = (String, (bool, i32), u64);
        let row = (String::from("é\0"), (true, -42i32), u64::MAX);
        let mut bytes = Vec::new();
        row.encode(&mut bytes);
        for n in 0..bytes.len() {
            assert!(Event::decode(&mut &bytes[..n]).is_none());
        }
        let mut input = bytes.as_slice();
        assert!(Event::decode(&mut input) == Some(row));
        assert!(input.is_empty());
        assert!(Event::shape() != <(String, (bool, u32), u64)>::shape());
    }

    #[test]
    fn rejects_invalid_bool_length_and_utf8() {
        assert!(Vec::<u8>::decode(&mut &[255; 8][..]).is_none());
        assert!(bool::decode(&mut &[2][..]).is_none());
        assert!(String::decode(&mut &[255; 8][..]).is_none());
        assert!(String::decode(&mut &[1, 0, 0, 0, 0, 0, 0, 0, 255][..]).is_none());
    }
}

// Separate modes keep the blanket impls disjoint even if a reference implements Codec.
pub enum Owned {}
pub enum Borrowed {}

pub trait Encode<Mode> {
    type Row: Codec;
    fn write_row(self, out: &mut Vec<u8>);
}

impl<T: Codec> Encode<Owned> for T {
    type Row = T;
    fn write_row(self, out: &mut Vec<u8>) {
        self.encode(out);
    }
}

impl<T: Codec> Encode<Borrowed> for &T {
    type Row = T;
    fn write_row(self, out: &mut Vec<u8>) {
        self.encode(out);
    }
}

impl Encode<Borrowed> for &str {
    type Row = String;
    fn write_row(self, out: &mut Vec<u8>) {
        self.len().encode(out);
        out.extend_from_slice(self.as_bytes());
    }
}

impl<T: Codec> Codec for Option<T> {
    fn shape() -> String {
        format!("Option<{}>", T::shape())
    }
    fn encode(&self, out: &mut Vec<u8>) {
        self.is_some().encode(out);
        if let Some(value) = self {
            value.encode(out);
        }
    }
    fn decode(input: &mut &[u8]) -> Option<Self> {
        if bool::decode(input)? { Some(Some(T::decode(input)?)) } else { Some(None) }
    }
}

impl<T: Codec> Codec for Vec<T> {
    fn shape() -> String {
        format!("Vec<{}>", T::shape())
    }
    fn encode(&self, out: &mut Vec<u8>) {
        self.len().encode(out);
        for value in self {
            let before = out.len();
            value.encode(out);
            // Even an empty record must cost one byte of vector input.
            if out.len() == before { out.push(0); }
        }
    }
    fn decode(input: &mut &[u8]) -> Option<Self> {
        let len = usize::decode(input)?;
        if len > input.len() { return None; }
        let mut values = Vec::new();
        for _ in 0..len {
            let before = input.len();
            let value = T::decode(input)?;
            if input.len() == before && u8::decode(input)? != 0 { return None; }
            values.push(value);
        }
        Some(values)
    }
}

/// Struct declarations precede the types that use them.
pub struct RowType {
    pub ty: String,
    pub declarations: Vec<String>,
}

/// Parse only the codec grammar. Never splice arbitrary frame text into a cell.
pub fn row_type(shape: &str) -> Option<RowType> {
    let mut parser = Shape { rest: shape, records: Vec::new() };
    let ty = parser.ty(64)?;
    if !parser.rest.is_empty() { return None; }
    Some(RowType { ty, declarations: parser.records.into_iter().map(|(_, decl)| decl).collect() })
}

struct Shape<'a> {
    rest: &'a str,
    records: Vec<(&'a str, String)>,
}

impl<'a> Shape<'a> {
    fn eat(&mut self, token: char) -> bool {
        if let Some(rest) = self.rest.strip_prefix(token) {
            self.rest = rest;
            return true;
        }
        false
    }

    fn ident(&mut self) -> Option<&'a str> {
        let n = self.rest.bytes().take_while(|b| b.is_ascii_alphanumeric() || *b == b'_').count();
        let (name, rest) = self.rest.split_at(n);
        if name.as_bytes().first()?.is_ascii_digit() || name == "_" { return None; }
        self.rest = rest;
        Some(name)
    }

    fn ty(&mut self, depth: usize) -> Option<String> {
        let next = depth.checked_sub(1)?;
        if self.eat('(') {
            let mut tuple = String::from("(");
            for _ in 0..3 {
                tuple.push_str(&self.ty(next)?);
                tuple.push(',');
                if !self.eat(',') { return None; }
                if self.eat(')') {
                    tuple.push(')');
                    return Some(tuple);
                }
            }
            return None;
        }
        let name = self.ident()?;
        match name {
            "Vec" | "Option" => {
                if !self.eat('<') { return None; }
                let inner = self.ty(next)?;
                if !self.eat('>') { return None; }
                Some(format!("{name}<{inner}>"))
            }
            "String" | "bool" | "u8" | "u16" | "u32" | "u64" | "u128" | "usize"
            | "i8" | "i16" | "i32" | "i64" | "i128" | "isize" => Some(name.to_string()),
            _ => {
                if !self.eat('{') { return None; }
                let mut decl = format!("struct {name}{{");
                while !self.eat('}') {
                    let field = self.ident()?;
                    if !self.eat(':') { return None; }
                    let ty = self.ty(next)?;
                    decl.push_str(&format!("{field}:{ty}"));
                    if self.eat('}') { break; }
                    if !self.eat(',') { return None; }
                    decl.push(',');
                }
                decl.push('}');
                for (seen, old) in &self.records {
                    if *seen == name {
                        return (old == &decl).then(|| name.to_string());
                    }
                }
                self.records.push((name, decl));
                Some(name.to_string())
            }
        }
    }
}
