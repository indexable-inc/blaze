//! Minimal RFC 8949 CBOR decoder for flecs-snapshot DAG-CBOR documents.
//!
//! Handles major types 0..=7, definite and indefinite byte strings, text strings, arrays and maps,
//! tags (including DAG-CBOR tag 42 CIDs), IEEE 754 f16/f32/f64 floats, booleans and null, with
//! explicit nesting, item-count and byte-length bounds.

use std::collections::BTreeMap;

/// Maximum container/tag nesting depth.
const MAX_DEPTH: usize = 64;
/// Maximum total CBOR items decoded in one document.
const MAX_ITEMS: usize = 1_000_000;
/// Maximum byte length of a single decoded byte or text string.
const MAX_BYTES: usize = 64 * 1024 * 1024;

#[derive(Clone, Debug, PartialEq)]
pub enum Cbor {
    Null,
    Bool(bool),
    Integer(i128),
    Float(f64),
    Bytes(Vec<u8>),
    String(String),
    List(Vec<Cbor>),
    Map(BTreeMap<String, Cbor>),
    Tag(u64, Box<Cbor>),
}

/// Decodes one CBOR data item from `bytes`, rejecting trailing bytes.
pub fn decode(bytes: &[u8]) -> Result<Cbor, String> {
    let mut dec = Decoder { bytes, pos: 0, items: 0 };
    let val = dec.decode_value(0)?;
    if dec.pos != bytes.len() {
        return Err(format!("trailing {} byte(s) after CBOR value", bytes.len() - dec.pos));
    }
    Ok(val)
}

struct Decoder<'a> {
    bytes: &'a [u8],
    pos: usize,
    items: usize,
}

impl<'a> Decoder<'a> {
    fn remaining(&self) -> usize {
        self.bytes.len() - self.pos
    }

    fn bump_items(&mut self) -> Result<(), String> {
        self.items += 1;
        if self.items > MAX_ITEMS {
            return Err(format!("CBOR item limit ({MAX_ITEMS}) exceeded"));
        }
        Ok(())
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn read_u8(&mut self) -> Result<u8, String> {
        let b = *self.bytes.get(self.pos).ok_or("unexpected EOF")?;
        self.pos += 1;
        Ok(b)
    }

    fn read_array<const N: usize>(&mut self) -> Result<[u8; N], String> {
        let slice = self.read_slice(N)?;
        let mut out = [0u8; N];
        out.copy_from_slice(slice);
        Ok(out)
    }

    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], String> {
        if len > self.remaining() {
            return Err("unexpected EOF".into());
        }
        let s = &self.bytes[self.pos..self.pos + len];
        self.pos += len;
        Ok(s)
    }

    fn read_arg(&mut self, ai: u8) -> Result<u64, String> {
        match ai {
            0..=23 => Ok(u64::from(ai)),
            24 => Ok(u64::from(self.read_u8()?)),
            25 => Ok(u64::from(u16::from_be_bytes(self.read_array::<2>()?))),
            26 => Ok(u64::from(u32::from_be_bytes(self.read_array::<4>()?))),
            27 => Ok(u64::from_be_bytes(self.read_array::<8>()?)),
            _ => Err(format!("invalid additional info {ai}")),
        }
    }

    fn read_len(&mut self, ai: u8) -> Result<usize, String> {
        let n = self.read_arg(ai)?;
        usize::try_from(n).map_err(|_| format!("length {n} exceeds usize"))
    }

    fn decode_bytes(&mut self, ai: u8) -> Result<Vec<u8>, String> {
        if ai != 31 {
            let len = self.read_len(ai)?;
            if len > MAX_BYTES {
                return Err(format!("byte string length {len} exceeds limit ({MAX_BYTES})"));
            }
            return Ok(self.read_slice(len)?.to_vec());
        }
        let mut out = Vec::new();
        loop {
            match self.peek() {
                Some(0xff) => {
                    self.pos += 1;
                    return Ok(out);
                }
                None => return Err("unterminated indefinite byte string".into()),
                _ => {}
            }
            let head = self.read_u8()?;
            let major = head >> 5;
            let chunk_ai = head & 0x1f;
            if major != 2 || chunk_ai == 31 {
                return Err("indefinite byte string chunk must be definite byte string".into());
            }
            let len = self.read_len(chunk_ai)?;
            if out.len().saturating_add(len) > MAX_BYTES {
                return Err(format!("byte string exceeds limit ({MAX_BYTES})"));
            }
            out.extend_from_slice(self.read_slice(len)?);
        }
    }

    fn decode_text(&mut self, ai: u8) -> Result<String, String> {
        if ai != 31 {
            let len = self.read_len(ai)?;
            if len > MAX_BYTES {
                return Err(format!("text string length {len} exceeds limit ({MAX_BYTES})"));
            }
            let raw = self.read_slice(len)?;
            let s = core::str::from_utf8(raw).map_err(|_| "invalid UTF-8 in text string")?;
            return Ok(s.to_owned());
        }
        let mut out = String::new();
        loop {
            match self.peek() {
                Some(0xff) => {
                    self.pos += 1;
                    return Ok(out);
                }
                None => return Err("unterminated indefinite text string".into()),
                _ => {}
            }
            let head = self.read_u8()?;
            let major = head >> 5;
            let chunk_ai = head & 0x1f;
            if major != 3 || chunk_ai == 31 {
                return Err("indefinite text string chunk must be definite text string".into());
            }
            let len = self.read_len(chunk_ai)?;
            if out.len().saturating_add(len) > MAX_BYTES {
                return Err(format!("text string exceeds limit ({MAX_BYTES})"));
            }
            let raw = self.read_slice(len)?;
            let s = core::str::from_utf8(raw).map_err(|_| "invalid UTF-8 in text string")?;
            out.push_str(s);
        }
    }

    fn decode_value(&mut self, depth: usize) -> Result<Cbor, String> {
        self.bump_items()?;
        let head = self.read_u8()?;
        let major = head >> 5;
        let ai = head & 0x1f;
        match major {
            0 => Ok(Cbor::Integer(i128::from(self.read_arg(ai)?))),
            1 => Ok(Cbor::Integer(-1 - i128::from(self.read_arg(ai)?))),
            2 => Ok(Cbor::Bytes(self.decode_bytes(ai)?)),
            3 => Ok(Cbor::String(self.decode_text(ai)?)),
            4 => {
                if depth >= MAX_DEPTH {
                    return Err(format!("nesting depth limit ({MAX_DEPTH}) exceeded"));
                }
                if ai == 31 {
                    let mut list = Vec::new();
                    loop {
                        match self.peek() {
                            Some(0xff) => {
                                self.pos += 1;
                                return Ok(Cbor::List(list));
                            }
                            None => return Err("unterminated indefinite array".into()),
                            _ => list.push(self.decode_value(depth + 1)?),
                        }
                    }
                }
                let len = self.read_len(ai)?;
                if len > self.remaining() {
                    return Err("unexpected EOF".into());
                }
                let mut list = Vec::with_capacity(len.min(1024));
                for _ in 0..len {
                    list.push(self.decode_value(depth + 1)?);
                }
                Ok(Cbor::List(list))
            }
            5 => {
                if depth >= MAX_DEPTH {
                    return Err(format!("nesting depth limit ({MAX_DEPTH}) exceeded"));
                }
                let mut map = BTreeMap::new();
                if ai == 31 {
                    loop {
                        match self.peek() {
                            Some(0xff) => {
                                self.pos += 1;
                                return Ok(Cbor::Map(map));
                            }
                            None => return Err("unterminated indefinite map".into()),
                            _ => {
                                let Cbor::String(k) = self.decode_value(depth + 1)? else {
                                    return Err("map key must be a text string".into());
                                };
                                let v = self.decode_value(depth + 1)?;
                                if map.insert(k, v).is_some() {
                                    return Err("duplicate map key".into());
                                }
                            }
                        }
                    }
                }
                let len = self.read_len(ai)?;
                if len > self.remaining() / 2 {
                    return Err("unexpected EOF".into());
                }
                for _ in 0..len {
                    let Cbor::String(k) = self.decode_value(depth + 1)? else {
                        return Err("map key must be a text string".into());
                    };
                    let v = self.decode_value(depth + 1)?;
                    if map.insert(k, v).is_some() {
                        return Err("duplicate map key".into());
                    }
                }
                Ok(Cbor::Map(map))
            }
            6 => {
                if depth >= MAX_DEPTH {
                    return Err(format!("nesting depth limit ({MAX_DEPTH}) exceeded"));
                }
                let tag = self.read_arg(ai)?;
                let inner = self.decode_value(depth + 1)?;
                Ok(Cbor::Tag(tag, Box::new(inner)))
            }
            7 => match ai {
                20 => Ok(Cbor::Bool(false)),
                21 => Ok(Cbor::Bool(true)),
                22 => Ok(Cbor::Null),
                25 => Ok(Cbor::Float(f16_to_f64(u16::from_be_bytes(self.read_array::<2>()?)))),
                26 => Ok(Cbor::Float(f64::from(f32::from_bits(u32::from_be_bytes(
                    self.read_array::<4>()?,
                ))))),
                27 => Ok(Cbor::Float(f64::from_bits(u64::from_be_bytes(
                    self.read_array::<8>()?,
                )))),
                31 => Err("unexpected break stop code".into()),
                _ => Err(format!("unsupported simple value {ai}")),
            },
            _ => unreachable!("3-bit major type"),
        }
    }
}

/// Converts an IEEE 754 binary16 bit pattern to `f64`.
fn f16_to_f64(bits: u16) -> f64 {
    let neg = (bits & 0x8000) != 0;
    let exp = (bits >> 10) & 0x1f;
    let mant = bits & 0x03ff;
    let sign = if neg { 1u64 << 63 } else { 0 };
    match exp {
        0 => {
            if mant == 0 {
                f64::from_bits(sign)
            } else {
                let v = f64::from(mant) / 16_777_216.0;
                if neg { -v } else { v }
            }
        }
        31 => {
            if mant == 0 {
                if neg { f64::NEG_INFINITY } else { f64::INFINITY }
            } else {
                f64::from_bits(sign | 0x7ff8_0000_0000_0000 | (u64::from(mant) << 42))
            }
        }
        _ => f64::from_bits(sign | ((u64::from(exp) + 1008) << 52) | (u64::from(mant) << 42)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn integers() {
        assert_eq!(decode(&[0x00]).unwrap(), Cbor::Integer(0));
        assert_eq!(decode(&[0x17]).unwrap(), Cbor::Integer(23));
        assert_eq!(decode(&[0x18, 0x18]).unwrap(), Cbor::Integer(24));
        assert_eq!(decode(&[0x19, 0x03, 0xe8]).unwrap(), Cbor::Integer(1000));
        assert_eq!(decode(&[0x1a, 0x00, 0x0f, 0x42, 0x40]).unwrap(), Cbor::Integer(1_000_000));
        assert_eq!(
            decode(&[0x1b, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]).unwrap(),
            Cbor::Integer(i128::from(u64::MAX))
        );

        assert_eq!(decode(&[0x20]).unwrap(), Cbor::Integer(-1));
        assert_eq!(decode(&[0x37]).unwrap(), Cbor::Integer(-24));
        assert_eq!(decode(&[0x38, 0x63]).unwrap(), Cbor::Integer(-100));
        assert_eq!(decode(&[0x39, 0x03, 0xe7]).unwrap(), Cbor::Integer(-1000));
        assert_eq!(
            decode(&[0x3b, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]).unwrap(),
            Cbor::Integer(-1 - i128::from(u64::MAX))
        );
    }

    #[test]
    fn bytes_and_text() {
        assert_eq!(decode(&[0x40]).unwrap(), Cbor::Bytes(vec![]));
        assert_eq!(decode(&[0x44, 1, 2, 3, 4]).unwrap(), Cbor::Bytes(vec![1, 2, 3, 4]));
        // Indefinite byte string: [_ h'0102', h'030405']
        assert_eq!(
            decode(&[0x5f, 0x42, 1, 2, 0x43, 3, 4, 5, 0xff]).unwrap(),
            Cbor::Bytes(vec![1, 2, 3, 4, 5])
        );

        assert_eq!(decode(&[0x60]).unwrap(), Cbor::String(String::new()));
        assert_eq!(decode(&[0x64, b'I', b'E', b'T', b'F']).unwrap(), Cbor::String("IETF".into()));
        // Indefinite text string: [_ "strea", "ming"]
        assert_eq!(
            decode(&[0x7f, 0x65, b's', b't', b'r', b'e', b'a', 0x64, b'm', b'i', b'n', b'g', 0xff])
                .unwrap(),
            Cbor::String("streaming".into())
        );

        // Invalid UTF-8 rejected.
        assert!(decode(&[0x62, 0xff, 0xfe]).is_err());
        // Nested indefinite chunk rejected.
        assert!(decode(&[0x5f, 0x5f, 0xff, 0xff]).is_err());
        assert!(decode(&[0x7f, 0x41, b'a', 0xff]).is_err());
    }

    #[test]
    fn arrays_and_maps() {
        // [1, [2, 3], [4, 5]]
        assert_eq!(
            decode(&[0x83, 0x01, 0x82, 0x02, 0x03, 0x82, 0x04, 0x05]).unwrap(),
            Cbor::List(vec![
                Cbor::Integer(1),
                Cbor::List(vec![Cbor::Integer(2), Cbor::Integer(3)]),
                Cbor::List(vec![Cbor::Integer(4), Cbor::Integer(5)]),
            ])
        );
        // Indefinite array: [_ 1, [_ 2, 3]]
        assert_eq!(
            decode(&[0x9f, 0x01, 0x9f, 0x02, 0x03, 0xff, 0xff]).unwrap(),
            Cbor::List(vec![Cbor::Integer(1), Cbor::List(vec![Cbor::Integer(2), Cbor::Integer(3)])])
        );

        // {"a": 1, "b": [2, 3]}
        let mut expected = BTreeMap::new();
        expected.insert("a".into(), Cbor::Integer(1));
        expected.insert("b".into(), Cbor::List(vec![Cbor::Integer(2), Cbor::Integer(3)]));
        assert_eq!(
            decode(&[0xa2, 0x61, b'a', 0x01, 0x61, b'b', 0x82, 0x02, 0x03]).unwrap(),
            Cbor::Map(expected.clone())
        );
        // Indefinite map
        assert_eq!(
            decode(&[0xbf, 0x61, b'a', 0x01, 0x61, b'b', 0x9f, 0x02, 0x03, 0xff, 0xff]).unwrap(),
            Cbor::Map(expected)
        );
        // Non-string key rejected.
        assert!(decode(&[0xa1, 0x01, 0x02]).is_err());
        // Duplicate key rejected.
        assert!(decode(&[0xa2, 0x61, b'a', 0x01, 0x61, b'a', 0x02]).is_err());
    }

    #[test]
    fn tags_and_simples() {
        assert_eq!(decode(&[0xf4]).unwrap(), Cbor::Bool(false));
        assert_eq!(decode(&[0xf5]).unwrap(), Cbor::Bool(true));
        assert_eq!(decode(&[0xf6]).unwrap(), Cbor::Null);
        // Tag 42 (DAG-CBOR CID link)
        assert_eq!(
            decode(&[0xd8, 0x2a, 0x43, 0x00, 0x01, 0x71]).unwrap(),
            Cbor::Tag(42, Box::new(Cbor::Bytes(vec![0x00, 0x01, 0x71])))
        );
        // Unsupported simple (undefined = 23) and stray break (31)
        assert!(decode(&[0xf7]).is_err());
        assert!(decode(&[0xff]).is_err());
    }

    #[test]
    fn floats() {
        // f16 RFC 8949 Appendix A vectors
        assert_eq!(decode(&[0xf9, 0x00, 0x00]).unwrap(), Cbor::Float(0.0));
        let Cbor::Float(neg_zero) = decode(&[0xf9, 0x80, 0x00]).unwrap() else { panic!() };
        assert!(neg_zero == 0.0 && neg_zero.is_sign_negative());
        assert_eq!(decode(&[0xf9, 0x3c, 0x00]).unwrap(), Cbor::Float(1.0));
        assert_eq!(decode(&[0xf9, 0x3e, 0x00]).unwrap(), Cbor::Float(1.5));
        assert_eq!(decode(&[0xf9, 0x7b, 0xff]).unwrap(), Cbor::Float(65504.0));
        assert_eq!(decode(&[0xf9, 0x00, 0x01]).unwrap(), Cbor::Float(5.960_464_477_539_063e-8));
        assert_eq!(decode(&[0xf9, 0x04, 0x00]).unwrap(), Cbor::Float(6.103_515_625e-5));
        assert_eq!(decode(&[0xf9, 0xc4, 0x00]).unwrap(), Cbor::Float(-4.0));
        assert_eq!(decode(&[0xf9, 0x7c, 0x00]).unwrap(), Cbor::Float(f64::INFINITY));
        assert_eq!(decode(&[0xf9, 0xfc, 0x00]).unwrap(), Cbor::Float(f64::NEG_INFINITY));
        let Cbor::Float(nan) = decode(&[0xf9, 0x7e, 0x00]).unwrap() else { panic!() };
        assert!(nan.is_nan());

        // f32: 100000.0
        assert_eq!(decode(&[0xfa, 0x47, 0xc3, 0x50, 0x00]).unwrap(), Cbor::Float(100_000.0));
        // f64: 1.1
        assert_eq!(
            decode(&[0xfb, 0x3f, 0xf1, 0x99, 0x99, 0x99, 0x99, 0x99, 0x9a]).unwrap(),
            Cbor::Float(1.1)
        );
    }

    #[test]
    fn errors_and_limits() {
        assert!(decode(&[]).is_err());
        assert!(decode(&[0x00, 0x01]).is_err());
        assert!(decode(&[0x19, 0x01]).is_err());
        // Huge declared array length does not OOM.
        assert!(decode(&[0x9a, 0x7f, 0xff, 0xff, 0xff]).is_err());
        assert!(decode(&[0xba, 0x7f, 0xff, 0xff, 0xff]).is_err());
        // Nesting depth > MAX_DEPTH rejected.
        let mut deep = vec![0x81; MAX_DEPTH + 1];
        deep.push(0x00);
        assert!(decode(&deep).is_err());
        // Exact MAX_DEPTH accepted.
        let mut ok_deep = vec![0x81; MAX_DEPTH];
        ok_deep.push(0x00);
        assert!(decode(&ok_deep).is_ok());
    }
}
