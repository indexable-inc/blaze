//! Strict DER decoding. EC keys and signatures admit at most two length octets, RSA three.

pub(crate) fn read_der_tlv<const MAX: usize>(
    input: &[u8],
    expected_tag: u8,
) -> Option<(&[u8], &[u8])> {
    let (&tag, rest) = input.split_first()?;
    if tag != expected_tag {
        return None;
    }
    let (&len_byte, rest) = rest.split_first()?;
    let (len, rest) = if (len_byte & 0x80) == 0 {
        (usize::from(len_byte), rest)
    } else {
        let count = usize::from(len_byte & 0x7f);
        if count == 0 || count > MAX {
            return None;
        }
        let (len_bytes, rest) = rest.split_at_checked(count)?;
        if *len_bytes.first()? == 0 {
            return None;
        }
        let mut val = 0usize;
        for &b in len_bytes {
            val = (val << 8) | usize::from(b);
        }
        if val < 128 {
            return None;
        }
        (val, rest)
    };
    rest.split_at_checked(len)
}

/// Reject negative integers and non-minimal sign padding. Canonical zero is allowed for RSA.
pub(crate) fn read_der_uint_bytes<const MAX: usize>(input: &[u8]) -> Option<(&[u8], &[u8])> {
    let (bytes, rest) = read_der_tlv::<MAX>(input, 0x02)?;
    let (&first, tail) = bytes.split_first()?;
    if first & 0x80 != 0 {
        return None;
    }
    if first == 0 && !tail.is_empty() {
        if *tail.first()? & 0x80 == 0 {
            return None;
        }
        return Some((tail, rest));
    }
    Some((bytes, rest))
}
