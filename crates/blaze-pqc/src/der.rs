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
        if count == 0 || count == 127 || count > MAX || count > core::mem::size_of::<usize>() {
            return None;
        }
        let (len_bytes, rest) = (rest.get(..count)?, rest.get(count..)?);
        if *len_bytes.first()? == 0 {
            return None;
        }
        let mut val = 0usize;
        for &b in len_bytes {
            val = val.checked_mul(256)?.checked_add(usize::from(b))?;
        }
        if val < 128 {
            return None;
        }
        (val, rest)
    };
    Some((rest.get(..len)?, rest.get(len..)?))
}

/// Accept exactly the attribute-free PKCS#8 v0 form for the given DER AlgorithmIdentifier.
pub(crate) fn read_pkcs8<'a, const MAX: usize>(input: &'a [u8], alg: &[u8]) -> Option<&'a [u8]> {
    let (seq, []) = read_der_tlv::<MAX>(input, 0x30)? else {
        return None;
    };
    let ([0], rest) = read_der_tlv::<MAX>(seq, 0x02)? else {
        return None;
    };
    let (key, []) = read_der_tlv::<MAX>(rest.strip_prefix(alg)?, 0x04)? else {
        return None;
    };
    Some(key)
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

#[cfg(test)]
mod tests {
    use super::{read_der_uint_bytes, read_pkcs8};

    #[test]
    fn der_lengths_and_unsigned_integers_are_minimal() {
        for bad in [
            &[2, 0x80, 0, 0][..],
            &[2, 0x81, 1, 1],
            &[2, 0x82, 0, 1, 1],
            &[2, 2, 1],
            &[2, 0],
            &[2, 1, 0x80],
            &[2, 2, 0, 1],
        ] {
            assert!(read_der_uint_bytes::<3>(bad).is_none());
        }
        assert_eq!(read_der_uint_bytes::<3>(&[2, 2, 0, 128]), Some((&[128][..], &[][..])));
    }

    #[test]
    fn private_key_info_requires_exact_envelope() {
        let alg = &[0x30, 3, 6, 1, 42];
        let mut der = [0x30, 11, 2, 1, 0, 0x30, 3, 6, 1, 42, 4, 1, 7, 0];
        assert_eq!(read_pkcs8::<3>(&der[..13], alg), Some(&[7][..]));
        assert!(read_pkcs8::<3>(&der, alg).is_none());
        der[1] = 12;
        assert!(read_pkcs8::<3>(&der, alg).is_none());
        der[1] = 11;
        der[4] = 1;
        assert!(read_pkcs8::<3>(&der[..13], alg).is_none());
    }
}
