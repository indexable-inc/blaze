use std::io::{Error, ErrorKind, Result};

pub fn invalid() -> Error {
    ErrorKind::InvalidData.into()
}

fn checksum(bytes: &[u8]) -> u32 {
    let mut hash = 2166136261u32;
    for &byte in bytes {
        hash = (hash ^ u32::from(byte)).wrapping_mul(16777619);
    }
    hash
}

pub fn seal(number: u64, payload: &[u8]) -> Result<Vec<u8>> {
    let len = u32::try_from(payload.len()).map_err(|_| invalid())?;
    let mut bytes = len.to_le_bytes().to_vec();
    bytes.extend_from_slice(&number.to_le_bytes());
    bytes.extend_from_slice(payload);
    bytes.extend_from_slice(&checksum(&bytes).to_le_bytes());
    Ok(bytes)
}

// None means a torn tail. Even that is an error in a published file.
pub fn parse(bytes: &[u8]) -> Result<Option<(u64, &[u8])>> {
    if bytes.len() < 16 {
        return Ok(None);
    }
    let len = u32::from_le_bytes(bytes[..4].try_into().map_err(|_| invalid())?) as usize;
    if len > bytes.len() - 16 {
        return Ok(None);
    }
    let end = 12 + len;
    if len != bytes.len() - 16 || checksum(&bytes[..end]).to_le_bytes() != bytes[end..] {
        return Err(invalid());
    }
    let number = u64::from_le_bytes(bytes[4..12].try_into().map_err(|_| invalid())?);
    Ok(Some((number, &bytes[12..end])))
}
