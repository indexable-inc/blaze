//! Independent reads of the native writers' binary fixtures.

#[track_caller]
pub fn offset(value: impl Into<u64>) -> usize {
    let value = value.into();
    let Ok(index) = usize::try_from(value) else {
        panic!("file offset {value:#x} exceeds the host address space");
    };
    index
}

#[track_caller]
pub fn u32_at(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(core::array::from_fn(|i| bytes[at + i]))
}

#[track_caller]
pub fn u64_at(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(core::array::from_fn(|i| bytes[at + i]))
}

#[track_caller]
pub fn cstr(bytes: &[u8], at: usize) -> &[u8] {
    let tail = &bytes[at..];
    let Some(end) = tail.iter().position(|&byte| byte == 0) else {
        panic!("unterminated string at {at:#x}");
    };
    &tail[..end]
}
