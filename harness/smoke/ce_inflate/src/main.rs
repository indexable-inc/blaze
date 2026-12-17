//! Inflates 4 MiB with miniz_oxide at run time and, with the feature `const`, in a constant
//! too, which the program checks against what it computes.

const DEFLATED: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/data.deflate"));

fn inflate() -> Result<(usize, u32), miniz_oxide::inflate::DecompressError> {
    let out = miniz_oxide::inflate::decompress_to_vec(DEFLATED)?;
    let mut hash = 0x811c_9dc5u32;
    for &b in &out {
        hash = (hash ^ u32::from(b)).wrapping_mul(0x0100_0193);
    }
    Ok((out.len(), hash))
}

#[cfg(feature = "const")]
const AT_COMPILE_TIME: Option<(usize, u32)> = match inflate() {
    Ok(result) => Some(result),
    Err(_) => None,
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let at_run_time = inflate()?;
    #[cfg(feature = "const")]
    assert_eq!(AT_COMPILE_TIME, Some(at_run_time), "the constant is not what the program computes");
    println!("inflated {} bytes, FNV-1a {}", at_run_time.0, at_run_time.1);
    Ok(())
}
