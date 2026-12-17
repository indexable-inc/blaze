//! Stream large artifacts through one fixed buffer for the script hashers.
use std::{fs::File, io::{ErrorKind, Read}, path::Path};

pub(super) fn visit(
    path: &Path,
    mut consume: impl FnMut(&[u8]) -> Result<(), String>,
) -> Result<(), String> {
    let mut file = File::open(path).map_err(|e| format!("opening {}: {e}", path.display()))?;
    let mut buffer = [0u8; 64 * 1024];
    loop {
        let n = match file.read(&mut buffer) {
            Ok(0) => return Ok(()),
            Ok(n) => n,
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("reading {}: {e}", path.display())),
        };
        let chunk = buffer.get(..n)
            .ok_or_else(|| format!("reading {}: invalid byte count {n}", path.display()))?;
        consume(chunk)?;
    }
}
