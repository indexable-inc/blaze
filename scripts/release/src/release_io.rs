#![forbid(unsafe_code)]

//! Hash compressed and raw release bytes from the same stream.

use std::{
    fs,
    io::{self, BufRead, Read, Seek, Write},
    process::{Command, Stdio},
};

use blaze_fetch::digest::{Algo, Hashed, Hashing};
use blaze_script::TempDir;

pub(crate) fn hash_stream(input: impl Read, mut out: impl Write, algo: Algo) -> io::Result<Hashed> {
    let mut reader = io::BufReader::with_capacity(64 * 1024, input);
    let mut hash = Hashing::new(algo);
    loop {
        let chunk = match reader.fill_buf() {
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            result => result?,
        };
        if chunk.is_empty() {
            return Ok(hash.finish());
        }
        let len = chunk.len();
        hash.update(chunk);
        out.write_all(chunk)?;
        reader.consume(len);
    }
}

pub(crate) fn archive_command(mut command: Command) -> Command {
    // Drop XZ_OPT, XZ_DEFAULTS, TAR_OPTIONS, GZIP and other ambient overrides.
    command.env_clear().env("LC_ALL", "C").env("LANG", "C");
    if let Some(path) = std::env::var_os("PATH") {
        command.env("PATH", path);
    }
    command
}

pub(crate) fn decoded_hash(decoder: &mut Command, file: fs::File, algo: Algo, name: &str) -> Result<Hashed, String> {
    let mut child = decoder
        .stdin(Stdio::from(file))
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("spawning decoder for {name}: {e}"))?;
    let hash = child.stdout.take().ok_or_else(|| format!("decoder for {name}: missing stdout"))
        .and_then(|stdout| hash_stream(stdout, io::sink(), algo)
            .map_err(|e| format!("reading decompressed {name}: {e}")));
    let exit = child.wait().map_err(|e| format!("waiting for decoder for {name}: {e}"))
        .and_then(|status| {
            if status.success() {
                Ok(())
            } else {
                Err(format!("decoder for {name} exited {status}"))
            }
        });
    match (hash, exit) {
        (result, Ok(())) => result,
        (Ok(_), Err(error)) => Err(error),
        (Err(read), Err(exit)) => Err(format!("{read}; {exit}")),
    }
}

/// The decoder must see exactly the bytes whose compressed digest we return,
/// even if the input is concurrently rewritten in place.
pub(crate) fn verify_raw_sha256(name: &str, file: fs::File, expected: &str) -> Result<Hashed, String> {
    let size = file.metadata().map_err(|e| format!("stat {name}: {e}"))?.len();
    let limit = size.checked_add(1).ok_or_else(|| format!("{name}: size overflow"))?;
    let staging = TempDir::new("bz-release-gzip-").map_err(|e| format!("staging {name}: {e}"))?;
    let path = staging.join("compressed");
    let mut snapshot = fs::OpenOptions::new().read(true).write(true).create_new(true)
        .open(&path).map_err(|e| format!("creating {path:?}: {e}"))?;
    let hashes = hash_stream(file.take(limit), &mut snapshot, Algo::Sha256)
        .map_err(|e| format!("staging {name}: {e}"))?;
    if hashes.len != size {
        return Err(format!("{name}: size changed during read"));
    }
    snapshot.rewind().map_err(|e| format!("rewinding {name}: {e}"))?;
    let mut decoder = archive_command(Command::new("gzip"));
    decoder.args(["-dc", "--"]);
    let raw = decoded_hash(&mut decoder, snapshot, Algo::Sha256, name)?;
    if raw.digest.hex().as_str() != expected {
        return Err(format!("{name}: uncompressed SHA-256 does not match sidecar"));
    }
    Ok(hashes)
}
