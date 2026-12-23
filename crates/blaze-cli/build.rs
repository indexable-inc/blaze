//! Supply stage identities to the CLI when the host runs build scripts.

#[path = "src/build_id_graph.rs"]
mod build_id_graph;

use std::{
    io::{self, Write},
    path::Path,
    process::{ExitCode, Termination},
};

use build_id_graph::StageGraphError;

fn main() -> ExitCode {
    // Result's Termination prints the typed error and returns ExitCode::FAILURE.
    emit().report()
}

fn emit() -> Result<(), StageGraphError> {
    // Stage identities need the workspace manifest, transitive sources and embedded
    // inputs. A package-only grant must fail before emitting any stage metadata.
    let relative = Path::new("../..");
    let manifest = relative.join("crates/blaze-cli/Cargo.toml");
    let workspace_root = if build_id_graph::source_at(&manifest, manifest.try_exists())? {
        relative.to_path_buf()
    } else {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
    };
    let outputs = build_id_graph::compute_all_stage_digests(&workspace_root)?;
    let mut out = io::stdout().lock();
    out.write_all(b"cargo:rustc-env=BLAZE_STAGE_SCHEMA=1\n")?;
    for (spec, digest) in outputs.digests {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut hex = [0u8; 64];
        for (digits, byte) in hex.chunks_exact_mut(2).zip(digest) {
            digits[0] = HEX[usize::from(byte >> 4)];
            digits[1] = HEX[usize::from(byte & 0x0f)];
        }
        out.write_all(b"cargo:rustc-env=")?;
        out.write_all(spec.env_var.as_bytes())?;
        out.write_all(b"=")?;
        out.write_all(&hex)?;
        out.write_all(b"\n")?;
    }
    for input in outputs.watches {
        let path = workspace_root.join(input);
        match path.to_str() {
            Some(text) if !text.contains(['\r', '\n']) => {
                out.write_all(b"cargo:rerun-if-changed=")?;
                out.write_all(text.as_bytes())?;
                out.write_all(b"\n")?;
            }
            _ => return Err(StageGraphError::InvalidPath(path)),
        }
    }
    out.flush()?;
    Ok(())
}
