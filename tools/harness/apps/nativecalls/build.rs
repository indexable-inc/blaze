//! The C half of the program, linked as an object, as bun links its C and C++.

use std::{env, path::PathBuf, process::Command};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let object = PathBuf::from(env::var_os("OUT_DIR").ok_or("OUT_DIR not set")?).join("native.o");
    let cc = env::var("CC").unwrap_or_else(|_| "cc".into());
    let built = Command::new(&cc)
        .args(["-c", "-O2", "native.c", "-o"])
        .arg(&object)
        .status()
        .map_err(|err| format!("failed to run {cc:?}: {err}"))?;
    if !built.success() {
        return Err(format!("{cc:?} failed to compile native.c: {built}").into());
    }
    println!("cargo:rerun-if-changed=native.c");
    println!("cargo:rustc-link-arg-bins={}", object.display());
    Ok(())
}
