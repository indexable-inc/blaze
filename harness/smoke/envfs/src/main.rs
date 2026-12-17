use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::{env, process};

fn scratch(name: &str) -> io::Result<PathBuf> {
    let dir = env::temp_dir().join(format!("blaze-smoke-{name}-{}", process::id()));
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

/// The sorted names of `dir`'s entries.
fn entries(dir: &Path) -> io::Result<Vec<String>> {
    let mut names = Vec::new();
    for entry in fs::read_dir(dir)? {
        let name = entry?.file_name().into_string().map_err(|raw| {
            io::Error::new(io::ErrorKind::InvalidData, format!("non-UTF-8 file name: {raw:?}"))
        })?;
        names.push(name);
    }
    names.sort();
    Ok(names)
}

fn main() -> io::Result<()> {
    println!("var {:?}", env::var("SMOKE_VAR"));
    println!("unset {}", env::var("SMOKE_UNSET").is_err());
    let args: Vec<String> = env::args().skip(1).collect();
    println!("args {args:?}");
    println!("cwd has Cargo.toml {}", env::current_dir()?.join("Cargo.toml").is_file());

    let dir = scratch("main")?;
    let file = dir.join("a.txt");
    fs::write(&file, "hello\n")?;
    fs::OpenOptions::new().append(true).open(&file)?.write_all(b"world\n")?;
    fs::rename(&file, dir.join("b.txt"))?;
    fs::create_dir(dir.join("sub"))?;
    fs::write(dir.join("sub").join("c.txt"), [1u8, 2, 3])?;
    println!("entries {:?}", entries(&dir)?);
    println!("b.txt {:?}", fs::read_to_string(dir.join("b.txt"))?);
    println!("c.txt {} bytes", fs::metadata(dir.join("sub").join("c.txt"))?.len());
    fs::remove_dir_all(&dir)?;
    println!("removed {}", !dir.exists());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn package() {
        assert_eq!(env!("CARGO_PKG_NAME"), "envfs");
        assert!(Path::new(env!("CARGO_MANIFEST_DIR")).join("expected.txt").is_file());
    }

    #[test]
    fn round_trip() -> io::Result<()> {
        let dir = scratch("test")?;
        fs::write(dir.join("x"), "x")?;
        assert_eq!(entries(&dir)?, ["x"]);
        fs::remove_dir_all(&dir)?;
        Ok(())
    }
}
