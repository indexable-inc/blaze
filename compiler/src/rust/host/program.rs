//! A build script as an ordinary program: main, std, and `$RUSTC` as a child.
use std::{env, fs, net, os::unix::fs::MetadataExt, path::Path, process::Command};

fn main() {
    let out = env::var("OUT_DIR").unwrap();
    let rustc = env::var("RUSTC").unwrap();
    if env::var("CASE").as_deref() == Ok("gap") {
        // A script reads any failed status as "not supported" and goes on.
        println!("cargo:rustc-cfg=fallback");
        assert!(!Command::new(&rustc).arg("--unknown-request").status().unwrap().success());
        return;
    }
    for path in ["/etc/passwd", "/Users", "/private/tmp"] {
        assert!(fs::read(path).is_err() && fs::read_dir(path).is_err(), "{path}");
    }
    // `canonicalize` works, and the directories above tell only what is the same on every machine.
    let here = env::var("CARGO_MANIFEST_DIR").unwrap();
    let home = env::var("HOME").unwrap();
    let xdg_cache = env::var("XDG_CACHE_HOME").unwrap();
    assert_eq!(Path::new(&xdg_cache), Path::new(&home).join("cache"));
    assert_eq!(fs::canonicalize(&xdg_cache).unwrap(), Path::new(&xdg_cache));
    for own in [&here, &out, &home] {
        assert_eq!(fs::canonicalize(own).unwrap(), Path::new(own));
        for above in Path::new(own).ancestors().skip(1).filter(|p| p.parent().is_some()) {
            let m = fs::metadata(above).unwrap();
            assert_eq!((m.mode(), m.uid(), m.gid(), m.ino(), m.dev(), m.mtime(), m.nlink(), m.size()), (0o40755, 0, 0, 0, 0, 0, 0, 0), "{above:?}");
            assert!(fs::read_dir(above).is_err() && fs::File::open(above).is_err(), "{above:?}");
        }
    }
    let cache_probe = Path::new(&xdg_cache).join("probe");
    fs::write(&cache_probe, "ok").unwrap();
    assert_eq!(fs::read_to_string(&cache_probe).unwrap(), "ok");
    let home_bin = Path::new(&home).join("probe_bin");
    fs::copy(&rustc, &home_bin).unwrap();
    assert_eq!(Command::new(&home_bin).output().unwrap_err().kind(), std::io::ErrorKind::PermissionDenied);
    for path in ["/etc", "/Users/Shared", "/Library", &format!("{here}x"), &here[..here.len() - 1]] {
        assert!(fs::metadata(path).is_err() && fs::symlink_metadata(path).is_err() && fs::canonicalize(path).is_err(), "{path}");
    }
    assert!(env::vars().all(|(name, _)| !name.starts_with("DYLD_")));
    assert_eq!(fs::read_to_string(env::var("LAST").unwrap()).unwrap(), "last");
    assert!(fs::write(Path::new(&env::var("CARGO_MANIFEST_DIR").unwrap()).join("x"), "x").is_err());
    assert!(net::TcpStream::connect("127.0.0.1:22").unwrap_err().kind() == std::io::ErrorKind::PermissionDenied);
    for tool in ["/bin/ls", "/bin/sh", "/usr/bin/true"] {
        assert!(Command::new(tool).output().is_err(), "{tool}");
    }
    let answer = Command::new(&rustc).arg("--version").output().unwrap();
    assert!(answer.status.success());
    let text = String::from_utf8(answer.stdout).unwrap();
    for (text, works) in [("good", true), ("bad", false)] {
        let source = Path::new(&out).join("probe.rs");
        fs::write(&source, text).unwrap();
        assert_eq!(Command::new(&rustc).arg("--emit=metadata").arg(&source).status().unwrap().success(), works);
        fs::remove_file(source).unwrap();
    }
    println!("cargo:rustc-env=VERSION={}", text.split(' ').nth(1).unwrap());
    fs::write(Path::new(&out).join("generated.rs"), "pub struct Generated;").unwrap();
    println!("cargo:rustc-cfg=program");
}
