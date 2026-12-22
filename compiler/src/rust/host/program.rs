//! A build script as an ordinary program: main, std, and `$RUSTC` as a child.
use std::{env, fs, net, path::Path, process::Command};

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
    assert!(fs::write(Path::new(&env::var("CARGO_MANIFEST_DIR").unwrap()).join("x"), "x").is_err());
    assert!(net::TcpStream::connect("127.0.0.1:22").unwrap_err().kind() == std::io::ErrorKind::PermissionDenied);
    for tool in ["/bin/ls", "/bin/sh", "/usr/bin/true"] {
        assert!(Command::new(tool).output().is_err(), "{tool}");
    }
    let copy = Path::new(&out).join("copy");
    fs::copy(&rustc, &copy).unwrap();
    assert!(Command::new(&copy).output().is_err(), "a written file ran");
    fs::remove_file(copy).unwrap();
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
