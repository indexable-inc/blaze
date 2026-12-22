use std::{env, fs, net, path::PathBuf, process::Command};

#[no_mangle]
pub extern "C" fn blaze_entry() -> i32 {
    match env::var("CASE").as_deref() {
        Ok("ready") => {
            println!("R");
            return 0;
        }
        Ok("timeout") => std::thread::sleep(std::time::Duration::from_secs(20)),
        Ok("memory") => {
            let mut data = Vec::new();
            loop {
                data.extend_from_slice(&[1u8; 1024 * 1024]);
                std::hint::black_box(&data);
                std::thread::sleep(std::time::Duration::from_millis(1));
            }
        }
        _ => (),
    }
    let dep = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let caller = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap());
    for (issue, path, want) in [
        (3397, dep.join("data"), "bundled"),
        (3349, caller.join("Cargo.toml"), "[package]\nname=\"caller\"\n"),
    ] {
        assert_eq!(fs::read_to_string(&path).unwrap(), want, "{issue}");
        assert!(fs::write(path, b"changed").is_err());
    }
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    assert_eq!(fs::read("input").unwrap(), b"declared");
    fs::write(out.join("result"), b"generated").unwrap();
    assert_eq!(fs::read(out.join("result")).unwrap(), b"generated");
    assert_eq!(fs::read("/etc/passwd").unwrap_err().raw_os_error(), Some(1));
    assert_eq!(fs::write("input", b"changed").unwrap_err().raw_os_error(), Some(1));
    assert_eq!(net::TcpListener::bind("127.0.0.1:0").unwrap_err().raw_os_error(), Some(1));
    assert_eq!(Command::new("/usr/bin/true").status().unwrap_err().raw_os_error(), Some(1));
    println!("cargo::rustc-cfg=confined");
    0
}
