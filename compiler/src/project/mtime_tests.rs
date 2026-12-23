use std::{
    fs,
    path::PathBuf,
    process::Command,
    thread::sleep,
    time::{Duration, SystemTime, UNIX_EPOCH},
};
fn dir(n: &str) -> PathBuf {
    let d = std::env::temp_dir().join(n);
    fs::create_dir_all(&d).unwrap();
    d
}
fn m(p: &PathBuf) -> SystemTime {
    fs::metadata(p).unwrap().modified().unwrap()
}
fn run(a: &[&str]) -> String {
    let o = Command::new(env!("CARGO_BIN_EXE_mprobe"))
        .args(a)
        .output()
        .unwrap();
    assert!(o.status.success());
    String::from_utf8(o.stdout).unwrap().trim().into()
}
#[test]
fn m1_set_modified() {
    let p = dir("m1").join("a");
    let f = fs::File::create(&p).unwrap();
    let t = UNIX_EPOCH + Duration::from_secs(1_000_000);
    f.set_modified(t).unwrap();
    assert_eq!(m(&p), t);
}
#[test]
fn m2_order_seen_reversed() {
    let d = dir("m2");
    let (a, b) = (d.join("a"), d.join("b"));
    fs::write(&a, "1").unwrap();
    sleep(Duration::from_millis(50));
    fs::write(&b, "2").unwrap();
    let tb = m(&b);
    let ta = m(&a);
    assert!(tb > ta);
}
#[test]
fn m3_child_reads_order() {
    let d = dir("m3");
    let (a, b) = (d.join("a"), d.join("b"));
    fs::write(&a, "1").unwrap();
    sleep(Duration::from_millis(50));
    fs::write(&b, "2").unwrap();
    assert_eq!(
        run(&["newest", b.to_str().unwrap(), a.to_str().unwrap()]),
        "true"
    );
}
#[test]
fn m4_child_reads_set() {
    let p = dir("m4").join("a");
    let f = fs::File::create(&p).unwrap();
    f.set_modified(UNIX_EPOCH + Duration::from_secs(1_000_000))
        .unwrap();
    assert_eq!(run(&["secs", p.to_str().unwrap()]), "1000000");
}
#[test]
fn m5_child_writes() {
    let p = dir("m5").join("a");
    fs::write(&p, "old").unwrap();
    let t = m(&p);
    sleep(Duration::from_millis(50));
    run(&["write", p.to_str().unwrap()]);
    assert!(m(&p) > t);
    assert!(m(&p) <= SystemTime::now());
}
#[test]
fn m6_copy_and_rename() {
    let d = dir("m6");
    let (a, b) = (d.join("a"), d.join("b"));
    fs::write(&a, "1").unwrap();
    let t = m(&a);
    sleep(Duration::from_millis(50));
    let copy = d.join("copy");
    fs::copy(&a, &copy).unwrap();
    assert!(m(&copy) > t);
    assert!(m(&copy) <= SystemTime::now());
    fs::rename(&a, &b).unwrap();
    assert_eq!(m(&b), t);
}
#[test]
fn m7_append_later() {
    use std::io::Write;
    let p = dir("m7").join("a");
    let mut f = fs::File::create(&p).unwrap();
    let t = m(&p);
    sleep(Duration::from_millis(50));
    f.write_all(b"x").unwrap();
    drop(f);
    assert!(m(&p) > t);
}
#[test]
fn m8_recreated_inode() {
    let d = dir("m8");
    let a = d.join("a");
    fs::write(&a, "1").unwrap();
    let t = m(&a);
    fs::remove_file(&a).unwrap();
    sleep(Duration::from_millis(50));
    fs::write(&a, "2").unwrap();
    assert!(m(&a) > t);
}
#[test]
fn m9_dir_mtime() {
    let d = dir("m9");
    let t = m(&d);
    sleep(Duration::from_millis(50));
    fs::write(d.join("x"), "1").unwrap();
    assert!(m(&d) > t);
}

#[test]
fn wait_observes_the_write_only() {
    let p = dir("wait").join("a");
    let start = SystemTime::now();
    run(&["delayed", p.to_str().unwrap()]);
    let now = SystemTime::now();
    assert!(m(&p) >= start + Duration::from_secs(2));
    assert!(m(&p) <= now);
    assert!(now < start + Duration::from_secs(3));
}

#[test]
fn child_sets_time() {
    let p = dir("set").join("a");
    fs::write(&p, "old").unwrap();
    run(&["set", p.to_str().unwrap()]);
    assert_eq!(m(&p), UNIX_EPOCH + Duration::from_secs(2_000_000));
}

#[test]
fn truncating_open() {
    let p = dir("truncate").join("a");
    fs::write(&p, "old").unwrap();
    let t = m(&p);
    sleep(Duration::from_millis(50));
    fs::OpenOptions::new()
        .write(true)
        .truncate(true)
        .open(&p)
        .unwrap();
    assert!(m(&p) > t);
}

#[test]
fn set_len() {
    let p = dir("resize").join("a");
    let f = fs::File::create(&p).unwrap();
    let t = m(&p);
    sleep(Duration::from_millis(50));
    f.set_len(3).unwrap();
    assert!(m(&p) > t);
    assert_eq!(f.metadata().unwrap().modified().unwrap(), m(&p));
}

#[test]
fn hard_link() {
    let d = dir("link");
    let (a, b) = (d.join("a"), d.join("b"));
    fs::write(&a, "one").unwrap();
    let t = m(&a);
    sleep(Duration::from_millis(50));
    fs::hard_link(&a, &b).unwrap();
    assert_eq!(m(&b), t);
    fs::write(&b, "two").unwrap();
    assert!(m(&a) > t);
    assert_eq!(m(&a), m(&b));
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn logical_mtime() {
    let p = dir("clock").join("a");
    let before = SystemTime::now();
    sleep(Duration::from_secs(2));
    fs::write(&p, "new").unwrap();
    let time = m(&p);
    assert!(time >= before + Duration::from_secs(2));
    assert!(time <= SystemTime::now());
    let since_epoch = time.duration_since(UNIX_EPOCH).unwrap();
    // The fixed world's clock starts on 2026-01-01.
    assert_eq!(since_epoch.as_secs(), 1_767_225_600 + 2);
    assert!(!fs::exists(format!("mtime-ns-{}", since_epoch.as_nanos())).unwrap());
}

#[test]
fn private_identity() {
    use std::os::unix::fs::MetadataExt;
    let d = dir("identity");
    let p = d.join("a");
    fs::write(&p, "data").unwrap();
    let a = fs::metadata(&p).unwrap();
    let b = fs::File::open(&p).unwrap().metadata().unwrap();
    assert_eq!((a.dev(), a.ino()), (b.dev(), b.ino()));
}
