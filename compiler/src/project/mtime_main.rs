use std::fs;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a[1].as_str() {
        "newest" => {
            let t = |p: &str| fs::metadata(p).unwrap().modified().unwrap();
            println!("{}", t(&a[2]) > t(&a[3]));
        }
        "secs" => {
            let t = fs::metadata(&a[2]).unwrap().modified().unwrap();
            println!(
                "{}",
                t.duration_since(std::time::UNIX_EPOCH).unwrap().as_secs()
            );
        }
        "delayed" => {
            std::thread::sleep(std::time::Duration::from_secs(2));
            fs::write(&a[2], "new").unwrap();
            std::thread::sleep(std::time::Duration::from_secs(10));
        }
        "write" => fs::write(&a[2], "new").unwrap(),
        "set" => fs::OpenOptions::new()
            .write(true)
            .open(&a[2])
            .unwrap()
            .set_modified(std::time::UNIX_EPOCH + std::time::Duration::from_secs(2_000_000))
            .unwrap(),
        _ => panic!(),
    }
}
