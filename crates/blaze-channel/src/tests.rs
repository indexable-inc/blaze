use super::*;

#[test]
fn reopen_and_resume() {
    let path = std::path::PathBuf::from(format!("target/channel-{}", std::process::id()));
    std::fs::create_dir(&path).unwrap();
    let open = || Channel::<(String, bool)>::open(Disk::new(path.clone(), true), "builds").unwrap();
    let c = open();
    let n = c.send(("server".to_string(), true)).unwrap();
    assert_eq!(open().read(n).unwrap(), Some(("server".to_string(), true)));
    let reader = c.reader("me").unwrap();
    assert!(reader.process(|_, _| Err(invalid())).is_err());
    assert!(open().reader("me").unwrap().process(|i, _| {
        assert_eq!(i, 1);
        Ok(())
    }).unwrap());
    assert!(!reader.process(|_, _| panic!()).unwrap());
    assert!(c.reader("ME").unwrap().process(|_, _| Ok(())).unwrap());
    let error = Channel::<u32>::open(Disk::new(path.clone(), false), "builds").err().unwrap();
    assert!(error.to_string().contains("String") && error.to_string().contains("u32"));
    std::fs::remove_dir_all(path).unwrap();
}
