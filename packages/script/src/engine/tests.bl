use super::*;
use crate::{json, json::Put};

fn obj(value: Value) -> Map {
    value.into_map().expect("an object")
}

#[test]
fn help_lines_are_read_whole() {
    let listed = "Commands:\n  build, b   Build\n  debug sql QUERY  ask\n  tables-of  x\n  status\n";
    assert!(help_lists(listed, "build") && help_lists(listed, "debug sql") && help_lists(listed, "status"));
    assert!(!help_lists(listed, "tables") && !help_lists(listed, "bui"));
}

#[test]
fn the_profile_is_cargos() {
    let words = |s: &str| argv(&s.split_whitespace().collect::<Vec<_>>());
    assert_eq!(profile_of("build", &words("")), "dev");
    assert_eq!(profile_of("test", &words("")), "test");
    assert_eq!(profile_of("build", &words("-r")), "release");
    assert_eq!(profile_of("build", &words("--profile dist --release")), "dist");
    assert_eq!(profile_of("build", &words("--profile=x")), "x");
    assert_eq!(profile_of("run", &words("-- --release")), "dev");
    assert_eq!(dev_backend_args("default", "build", &words("-p a")), words("-p a"));
    assert_eq!(dev_backend_args("stencil", "check", &words("-p a")), words("-p a"));
    assert_eq!(
        dev_backend_args("stencil", "run", &words("-p a -- x")),
        argv(&["-p", "a", "-Zcodegen-backend", "--config", "profile.dev.codegen-backend=\"stencil\"", "--", "x"])
    );
}

#[test]
fn work_lines_are_read_and_checked() {
    let out = "x\n{\"reason\": \"blaze-work\", \"reran\": 1}\n{\"reason\": \"other\", \"x\": \"blaze-work\"}\n{bad \"blaze-work\"\n\
        {\"reason\": \"blaze-report\", \"rule\": \"why:edit\"}\n{\"reason\": \"blaze-report\", \"rule\": \"lint\"}\n";
    assert_eq!(worked_lines(out).len(), 1);
    assert_eq!(report_lines(out), vec!["{\"reason\": \"blaze-report\", \"rule\": \"why:edit\"}".to_owned()]);
    let good = obj(json!({"reran": 1, "green": 0, "compiled": 2, "found": 3, "critical_path_us": 9, "link": "placed"}));
    assert!(required("b", Some(&good)).is_ok());
    let said = required("b", None).unwrap_err();
    assert!(said.said().starts_with("b: no `blaze-work` line"));
    let mut bad = good.clone();
    bad.put("reran", json!(true));
    assert_eq!(
        work_count("b", &bad, "reran").unwrap_err().said(),
        "b: `blaze-work` has reran True, not a count: {'reran': True, 'green': 0, 'compiled': 2, 'found': 3, 'critical_path_us': 9, 'link': 'placed'}"
    );
    let mut odd = good;
    odd.put("link", json!("full"));
    assert!(required("b", Some(&odd)).unwrap_err().said().contains("has link 'full', not \"patched\" or \"placed\""));
}

#[test]
fn a_build_directory_name_is_blazes() {
    assert_eq!(build_dir_name(Path::new("/w/my ws.é")), "my_ws._-");
    assert_eq!(build_dir_name(Path::new("/")), "");
    let home = crate::TempDir::new("blaze-script-engine-").unwrap();
    let builds = home.path().join("build");
    std::fs::create_dir_all(builds.join(format!("ws-{}", "a".repeat(32)))).unwrap();
    std::fs::create_dir_all(builds.join("ws-nothex")).unwrap();
    assert_eq!(default_build_dir(home.path(), Path::new("/x/ws")).unwrap(), builds.join(format!("ws-{}", "a".repeat(32))));
    assert!(default_build_dir(home.path(), Path::new("/x/other")).unwrap_err().said().contains("0 directories named `other-<32 hex digits>`"));
}

#[test]
fn a_status_is_read_as_storelib_reads_it() {
    let none = r#"{"format": 1, "version": "v", "api_schema": 3, "home": "/h", "state": "/h/v2", "socket": "/h/v2.sock", "daemon": null}"#;
    let status = blaze_status_of(none).unwrap();
    assert!(status.daemon.is_none() && status.home == "/h");
    assert_eq!(blaze_status_of(&none.replace("\"format\": 1", "\"format\": 2")).unwrap_err().said(), "`blaze status --json` is of format 2, this harness reads 1");
    assert_eq!(
        blaze_status_of(&none.replace("\"daemon\"", "\"extra\": 1, \"daemon\"")).unwrap_err().said(),
        "`blaze status --json` has fields this harness does not know: extra"
    );
    assert!(blaze_status_of(&none.replace("\"/h\"", "1")).unwrap_err().said().contains("`home` must be a string"));
    let running = none.replace(
        "null",
        r#"{"pid": 7, "build": "ab", "exe": "/b", "uptime_ms": 1, "memory_bytes": 2, "budget_bytes": 3, "bugs": 0, "requests": [1], "views": 0, "history": null, "settings": {"b": "x", "a": null}}"#,
    );
    let daemon = blaze_status_of(&running).unwrap().daemon.unwrap();
    assert_eq!((daemon.pid, daemon.settings), (7, vec![("a".to_owned(), None), ("b".to_owned(), Some("x".to_owned()))]));
}

/// Not there is the one case answered by the lexical path; a path that cannot be read for
/// another cause (here through a file: ENOTDIR) is said, naming it. Fails with the old
/// `unwrap_or_else(|_| abspath)` in `real_or_lexical`. A home left behind for a cause other
/// than not being there is said by `remove_tree` the same way.
#[test]
fn a_path_that_cannot_be_read_is_said_not_taken_as_written() {
    let dir = crate::TempDir::new("blaze-script-real-").unwrap();
    let file = dir.path().join("f");
    std::fs::write(&file, b"").unwrap();
    let gone = dir.path().join("gone/x");
    assert_eq!(real_path(&gone).unwrap(), PathBuf::from(crate::pypath::abspath(&shown(&gone))));
    let through = file.join("x");
    let said = real_path(&through).unwrap_err();
    assert!(said.said().starts_with("NotADirectoryError: ") && said.said().contains(&shown(&through)), "{}", said.said());
    assert!(remove_tree(&gone).is_ok(), "a tree that is not there is removed already");
    assert!(remove_tree(&through).is_err(), "a tree under a file is no tree to remove: said");
}

#[test]
fn files_differ_where_they_differ() {
    let dir = crate::TempDir::new("blaze-script-engine-").unwrap();
    let (a, b, c) = (dir.path().join("a"), dir.path().join("b"), dir.path().join("c"));
    std::fs::write(&a, b"abcd").unwrap();
    std::fs::write(&b, b"abXd").unwrap();
    std::fs::write(&c, b"ab").unwrap();
    assert_eq!(first_difference(&a, &b).unwrap(), "byte 0x2: 0x63 against 0x58");
    assert_eq!(first_difference(&a, &c).unwrap(), "one ends at byte 0x2");
    assert_eq!(first_difference(&a, &a).unwrap(), "the same");
}

#[test]
fn python_strings_are_cut_by_characters() {
    assert_eq!(last_chars("héllo", 3), "llo");
    assert_eq!(last_chars("hé", 3), "hé");
    assert_eq!(first_chars("héllo", 2), "hé");
    assert_eq!(dumps_sorted(&json!({"b": 1, "a": {"d": 2, "c": [1]}})), r#"{"a": {"c": [1], "d": 2}, "b": 1}"#);
    assert_eq!(layout(Path::new("/h")).store, PathBuf::from("/h").join(blaze_paths::home::names::STORE));
}
