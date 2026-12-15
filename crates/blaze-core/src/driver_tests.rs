// Shared by the test modules of kqueue and IOCP. Each imports its driver as NativeDriver.

fn name(it: &str) -> FileName {
    FileName::new(it).unwrap()
}

fn run(driver: &mut impl Driver, mut effects: Vec<Effect>) -> BTreeMap<u64, Done> {
    let mut seen = BTreeMap::new();
    run_until_idle(driver, &mut effects, |done, _| _ = seen.insert(done.tag.0, done.done))
        .expect("the effects end");
    assert_eq!(driver.in_flight(), 0);
    seen
}

fn exit(done: &Done) -> &Exit {
    match done {
        Done::Exited(exit) => exit,
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_unix_socket_round_trip() {
    let root = dir("unix");
    round_trip(&root, Address::Unix(name("s")));
    assert!(!root.join("s").exists());
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn what_names_nothing_fails() {
    let root = dir("nothing");
    let mut driver = NativeDriver::new(&root, 1).unwrap();
    let seen = run(
        &mut driver,
        vec![
            Effect::Unwatch { tag: Tag(1) },
            Effect::Unlisten { tag: Tag(2) },
            Effect::Recv { conn: Conn(77), most: 8, into: b"kept".to_vec(), tag: Tag(3) },
            Effect::Hangup { conn: Conn(77), tag: Tag(4) },
            Effect::Connect {
                at: Address::Unix(name("nobody")),
                options: crate::sockopt::Tcp::DEFAULT,
                tag: Tag(5),
            },
            Effect::Kill { tag: Tag(6) },
        ],
    );
    assert_eq!(seen.keys().copied().collect::<Vec<_>>(), [1, 2, 3, 4, 5]);
    assert!(matches!(&seen[&3], Done::Broken { buffer, .. } if buffer == b"kept"), "{seen:?}");
    assert!(
        seen.iter().all(|(tag, it)| *tag == 3 || matches!(it, Done::Failed(_))),
        "{seen:?}"
    );
    drop(driver);
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn timers_fire_in_their_order() {
    let root = dir("timers");
    let mut driver = NativeDriver::new(root.path(), 1).unwrap();
    let mut effects: Vec<Effect> = (0..3)
        .map(|n| Effect::Timer { after: Duration::from_millis(10 * (3 - n)), tag: Tag(n) })
        .collect();
    effects.push(Effect::Timer { after: Duration::ZERO, tag: Tag(3) });
    let mut fired = Vec::new();
    run_until_idle(&mut driver, &mut effects, |done, _| {
        assert_eq!(done.done, Done::Fired);
        fired.push(done.tag.0);
    }).expect("the effects end");
    assert_eq!(fired, [3, 2, 1, 0]);
}

#[test]
fn a_wait_ends_at_its_time() {
    let root = dir("wait");
    let mut driver = NativeDriver::new(root.path(), 1).unwrap();
    driver.submit(&mut vec![Effect::Timer { after: Duration::from_secs(60), tag: Tag(1) }]);
    let began = Instant::now();
    let mut out = Vec::new();
    let until = Deadline::after(driver.now(), Duration::from_millis(20));
    assert_eq!(driver.poll(&mut out, until), 0);
    let waited = began.elapsed();
    assert!(
        waited >= Duration::from_millis(19) && waited < Duration::from_secs(5),
        "{waited:?}"
    );
    assert_eq!(driver.in_flight(), 1);
}

#[test]
fn a_mapping_is_the_file() {
    let root = dir("map");
    let mut driver = NativeDriver::new(&root, 2).unwrap();
    let file = name("store/pack");
    let seen = run(
        &mut driver,
        vec![Effect::Write { file: file.clone(), bytes: b"packed".to_vec(), tag: Tag(1) }],
    );
    assert_eq!(seen[&1], Done::Written);
    let seen = run(
        &mut driver,
        vec![
            Effect::Map { file, extent: crate::Extent::Whole, tag: Tag(2) },
            Effect::Map { file: name("missing"), extent: crate::Extent::Whole, tag: Tag(3) },
        ],
    );
    match &seen[&2] {
        Done::Mapped(mapping) => assert_eq!(mapping.bytes(), b"packed"),
        other => panic!("{other:?}"),
    }
    assert!(matches!(seen[&3], Done::Failed(_)));
    drop(seen);
    drop(driver);
    std::fs::remove_dir_all(root).unwrap();
}

fn exchange(driver: &mut impl Driver, mut effects: Vec<Effect>, kept: &[u8]) {
    let (mut server, mut client) = (None, None);
    let mut ends = Vec::new();
    run_until_idle(driver, &mut effects, |done, effects| match (done.tag.0, done.done) {
        (1, Done::Accepted { conn }) => {
            server = Some(conn);
            effects.push(Effect::Recv { conn, most: 64, into: Vec::new(), tag: Tag(3) });
        }
        (2, Done::Connected { conn }) => {
            client = Some(conn);
            effects.push(Effect::Send { conn, bytes: b"ping".to_vec(), tag: Tag(4) });
        }
        (3, Done::Read(bytes)) => {
            assert_eq!(bytes, b"ping");
            let (server, client) = (server.unwrap(), client.unwrap());
            effects.push(Effect::Send { conn: server, bytes: b"pong".to_vec(), tag: Tag(5) });
            effects.push(Effect::Recv {
                conn: client,
                most: 64,
                into: Vec::new(),
                tag: Tag(6),
            });
        }
        (6, Done::Read(bytes)) => {
            assert_eq!(bytes, b"pong");
            effects.push(Effect::Hangup { conn: client.unwrap(), tag: Tag(7) });
            effects.push(Effect::Recv {
                conn: server.unwrap(),
                most: 64,
                into: kept.to_vec(),
                tag: Tag(8),
            });
        }
        (8, Done::Read(bytes)) => {
            assert_eq!(bytes, kept, "nothing appended once the peer hung up");
            effects.push(Effect::Hangup { conn: server.unwrap(), tag: Tag(9) });
            effects.push(Effect::Unlisten { tag: Tag(1) });
        }
        (tag @ (4 | 5), Done::Sent(bytes)) if bytes.is_empty() => ends.push(tag),
        (tag @ (7 | 9), Done::HungUp) | (tag @ 1, Done::Unlistened) => ends.push(tag),
        (tag, other) => panic!("{tag}: {other:?}"),
    }).expect("the effects end");
    ends.sort();
    assert_eq!(ends, [1, 4, 5, 7, 9]);
    assert_ne!(server, client);
    assert_eq!(driver.in_flight(), 0);
}

fn file_script(driver: &mut impl Driver, file: &FileName) -> Vec<String> {
    let mut effects =
        vec![Effect::Write { file: file.clone(), bytes: b"one".to_vec(), tag: Tag(1) }];
    let mut seen = Vec::new();
    run_until_idle(driver, &mut effects, |done, effects| {
        seen.push(match done.done {
            Done::Stat(Some(meta)) => format!("stat {} {}", meta.len, meta.dir),
            Done::Listed(entries) => {
                let entries: Vec<_> = entries
                    .iter()
                    .map(|(name, meta)| (name.as_str(), meta.len, meta.dir))
                    .collect();
                format!("listed {entries:?}")
            }
            Done::Failed(_) => "failed".to_owned(),
            other => format!("{other:?}"),
        });
        let next = match done.tag.0 {
            1 => Effect::Append { file: file.clone(), bytes: b"two".to_vec(), tag: Tag(2) },
            2 => Effect::Sync { file: file.clone(), tag: Tag(3) },
            3 => Effect::Read { file: file.clone(), at: 2, len: 3, tag: Tag(4) },
            4 => Effect::Truncate { file: file.clone(), len: 4, tag: Tag(5) },
            5 => Effect::ReadAll { file: file.clone(), tag: Tag(6) },
            6 => Effect::Stat { file: file.clone(), tag: Tag(7) },
            7 => Effect::Stat { file: name("vfs"), tag: Tag(8) },
            8 => Effect::Clone { from: file.clone(), to: name("out/c"), tag: Tag(9) },
            9 => Effect::Link { from: file.clone(), to: name("out/l"), tag: Tag(10) },
            10 => Effect::ReadAll { file: name("out/l"), tag: Tag(11) },
            11 => Effect::Remove { file: name("out/l"), tag: Tag(12) },
            12 => Effect::Stat { file: name("out/l"), tag: Tag(13) },
            13 => Effect::ReadAll { file: name("missing"), tag: Tag(14) },
            14 => Effect::Read { file: name("missing"), at: 0, len: 1, tag: Tag(15) },
            15 => Effect::WriteAt {
                file: file.clone(),
                at: 6,
                bytes: b"!".to_vec(),
                tag: Tag(16),
            },
            16 => Effect::ReadAll { file: file.clone(), tag: Tag(17) },
            17 => Effect::Mode { file: file.clone(), mode: 0o600, tag: Tag(18) },
            18 => {
                Effect::Rename { from: file.clone(), to: name("vfs/moved"), tag: Tag(19) }
            }
            19 => Effect::List { dir: name("vfs").into(), tag: Tag(20) },
            20 => Effect::List { dir: name("missing").into(), tag: Tag(21) },
            21 => Effect::WriteAt {
                file: name("missing"),
                at: 0,
                bytes: vec![1],
                tag: Tag(22),
            },
            _ => return,
        };
        effects.push(next);
    }).expect("the effects end");
    seen
}
