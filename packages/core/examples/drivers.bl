//! The drivers on the same effects, under a directory of the disk to measure:
//!
//!     cargo run --release -p blaze-core --example drivers -- DIR [threads N] [uring]
//!
//! `commit`: one append of 3 KB and its sync, then the next, as the journal commits one
//! transaction at a time (2,000 of them; microseconds from the append asked to the sync done).
//! `batch`: 64 appends of 4 KB to 8 files and a sync of each, all in flight together (200
//! rounds; microseconds a round). `reads`: 4,096 reads of 4 KB at random places of a 64 MB
//! file, all in flight (milliseconds for all, five times; the file is read once first, so they
//! come from the page cache).

#![forbid(unsafe_code)]

use std::{io::Write, time::Instant};

use blaze_core::{
    Completion, Done, Driver, Effect, FileName, Tag, run_until_idle, threads::Threads,
};
use blaze_own::Share;
use blaze_rng::SplitMix64;

fn percentile(values: &mut [f64], p: usize) -> f64 {
    values.sort_by(f64::total_cmp);
    // At most 2,000 samples and p <= 100.
    values[((values.len() - 1) * p + 50) / 100]
}

fn check(done: &Completion) {
    assert!(!matches!(done.done, Done::Failed(_)), "{done:?}");
}

fn file_name(name: &str) -> FileName {
    let Some(file) = FileName::new(name) else {
        panic!("invalid benchmark file name: {name}");
    };
    file
}

fn commit(driver: &mut impl Driver) -> Vec<f64> {
    let file = file_name("commit/journal");
    let bytes = vec![7u8; 3 << 10];
    (0..2000)
        .map(|n| {
            let began = Instant::now();
            let mut effects =
                vec![Effect::Append { file: file.share(), bytes: bytes.clone(), tag: Tag(n) }];
            if let Err(error) = run_until_idle(driver, &mut effects, |done, effects| {
                check(&done);
                if done.done == Done::Appended {
                    effects.push(Effect::Sync { file: file.share(), tag: done.tag });
                }
            }) {
                panic!("commit stalled: {error}");
            }
            began.elapsed().as_secs_f64() * 1e6
        })
        .collect()
}

fn batch(driver: &mut impl Driver) -> Vec<f64> {
    let files: Vec<FileName> = (0..8).map(|n| file_name(&format!("batch/{n}"))).collect();
    let bytes = vec![9u8; 4 << 10];
    (0..200)
        .map(|_| {
            let began = Instant::now();
            let mut effects: Vec<Effect> = (0u8..64)
                .map(|n| Effect::Append {
                    file: files[usize::from(n % 8)].share(),
                    bytes: bytes.clone(),
                    tag: Tag(u64::from(n)),
                })
                .collect();
            let mut left = [8usize; 8];
            if let Err(error) = run_until_idle(driver, &mut effects, |done, effects| {
                check(&done);
                if done.done == Done::Appended {
                    let Ok(at) = usize::try_from(done.tag.0 % 8) else {
                        panic!("file index below 8 must fit usize");
                    };
                    left[at] -= 1;
                    if left[at] == 0 {
                        effects.push(Effect::Sync {
                            file: files[at].share(),
                            tag: Tag(100 + done.tag.0 % 8),
                        });
                    }
                }
            }) {
                panic!("batch stalled: {error}");
            }
            began.elapsed().as_secs_f64() * 1e6
        })
        .collect()
}

fn reads(driver: &mut impl Driver, dir: &std::path::Path) -> std::io::Result<Vec<f64>> {
    let name = "reads/data";
    let path = dir.join(name);
    std::fs::create_dir_all(dir.join("reads"))?;
    std::fs::write(&path, vec![3u8; 64 << 20])?;
    std::fs::read(&path)?;
    let file = file_name(name);
    let mut rng = SplitMix64::new(0x9e37_79b9_7f4a_7c15);
    Ok((0..5)
        .map(|_| {
            let mut effects: Vec<Effect> = (0..4096)
                .map(|n| {
                    let at = rng.below((64 << 20) - (4 << 10));
                    Effect::Read { file: file.share(), at, len: 4 << 10, tag: Tag(n) }
                })
                .collect();
            let began = Instant::now();
            if let Err(error) = run_until_idle(driver, &mut effects, |done, _| {
                let Done::Read(bytes) = &done.done else {
                    panic!("unexpected read completion: {done:?}");
                };
                assert_eq!(bytes.len(), 4 << 10);
            }) {
                panic!("reads stalled: {error}");
            }
            began.elapsed().as_secs_f64() * 1e3
        })
        .collect())
}

fn measure(name: &str, dir: &std::path::Path, driver: &mut impl Driver) -> std::io::Result<()> {
    let mut commits = commit(driver);
    let mut batches = batch(driver);
    let mut read = reads(driver, dir)?;
    writeln!(
        std::io::stdout(),
        "{name:12} commit p50 {:7.1} us p99 {:7.1} us | batch p50 {:8.1} us p99 {:8.1} us | 4096 reads {:6.2} ms (best {:6.2})",
        percentile(&mut commits, 50),
        percentile(&mut commits, 99),
        percentile(&mut batches, 50),
        percentile(&mut batches, 99),
        percentile(&mut read, 50),
        percentile(&mut read, 0),
    )
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let root = std::path::PathBuf::from(args.next().ok_or("a directory to measure under")?);
    let rest: Vec<String> = args.collect();
    let mut asked = rest.iter().peekable();
    let mut drivers: Vec<(String, Option<usize>)> = Vec::new();
    while let Some(name) = asked.next() {
        match name.as_str() {
            "threads" => {
                let n = asked
                    .next_if(|it| it.parse::<usize>().is_ok())
                    .map(|it| it.parse::<usize>())
                    .transpose()?
                    .unwrap_or(4);
                if n == 0 {
                    return Err("thread count must be positive".into());
                }
                drivers.push((format!("threads {n}"), Some(n)));
            }
            "uring" => drivers.push(("uring".to_owned(), None)),
            other => return Err(format!("no driver {other}").into()),
        }
    }
    if drivers.is_empty() {
        drivers = vec![("threads 4".to_owned(), Some(4)), ("uring".to_owned(), None)];
    }
    std::fs::create_dir_all(&root)?;
    for (name, threads) in drivers {
        let dir = root.join(name.replace(' ', "-"));
        // Never delete a pre-existing directory under a caller-supplied root.
        std::fs::create_dir(&dir)?;
        match threads {
            Some(n) => measure(&name, &dir, &mut Threads::new(&dir, n))?,
            #[cfg(target_os = "linux")]
            None => measure(&name, &dir, &mut blaze_core::uring::Uring::new(&dir)?)?,
            #[cfg(not(target_os = "linux"))]
            None => eprintln!("uring: Linux only"),
        }
        std::fs::remove_dir_all(&dir)?;
    }
    Ok(())
}
