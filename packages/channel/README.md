# blaze-channel

A channel is a typed table shared by processes on one machine. Give each
process the same dedicated local directory and channel name. Names accept
ASCII letters, digits, hyphens and underscores. Case matters.

```rust
use blaze_channel::{Channel, Disk};

fn send(move root: std::path::PathBuf) -> std::io::Result<u64> {
    let builds = Channel::open(Disk::new(move root, false), "builds")?;
    builds.send(("server".to_string(), true))
}

fn drain(move root: std::path::PathBuf) -> std::io::Result<()> {
    let builds = Channel::<(String, bool)>::open(Disk::new(move root, false), "builds")?;
    let reader = builds.reader("alerts")?;
    while reader.process(|number, (target, failed)| {
        if failed {
            println!("{number} {target}");
        }
        Ok(())
    })? {}
    Ok(())
}
```

`process` calls the handler once and acknowledges on success. It returns
false when caught up. An error or crash can repeat a delivery. Deduplicate
by channel and row number, starting at 1. Two processes using the same
reader name may both handle a row. Different names have independent places.
`read(number)` fetches one row without moving any reader.

## Query or subscribe

Import `blaze_rows::prelude::*` for `rows` and `watch`. Both start at row 1.
`rows` fixes its end when the scan starts. `watch` keeps polling for more,
sleeping from 1 to 250 ms between attempts and resetting after each row.
Use `drive` to receive each match immediately. Return false to stop. Bound a
watch with `take` before collecting, counting or sorting it.

```rust
use blaze_rows::prelude::*;

struct Build { target: String, failed: bool }

impl Codec for Build {
    fn shape() -> String {
        String::from("Build{target:String,failed:bool}")
    }
    fn encode(self, out: &mut Vec<u8>) {
        self.target.encode(mut out);
        self.failed.encode(mut out);
    }
    fn decode(input: &mut &[u8]) -> Option<Self> {
        Some(Self { target: String::decode(mut input)?, failed: bool::decode(mut input)? })
    }
}

fn follow(builds: &Channel<Build>) -> std::io::Result<()> {
    let first = builds.rows().where(.failed).take(10).run()?;
    println!("{} failures in sample", first.len());
    builds.watch().where(.failed).drive(|row| {
        println!("{}", row.target);
        true
    })
}
```

The codec covers integers, bool, String, Vec, Option and tuples of one to
three fields. Use `send(move row)` to transfer a value or `send(&row)` to keep using it.
A string slice encodes directly as a String row.
Keep the type name, field names, field types and order in `shape`. Opening a
different shape reports both. A handwritten codec can lie about its shape.

## REPL

The rows prelude uses `.blaze/channels` under the working directory. Eval
embeds the crates at compiler build time. With a rebuilt compiler and that
directory already created, try

```
blaze eval --grant fs=rw:.blaze/channels 'channel("jobs")?.send("build")?'
blaze eval 'channels().where(.rows > 0)'
blaze eval 'channel::<String>("jobs")?.rows().run()?'
```

A separate read needs a type when the cell has no other clue. An annotation
also works, as in `let jobs: Vec<String> = channel("jobs")?.rows().run()?;`.

`channel_shape("jobs")?` returns the stored shape or `None` for an unknown
name. From blaze-channel, call `channel_shape(&disk, "jobs")?`.
`row_type(&shape)` returns the type spelling in `ty` and any struct definitions
in `declarations`, or `None` for an unsupported shape. A struct still needs
its Codec implementation.

Creating a channel, sending and acknowledging need write access. Existing
channels can be read with the default grant.

## Storage

Use a trusted directory with stable paths, local file locks and atomic rename.
Keep other files and symlinks out. Every row costs one file and stays forever.
`Disk::new(root, false)` promises process crash recovery. With `true` each
publication also syncs the file and directory. Use an already durable root
and enable sync for every producer and reader if power loss matters.
An error can follow publication. Retrying a send can add another row.

See [remaining channel work](channels.md).
