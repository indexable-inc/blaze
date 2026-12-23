mod reload;
mod terminal;

use reload::Game;
use state::{HEIGHT, Input, WIDTH, World};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::{self, Write};
use std::time::{Duration, Instant};
use terminal::Terminal;

type Error = Box<dyn std::error::Error>;

fn main() -> Result<(), Error> {
    let mut args = std::env::args().skip(1);
    let mut frames = None;
    let mut seed = 1;
    let mut script = String::new();
    while let Some(flag) = args.next() {
        let value = args.next().ok_or("missing option value")?;
        match flag.as_str() {
            "--frames" => frames = Some(value.parse::<u64>()?),
            "--seed" => seed = value.parse()?,
            "--script" => script = value,
            _ => return Err("expected --frames N, --seed S or --script KEYS".into()),
        }
    }
    let mut game = Game::open()?;
    let mut world = World::new(seed);
    if let Some(count) = frames {
        let mut keys = script.bytes();
        for _ in 0..count {
            let mut key = keys.next();
            // A test can edit rules at an exact frame boundary without a timer.
            while key == Some(b'|') {
                eprintln!("ready {} {}", world.tick, game.status());
                if io::stdin().read_line(&mut String::new())? == 0 {
                    return Err("expected a line to resume the script".into());
                }
                key = keys.next();
            }
            if !game.frame(&mut world, input(key.unwrap_or(b'.'))) {
                return Err(game.status().into());
            }
        }
        let mut hash = DefaultHasher::new();
        world.hash(&mut hash);
        writeln!(io::stdout(), "{:016x}", hash.finish())?;
    } else {
        if !script.is_empty() {
            return Err("--script requires --frames".into());
        }
        play(&mut game, &mut world)?;
    }
    Ok(())
}

fn input(key: u8) -> Input {
    Input {
        steer: match key {
            b'a' => -1,
            b'd' => 1,
            _ => 0,
        },
    }
}

fn play(game: &mut Game, world: &mut World) -> io::Result<()> {
    let terminal = Terminal::enter()?;
    let mut keys = [0; 64];
    let mut previous = world.cells;
    let mut status = String::new();
    let mut deadline = Instant::now();
    loop {
        let n = terminal.read(&mut keys)?;
        let pressed = &keys[..n];
        if pressed.contains(&b'q') || pressed.contains(&3) {
            return Ok(());
        }
        let key = pressed.last().copied().unwrap_or(b'.');
        game.frame(&mut *world, input(key));

        let mut out = io::stdout().lock();
        for row in 0..HEIGHT {
            for col in 0..WIDTH {
                let cell = world.cells[row][col];
                if previous[row][col] != cell {
                    let glyph = if cell.is_ascii_graphic() || cell == b' ' { cell } else { b'?' };
                    write!(out, "\x1b[{};{}H{}", row.saturating_add(1), col.saturating_add(1), glyph as char)?;
                }
            }
        }
        previous = world.cells;
        let line: String = format!("score {}  {}", world.score, game.status())
            .chars()
            .filter(|c| c.is_ascii_graphic() || *c == ' ')
            .take(79)
            .collect();
        if line != status {
            write!(out, "\x1b[{};1H\x1b[K{}", HEIGHT + 1, line)?;
            status = line;
        }
        out.flush()?;
        drop(move out);

        // Drop elapsed time during builds instead of replaying missed frames.
        deadline = (deadline + Duration::from_millis(100)).max(Instant::now());
        std::thread::sleep(deadline.saturating_duration_since(Instant::now()));
    }
}
