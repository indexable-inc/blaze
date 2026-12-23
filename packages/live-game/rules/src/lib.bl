use state::{HEIGHT, Input, Kind, SLOTS, WIDTH, World};

const SPEED: i32 = 2;
const WIND: i32 = 0;
const SPAWN_EVERY: u64 = 2;
const STAR: u8 = b'*';
const ROCK: u8 = b'@';
const REWARD: i64 = 5;

/// Return the final world hash with a fixed version of the rules.
pub fn replay(frames: u64, seed: u64, script: &str) -> u64 {
    let Ok(hash) = state::replay(frames, seed, script, |world, key| {
        if let Some(key) = key {
            simulate(world, key);
        }
        Ok::<(), core::convert::Infallible>(())
    });
    hash
}

#[blaze::module]
pub fn step(world: &mut World, input: Input) {
    simulate(mut world, input);
}

fn simulate(world: &mut World, input: Input) {
    advance(mut world, input);
    if world.tick % SPAWN_EVERY == 0 {
        spawn(mut world);
    }
    catch(mut world);
    draw(mut world);
    world.tick = world.tick.wrapping_add(1);
}

fn advance(w: &mut World, input: Input) {
    let dx = SPEED.saturating_mul(input.steer as i32);
    w.ship = w.ship.saturating_add(dx).max(1).min(WIDTH as i32 - 2);
    for i in 0..SLOTS {
        if w.life[i] > 0 {
            w.life[i] = w.life[i].saturating_sub(1);
            w.y[i] = w.y[i].saturating_add(1);
            let dx = w.drift[i].wrapping_add(WIND);
            w.x[i] = w.x[i].wrapping_add(dx).rem_euclid(WIDTH as i32);
        }
    }
}

fn spawn(w: &mut World) {
    for i in 0..SLOTS {
        if w.life[i] == 0 {
            w.rng = w.rng.wrapping_mul(6364136223846793005).wrapping_add(1);
            let roll = w.rng >> 32;
            w.x[i] = (roll % WIDTH as u64) as i32;
            w.y[i] = 0;
            w.drift[i] = ((roll >> 8) % 3) as i32 - 1;
            w.kind[i] = if roll >> 30 == 0 { Kind::Rock } else { Kind::Star };
            w.life[i] = HEIGHT;
            return;
        }
    }
}

fn catch(w: &mut World) {
    for i in 0..SLOTS {
        if w.life[i] == 1 && w.x[i].abs_diff(w.ship) <= 1 {
            w.score = w.score.saturating_add(match w.kind[i] {
                Kind::Star => REWARD,
                Kind::Rock => -10,
            });
            w.life[i] = 0;
        }
    }
}

fn draw(w: &mut World) {
    w.cells = [[b' '; WIDTH]; HEIGHT];
    for i in 0..SLOTS {
        if w.life[i] > 0 {
            w.cells[w.y[i]][w.x[i] as usize] = match w.kind[i] {
                Kind::Star => STAR,
                Kind::Rock => ROCK,
            };
        }
    }
    let x = w.ship as usize;
    w.cells[HEIGHT - 1][x.saturating_sub(1)] = b'\\';
    w.cells[HEIGHT - 1][x] = b'_';
    w.cells[HEIGHT - 1][x.saturating_add(1)] = b'/';
}

#[cfg(test)]
mod tests;
