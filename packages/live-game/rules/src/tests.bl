use super::*;

#[test]
fn movement_wraps_and_expires() {
    let mut w = World::new(1);
    w.life[0] = 2;
    w.y[0] = HEIGHT - 2;
    w.drift[0] = -1;
    w.ship = 1;
    advance(&mut w, Input { steer: -1 });
    assert_eq!(w.ship, 1);
    assert_eq!(w.x[0], WIDTH as i32 - 1);
    assert_eq!(w.y[0], HEIGHT - 1);
    advance(&mut w, Input { steer: 1 });
    assert_eq!(w.life[0], 0);
    assert_eq!(w.ship, 1 + SPEED);
}

#[test]
fn spawn_uses_first_free_slot_and_stops_when_full() {
    let mut w = World::new(0);
    w.life = [1; SLOTS];
    spawn(&mut w);
    assert_eq!(w.rng, 0);
    w.life[2] = 0;
    spawn(&mut w);
    assert_eq!(w.life[2], HEIGHT);
    assert_eq!(w.rng, 1);
    assert!(w.kind[2] == Kind::Rock);
}

#[test]
fn both_edges_score_once_and_near_misses_survive() {
    let mut w = World::new(1);
    w.life = [1; SLOTS];
    w.x[0] = w.ship.saturating_sub(1);
    w.x[1] = w.ship.saturating_add(1);
    w.kind[1] = Kind::Rock;
    w.x[2] = w.ship.saturating_add(2);
    catch(&mut w);
    catch(&mut w);
    assert_eq!(w.score, REWARD - 10);
    assert_eq!(w.life[2], 1);
}

#[test]
fn drawing_clears_old_cells() {
    let mut w = World::new(0);
    spawn(&mut w);
    draw(&mut w);
    assert_eq!(w.cells[0][0], ROCK);
    assert_eq!(w.cells[HEIGHT - 1][WIDTH / 2], b'_');
    advance(&mut w, Input { steer: 0 });
    draw(&mut w);
    assert_eq!(w.cells[0][0], b' ');
    assert_eq!(w.cells[1][WIDTH - 1], ROCK);
}

#[test]
fn replay_continues_from_a_snapshot() {
    let mut w = World::new(42);
    simulate(&mut w, Input { steer: -1 });
    let mut resumed = w;
    for _ in 0..40 {
        simulate(&mut w, Input { steer: 1 });
        simulate(&mut resumed, Input { steer: 1 });
    }
    assert_eq!(resumed.tick, 41);
    assert_eq!(resumed.rng, w.rng);
    assert_eq!(resumed.score, w.score);
    assert!(resumed.cells == w.cells);
}

#[test]
fn replay_counts_frames_and_skips_edit_markers() {
    assert_eq!(replay(3, 42, "a|.d"), replay(3, 42, "a.d"));
    assert_eq!(replay(3, 42, "a"), replay(3, 42, "a.."));
    assert_ne!(replay(3, 42, "a"), replay(3, 42, "d"));
}
