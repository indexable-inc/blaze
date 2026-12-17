use blaze_rng::SplitMix64;

#[test]
fn choose_takes_open_arms_evenly() -> Result<(), &'static str> {
    let mut rng = SplitMix64::new(11);
    let mut values = rng.clone();
    let mut taken = [0u32; 4];
    for _ in 0..12_000 {
        let arm = rng.choose_open(&[true, false, true, true]).ok_or("no open arm selected")?;
        if values.choose_from(&[(true, 0), (false, 1), (true, 2), (true, 3)]) != Some(arm) {
            return Err("value and position draws disagree");
        }
        *taken.get_mut(arm).ok_or("invalid arm")? += 1;
    }
    let [a, closed, b, c] = taken;
    if closed != 0 || ![a, b, c].into_iter().all(|n| (3600..4400).contains(&n)) {
        return Err("unexpected selection frequencies");
    }
    Ok(())
}

#[test]
fn guarded_choices_return_an_option() -> Result<(), &'static str> {
    let mut rng = SplitMix64::new(0);
    if rng.choose_from(&[(false, 0u8)]).is_some()
        || rng.choose_from(&[(false, 0u8), (true, 1u8)]) != Some(1)
    {
        return Err("expected only enabled values");
    }
    Ok(())
}

#[test]
fn fallback_skips_the_callback_but_consumes_a_draw() -> Result<(), &'static str> {
    let mut rng = SplitMix64::new(11);
    let mut expected = rng.clone();
    let mut calls = 0;
    let mut run = |i| {
        calls += 1;
        i
    };
    let closed = rng.choose_or(&[false, false], 9, &mut run);
    let open = rng.choose_or(&[false, true], 9, &mut run);
    expected.next_u64();
    expected.next_u64();
    if closed != 9 || open != 1 || calls != 1 || rng != expected {
        return Err("unexpected choice, callback count or stream position");
    }
    Ok(())
}
