//! The app's side of the world api (src/world_api.rs): each call answered on the main thread against the live world,
//! and the journal of saved edits replayed at launch.
use super::*;
use crate::proto::{H, Value};
use crate::world_api::{self, Call, Kept};

/// How the JSON flecs writes is read: blaze-json's shipped bounds, a duplicate key last-wins (as serde_json read it).
pub(super) const FLECS_JSON: blaze_json::Limits =
    blaze_json::Limits { duplicates: blaze_json::Duplicates::LastWins, ..blaze_json::Limits::SHIPPED };

impl App {
    /// Serve the world to agents (the window's only: a shot or a test serves nothing) and replay the saved edits.
    pub fn serve_world(&mut self) {
        match world_api::serve(self.link.waker(), self.shared) {
            Ok(rx) => self.world_rx = Some(rx),
            Err(e) => eprintln!("harness-native: world api: {e}"),
        }
        self.replay_world();
    }

    /// Apply the journal's edits in order, as a launch does after the scene loads. One that no longer applies (its
    /// entity or token is gone from the scene), or that this app cannot read (a newer app's), is said, naming it, and
    /// the rest go on.
    pub fn replay_world(&mut self) {
        let edits = match world_api::journal(self.shared) {
            Ok(e) => e,
            Err(e) => return eprintln!("harness-native: world journal: {e}"),
        };
        for (i, edit) in edits.into_iter().enumerate() {
            let edit = match edit {
                Kept::Unread { why, .. } => {
                    eprintln!("harness-native: world journal: edit {i} is not one this app reads (kept as it is): {why}");
                    continue;
                }
                Kept::Edit(Call::Set { path, component, value, .. }) => Call::Set { path, component, value, save: false },
                Kept::Edit(Call::Token { name, value, .. }) => Call::Token { name, value, save: false },
                Kept::Edit(Call::Script { code, .. }) => Call::Script { code, save: false },
                Kept::Edit(Call::Emotion { session, .. }) => {
                    eprintln!("harness-native: world journal: emotion for s{session} is live state and cannot be replayed");
                    continue;
                }
                Kept::Edit(other) => other,
            };
            if let Err(e) = self.world_call(edit) {
                eprintln!("harness-native: world journal: edit {i}: {e}");
            }
        }
    }

    /// Answer the calls that came in since the last frame.
    pub(super) fn step_world(&mut self) {
        let mut any = false;
        while let Some(p) = self.world_rx.as_ref().and_then(|rx| rx.try_recv().ok()) {
            // A caller that stopped waiting gets nothing: its answer is dropped.
            let _ = p.answer.try_send(self.world_call(p.call));
            any = true;
        }
        if any {
            self.poke();
        }
    }

    /// One call against the app's world ([`call`]).
    ///
    /// # Errors
    /// What refused it and why.
    pub fn world_call(&mut self, call: Call) -> Result<Value, String> {
        if let Call::Emotion { device, session, emotion, reason } = call {
            let update = super::emotion::apply(self.world.world_ref(), &device, session, emotion, &reason)?;
            if update.cue && crate::prefs::get("emotion_sound", self.shared).and_then(|v| v.as_bool()) != Some(false) {
                crate::audio::cue("emotion_negative");
            }
            self.poke();
            return Ok(update.value(self.shared));
        }
        self::call(&self.world, &mut self.world_scripts, call, self.alloc, self.shared)
    }
}

/// One call against `world`; `scripts` counts the scripts run, each a script entity of its own. What flecs writes is
/// written in `alloc`; the answer is read into `a`.
///
/// # Errors
/// What refused it and why, naming the entity, component, token or script.
pub(super) fn call(world: &World, scripts: &mut u32, call: Call, alloc: blaze_own::Alloc<'static>, a: H) -> Result<Value, String> {
    let parse = |what: &str, s: blaze_own::String<blaze_own::Alloc<'static>>| {
        blaze_json::read_in(s.as_str().as_bytes(), FLECS_JSON, a)
            .map_err(|e| format!("{what}: flecs wrote JSON this app cannot read: {e}"))
    };
    // A value as the JSON flecs reads.
    let text = |v: &Value| {
        blaze_json::to_string_in(v, blaze_json::WriteOptions::COMPACT, alloc).map_err(|e| format!("a value flecs cannot take: {e}"))
    };
    let w = world.world_ref();
    let no_var = |name: &str| format!("the scene has no variable `{name}` (scene/00-tokens.flecs)");
    match call {
        Call::Emotion { device, session, emotion, reason } => Ok(super::emotion::apply(w, &device, session, emotion, &reason)?.value(a)),
        Call::Query { expr } => parse(&expr, w.query_json_in(&expr, alloc).map_err(|e| format!("{}", blaze_text::Shown(&e)))?),
        Call::Get { path } => parse(&path, w.entity_json_in(&path, alloc).map_err(|e| format!("{}", blaze_text::Shown(&e)))?),
        Call::Set { path, component, value, save } => {
            let json = text(&value)?;
            let now = parse(&path, w.set_json_in(&path, &component, json.as_str(), alloc).map_err(|e| format!("{}", blaze_text::Shown(&e)))?)?;
            if save {
                world_api::keep(Call::Set { path, component, value: now.clone(), save: true }, a)?;
            }
            Ok(now)
        }
        Call::Token { name, value: None, .. } => parse(&name, w.var_json_in(&name, alloc).ok_or_else(|| no_var(&name))?),
        Call::Token { name, value: Some(value), save } => {
            let mut whole = parse(&name, w.var_json_in(&name, alloc).ok_or_else(|| no_var(&name))?)?;
            world_api::merge(&mut whole, value, a);
            let shown = text(&whole)?;
            // A colour goes down every copy of it (ghostty.rs `retint`); anything else is the variable alone.
            let set = match ghostty::fill_of(&whole) {
                Some(f) => ghostty::retint(w, &name, f),
                None => w.set_mut_var(&name, shown.as_str()),
            };
            if !set {
                return Err(format!(
                    "`{name}` did not take {}: only an `export mut` variable changes while the app runs, and the value must fit its type",
                    shown.as_str()
                ));
            }
            let now = parse(&name, w.var_json_in(&name, alloc).ok_or_else(|| no_var(&name))?)?;
            if save {
                world_api::keep(Call::Token { name, value: Some(now.clone()), save: true }, a)?;
            }
            Ok(now)
        }
        Call::Script { code, save } => {
            *scripts += 1;
            let e = world.script_named(&format!("world::edit{scripts}")).build_from_code(&code);
            if let Some(err) = script_error(*e) {
                return Err(format!("the script did not run: {err}"));
            }
            if save {
                world_api::keep(Call::Script { code, save: true }, a)?;
            }
            Ok(Value::Null)
        }
        Call::Schema { component: None } => parse("the schema", w.schema_json_in(alloc)),
        Call::Schema { component: Some(c) } => parse(&c, w.type_info_json_in(&c, alloc).ok_or_else(|| format!("the world has no component `{c}` with a type"))?),
        Call::Saved => Ok(world_api::journal_value(&world_api::journal(a)?, a)),
        Call::Forget { index } => Ok(blaze_data::value!(in a; {"left": world_api::forget(index, a)?})),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn json(text: &str) -> Value {
        blaze_json::read_in(text.as_bytes(), FLECS_JSON, blaze_own::testing::heap().shared()).unwrap()
    }

    /// `v` at the keys `path`, if every one is there.
    fn at<'v>(v: &'v Value, path: &[&str]) -> Option<&'v Value> {
        path.iter().try_fold(v, |v, k| v.get(k))
    }

    fn num(v: &Value, path: &[&str]) -> Option<f64> {
        at(v, path).and_then(Value::as_f64)
    }

    /// The refinement: a world call does to the live world what its words say. A token written is read back with only
    /// the named members changed and reaches what the scene made from it; a component set on an entity is that
    /// entity's value; a query finds it; what cannot be done is refused naming it.
    #[test]
    fn world_calls_read_and_edit_the_live_world() {
        let world = scene_world().unwrap_or_else(|e| panic!("{e}"));
        let mut n = 0;
        let heap = blaze_own::testing::heap();
        let mut ask = |c: Call| call(&world, &mut n, c, heap.alloc(), heap.shared());
        let was = ask(Call::Token { name: "tone_accent".into(), value: None, save: false }).unwrap();
        let now = ask(Call::Token { name: "tone_accent".into(), value: Some(json(r#"{"dark": {"r": 1.0, "g": 0.25, "b": 0.5}}"#)), save: false })
            .unwrap();
        assert_eq!((num(&now, &["dark", "r"]), num(&now, &["dark", "g"])), (Some(1.0), Some(0.25)));
        assert_eq!(at(&now, &["light"]), at(&was, &["light"]), "the members not named changed");
        // The theme's role made from the token follows it.
        let role = ask(Call::Get { path: "hn.Theme.accent".into() }).unwrap();
        assert_eq!(num(&role, &["components", "Fill", "dark", "g"]), Some(0.25), "{role:?}");
        // A component set on an entity, then found by a query.
        let set = ask(Call::Set { path: "hn.Theme.card".into(), component: "Fill".into(), value: json(r#"{"dark": {"r": 0.5}}"#), save: false })
            .unwrap();
        assert_eq!(num(&set, &["dark", "r"]), Some(0.5));
        let rows = ask(Call::Query { expr: "Fill, (ChildOf, hn.Theme), Prefab".into() }).unwrap();
        assert!(
            at(&rows, &["results"])
                .and_then(Value::as_list)
                .is_some_and(|r| r.iter().any(|e| at(e, &["name"]).is_some_and(|n| *n == "card"))),
            "{rows:?}"
        );
        // Script makes entities; a bad one says why.
        ask(Call::Script { code: "world_test_made { }".into(), save: false }).unwrap();
        assert!(ask(Call::Get { path: "world_test_made".into() }).is_ok());
        assert!(ask(Call::Script { code: "a { NoSuchComponent: {x: 1} }".into(), save: false }).is_err());
        for bad in [
            Call::Get { path: "no.such.entity".into() },
            Call::Set { path: "hn.Theme.card".into(), component: "NoSuch".into(), value: json("{}"), save: false },
            Call::Token { name: "no_such_token".into(), value: Some(json("1")), save: false },
        ] {
            assert!(ask(bad.clone()).is_err(), "{bad:?} was not refused");
        }
    }
}
