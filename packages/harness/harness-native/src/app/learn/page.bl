//! The start page and lessons as a web page (packages/harness/web, its README the contract): the harness browser draws it
//! as one `ui.Browser` filling the main pane; this file sends it the screen and does what it says the person did.

use super::{App, Learn, Run, Screen, Step, today};
use blaze_data::{Cursor, FromValue, ShapeError, value};
use harness_learn::{Input, Mark};

use crate::proto::{H, Value};

/// The page to load: `$HARNESS_WEB_URL` as `config` read it (the dev server, while designing), else the build in
/// packages/harness/web/dist.
fn page_url(config: &crate::config::Config) -> Result<String, String> {
    if let Some(url) = config.get(crate::config::Var::WebUrl) {
        return Ok(url.to_owned());
    }
    // Resolved: Chromium resolves `..` in the url it loads, and a UI view stays on the url it was opened at.
    let built = concat!(env!("CARGO_MANIFEST_DIR"), "/../web/dist/index.html");
    match std::fs::canonicalize(built) {
        Ok(p) => Ok(super::super::browser::file_url(&p.to_string_lossy())),
        Err(e) => Err(format!("cannot resolve the app's page {built} ({e}): cd packages/harness/web && bun install && bun run build")),
    }
}

/// The whole screen as the page draws it (`{t: "state", screen}`), in the learn's allocator.
fn screen(l: &Learn) -> Value {
    let day = today();
    let p = &l.saved.progress;
    let a = l.saved.a;
    let home = || {
        let rows: Vec<Value> = l
            .saved
            .courses
            .iter()
            .take(3)
            .map(|c| value!(in a; {"id": c.id.as_str(), "title": c.title.as_str(), "due": p.due_count(c, day), "mastery": p.mastery(c)}))
            .collect();
        value!(in a; {"kind": "start", "note": l.note, "continue": rows})
    };
    let screen = match (&l.screen, &l.run) {
        (Screen::Making { kicker, title, sub }, _) => value!(in a; {"kind": "making", "kicker": kicker, "title": title, "sub": sub}),
        (Screen::Step, Some(run)) => step(l, run),
        (Screen::Course { course }, _) => l.course(course).map_or_else(home, |c| {
            let next = p.next_lesson(c).map(|x| x.id.as_str());
            let lessons: Vec<Value> = c
                .lessons
                .iter()
                .map(|x| {
                    let state = if next == Some(x.id.as_str()) {
                        "next"
                    } else if p.finished(&c.id, &x.id) {
                        "done"
                    } else {
                        "later"
                    };
                    value!(in a; {"id": x.id.as_str(), "title": x.title.as_str(), "about": x.about.as_str(), "state": state, "mastery": p.lesson_mastery(&c.id, x)})
                })
                .collect();
            value!(in a; {"kind": "course", "id": c.id.as_str(), "title": c.title.as_str(), "goal": c.goal.as_str(), "mastery": p.mastery(c),
                   "due": p.due_count(c, day), "lessons": lessons})
        }),
        (Screen::Done { kicker, title, score, next: _, course }, _) => {
            let next = l.course(course).and_then(|c| p.next_lesson(c)).map_or(String::new(), |x| x.title.as_str().to_owned());
            value!(in a; {"kind": "done", "kicker": kicker, "title": title, "score": score, "next": next})
        }
        (Screen::Home, _) | (Screen::Step, None) => home(),
    };
    value!(in a; {"t": "state", "screen": screen})
}

/// A lesson's step in front.
fn step(l: &Learn, run: &Run) -> Value {
    let a = l.saved.a;
    let Some(s) = run.view() else { return value!(in a; {"kind": "start", "note": "", "continue": []}) };
    let course = l.course(run.course_id());
    let lesson = run.lesson_id().and_then(|id| course.and_then(|c| c.lesson(id))).map_or("Review", |x| x.title.as_str());
    // A fn, not a closure: its result borrows its argument, which a closure's inferred return type cannot name
    // (rustc refuses the closure form too).
    fn words(v: &[crate::proto::Str]) -> Vec<&str> {
        v.iter().map(|w| w.as_str()).collect::<Vec<&str>>() // alloc: one step's options, for its JSON
    }
    let (shown, answer) = match s.step {
        Step::Read { title, body, code } => {
            (value!(in a; {"kind": "read", "title": title.as_str(), "body": body.as_str(), "code": code.as_str()}), String::new())
        }
        Step::Choice { prompt, code, options, answer, .. } => (
            value!(in a; {"kind": "choice", "prompt": prompt.as_str(), "code": code.as_str(), "options": words(options.as_slice())}),
            options.get(*answer).map(|o| o.as_str().to_owned()).unwrap_or_default(),
        ),
        Step::Fill { prompt, answer, .. } => (value!(in a; {"kind": "fill", "prompt": prompt.as_str()}), answer.as_str().to_owned()),
        Step::Order { prompt, items, .. } => {
            (value!(in a; {"kind": "order", "prompt": prompt.as_str(), "items": words(items.as_slice())}), words(items.as_slice()).join(" \u{2192} "))
        }
    };
    let mark = s.mark.map(|m| value!(in a; {"right": (m == Mark::Right), "answer": answer, "why": s.step.why()}));
    value!(in a; {"kind": "step", "course": course.map_or("", |c| c.title.as_str()), "lesson": lesson,
           "progress": s.progress, "again": s.again, "step": shown, "picked": s.picked, "typed": s.typed,
           "order": s.order, "mark": mark, "can_submit": s.can_submit})
}

/// What the page said, as the contract has it: a map, `t` naming the variant in snake case beside its fields (serde's
/// `tag = "t", rename_all = "snake_case"` before); a key it does not know is skipped, as serde's derive skipped it.
enum Up {
    Ready,
    Ask { text: String, course: bool },
    Open { course: String },
    Lesson { course: String, lesson: String },
    Pick { i: usize },
    Type { text: String },
    Order { order: Vec<usize> },
    Submit,
    Next,
    Back,
    Cancel,
    Link { url: String },
}

impl Up {
    const NAMES: &'static [&'static str] =
        &["ready", "ask", "open", "lesson", "pick", "type", "order", "submit", "next", "back", "cancel", "link"];
}

impl FromValue<H> for Up {
    fn from_value(c: &Cursor<'_, '_, H>) -> Result<Up, ShapeError<H>> {
        let t = c.field("t")?.one_of(Self::NAMES)?;
        let (up, _skipped) = c.fields_allowing_extra(|f| {
            Ok::<_, ShapeError<H>>(match t {
                0 => Up::Ready,
                1 => Up::Ask { text: f.take("text")?, course: f.take("course")? },
                2 => Up::Open { course: f.take("course")? },
                3 => Up::Lesson { course: f.take("course")?, lesson: f.take("lesson")? },
                4 => Up::Pick { i: f.take("i")? },
                5 => Up::Type { text: f.take("text")? },
                6 => Up::Order { order: f.take("order")? },
                7 => Up::Submit,
                8 => Up::Next,
                9 => Up::Back,
                10 => Up::Cancel,
                _ => Up::Link { url: f.take("url")? },
            })
        })?;
        Ok(up)
    }
}

impl App {
    /// Each frame Learn is in front: the page's view opened, given the keys while the pane has them, sent the screen
    /// when it changed, and what it said done.
    pub(in crate::app) fn learn_page(&mut self, pane_focused: bool) {
        let url = match page_url(self.config()) {
            Ok(url) => url,
            Err(why) => {
                let mut l = self.learn.borrow_mut();
                l.page_view.set(0);
                if l.page_sent != why {
                    eprintln!("harness-native: learn: {why}");
                    l.page_sent = why;
                }
                return;
            }
        };
        let Some(view) = self.ui_view("learn", &url) else {
            // Refused or closed by the host: said once, in the log and on the pane's plate (browser.rs).
            let why = self.ui_failed("learn").map(str::to_owned);
            let mut l = self.learn.borrow_mut();
            if let Some(why) = why.filter(|w| *w != l.page_sent) {
                eprintln!("harness-native: learn: the page {url} could not be shown: {why}");
                l.page_sent = why;
            }
            return;
        };
        self.learn.borrow().page_view.set(view);
        for (from, msg) in self.ui_messages() {
            if from != view {
                eprintln!("harness-native: learn: a message from view {from}, not the page's ({view}): {msg}");
                continue;
            }
            match blaze_json::from_slice_in::<Up, H>(msg.as_bytes(), blaze_json::Limits::SHIPPED, self.shared) {
                Ok(up) => self.learn_up(up),
                Err(e) => eprintln!("harness-native: learn: the page sent {msg:?}, which is not a message of web/README.md: {e}"),
            }
        }
        if pane_focused {
            self.learn_page_focus();
        }
        let text = {
            self.learn_arrivals();
            let v = screen(&self.learn.borrow());
            match blaze_json::to_string_in(&v, blaze_json::WriteOptions::COMPACT, self.shared) {
                Ok(s) => s.as_str().to_owned(),
                Err(e) => return eprintln!("harness-native: learn: the screen has no JSON form: {e}"),
            }
        };
        let mut l = self.learn.borrow_mut();
        if l.page_sent != text {
            l.page_sent.clone_from(&text);
            drop(l);
            self.ui_post(view, &text);
        }
    }

    /// One message of the page's.
    fn learn_up(&mut self, up: Up) {
        match up {
            // A page (re)loaded holds nothing: send it all again.
            Up::Ready => self.learn.borrow_mut().page_sent.clear(),
            Up::Ask { text, course } => {
                self.learn.borrow_mut().draft = super::line_draft(&text);
                self.learn_start_ask(course);
            }
            Up::Open { course } => self.learn_action(&format!("course:{course}")),
            Up::Lesson { course, lesson } => self.learn_action(&format!("lesson:{course}/{lesson}")),
            Up::Pick { i } => self.learn_action(&format!("pick:{i}")),
            Up::Type { text } => self.learn_input(Input::Type(&text)),
            Up::Order { order } => {
                // The new order as moves: each place in turn takes the item the page put there.
                let now = self.learn.borrow().run.as_ref().and_then(|r| r.view().map(|v| v.order.to_vec())).unwrap_or_default();
                // Reject malformed orders before applying even the first move.
                let mut seen = vec![false; now.len()];
                if order.len() != now.len() || order.iter().any(|&i| seen.get_mut(i).map_or(true, |slot| core::mem::replace(slot, true))) {
                    eprintln!("harness-native: learn: the page's order {order:?} is not a permutation of {now:?}");
                    return;
                }
                let mut now = now;
                for (to, want) in order.iter().enumerate() {
                    let Some(from) = now.iter().position(|x| x == want) else {
                        eprintln!("harness-native: learn: the page's order {order:?} names item {want}, not in {now:?}");
                        return;
                    };
                    if from != to {
                        let x = now.remove(from);
                        now.insert(to, x);
                        self.learn_input(Input::Move { from, to });
                    }
                }
            }
            Up::Submit | Up::Next => {
                let me = &*self;
                me.learn_next(&mut me.learn.borrow_mut());
            }
            Up::Back => {
                let me = &*self;
                let mut l = me.learn.borrow_mut();
                // Out of a lesson, a wait or its end to the course's page; out of a course's page to the start.
                let course = match (&l.screen, &l.run) {
                    (Screen::Step, Some(run)) => Some(run.course_id().to_owned()),
                    (Screen::Done { course, .. }, _) => Some(course.clone()),
                    (Screen::Home | Screen::Course { .. } | Screen::Making { .. }, _) | (Screen::Step, None) => None,
                };
                me.learn_leave(&mut l);
                if let Some(course) = course.filter(|c| l.course(c).is_some()) {
                    l.screen = Screen::Course { course };
                }
            }
            Up::Cancel => {
                let me = &*self;
                me.learn_leave(&mut me.learn.borrow_mut());
            }
            Up::Link { url } => self.open_target(&url, false),
        }
        self.poke();
    }

    /// An input to the run in hand, and the progress it changed kept.
    fn learn_input(&mut self, input: Input) {
        let mut l = self.learn.borrow_mut();
        let l = &mut *l;
        if let Some(run) = l.run.as_mut() {
            run.step(input, &mut l.saved.progress, today());
        }
    }
}
