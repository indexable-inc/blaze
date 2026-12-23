//! The socket's DST: the real [`CdpIds`] core, routed as host.rs routes it (`cdp`, `devtools`, `closed`, `dropped`),
//! between kernel connections and views' browsers, over the queues the host has: one FIFO of commands every
//! connection's reader thread posts to the UI thread (kernel.rs, `host::post`), each connection's FIFO writer queue,
//! and each browser answering its pending requests in any order. The id space is four ids, so ids wrap and are reused.
//!
//! The draws: connections connect, send requests (their own ids, colliding across connections) and drop; the UI
//! thread drains one command; a browser answers any one of its requests; a view closes and another opens (with the
//! host's own `Target.getTargetInfo`); a connection reads one message.
//!
//! The oracle: a connection gets only answers to requests it sent, each with its own id and its own request's result
//! (a token the request carried), each at most once; after the run settles (everything drained and answered) every
//! live connection has had exactly one answer or one error for each of its requests; a browser's answer is never
//! refused as crossed.
//!
//! Control: freeing a dropped connection's ids at once (the bug the tombstones fix) must be caught.
//!
//! The oracle's findings are blaze-sim's `Broke::Oracle` text (a std `String`, blaze-sim's own interface).
use super::*;
use blaze_own::testing::{TestHeap, heap};
use blaze_own::{BTreeSet, DropWith, cap, replace_linear};
use blaze_sim::{Broke, Config, Tape};
use blaze_text::Shown;

const SPACE: i32 = 4;
const CONTROL_SEEDS: u32 = 3000;

type Text = String<TestHeap>;

enum Cmd {
    Kernel { conn: usize, view: u64, text: Text },
    Dropped { conn: usize },
}

struct Conn {
    /// The reader still runs: it can post requests.
    live: bool,
    next_client: i64,
    /// client id -> token
    asked: BTreeMap<i64, u64, TestHeap>,
    /// The writer queue.
    inbox: cap::VecDeque<Text>,
}

struct World {
    ids: CdpIds<TestHeap>,
    conns: OwnedVec<Conn, TestHeap>,
    /// Connections the host knows (removed when it handles their Dropped).
    host_conns: BTreeSet<usize, TestHeap>,
    ui: cap::VecDeque<Cmd>,
    /// Two open views (their ids), each with its browser's requests awaiting an answer: (host id, token).
    views: [(u64, OwnedVec<(i32, Option<u64>), TestHeap>); 2],
    next_view: u64,
    next_token: u64,
}

impl Drop for Conn {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.inbox, cap::VecDeque::new()).drop_with(heap().alloc());
    }
}

impl Drop for World {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.ui, cap::VecDeque::new()).drop_with(heap().alloc());
    }
}

fn json(text: &str) -> Result<Value<TestHeap>, std::string::String> {
    blaze_json::read_in(text.as_bytes(), LIMITS, TestHeap).map_err(|e| format!("{text} is not JSON: {e}"))
}

/// The id a message's text carries, as the client wrote it.
fn id_of(text: &str) -> Result<Value<TestHeap>, std::string::String> {
    let v = json(text)?;
    Ok(v.get("id").map_or(Value::Null, |id| id.copy_in(TestHeap)))
}

fn cdp_error(id: &Value<TestHeap>) -> Text {
    let id = blaze_json::to_string_in(id, WriteOptions::COMPACT, TestHeap).unwrap_or_else(|_| String::from_str_in("null", TestHeap));
    blaze_text::text_in(TestHeap, |out| out.str("{\"error\":{\"code\":-32000,\"message\":\"refused\"},\"id\":").str(&id).str("}"))
}

impl World {
    fn new(plant: bool) -> Result<Self, std::string::String> {
        let mut ids = CdpIds::with_ids(SPACE, TestHeap);
        ids.plant_free_on_drop = plant;
        let mut w = Self {
            ids,
            conns: OwnedVec::new_in(TestHeap),
            host_conns: BTreeSet::new_in(TestHeap),
            ui: cap::VecDeque::new(),
            views: [(0, OwnedVec::new_in(TestHeap)), (0, OwnedVec::new_in(TestHeap))],
            next_view: 0,
            next_token: 0,
        };
        w.open(0)?;
        w.open(1)?;
        Ok(w)
    }

    fn to_conn(&mut self, conn: usize, msg: Text) -> Result<(), &'static str> {
        if self.host_conns.contains(&conn) {
            let c = self.conns.get_mut(conn).ok_or("unknown connection")?;
            with alloc = heap().alloc() { c.inbox.push_back(msg); }
        }
        Ok(())
    }

    /// host.rs's `open`: the view's own Target.getTargetInfo goes first.
    fn open(&mut self, slot: usize) -> Result<(), std::string::String> {
        self.next_view += 1;
        let view = self.next_view;
        let text = self.ids.host_request(view, HostAsk::TargetInfo, "Target.getTargetInfo", Value::Map(Map::new_in(TestHeap)));
        self.views[slot] = (view, OwnedVec::new_in(TestHeap));
        match text {
            Ok(t) => {
                let id = json(&t)?.get("id").and_then(Value::as_i64).ok_or("no id")?;
                self.views[slot].1.push((i32::try_from(id).map_err(|error| format!("host id {id}: {error}"))?, None));
            }
            // Every id pending: host.rs closes the view; here it opens with nothing asked.
            Err(HostRequestError::Ids { .. }) => {}
            Err(e) => return Err(Shown(e).to_string()),
        }
        Ok(())
    }

    /// host.rs's `closed`: every pending request of the view is answered with an error; the browser's are gone.
    fn close(&mut self, slot: usize) -> Result<(), std::string::String> {
        let view = self.views[slot].0;
        for a in self.ids.forget_view(view).iter() {
            if let Asker::Conn { conn, id } = *a {
                self.to_conn(usize::try_from(conn).map_err(|error| format!("connection {conn}: {error}"))?, cdp_error(&id.value()))?;
            }
        }
        self.open(slot)
    }

    fn connect(&mut self) {
        if self.conns.len() < 4 {
            self.host_conns.insert(self.conns.len());
            self.conns.push(Conn { live: true, next_client: 1, asked: BTreeMap::new_in(TestHeap), inbox: cap::VecDeque::new() });
        }
    }

    fn send(&mut self, conn: usize, slot: usize) {
        let Some(c) = self.conns.get_mut(conn).filter(|c| c.live) else { return };
        let id = c.next_client;
        c.next_client += 1;
        self.next_token += 1;
        c.asked.insert(id, self.next_token);
        let token = self.next_token;
        let text = blaze_text::text_in(TestHeap, |out| {
            out.str("{\"id\":").int(id).str(",\"method\":\"Runtime.evaluate\",\"params\":{\"t\":").int(token).str("}}")
        });
        with alloc = heap().alloc() { self.ui.push_back(Cmd::Kernel { conn, view: self.views[slot].0, text }); }
    }

    fn drop_conn(&mut self, conn: usize) {
        let Some(c) = self.conns.get_mut(conn).filter(|c| c.live) else { return };
        c.live = false;
        c.asked = BTreeMap::new_in(TestHeap);
        with alloc = heap().alloc() { self.ui.push_back(Cmd::Dropped { conn }); }
    }

    /// The UI thread handles one command.
    fn drain(&mut self) -> Result<(), std::string::String> {
        match self.ui.pop_front() {
            None => Ok(()),
            Some(Cmd::Dropped { conn }) => {
                self.host_conns.remove(&conn);
                self.ids.forget_conn(u64::try_from(conn).map_err(|error| format!("connection {conn}: {error}"))?);
                // Its writer queue goes with it.
                self.conns.get_mut(conn).ok_or("unknown dropped connection")?.inbox.clear();
                Ok(())
            }
            Some(Cmd::Kernel { conn, view, text }) => {
                let Some(slot) = self.views.iter().position(|v| v.0 == view) else {
                    let id = id_of(&text)?;
                    self.to_conn(conn, cdp_error(&id))?;
                    return Ok(());
                };
                match self.ids.outgoing(view, u64::try_from(conn).map_err(|error| format!("connection {conn}: {error}"))?, &text) {
                    Ok((id, sent)) => {
                        let v = json(&sent)?;
                        if v.get("id").and_then(Value::as_i64) != Some(i64::from(id)) {
                            return Err(format!("outgoing gave host id {id} but sent {sent}"));
                        }
                        let token = v.get("params").and_then(|p| p.get("t")).and_then(Value::as_u64);
                        self.views[slot].1.push((id, token));
                    }
                    Err(_) => {
                        let id = id_of(&text)?;
                        self.to_conn(conn, cdp_error(&id))?;
                    }
                }
                Ok(())
            }
        }
    }

    /// View `slot`'s browser answers request `pick` (mod its count): host.rs's `devtools`.
    fn answer(&mut self, slot: usize, pick: usize) -> Result<(), std::string::String> {
        let (view, reqs) = &mut self.views[slot];
        if reqs.is_empty() {
            return Ok(());
        }
        let (id, token) = reqs.remove_shift(pick % reqs.len()).ok_or("chosen request is missing")?;
        let view = *view;
        let text = match token {
            Some(t) => blaze_text::text_in(TestHeap, |out| out.str("{\"id\":").int(id).str(",\"result\":{\"t\":").int(t).str("}}")),
            None => blaze_text::text_in(TestHeap, |out| out.str("{\"id\":").int(id).str(",\"result\":{\"targetInfo\":{\"targetId\":\"T\"}}}")),
        };
        match self.ids.incoming(view, text.as_bytes()).map_err(|e| Shown(e).to_string())? {
            Incoming::Answer { asker: Asker::Conn { conn, .. }, message, .. } => self.to_conn(usize::try_from(conn).map_err(|error| format!("connection {conn}: {error}"))?, message)?,
            Incoming::Answer { asker: Asker::Host(_), message, .. } => {
                if token.is_some() {
                    return Err(format!("view {view}'s answer to a connection's request {id} was taken as the host's own: {message}"));
                }
            }
            Incoming::Event => return Err(format!("an answer {text} was taken for an event")),
            Incoming::Orphan { .. } => {}
        }
        Ok(())
    }

    /// Connection `conn` reads one message: the oracle.
    fn read(&mut self, conn: usize) -> Result<(), std::string::String> {
        // A dropped connection reads nothing: its socket is closed.
        let Some(c) = self.conns.get_mut(conn).filter(|c| c.live) else { return Ok(()) };
        let Some(msg) = c.inbox.pop_front() else { return Ok(()) };
        let v = json(&msg).map_err(|e| format!("connection {conn} read {msg}: {e}"))?;
        let id = v.get("id").and_then(Value::as_i64).ok_or_else(|| format!("connection {conn} read an answer with no id: {msg}"))?;
        let Some(token) = c.asked.remove(&id) else {
            return Err(format!("connection {conn} got {msg}, an answer to id {id}, which it has not asked or already had answered"));
        };
        let got = v.get("result").and_then(|r| r.get("t")).and_then(Value::as_u64);
        if v.get("error").is_none() && got != Some(token) {
            return Err(format!("connection {conn} got {msg} for its request {id}, which carried token {token}: another request's answer"));
        }
        Ok(())
    }

    fn step(&mut self, op: u8, a: u8, b: u8) -> Result<(), std::string::String> {
        let conn = usize::from(a) % 4;
        let slot = usize::from(b) % 2;
        match op % 9 {
            0 => Ok(self.connect()),
            1 | 2 => Ok(self.send(conn, slot)),
            3 => Ok(if b % 3 == 0 { self.drop_conn(conn) }),
            4 | 5 => self.drain(),
            6 => self.answer(slot, usize::from(a)),
            7 => if a % 5 == 0 { self.close(slot) } else { Ok(()) },
            _ => self.read(conn),
        }
    }

    /// Drain everything, answer everything, read everything; every live connection is answered for every request.
    fn settle(&mut self) -> Result<(), std::string::String> {
        while !self.ui.is_empty() {
            self.drain()?;
        }
        for slot in 0..2 {
            while !self.views[slot].1.is_empty() {
                self.answer(slot, 0)?;
            }
        }
        for conn in 0..self.conns.len() {
            while !self.conns.get(conn).ok_or("missing connection")?.inbox.is_empty() {
                self.read(conn)?;
            }
            let c = self.conns.get(conn).ok_or("missing connection")?;
            if let Some((id, _)) = c.asked.iter().next().filter(|_| c.live) {
                return Err(format!("live connection {conn}'s request {id} was never answered"));
            }
        }
        Ok(())
    }
}

fn run(ops: &[(u8, u8, u8)], plant: bool) -> Result<(), std::string::String> {
    let mut w = World::new(plant)?;
    w.connect();
    w.connect();
    for (i, &(op, a, b)) in ops.iter().enumerate() {
        w.step(op, a, b).map_err(|e| format!("step {i} {:?}: {e}", (op, a, b)))?;
    }
    w.settle()
}

/// A plan drawn from the tape: 10 to 99 steps, each an op and its two arguments, uniform over `u8`.
fn plan(tape: &Tape) -> std::vec::Vec<(u8, u8, u8)> {
    let n = tape.int_in(10..=99usize, "steps");
    (0..n)
        .map(|_| {
            tape.span("step", |tape| {
                (tape.int_in(0..=u8::MAX, "op"), tape.int_in(0..=u8::MAX, "conn"), tape.int_in(0..=u8::MAX, "view"))
            })
        })
        .collect() // alloc: a test plan, in blaze-sim's std Vec
}

/// The invariant: every CDP answer reaches only its asker once, every live request is answered,
/// and a dropped connection's ids are never freed prematurely.
#[test]
fn every_cdp_answer_reaches_only_its_asker_once_and_every_live_request_is_answered() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let ops = tape.vec(0..=150, "ops", |tape| (tape.int::<u8>("op"), tape.int::<u8>("conn"), tape.int::<u8>("view")));
        run(&ops, false)
    });
}

#[test]
fn seeded_plans_pass() {
    blaze_sim::check(Config::cases(CONTROL_SEEDS), |tape| run(&plan(tape), false));
}

/// Any error of a planted run counts as the catch, as the seed loop this replaced accepted any.
#[test]
fn the_oracle_catches_a_dropped_connections_ids_freed_at_once() {
    blaze_sim::control(Config::cases(CONTROL_SEEDS), false, true, "", |tape, plant| run(&plan(tape), plant).map_err(Broke::Oracle));
}
