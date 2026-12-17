//! CDP id renumbering, sans IO: every client's ids are its own, so two connections driving one view never mix their
//! answers. A message going to a browser gets a host id (unique across the host while it is pending); its answer comes
//! back with the client's own id restored and goes only to the connection that asked. Events (no id) go to every
//! connection attached to the view, which the driver decides; this core only tells answers from events.
//!
//! The host's own requests (`Target.getTargetInfo` after a view opens; a UI view's `Runtime.enable` and
//! `Runtime.addBinding`) take ids from the same space, with [`Asker::Host`] as their asker, so no connection's
//! renumbered id can be one of them and their answers go to the host alone.
//!
//! The JSON is blaze-json's, read with a later duplicate key replacing an earlier one and written compact with keys
//! sorted: the bytes serde_json (its default `BTreeMap` map) wrote before. An event is only scanned for its top-level
//! `id` by the pull reader, building nothing.
#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_data::{Int, Kind, Map, Value};
use blaze_json::{Duplicates, Event, Limits, Reader, Unwritable, WriteError, WriteOptions};
use blaze_own::{BTreeMap, String};
use harness_proto::OwnedVec;
use blaze_text::{Put, PutDisplay, Show, Writes};

/// The limits every CDP message is read under: the shipped bounds, a later duplicate key winning as serde_json's did.
const LIMITS: Limits = Limits { duplicates: Duplicates::LastWins, ..Limits::SHIPPED };

/// A client's own request id, a JSON number, restored on its answer exactly as it was.
#[derive(Clone, Copy, PartialEq)]
#[cfg_attr(test, derive(Debug))]
pub enum ClientId {
    Int(Int),
    Float(f64),
}

impl ClientId {
    /// The id as a JSON value.
    #[must_use]
    pub fn value<A: Allocator>(self) -> Value<A> {
        match self {
            Self::Int(n) => Value::Int(n),
            Self::Float(f) => Value::Float(f),
        }
    }
}

impl Show for ClientId {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            Self::Int(n) => out.int(n.as_i128()),
            Self::Float(f) => out.float(f),
        };
    }
}

/// Who asked a pending request.
#[derive(Clone, Copy, PartialEq)]
#[cfg_attr(test, derive(Debug))]
pub enum Asker {
    /// A socket connection, with the id it gave.
    Conn { conn: u64, id: ClientId },
    /// The host itself.
    Host(HostAsk),
}

/// The host's own requests.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum HostAsk {
    /// `Target.getTargetInfo`, to learn a new view's page target id.
    TargetInfo,
    /// A UI view's `Runtime.enable` and `Runtime.addBinding { name: "harnessPost" }` (host.rs `open`): the binding's
    /// answer is when the view loads its page.
    RuntimeEnable,
    AddBinding,
}

/// What a message from a browser is.
#[cfg_attr(test, derive(Debug))]
pub enum Incoming<A: Allocator> {
    /// The answer to a pending request: `message` is the JSON text to hand on (the client's id restored), `value` the
    /// parsed message, an object (for the host's own requests).
    Answer { asker: Asker, message: String<A>, value: Value<A> },
    /// An event: hand the text on unchanged to every attached connection.
    Event,
    /// An answer whose asker is gone (its connection dropped, its view closed): nobody gets it.
    Orphan { id: i64 },
}

/// The id space is full or its configured size cannot be represented on this host.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum IdsPending {
    Full { max: i32 },
    InvalidLimit { max: i32, error: core::num::TryFromIntError },
}

impl Show for IdsPending {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Full { max } => out.str("every DevTools request id (1..=").int(*max).str(") is pending"),
            Self::InvalidLimit { max, error } => out.str("invalid DevTools request id limit ").int(*max).str(": ").put_display(error),
        };
    }
}

/// What is wrong with a connection's CDP message.
#[derive(Clone, Copy, PartialEq)]
#[cfg_attr(test, derive(Debug))]
pub enum OutWhy {
    NotJson(blaze_json::Error),
    NotObject(Kind),
    NoId,
    IdNotNumber(Kind),
    NoMethod(ClientId),
    Ids(ClientId, IdsPending),
    Unwritable(Unwritable),
}

/// A connection's CDP message refused, naming the connection, the view and what is wrong.
#[derive(Clone, Copy, PartialEq)]
#[cfg_attr(test, derive(Debug))]
pub struct OutgoingError {
    pub conn: u64,
    pub view: u64,
    pub why: OutWhy,
}

impl Show for OutgoingError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("connection ").int(self.conn).str("'s CDP message ");
        let view = |out: &mut P| {
            out.str("for view ").int(self.view);
        };
        match self.why {
            OutWhy::NotJson(e) => {
                view(out);
                out.str(" is not a JSON object: ").put_display(&e);
            }
            OutWhy::NotObject(kind) => {
                view(out);
                out.str(" is not a JSON object: it is a ").str(kind.name());
            }
            OutWhy::NoId => {
                view(out);
                out.str(" has no \"id\"");
            }
            OutWhy::IdNotNumber(kind) => {
                view(out);
                out.str(" has an \"id\" that is not a number: a ").str(kind.name());
            }
            OutWhy::NoMethod(id) => {
                out.show(&id).str(" ");
                view(out);
                out.str(" has no string \"method\"");
            }
            OutWhy::Ids(id, e) => {
                out.show(&id).str(" ");
                view(out);
                out.str(": ").show(&e);
            }
            OutWhy::Unwritable(u) => {
                view(out);
                out.str(" cannot be written back as JSON: ").debug(&u);
            }
        }
    }
}

/// The host's own request refused, naming the view and method.
#[derive(Clone, Copy, PartialEq)]
#[cfg_attr(test, derive(Debug))]
pub enum HostRequestError {
    Ids { view: u64, method: &'static str, pending: IdsPending },
    /// Its params hold what JSON cannot say (bytes, a non-finite float).
    Unwritable { view: u64, method: &'static str, what: Unwritable },
}

impl Show for HostRequestError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            Self::Ids { view, method, pending } => {
                out.str("the host's ").str(method).str(" for view ").int(view).str(": ").show(&pending);
            }
            Self::Unwritable { view, method, what } => {
                out.str("the host's ").str(method).str(" for view ").int(view).str(" has params JSON cannot say: ").debug(&what);
            }
        }
    }
}

/// What is wrong with a message a view's browser sent.
#[derive(Clone, Copy, PartialEq)]
#[cfg_attr(test, derive(Debug))]
pub enum InWhy {
    NotJson(blaze_json::Error),
    /// The answer is valid JSON but not an object.
    NotObject(Kind),
    /// Its `id` is neither null nor an integer that fits an i64.
    BadId(Kind),
    /// It answers a request sent to another view.
    Crossed { host_id: i32, owner: u64 },
    Unwritable(Unwritable),
}

/// A browser's message refused, naming the view.
#[derive(Clone, Copy, PartialEq)]
#[cfg_attr(test, derive(Debug))]
pub struct IncomingError {
    pub view: u64,
    pub why: InWhy,
}

impl Show for IncomingError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("view ").int(self.view).str("'s browser ");
        match self.why {
            InWhy::NotJson(e) => {
                out.str("sent a DevTools message that is not JSON: ").put_display(&e);
            }
            InWhy::NotObject(kind) => {
                out.str("sent a DevTools answer that is not a JSON object: a ").str(kind.name());
            }
            InWhy::BadId(kind) => {
                out.str("sent a DevTools message whose \"id\" is a ").str(kind.name()).str(", not an integer");
            }
            InWhy::Crossed { host_id, owner } => {
                out.str("answered DevTools request ").int(host_id).str(", which was sent to view ").int(owner);
            }
            InWhy::Unwritable(u) => {
                out.str("sent an answer that cannot be written back as JSON: ").debug(&u);
            }
        }
    }
}

/// The pending requests of every view.
///
/// A request whose connection dropped stays here, its asker gone (`None`), until the browser answers it or its view
/// closes: freeing its id at once would let a later request take it, and the late answer to the dropped one would go to
/// that request's connection as if it were its own.
pub struct CdpIds<A: Allocator + Clone> {
    alloc: A,
    next: i32,
    /// The largest id handed out, also the limit on pending requests.
    max: i32,
    /// host id -> (view, asker, or `None` once the asker's connection dropped)
    pending: BTreeMap<i32, (u64, Option<Asker>), A>,
    #[cfg(test)]
    plant_free_on_drop: bool,
}

/// A message's top-level `id`, scanned with the pull reader: `None` when absent or null.
fn head_id<S: Allocator + Clone>(message: &[u8], scratch: S) -> Result<Option<i64>, InWhy> {
    let mut r = Reader::new_in(message, LIMITS, scratch.clone()).map_err(InWhy::NotJson)?;
    let mut id = None;
    let mut first = true;
    // The reader's depth after a top-level key is 1; its value is the next event.
    let mut at_id = false;
    while let Some(item) = r.next().map_err(InWhy::NotJson)? {
        if core::mem::take(&mut first) {
            match item.event {
                Event::StartMap => continue,
                Event::Null => return Err(InWhy::NotObject(Kind::Null)),
                Event::Bool(_) => return Err(InWhy::NotObject(Kind::Bool)),
                Event::Int(_) => return Err(InWhy::NotObject(Kind::Int)),
                Event::Float(_) => return Err(InWhy::NotObject(Kind::Float)),
                Event::Text(_) => return Err(InWhy::NotObject(Kind::Text)),
                Event::StartList => return Err(InWhy::NotObject(Kind::List)),
                Event::Key(_) | Event::EndList | Event::EndMap => return Err(InWhy::NotObject(Kind::Null)),
            }
        }
        if core::mem::take(&mut at_id) {
            id = match item.event {
                Event::Null => None,
                Event::Int(n) => Some(n.as_i64().ok_or(InWhy::BadId(Kind::Int))?),
                Event::Float(_) => return Err(InWhy::BadId(Kind::Float)),
                Event::Text(_) => return Err(InWhy::BadId(Kind::Text)),
                Event::Bool(_) => return Err(InWhy::BadId(Kind::Bool)),
                Event::StartList => return Err(InWhy::BadId(Kind::List)),
                Event::StartMap => return Err(InWhy::BadId(Kind::Map)),
                Event::Key(_) | Event::EndList | Event::EndMap => None,
            };
            continue;
        }
        if let Event::Key(k) = item.event {
            if r.depth() == 1 {
                at_id = match k.as_plain() {
                    Some(plain) => plain == "id",
                    // `"id"` is 2 ASCII bytes; even with `\uXXXX` escapes it is at most 12 raw bytes.
                    None => k.raw().len() <= 12 && k.to_string_in(scratch.clone()).as_str() == "id",
                };
            }
        }
    }
    Ok(id)
}

impl<A: Allocator + Clone> CdpIds<A> {
    #[must_use]
    pub fn new(alloc: A) -> Self {
        // Disconnected clients can leave ids pending until a view closes.
        Self::with_ids(65_536, alloc)
    }

    fn with_ids(max: i32, alloc: A) -> Self {
        Self {
            pending: BTreeMap::new_in(alloc.clone()),
            alloc,
            next: 1,
            max,
            #[cfg(test)]
            plant_free_on_drop: false,
        }
    }

    /// A fresh host id: the next of 1..=max not pending. Bounded: at most `max` steps.
    fn take_id(&mut self) -> Result<i32, IdsPending> {
        let limit = usize::try_from(self.max).map_err(|error| IdsPending::InvalidLimit { max: self.max, error })?;
        if self.pending.len() >= limit {
            return Err(IdsPending::Full { max: self.max });
        }
        for _ in 0..self.max {
            let id = self.next;
            self.next = if self.next >= self.max { 1 } else { self.next + 1 };
            if !self.pending.contains_key(&id) {
                return Ok(id);
            }
        }
        Err(IdsPending::Full { max: self.max })
    }

    fn key(&self, k: &str) -> String<A> {
        String::from_str_in(k, self.alloc.clone())
    }

    fn write(&self, value: &Value<A>) -> Result<String<A>, Unwritable> {
        blaze_json::to_string_in(value, WriteOptions::COMPACT, self.alloc.clone()).map_err(|e: WriteError<A>| e.what)
    }

    /// Renumber connection `conn`'s CDP message `message` for view `view`: the host id and the JSON text to send to the
    /// browser.
    ///
    /// # Errors
    /// Text that is not a JSON object with a numeric `id` and a string `method`, or every id pending, naming the
    /// connection, the view and what is wrong.
    pub fn outgoing(&mut self, view: u64, conn: u64, message: &str) -> Result<(i32, String<A>), OutgoingError> {
        let bad = |why| OutgoingError { conn, view, why };
        let value = blaze_json::read_in(message.as_bytes(), LIMITS, self.alloc.clone()).map_err(|e| bad(OutWhy::NotJson(e)))?;
        let kind = value.kind();
        let mut obj = value.into_map().ok_or(bad(OutWhy::NotObject(kind)))?;
        let client_id = match obj.get("id") {
            None => return Err(bad(OutWhy::NoId)),
            Some(Value::Int(n)) => ClientId::Int(*n),
            Some(Value::Float(f)) => ClientId::Float(*f),
            Some(other) => return Err(bad(OutWhy::IdNotNumber(other.kind()))),
        };
        if !matches!(obj.get("method"), Some(Value::Text(_))) {
            return Err(bad(OutWhy::NoMethod(client_id)));
        }
        let id = self.take_id().map_err(|e| bad(OutWhy::Ids(client_id, e)))?;
        obj.insert(self.key("id"), Value::Int(Int::from_i64(i64::from(id))));
        let text = self.write(&Value::Map(obj)).map_err(|u| bad(OutWhy::Unwritable(u)))?;
        self.pending.insert(id, (view, Some(Asker::Conn { conn, id: client_id })));
        Ok((id, text))
    }

    /// Forget host request `id` (the browser refused it, so no answer will come): its asker.
    pub fn cancel(&mut self, id: i32) -> Option<Asker> {
        self.pending.remove(&id).and_then(|(_, a)| a)
    }

    /// The host's own request `method` (with `params`) for view `view`: the JSON text to send.
    ///
    /// # Errors
    /// Every id is pending, or `params` holds what JSON cannot say, naming the view and method.
    pub fn host_request(&mut self, view: u64, ask: HostAsk, method: &'static str, params: Value<A>) -> Result<String<A>, HostRequestError> {
        let id = self.take_id().map_err(|pending| HostRequestError::Ids { view, method, pending })?;
        let mut m = Map::new_in(self.alloc.clone());
        m.insert(self.key("id"), Value::Int(Int::from_i64(i64::from(id))));
        m.insert(self.key("method"), Value::Text(self.key(method)));
        m.insert(self.key("params"), params);
        let text = self.write(&Value::Map(m)).map_err(|what| HostRequestError::Unwritable { view, method, what })?;
        self.pending.insert(id, (view, Some(Asker::Host(ask))));
        Ok(text)
    }

    /// Classify a message view `view`'s browser sent.
    ///
    /// # Errors
    /// Bytes that are not JSON, an answer that is not an object, or an answer that names another view's request,
    /// naming the view.
    pub fn incoming(&mut self, view: u64, message: &[u8]) -> Result<Incoming<A>, IncomingError> {
        let bad = |why| IncomingError { view, why };
        let Some(id) = head_id(message, self.alloc.clone()).map_err(bad)? else { return Ok(Incoming::Event) };
        let Ok(host_id) = i32::try_from(id) else { return Ok(Incoming::Orphan { id }) };
        let Some((owner, asker)) = self.pending.remove(&host_id) else { return Ok(Incoming::Orphan { id }) };
        if owner != view {
            self.pending.insert(host_id, (owner, asker));
            return Err(bad(InWhy::Crossed { host_id, owner }));
        }
        // Its connection dropped: the id is free now, and nobody gets the answer.
        let Some(asker) = asker else { return Ok(Incoming::Orphan { id }) };
        let parsed = blaze_json::read_in(message, LIMITS, self.alloc.clone()).map_err(|e| bad(InWhy::NotJson(e)))?;
        let kind = parsed.kind();
        let mut value = parsed.into_map().ok_or(bad(InWhy::NotObject(kind)))?;
        if let Asker::Conn { id: client_id, .. } = asker {
            value.insert(self.key("id"), client_id.value());
        }
        let value = Value::Map(value);
        let message = self.write(&value).map_err(|u| bad(InWhy::Unwritable(u)))?;
        Ok(Incoming::Answer { asker, message, value })
    }

    /// Drop every request connection `conn` has pending (it went away).
    /// Its requests' ids stay taken until each is answered or its view closes (the type's doc).
    pub fn forget_conn(&mut self, conn: u64) {
        #[cfg(test)]
        if self.plant_free_on_drop {
            self.pending.retain(|_, (_, a)| !matches!(a, Some(Asker::Conn { conn: c, .. }) if *c == conn));
            return;
        }
        for (_, a) in self.pending.values_mut() {
            if matches!(a, Some(Asker::Conn { conn: c, .. }) if *c == conn) {
                *a = None;
            }
        }
    }

    /// Drop every request pending on view `view` (it closed): the askers, for the driver to answer, in host id order.
    pub fn forget_view(&mut self, view: u64) -> OwnedVec<Asker, A> where A: Allocator + Copy {
        let mut askers = OwnedVec::new_in(self.alloc);
        self.pending.retain(|_, (v, a)| {
            if *v != view {
                return true;
            }
            if let Some(a) = a.take() {
                askers.push(a);
            }
            false
        });
        askers
    }

    /// Requests pending, a dropped connection's among them.
    #[cfg(test)]
    fn pending(&self) -> usize {
        self.pending.len()
    }
}

#[cfg(test)]
mod dst;

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::testing::TestHeap;

    type Ids = CdpIds<TestHeap>;

    fn sent_id(text: &str) -> Result<i64, String<TestHeap>> {
        let item = blaze_json::read_in(text.as_bytes(), LIMITS, TestHeap).map_err(|e| blaze_text::text_in(TestHeap, |out| out.put_display(&e)))?;
        item.get("id").and_then(Value::as_i64).ok_or_else(|| blaze_text::text_in(TestHeap, |out| out.str("missing integer id in ").str(text)))
    }

    fn text_of(e: impl Show) -> String<TestHeap> {
        blaze_text::text_in(TestHeap, |out| out.show(&e))
    }

    fn sent(r: Result<(i32, String<TestHeap>), OutgoingError>) -> Result<String<TestHeap>, String<TestHeap>> {
        let (id, text) = r.map_err(text_of)?;
        assert_eq!(i64::from(id), sent_id(&text)?);
        Ok(text)
    }

    fn answer(id: i64, rest: &str) -> String<TestHeap> {
        blaze_text::text_in(TestHeap, |out| out.str("{\"id\":").int(id).str(rest).str("}"))
    }

    fn one() -> ClientId {
        ClientId::Int(Int::from_i64(1))
    }

    #[test]
    fn two_connections_with_the_same_ids_get_their_own_answers() -> Result<(), String<TestHeap>> {
        let mut c = Ids::new(TestHeap);
        let a = sent(c.outgoing(7, 1, r#"{"id":1,"method":"Runtime.evaluate","params":{"expression":"1"}}"#))?;
        let b = sent(c.outgoing(7, 2, r#"{"id":1,"method":"Page.reload"}"#))?;
        let (ha, hb) = (sent_id(&a)?, sent_id(&b)?);
        assert_ne!(ha, hb);
        let Incoming::Answer { asker, message, .. } = c.incoming(7, answer(hb, r#","result":{}"#).as_bytes()).map_err(text_of)? else {
            return Err(String::from_str_in("expected a CDP answer", TestHeap));
        };
        assert_eq!(asker, Asker::Conn { conn: 2, id: one() });
        assert_eq!(sent_id(&message)?, 1);
        let Incoming::Answer { asker, .. } = c.incoming(7, answer(ha, r#","result":{"v":1}"#).as_bytes()).map_err(text_of)? else {
            return Err(String::from_str_in("expected a CDP answer", TestHeap));
        };
        assert_eq!(asker, Asker::Conn { conn: 1, id: one() });
        assert_eq!(c.pending(), 0);
        Ok(())
    }

    /// The text sent is serde_json's: compact, keys sorted, the client's other fields kept, and on the answer its own
    /// id back as it wrote it.
    #[test]
    fn the_wire_text_is_compact_with_sorted_keys() -> Result<(), String<TestHeap>> {
        let mut c = Ids::new(TestHeap);
        let (id, text) = c.outgoing(1, 1, r#"{"params":{"b":1,"a":[true,null]},"method":"X","id":7}"#).map_err(text_of)?;
        assert_eq!(text.as_str(), answer(i64::from(id), r#","method":"X","params":{"a":[true,null],"b":1}"#).as_str());
        let Incoming::Answer { message, .. } = c.incoming(1, answer(i64::from(id), r#","result":{"z":2,"y":"s"}"#).as_bytes()).map_err(text_of)? else {
            return Err(String::from_str_in("expected a CDP answer", TestHeap));
        };
        assert_eq!(message.as_str(), r#"{"id":7,"result":{"y":"s","z":2}}"#);
        let t = c.host_request(2, HostAsk::RuntimeEnable, "Runtime.enable", Value::Map(Map::new_in(TestHeap))).map_err(text_of)?;
        assert_eq!(t.as_str(), answer(sent_id(&t)?, r#","method":"Runtime.enable","params":{}"#).as_str());
        Ok(())
    }

    #[test]
    fn events_orphans_and_forgetting() -> Result<(), String<TestHeap>> {
        let mut c = Ids::new(TestHeap);
        assert!(matches!(c.incoming(3, br#"{"method":"Page.loadEventFired","params":{"id":4}}"#).map_err(text_of)?, Incoming::Event));
        assert!(matches!(c.incoming(3, br#"{"id":null,"method":"X"}"#).map_err(text_of)?, Incoming::Event));
        let a = sent(c.outgoing(3, 9, r#"{"id":5,"method":"DOM.getDocument"}"#))?;
        c.forget_conn(9);
        let id = sent_id(&a)?;
        assert!(matches!(c.incoming(3, answer(id, r#","result":{}"#).as_bytes()).map_err(text_of)?, Incoming::Orphan { id: i } if i == id));
        let t = c.host_request(4, HostAsk::TargetInfo, "Target.getTargetInfo", Value::Map(Map::new_in(TestHeap))).map_err(text_of)?;
        assert_eq!(c.forget_view(4).as_slice(), &[Asker::Host(HostAsk::TargetInfo)]);
        let id = sent_id(&t)?;
        assert!(matches!(c.incoming(4, answer(id, "").as_bytes()).map_err(text_of)?, Incoming::Orphan { id: i } if i == id));
        Ok(())
    }

    #[test]
    fn refuses_what_is_not_a_request_and_crossed_answers() -> Result<(), String<TestHeap>> {
        let refusal = || String::from_str_in("expected a CDP refusal", TestHeap);
        let mut c = Ids::new(TestHeap);
        assert!(text_of(c.outgoing(1, 1, "[]").err().ok_or_else(refusal)?).contains("connection 1"));
        assert!(text_of(c.outgoing(1, 1, "{").err().ok_or_else(refusal)?).contains("not a JSON object"));
        assert!(text_of(c.outgoing(1, 1, r#"{"method":"X"}"#).err().ok_or_else(refusal)?).contains("no \"id\""));
        assert!(text_of(c.outgoing(1, 1, r#"{"id":"a","method":"X"}"#).err().ok_or_else(refusal)?).contains("not a number"));
        assert!(text_of(c.outgoing(1, 1, r#"{"id":2}"#).err().ok_or_else(refusal)?).contains("method"));
        let a = sent(c.outgoing(1, 1, r#"{"id":2,"method":"X"}"#))?;
        let id = sent_id(&a)?;
        let e = c.incoming(2, answer(id, "").as_bytes()).err().ok_or_else(refusal)?;
        assert!(text_of(e).contains("sent to view 1"));
        assert_eq!(c.pending(), 1, "a crossed answer leaves the request pending for its own view");
        assert!(matches!(c.incoming(1, br#"{"id":"x"}"#).err().ok_or_else(refusal)?.why, InWhy::BadId(Kind::Text)));
        assert!(matches!(c.incoming(1, b"{\"id\":").err().ok_or_else(refusal)?.why, InWhy::NotJson(_)));
        Ok(())
    }

    #[test]
    fn ids_wrap_and_skip_pending() -> Result<(), String<TestHeap>> {
        let mut c = Ids::new(TestHeap);
        c.next = c.max;
        let a = sent(c.outgoing(1, 1, r#"{"id":1,"method":"X"}"#))?;
        assert_eq!(sent_id(&a)?, i64::from(c.max));
        let b = sent(c.outgoing(1, 1, r#"{"id":2,"method":"X"}"#))?;
        assert_eq!(sent_id(&b)?, 1);
        c.next = c.max;
        let d = sent(c.outgoing(1, 1, r#"{"id":3,"method":"X"}"#))?;
        assert_eq!(sent_id(&d)?, 2, "skips MAX and 1, both pending");
        Ok(())
    }

    #[test]
    fn incoming_refuses_non_object_json_and_handles_escaped_id() -> Result<(), String<TestHeap>> {
        let mut c = Ids::new(TestHeap);
        assert!(matches!(c.incoming(1, b"[]"), Err(IncomingError { view: 1, why: InWhy::NotObject(Kind::List) })));
        assert!(matches!(c.incoming(1, b"42"), Err(IncomingError { view: 1, why: InWhy::NotObject(Kind::Int) })));
        assert!(matches!(c.incoming(1, b"\"hi\""), Err(IncomingError { view: 1, why: InWhy::NotObject(Kind::Text) })));
        assert!(matches!(c.incoming(1, b"null"), Err(IncomingError { view: 1, why: InWhy::NotObject(Kind::Null) })));
        assert!(matches!(c.incoming(1, b"true"), Err(IncomingError { view: 1, why: InWhy::NotObject(Kind::Bool) })));

        let a = sent(c.outgoing(1, 1, r#"{"id":9,"method":"X"}"#))?;
        let hid = sent_id(&a)?;
        let escaped = blaze_text::text_in(TestHeap, |out| out.str(r#"{"\u0069d":"#).int(hid).str(r#","result":{}}"#));
        let Incoming::Answer { asker, .. } = c.incoming(1, escaped.as_bytes()).map_err(text_of)? else {
            return Err(String::from_str_in("expected escaped id to match pending request", TestHeap));
        };
        assert_eq!(asker, Asker::Conn { conn: 1, id: ClientId::Int(Int::from_i64(9)) });
        Ok(())
    }
}
