//! tracing = { version = "=0.1.41", default-features = false, features = ["std"] }
use std::{
    collections::HashMap,
    fmt,
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, Ordering},
    },
};
use tracing::{
    Event, Instrument, Level, Metadata, Subscriber, debug, debug_span, error, event, event_enabled,
    field::{Empty, Field, Visit, display},
    info, info_span, span, subscriber, trace, warn,
    span::{Attributes, Id, Record},
};

#[derive(Default)]
struct Log {
    next: AtomicU64,
    /// The name and the references of each open span.
    spans: Mutex<HashMap<u64, (&'static str, usize)>>,
    stack: Mutex<Vec<u64>>,
}
struct Fields(String);
impl Visit for Fields {
    fn record_debug(&mut self, f: &Field, v: &dyn fmt::Debug) {
        self.0 += &format!(" {}={v:?}", f.name());
    }
    fn record_u64(&mut self, f: &Field, v: u64) {
        self.0 += &format!(" {}:u64={v}", f.name());
    }
    fn record_str(&mut self, f: &Field, v: &str) {
        self.0 += &format!(" {}:str={v}", f.name());
    }
    fn record_error(&mut self, f: &Field, v: &(dyn std::error::Error + 'static)) {
        self.0 += &format!(" {}:error={v}", f.name());
    }
}
impl Subscriber for Log {
    fn enabled(&self, m: &Metadata<'_>) -> bool {
        *m.level() <= Level::DEBUG && m.target() != "quiet"
    }
    fn new_span(&self, a: &Attributes<'_>) -> Id {
        let id = self.next.fetch_add(1, Ordering::Relaxed) + 1;
        let mut f = Fields(String::new());
        a.record(&mut f);
        println!("new {id} {}{} root={}", a.metadata().name(), f.0, a.is_root());
        self.spans.lock().unwrap().insert(id, (a.metadata().name(), 1));
        Id::from_u64(id)
    }
    fn record(&self, id: &Id, r: &Record<'_>) {
        let mut f = Fields(String::new());
        r.record(&mut f);
        println!("record {}{}", id.into_u64(), f.0);
    }
    fn record_follows_from(&self, id: &Id, from: &Id) {
        println!("{} follows {}", id.into_u64(), from.into_u64());
    }
    fn event(&self, e: &Event<'_>) {
        let mut f = Fields(String::new());
        e.record(&mut f);
        let m = e.metadata();
        println!("{} {} {:?}{}", m.level(), m.target(), self.stack.lock().unwrap(), f.0);
    }
    fn enter(&self, id: &Id) {
        self.stack.lock().unwrap().push(id.into_u64());
    }
    fn exit(&self, id: &Id) {
        assert_eq!(self.stack.lock().unwrap().pop(), Some(id.into_u64()));
    }
    fn clone_span(&self, id: &Id) -> Id {
        self.spans.lock().unwrap().get_mut(&id.into_u64()).unwrap().1 += 1;
        id.clone()
    }
    fn try_close(&self, id: Id) -> bool {
        let mut spans = self.spans.lock().unwrap();
        let s = spans.get_mut(&id.into_u64()).unwrap();
        s.1 -= 1;
        if s.1 == 0 {
            println!("close {}", s.0);
            spans.remove(&id.into_u64());
            return true;
        }
        false
    }
}

fn block<F: Future>(f: F) -> F::Output {
    let mut f = std::pin::pin!(f);
    loop {
        if let std::task::Poll::Ready(x) = f.as_mut().poll(&mut std::task::Context::from_waker(std::task::Waker::noop())) {
            return x;
        }
    }
}

fn work() {
    let user = "ada";
    info!(user, tries = 3u64, "logged in after {}ms", 12);
    trace!("not shown");
    warn!(target: "quiet", "not shown");
    let e = std::io::Error::other("disk");
    error!(error = &e as &dyn std::error::Error, code = ?Some(5), path = %"/tmp", ok = false);
    let outer = info_span!("outer", id = 7u64, late = Empty);
    outer.record("late", display(1.5));
    outer.in_scope(|| {
        debug!("inside");
        let inner = debug_span!("inner");
        inner.follows_from(&outer);
        let _held = inner.clone().entered();
        event!(Level::INFO, { a.b = 1i64, "type" = "x" }, "both");
    });
    let ready = block(
        async {
            let mut turns = 0;
            std::future::poll_fn(|_| {
                turns += 1;
                debug!(turns);
                if turns == 3 { std::task::Poll::Ready(turns) } else { std::task::Poll::Pending }
            })
            .await
        }
        .instrument(span!(parent: None, Level::INFO, "task")),
    );
    println!("{ready} {} {}", event_enabled!(Level::DEBUG), event_enabled!(Level::TRACE));
}

fn main() {
    info!("nobody listens");
    let log = Arc::new(Log::default());
    subscriber::with_default(log.clone(), work);
    println!("{} {}", log.spans.lock().unwrap().len(), log.next.load(Ordering::Relaxed));
    subscriber::set_global_default(log).unwrap();
    std::thread::spawn(|| info!("from a thread")).join().unwrap();
}
