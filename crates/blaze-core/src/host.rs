//! Host support for [`crate::Effect`] requests involving UDP sockets, name resolution,
//! standard streams, the wall clock, random bytes and TLS trust anchors. Making and
//! removing an empty directory are file effects, in `threads::run` with the rest.
//!
//! On Unix a `Host` runs them for the threads, kqueue and io_uring drivers. What waits on a
//! peer (a receive, a read of the input, a write the output's reader is slow to take) waits on
//! a thread of the host's through `crate::wait::readable`, with no deadline (it waits as long
//! as nothing comes) and with the host's stop and, for a socket, the socket's own among its
//! descriptors, so an unbind or the driver's end wakes it. Every answer goes through the
//! driver's `Sink`, which wakes the driver's wait.
//!
//! A batch of datagrams moves in one system call per [`crate::dgram::BATCH_MOST`] messages
//! (`net::udp`: `sendmmsg` and `recvmmsg` on Linux, `sendmsg_x` and `recvmsg_x` on macOS). A
//! send is tried at once on the driver's thread, where nearly every one ends; one the socket
//! has no room for waits on a thread for room. Each socket has one receiving thread, started
//! with its first receive, which answers its receives in the order asked and parks on the
//! socket's [`crate::wait::Parker`] while none is queued: a receive costs no thread's start.
//! A resolve is `getaddrinfo` on a thread of its own, waited for until
//! [`crate::dgram::RESOLVE_WAIT`].
//!
//! The datagram drivers do not yet put a socket on their own kernel queue (io_uring's
//! `IORING_OP_RECVMSG` multishot with provided buffers, kqueue's `EVFILT_READ`): a socket's
//! receives wait on a thread of its own, and a datagram's arrival costs that thread's wake and
//! a wake of the driver.
//!
//! Windows IOCP also resolves names on its workers and reads the system trust store.
//! It refuses datagrams and standard stream effects. WASI provides only [`wall`] and [`random`].

use std::time::{SystemTime, UNIX_EPOCH};

use crate::{Done, IoError, RANDOM_MOST};

#[cfg(unix)]
pub(crate) use unix::{Host, Sink};

/// [`Effect::Now`](crate::Effect::Now) of the system's wall clock.
pub(crate) fn wall() -> Done {
    match SystemTime::now().duration_since(UNIX_EPOCH) {
        Ok(since) => Done::Wall(since),
        // alloc: an error path.
        Err(error) => Done::Failed(IoError(format!(
            "the wall clock reads {:?} before the Unix epoch",
            error.duration()
        ))),
    }
}

/// [`Effect::Random`](crate::Effect::Random) of `len` bytes of the system's secure source
/// (`std::random`'s: `getrandom` on Linux, `arc4random_buf` on macOS, `ProcessPrng` on Windows,
/// `random_get` on WASI).
pub(crate) fn random(len: usize) -> Done {
    if len > RANDOM_MOST {
        // alloc: an error path.
        return Done::Failed(IoError(format!(
            "a draw of {len} random bytes: one draw is at most RANDOM_MOST, {RANDOM_MOST}"
        )));
    }
    // alloc: the bytes, which the completion carries.
    let mut bytes = Vec::with_capacity(len);
    while bytes.len() < len {
        let word: u64 = std::random::random(..);
        let remaining = len - bytes.len();
        bytes.extend(word.to_le_bytes().into_iter().take(remaining));
    }
    Done::Random(bytes)
}

/// [`Effect::Roots`](crate::Effect::Roots): the machine's trust anchors, read now; asked once,
/// on a process's first connection. Where [`crate::trust`] reads no store, refused by name.
pub(crate) fn roots(cert_file: Option<String>, cert_dir: Option<String>) -> Done {
    #[cfg(any(target_os = "linux", target_os = "macos", windows))]
    {
        let places = crate::trust::Places {
            cert_file: cert_file.as_deref().map(std::ffi::OsStr::new),
            cert_dir: cert_dir.as_deref().map(std::ffi::OsStr::new),
        };
        match crate::trust::system(places, std::alloc::Global) {
            // alloc: once per process, its roots.
            Ok(roots) => Done::Roots(Box::new(roots)),
            // alloc: an error path.
            Err(error) => Done::Untrusted(Box::new(error)),
        }
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
    {
        let _ = (cert_file, cert_dir);
        // alloc: an error path.
        Done::Failed(IoError(String::from(
            "Effect::Roots is refused on this target: crate::trust reads the stores of macOS, Linux and Windows only",
        )))
    }
}

/// Refuse unsupported datagram, resolver or standard stream requests on non-Unix drivers.
/// Buffers come back as [`Effect::Send`]'s and [`Effect::Recv`]'s do.
///
/// [`Effect::Send`]: crate::Effect::Send
/// [`Effect::Recv`]: crate::Effect::Recv
#[cfg(not(unix))]
pub(crate) fn refused(effect: crate::Effect) -> Done {
    use crate::Effect;
    #[cfg(windows)]
    let why = "on Windows: the IOCP driver's datagram receive is to be a WSARecvFrom on its \
               port and a standard stream's wait a wait on the stream's handle, and neither is \
               built yet";
    #[cfg(not(windows))]
    let why = "on WASI (the wasm32-wasip1 seed): it has no sockets, and a read of its input \
               or a write of its output would block with no deadline wait to put it behind";
    match effect {
        Effect::SendTo { sock, batch, .. } => Done::dgram_failed(
            batch,
            false,
            sock,
            None,
            None,
            None,
            format_args!("Effect::SendTo is refused {why}"),
        ),
        Effect::WriteOut { bytes, .. } => {
            Done::unsent(bytes, format_args!("Effect::WriteOut is refused {why}"))
        }
        Effect::RecvFrom { sock, into, .. } => Done::dgram_failed(
            into,
            true,
            sock,
            None,
            None,
            None,
            format_args!("Effect::RecvFrom is refused {why}"),
        ),
        Effect::Resolve { name, port, .. } => Done::Unresolved(crate::dgram::Unresolved {
            name,
            port,
            why: format!("Effect::Resolve is refused {why}"),
        }),
        Effect::ReadStdin { into, .. } => {
            Done::unread(into, format_args!("Effect::ReadStdin is refused {why}"))
        }
        // alloc: an error path.
        Effect::Bind { .. } => Done::Failed(IoError(format!("Effect::Bind is refused {why}"))),
        // alloc: an error path.
        Effect::Unbind { .. } => Done::Failed(IoError(format!("Effect::Unbind is refused {why}"))),
        effect => Done::Failed(IoError(format!("{:?} is no socket's or stream's", effect.tag()))),
    }
}

#[cfg(any(unix, windows))]
fn spawn(name: &str, f: impl FnOnce() + Send + 'static) -> std::io::Result<()> {
    // alloc: a thread's name, once per thread.
    std::thread::Builder::new().name(name.to_owned()).spawn(f).map(drop)
}

#[cfg(any(unix, windows))]
fn resolve_name(name: String, port: u16) -> Result<String, crate::dgram::Unresolved> {
    use crate::dgram;

    if name.len() > dgram::NAME_MOST || name.contains('\0') || name.is_empty() {
        let why = format!(
            "a name of {} bytes: one is 1 to NAME_MOST ({}) bytes with no NUL",
            name.len(),
            dgram::NAME_MOST
        );
        return Err(dgram::Unresolved { name, port, why });
    }
    Ok(name)
}

/// Called on a blocking worker, never on the IOCP polling thread.
#[cfg(windows)]
pub(crate) fn resolve(name: String, port: u16) -> Done {
    match resolve_name(name, port) {
        Ok(name) => resolve_by(name, port),
        Err(error) => Done::Unresolved(error),
    }
}

/// `name`'s addresses by `getaddrinfo`, on a thread of their own, waited for until
/// [`crate::dgram::RESOLVE_WAIT`].
#[cfg(any(unix, windows))]
fn resolve_by(name: String, port: u16) -> Done {
    use std::{alloc::Global, io, net::{SocketAddr, ToSocketAddrs as _}, sync::Arc};
    use crate::{dgram, lock::Lock, wait::{self, Deadline, Monotonic, Parker, Waited}};

    struct Answer {
        got: Lock<Option<io::Result<Vec<SocketAddr>>>>,
        parker: Parker,
    }
    let answer = Arc::new_in(
        Answer { got: Lock::new("core.host.resolve_answer", None), parker: Parker::new() },
        Global,
    );
    // clone: a count, for the thread that calls getaddrinfo.
    let theirs = Arc::clone(&answer);
    // clone: the name, for that thread; this one names it in the answer.
    let asked = name.clone();
    let started = spawn("blaze-host-getaddrinfo", move || {
        let got = (asked.as_str(), port).to_socket_addrs().map(|found| {
            let mut addresses = Vec::new_in(Global);
            addresses.extend(found);
            addresses
        });
        *theirs.got.lock() = Some(got);
        theirs.parker.unpark();
    });
    if let Err(error) = started {
        let why = format!("starting its thread: {error}");
        return Done::Unresolved(dgram::Unresolved { name, port, why });
    }
    let clock = Monotonic::new();
    let deadline = Deadline::after(wait::Clock::now(&clock), dgram::RESOLVE_WAIT);
    // Each park ends with the answer, a spurious wake (parked again) or the deadline, so
    // this ends by the deadline.
    loop {
        if let Some(got) = answer.got.lock().take() {
            return match got {
                Ok(addresses) if addresses.is_empty() => Done::Unresolved(dgram::Unresolved {
                    name,
                    port,
                    why: "the system resolver gave no address".to_owned(),
                }),
                Ok(addresses) => Done::Resolved(addresses),
                Err(error) => Done::Unresolved(dgram::Unresolved {
                    name,
                    port,
                    why: error.to_string(),
                }),
            };
        }
        let what = "getaddrinfo's answer for an Effect::Resolve";
        match answer.parker.park(what, Some(deadline), &clock) {
            Ok(Waited::Ready(())) => {}
            Ok(Waited::Deadline) => {
                let why = format!(
                    "the system resolver gave no answer in RESOLVE_WAIT, {:?}",
                    dgram::RESOLVE_WAIT
                );
                return Done::Unresolved(dgram::Unresolved { name, port, why });
            }
            Err(error) => {
                let why = error.to_string();
                return Done::Unresolved(dgram::Unresolved { name, port, why });
            }
        }
    }
}

#[cfg(unix)]
mod unix {
    use super::{resolve_by, resolve_name, spawn};
    use blaze_sys::posix::io::PollEvents;
    use std::{
        alloc::Global,
        io,
        net::{SocketAddr, UdpSocket},
        os::fd::{AsFd as _, AsRawFd as _, BorrowedFd, OwnedFd},
        sync::{
            Arc,
            atomic::{AtomicBool, Ordering},
        },
    };

    use blaze_hash::{FixedState, Map, MapOpts};
    use crate::chan::{Receiver, Sender};
    use blaze_queue::SegQueue;

    use crate::{
        Completion, Dgram, Done, Effect, IoError, RECV_MOST, Stream, Tag,
        dgram::{self, Batch, Ecn, Options, Slots},
        net::udp::{self, At},
        wait::{self, Monotonic, Parker, Waited},
    };

    /// Where the host tells a completion: the driver's mailbox, waking its wait. Called from
    /// the driver's thread and from the host's.
    pub(crate) trait Sink: Send + Sync + 'static {
        fn tell(&self, completion: Completion);
    }

    /// The most bytes one write of a standard stream writes after its wait said it is
    /// writable: POSIX's least `PIPE_BUF`, which a pipe that is writable always takes whole
    /// without blocking.
    const WRITE_MOST: usize = 512;

    /// A stop: a pipe whose read end is readable for good once a byte is written to it (the
    /// byte is never read) or once its write end is closed.
    struct Stop {
        read: OwnedFd,
        write: OwnedFd,
    }

    impl Stop {
        fn new() -> io::Result<Stop> {
            let (read, write) = crate::raw::pipe()?;
            crate::raw::set_nonblocking(write.as_fd())?;
            Ok(Stop { read, write })
        }

        fn fire(&self) {
            // A full pipe fails it, and is readable already: the stop is seen either way.
            _ = crate::raw::write(self.write.as_fd(), b"x");
        }
    }

    /// A socket bound, shared by the host's table and the threads that wait on it.
    struct Bound {
        sock: Dgram,
        socket: UdpSocket,
        local: SocketAddr,
        options: Options,
        /// Its buffers as the kernel said them once bound.
        buffers: crate::sockopt::Buffers,
        /// Fired as it is unbound.
        stop: Stop,
        /// The receives asked of it, in order, for its one receiving thread.
        receives: SegQueue<Receive, std::alloc::Global>,
        /// What its receiving thread parks on while `receives` is empty.
        parker: Parker,
        /// Whether a worker owns the receive queue, including while it starts.
        receiving: AtomicBool,
        /// Set as it is unbound: its receiving thread ends once `receives` is drained.
        unbound: AtomicBool,
    }

    /// A receive of a socket, for its receiving thread.
    struct Receive {
        tag: Tag,
        into: Batch,
        slots: Slots,
    }

    impl Bound {
        fn failed(
            &self,
            batch: Batch,
            clear: bool,
            peer: Option<SocketAddr>,
            error: Option<&io::Error>,
            why: impl core::fmt::Display,
        ) -> Done {
            let errno = error.and_then(io::Error::raw_os_error);
            Done::dgram_failed(batch, clear, self.sock, Some(self.local), peer, errno, why)
        }
    }

    /// What the host's threads share with it.
    struct Shared {
        // dyn: the driver's mailbox, given once as the driver is made.
        sink: Arc<dyn Sink>,
        /// Fired as the host is dropped: every thread of its ends.
        stop: Stop,
    }

    /// A write of a standard stream, for the stream's thread.
    struct Write {
        tag: Tag,
        bytes: Vec<u8>,
    }

    /// A read of the standard input, for its thread.
    struct Read {
        tag: Tag,
        most: usize,
        into: Vec<u8>,
    }

    /// The host's effects for one driver. Kept on the driver's thread.
    pub(crate) struct Host {
        // dyn: as `Shared::sink`, until the first effect that needs a thread.
        sink: Arc<dyn Sink>,
        /// Made with the first effect that waits.
        shared: Option<Arc<Shared>>,
        /// Each socket bound, by its [`Dgram`].
        socks: Map<u64, Arc<Bound>, FixedState, Global>,
        /// The next socket's name: from 1, never named twice.
        next: u64,
        /// The queues of the threads that write the standard output and error, and read the
        /// standard input, each made with its stream's first effect.
        stdout: Option<Sender<Write>>,
        stderr: Option<Sender<Write>>,
        stdin: Option<Sender<Read>>,
    }

    impl Host {
        // dyn: as `Shared::sink`.
        pub(crate) fn new(sink: Arc<dyn Sink>) -> Host {
            Host {
                sink,
                shared: None,
                socks: Map::new(MapOpts { hasher: FixedState, alloc: Global, capacity: None }),
                next: 1,
                stdout: None,
                stderr: None,
                stdin: None,
            }
        }

        /// Whether `effect` is the host's: [`Host::submit`] takes it, and it ends with one
        /// completion told through the sink.
        pub(crate) fn takes(effect: &Effect) -> bool {
            matches!(
                effect,
                Effect::Bind { .. }
                    | Effect::SendTo { .. }
                    | Effect::RecvFrom { .. }
                    | Effect::Unbind { .. }
                    | Effect::Resolve { .. }
                    | Effect::ReadStdin { .. }
                    | Effect::WriteOut { .. }
                    | Effect::Now { .. }
                    | Effect::Random { .. }
                    | Effect::Roots { .. }
            )
        }

        fn tell(&self, tag: Tag, done: Done) {
            self.sink.tell(Completion { tag, done });
        }

        /// What the host's threads share, made for the first effect that waits.
        fn shared(&mut self) -> io::Result<Arc<Shared>> {
            if let Some(shared) = &self.shared {
                // clone: a count of the shared state, for a thread.
                return Ok(Arc::clone(shared));
            }
            // clone: a count of the driver's mailbox.
            // alloc: once per host.
            let shared = Arc::new(Shared { sink: Arc::clone(&self.sink), stop: Stop::new()? });
            // clone: a count, kept.
            self.shared = Some(Arc::clone(&shared));
            Ok(shared)
        }

        /// Runs the host's `effect` ([`Host::takes`]), its completion told through the sink.
        pub(crate) fn submit(&mut self, effect: Effect) {
            match effect {
                Effect::Now { tag } => self.tell(tag, super::wall()),
                Effect::Random { len, tag } => self.tell(tag, super::random(len)),
                // On a thread of its own, as a resolve: macOS's keychain calls go through
                // securityd, and the driver's thread never waits on another process.
                Effect::Roots { cert_file, cert_dir, tag } => {
                    let started = self.shared().and_then(|shared| {
                        spawn("blaze-host-roots", move || {
                            let done = super::roots(cert_file, cert_dir);
                            shared.sink.tell(Completion { tag, done });
                        })
                    });
                    if let Err(error) = started {
                        // alloc: an error path.
                        self.tell(tag, Done::Failed(IoError(format!("Effect::Roots: starting its thread: {error}"))));
                    }
                }
                Effect::Bind { at, options, tag } => {
                    let Some(next) = self.next.checked_add(1) else {
                        return self.tell(tag, Done::Failed(IoError("UDP socket IDs exhausted".into())));
                    };
                    let sock = Dgram(self.next);
                    let done = match bind(sock, at, options) {
                        Ok(bound) => {
                            self.next = next;
                            let (local, buffers) = (bound.local, bound.buffers);
                            // Once per socket bound, shared with its receiving thread.
                            self.socks.insert(sock.0, Arc::new_in(bound, Global));
                            Done::Bound { sock, local, buffers }
                        }
                        Err((what, error)) => Done::Failed(IoError(format!(
                            "binding a UDP socket at {at} ({options:?}): {what}: {error}"
                        ))),
                    };
                    self.tell(tag, done);
                }
                Effect::Unbind { sock, tag } => {
                    let done = match self.socks.remove(&sock.0) {
                        Some(bound) => {
                            // The receives in flight wake and end; the socket closes with the
                            // last of them.
                            bound.unbound.store(true, Ordering::Release);
                            bound.stop.fire();
                            bound.parker.unpark();
                            Done::Unbound
                        }
                        // alloc: an error path.
                        None => Done::Failed(IoError(format!(
                            "unbinding {sock:?}: no such socket is bound"
                        ))),
                    };
                    self.tell(tag, done);
                }
                Effect::SendTo { sock, batch, tag } => self.send_to(sock, batch, tag),
                Effect::RecvFrom { sock, into, slots, tag } => {
                    self.recv_from(sock, into, slots, tag);
                }
                Effect::Resolve { name, port, tag } => self.resolve(name, port, tag),
                Effect::WriteOut { stream, bytes, tag } => self.write_out(stream, bytes, tag),
                Effect::ReadStdin { most, into, tag } => self.read_stdin(most, into, tag),
                effect => self.tell(effect.tag(), Done::Failed(IoError(format!(
                    "{:?} is no effect of the host's", effect.tag()
                )))),
            }
        }

        /// A batch's send: tried at once on the driver's thread, which is where nearly every
        /// send ends (one `sendmmsg` or `sendmsg_x` per [`dgram::BATCH_MOST`] runs); one the
        /// socket has no room for yet waits for room on a thread of its own.
        fn send_to(&mut self, sock: Dgram, batch: Batch, tag: Tag) {
            let Some(bound) = self.socks.get(&sock.0) else {
                let done = Done::dgram_failed(
                    batch,
                    false,
                    sock,
                    None,
                    None,
                    None,
                    "sending: no such socket is bound",
                );
                return self.tell(tag, done);
            };
            if let Some(refused) = batch.refused() {
                let peer = batch.heads.first().map(|it| it.peer);
                let done = bound.failed(batch, false, peer, None, format_args!("sending {refused}"));
                return self.tell(tag, done);
            }
            if !bound.options.ecn {
                if let Some(head) = batch.heads.iter().find(|it| it.ecn != Ecn::NotEct) {
                    let (peer, ecn) = (head.peer, head.ecn);
                    let done = bound.failed(
                        batch,
                        false,
                        Some(peer),
                        None,
                        format_args!(
                            "sending a datagram marked {ecn:?} on a socket bound without \
                             Options::ecn: its codepoint would not be sent"
                        ),
                    );
                    return self.tell(tag, done);
                }
            }
            match send_now(bound, batch, At::default()) {
                Ok(done) => self.tell(tag, done),
                // No room in the socket's buffer yet: a thread waits for it.
                Err((batch, at)) => {
                    // clone: a count of the socket, for the thread that waits on it.
                    let bound = Arc::clone(bound);
                    let started = start_send(batch, |pending| {
                        let thread = self.shared()?;
                        let socket = Arc::clone(&bound);
                        spawn("blaze-host-send", move || {
                            let batch = core::mem::take(&mut *pending.lock());
                            let done = send_when_room(&thread, &socket, batch, at);
                            thread.sink.tell(Completion { tag, done });
                        })
                    });
                    if let Err((batch, error)) = started {
                        let peer = batch.heads.get(at.run).map(|it| it.peer);
                        let why = format!("sending: starting its wait for room: {error}");
                        let done = bound.failed(batch, false, peer, Some(&error), why);
                        self.tell(tag, done);
                    }
                }
            }
        }

        /// A batch's receive, queued for the socket's one receiving thread (started with its
        /// first receive), which answers them in the order asked.
        fn recv_from(&mut self, sock: Dgram, into: Batch, slots: Slots, tag: Tag) {
            let Some(bound) = self.socks.get(&sock.0) else {
                let done = Done::dgram_failed(
                    into,
                    true,
                    sock,
                    None,
                    None,
                    None,
                    "receiving: no such socket is bound",
                );
                return self.tell(tag, done);
            };
            if let Some(why) = slots.refused(bound.options.coalesce) {
                let done = bound.failed(into, true, None, None, why);
                return self.tell(tag, done);
            }
            bound.receives.push(Receive { tag, into, slots });
            if bound.receiving.swap(true, Ordering::AcqRel) {
                bound.parker.unpark();
                return;
            }
            // clone: a count of the socket, for its receiving thread.
            let bound = Arc::clone(bound);
            let started = self.shared().and_then(|shared| {
                // clone: a count of the socket, for the thread.
                let thread = Arc::clone(&bound);
                spawn("blaze-host-recv", move || serve_receives(&shared, &thread))
            });
            if let Err(error) = started {
                while let Some(Receive { tag, into, .. }) = bound.receives.pop() {
                    let why = format!("receiving: starting its thread: {error}");
                    self.tell(tag, bound.failed(into, true, None, None, why));
                }
                bound.receiving.store(false, Ordering::Release);
            }
        }

        /// A name resolved by `getaddrinfo` on a thread of its own, which the thread that
        /// waits for it gives [`dgram::RESOLVE_WAIT`]: `getaddrinfo` cannot be cancelled, so
        /// one past its wait fails the resolve, naming the name, and its answer, when it
        /// comes, has no one to go to.
        fn resolve(&mut self, name: String, port: u16, tag: Tag) {
            let name = match resolve_name(name, port) {
                Ok(name) => name,
                Err(error) => return self.tell(tag, Done::Unresolved(error)),
            };
            // clone: the name, for the error of a thread not started, which takes the other.
            let named = name.clone();
            let started = self.shared().and_then(|shared| {
                spawn("blaze-host-resolve", move || {
                    let done = resolve_by(name, port);
                    shared.sink.tell(Completion { tag, done });
                })
            });
            if let Err(error) = started {
                let why = format!("starting its thread: {error}");
                let unresolved = dgram::Unresolved { name: named, port, why };
                self.tell(tag, Done::Unresolved(unresolved));
            }
        }

        fn write_out(&mut self, stream: Stream, bytes: Vec<u8>, tag: Tag) {
            let queue = match stream {
                Stream::Stdout => self.stdout.as_ref(),
                Stream::Stderr => self.stderr.as_ref(),
            };
            let queue = match queue {
                // clone: a channel's handle.
                Some(queue) => blaze_own::Share::share(queue),
                None => match self.stream_thread(stream) {
                    Ok(queue) => queue,
                    Err(error) => {
                        let done = Done::unsent(
                            bytes,
                            format_args!("writing {stream}: starting its thread: {error}"),
                        );
                        return self.tell(tag, done);
                    }
                },
            };
            if let Err(crate::chan::SendError(write)) = queue.send(Write { tag, bytes }) {
                let done = Done::unsent(
                    write.bytes,
                    format_args!("writing {stream}: its thread has ended"),
                );
                self.tell(tag, done);
            }
        }

        /// The thread that writes `stream`, started, and its queue kept.
        fn stream_thread(&mut self, stream: Stream) -> io::Result<Sender<Write>> {
            let shared = self.shared()?;
            // alloc: once per stream written, the queue of its writes.
            let (send, take): (Sender<Write>, Receiver<Write>) = crate::chan::unbounded();
            spawn("blaze-host-out", move || {
                while let Ok(Write { tag, bytes }) = take.recv() {
                    let done = write_all(&shared, stream, bytes);
                    shared.sink.tell(Completion { tag, done });
                }
            })?;
            let kept = match stream {
                Stream::Stdout => &mut self.stdout,
                Stream::Stderr => &mut self.stderr,
            };
            // clone: a channel's handle, kept.
            *kept = Some(blaze_own::Share::share(&send));
            Ok(send)
        }

        fn read_stdin(&mut self, most: usize, into: Vec<u8>, tag: Tag) {
            let queue: &Sender<Read> = if let Some(queue) = self.stdin.as_ref() {
                queue
            } else {
                let started = self.shared().and_then(|shared| {
                    // alloc: once per host that reads its input, the queue of its reads.
                    let (send, take): (Sender<Read>, Receiver<Read>) =
                        crate::chan::unbounded();
                    spawn("blaze-host-in", move || {
                        while let Ok(Read { tag, most, into }) = take.recv() {
                            let done = read_input(&shared, most, into);
                            shared.sink.tell(Completion { tag, done });
                        }
                    })?;
                    Ok(send)
                });
                match started {
                    Ok(send) => self.stdin.insert(send),
                    Err(error) => {
                        let done = Done::unread(
                            into,
                            format_args!(
                                "reading the standard input: starting its thread: {error}"
                            ),
                        );
                        return self.tell(tag, done);
                    }
                }
            };
            if let Err(crate::chan::SendError(read)) = queue.send(Read { tag, most, into }) {
                let why = "reading the standard input: its thread has ended";
                self.tell(tag, Done::unread(read.into, why));
            }
        }
    }

    impl Drop for Host {
        fn drop(&mut self) {
            if let Some(shared) = &self.shared {
                shared.stop.fire();
            }
            for bound in self.socks.values() {
                bound.unbound.store(true, Ordering::Release);
                bound.stop.fire();
                bound.parker.unpark();
            }
        }
    }

    fn bind(
        sock: Dgram,
        at: SocketAddr,
        options: Options,
    ) -> Result<Bound, (&'static str, io::Error)> {
        let socket: UdpSocket = udp::bind(at, options)?;
        let local = socket.local_addr().map_err(|error| ("its address", error))?;
        let buffers = {
            use std::os::fd::AsRawFd as _;
            crate::sockopt::buffers(socket.as_raw_fd(), at.is_ipv6())
        }
        .map_err(|error| ("its buffers read back", error))?;
        let stop = Stop::new().map_err(|error| ("its stop", error))?;
        Ok(Bound {
            sock,
            socket,
            local,
            options,
            buffers,
            stop,
            receives: SegQueue::new(),
            parker: Parker::new(),
            receiving: AtomicBool::new(false),
            unbound: AtomicBool::new(false),
        })
    }

    /// Sends of the batch from `at`, one system call each, until all of it is sent: done, or
    /// the batch back and how far it got where the socket has no room yet. Each call moves
    /// at least one message, so this ends in at most as many calls as the batch has
    /// datagrams.
    fn send_now(bound: &Bound, mut batch: Batch, mut at: At) -> Result<Done, (Batch, At)> {
        let v6 = bound.local.is_ipv6();
        while !at.done(&batch) {
            match udp::send(&bound.socket, v6, &batch, at) {
                Ok(next) => at = next,
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                    return Err((batch, at));
                }
                Err(error) => {
                    let peer = batch.heads.get(at.run).map(|it| it.peer);
                    return Ok(bound.failed(batch, false, peer, Some(&error), error.to_string()));
                }
            }
        }
        batch.clear();
        Ok(Done::SentDatagrams(batch))
    }

    /// What woke a wait of the host's: its descriptor, or a stop.
    enum Woke {
        Ready,
        Stopped,
        Failed(io::Error),
    }

    /// Waits until `fd` is ready for `events`, or `stop` or the host's stop fires.
    fn wait_for(
        what: &'static str,
        fd: BorrowedFd<'_>,
        events: core::ffi::c_short,
        stop: Option<&Stop>,
        shared: &Shared,
    ) -> Woke {
        use blaze_sys::{Fd, posix::io::PollFd};
        let mut fds = [
            PollFd::new(Fd::new(fd.as_raw_fd()), PollEvents::from_bits(events)),
            PollFd::new(Fd::new(shared.stop.read.as_raw_fd()), PollEvents::IN),
            // A second look at the host's stop where there is no socket's: the same either way.
            PollFd::new(Fd::new(stop.unwrap_or(&shared.stop).read.as_raw_fd()), PollEvents::IN),
        ];
        match wait::readable(what, &mut fds, None, &Monotonic::new()) {
            Ok(Waited::Ready(_))
                if fds.iter().skip(1).any(|fd| fd.found() != PollEvents::NONE) =>
            {
                Woke::Stopped
            }
            Ok(Waited::Ready(_)) => Woke::Ready,
            // No deadline: it does not pass.
            Ok(Waited::Deadline) => Woke::Ready,
            Err(error) => Woke::Failed(io::Error::other(error)),
        }
    }

    /// Spawning consumes the closure even on failure. Keep the batch recoverable
    /// until the worker starts, without copying its bytes on the blocked path.
    fn start_send(
        batch: Batch,
        start: impl FnOnce(Arc<Lock<Batch>>) -> io::Result<()>,
    ) -> Result<(), (Batch, io::Error)> {
        let pending = Arc::new_in(Lock::new("core.host.pending_send", batch), Global);
        start(Arc::clone(&pending)).map_err(|error| {
            (core::mem::take(&mut *pending.lock()), error)
        })
    }

    #[cfg(test)]
    #[test]
    fn failed_send_start_returns_the_original_batch() {
        let mut batch = Batch::new();
        let peer = SocketAddr::from(([127, 0, 0, 1], 1234));
        batch.push(peer, Ecn::NotEct, b"sent");
        batch.push(peer, Ecn::NotEct, b"pending");
        let bytes = batch.bytes.as_ptr();
        let (back, error) = start_send(batch, |worker| {
            drop(worker);
            Err(io::Error::from(io::ErrorKind::WouldBlock))
        }).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::WouldBlock);
        assert_eq!(back.bytes.as_ptr(), bytes);
        assert_eq!(back.bytes.as_slice(), b"sentpending");
        assert_eq!(back.heads.len(), 2);
    }

    /// The rest of a batch's send after a wait for room. Each wait ends with room, the
    /// socket's unbind or the host's end; each send after it moves at least a message, so the
    /// loop ends in at most as many turns as the batch has datagrams.
    fn send_when_room(shared: &Shared, bound: &Bound, batch: Batch, at: At) -> Done {
        let (mut batch, mut at) = (batch, at);
        loop {
            let what = "room in a UDP socket's buffer for an Effect::SendTo";
            let peer = batch.heads.get(at.run).map(|it| it.peer);
            match wait_for(what, bound.socket.as_fd(), PollEvents::OUT.bits(), Some(&bound.stop), shared) {
                Woke::Ready => {}
                Woke::Stopped => {
                    return bound.failed(batch, false, peer, None, "unbound with the send in flight");
                }
                Woke::Failed(error) => {
                    return bound.failed(batch, false, peer, Some(&error), error.to_string());
                }
            }
            match send_now(bound, batch, at) {
                Ok(done) => return done,
                Err((back, next)) => (batch, at) = (back, next),
            }
        }
    }

    /// Release the failed worker's claim after draining errors. A submitter that
    /// saw the old claim published its push before our swap, so check again.
    /// A later submitter can start a replacement, in which case it owns the queue.
    fn reclaim_receives(receiving: &AtomicBool, pending: impl FnOnce() -> bool) -> bool {
        let _ = receiving.swap(false, Ordering::AcqRel);
        pending() && !receiving.swap(true, Ordering::AcqRel)
    }

    #[cfg(test)]
    #[test]
    fn park_failure_hands_off_receives_without_losing_a_push() {
        let receiving = AtomicBool::new(true);
        // Empty queue. The next submission starts a new worker.
        assert!(!reclaim_receives(&receiving, || false));
        assert!(!receiving.swap(true, Ordering::AcqRel));
        // A push after the failed worker's last pop, before release.
        assert!(receiving.swap(true, Ordering::AcqRel));
        assert!(reclaim_receives(&receiving, || true));
        // A push during the recheck already started a replacement.
        assert!(!reclaim_receives(&receiving, || {
            assert!(!receiving.swap(true, Ordering::AcqRel));
            true
        }));
        assert!(receiving.load(Ordering::Acquire));
    }

    /// A socket's receiving thread: each receive queued, in order, until the socket is
    /// unbound or the host ends, when each left ends failed. It parks while none is queued.
    fn serve_receives(shared: &Shared, bound: &Bound) {
        let clock = Monotonic::new();
        loop {
            while let Some(Receive { tag, into, slots }) = bound.receives.pop() {
                let done = match bound.unbound.load(Ordering::Acquire) {
                    true => bound.failed(into, true, None, None, "unbound with the receive in flight"),
                    false => receive(shared, bound, into, slots),
                };
                shared.sink.tell(Completion { tag, done });
            }
            if bound.unbound.load(Ordering::Acquire) {
                // A receive pushed between the pop above and the flag is answered, not lost.
                if bound.receives.is_empty() {
                    return;
                }
                continue;
            }
            let what = "the next Effect::RecvFrom of a UDP socket";
            if let Err(error) = bound.parker.park(what, None, &clock) {
                while let Some(Receive { tag, into, .. }) = bound.receives.pop() {
                    let done = bound.failed(into, true, None, None, format_args!("{error}"));
                    shared.sink.tell(Completion { tag, done });
                }
                if !reclaim_receives(&bound.receiving, || !bound.receives.is_empty()) {
                    return;
                }
            }
        }
    }

    /// One receive: a wait until the socket is readable (or unbound, or the host ends), then
    /// one call that takes what is there. A wake with nothing there (another reader of the
    /// socket's, or a spurious one) waits again; each wait is unbounded in time, as the
    /// effect waits as long as nothing comes, and ends with the socket's unbind.
    fn receive(shared: &Shared, bound: &Bound, mut into: Batch, slots: Slots) -> Done {
        loop {
            match udp::recv(&bound.socket, &mut into, slots) {
                Ok(_) => return Done::Datagrams(into),
                Err(error)
                    if matches!(
                        error.kind(),
                        io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
                    ) => {}
                Err(error) => {
                    return bound.failed(into, true, None, Some(&error), error.to_string());
                }
            }
            let what = "a datagram for an Effect::RecvFrom";
            match wait_for(what, bound.socket.as_fd(), PollEvents::IN.bits(), Some(&bound.stop), shared) {
                Woke::Ready => {}
                Woke::Stopped => {
                    return bound.failed(into, true, None, None, "unbound with the receive in flight");
                }
                Woke::Failed(error) => {
                    return bound.failed(into, true, None, Some(&error), error.to_string());
                }
            }
        }
    }

    /// All of `bytes` written to `stream`, [`WRITE_MOST`] at a time after a wait for room.
    fn write_all(shared: &Shared, stream: Stream, mut bytes: Vec<u8>) -> Done {
        let (out, err) = (std::io::stdout(), std::io::stderr());
        let fd = match stream {
            Stream::Stdout => out.as_fd(),
            Stream::Stderr => err.as_fd(),
        };
        let mut at = 0usize;
        while at < bytes.len() {
            let what = "room in a standard stream for an Effect::WriteOut";
            match wait_for(what, fd, PollEvents::OUT.bits(), None, shared) {
                Woke::Ready => {}
                Woke::Stopped => {
                    return Done::unsent(bytes, format_args!("writing {stream}: the driver ended"));
                }
                Woke::Failed(error) => {
                    return Done::unsent(bytes, format_args!("writing {stream}: {error}"));
                }
            }
            let end = bytes.len().min(at.saturating_add(WRITE_MOST));
            let Some(chunk) = bytes.get(at..end) else {
                return Done::unsent(bytes, format_args!("writing {stream}: invalid output range"));
            };
            match crate::raw::write(fd, chunk) {
                Ok(0) => return Done::unsent(bytes, format_args!("writing {stream}: zero progress")),
                Ok(n) if n <= chunk.len() => at += n,
                Ok(_) => return Done::unsent(bytes, format_args!("writing {stream}: invalid count")),
                Err(error)
                    if matches!(
                        error.kind(),
                        io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
                    ) => {}
                Err(error) => {
                    return Done::unsent(bytes, format_args!("writing {stream}: {error}"));
                }
            }
        }
        bytes.clear();
        Done::Sent(bytes)
    }

    /// What the standard input holds next, at most `most` and [`RECV_MOST`], after `into`'s.
    fn read_input(shared: &Shared, most: usize, mut into: Vec<u8>) -> Done {
        let most = most.min(RECV_MOST);
        if most == 0 {
            return Done::Read(into);
        }
        let input = std::io::stdin();
        let fd = input.as_fd();
        loop {
            let what = "the standard input for an Effect::ReadStdin";
            match wait_for(what, fd, PollEvents::IN.bits(), None, shared) {
                Woke::Ready => {}
                Woke::Stopped => {
                    let why = "reading the standard input: the driver ended";
                    return Done::unread(into, why);
                }
                Woke::Failed(error) => {
                    return Done::unread(into, format_args!("reading the standard input: {error}"));
                }
            }
            let kept = into.len();
            // alloc: none once the asker's buffer has room for what comes.
            if let Err(error) = into.try_reserve(most) {
                return Done::unread(into, format_args!("reserving standard input buffer: {error}"));
            }
            into.resize(kept + most, 0);
            let Some(dst) = into.get_mut(kept..) else {
                into.truncate(kept);
                return Done::unread(into, "reading the standard input: invalid buffer range");
            };
            match crate::raw::read(fd, dst) {
                Ok(n) if n <= most => {
                    into.truncate(kept + n);
                    return Done::Read(into);
                }
                Ok(_) => {
                    into.truncate(kept);
                    return Done::unread(into, "reading the standard input: invalid byte count");
                }
                Err(error)
                    if matches!(
                        error.kind(),
                        io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
                    ) =>
                {
                    into.truncate(kept);
                }
                Err(error) => {
                    into.truncate(kept);
                    return Done::unread(into, format_args!("reading the standard input: {error}"));
                }
            }
        }
    }
}
