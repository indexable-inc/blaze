const run = @import("mod.zig").run;
const root = @import("../../lower.zig");
const std = root.std;
const workspace = root.workspace;
const resolve = root.resolve;
const typeck = root.typeck;
const lowerWorkspace = root.lowerWorkspace;

test "swarm21f socket address parsing and mutation" {
    const src = try std.fmt.allocPrint(std.testing.allocator,
        \\use std::net::Ipv4Addr;
        \\#[test] fn check() {{
        \\    let mut addr = "{f}".parse::<std::net::SocketAddr>().unwrap();
        \\    let local = "{f}".parse::<std::net::SocketAddrV4>().unwrap();
        \\    assert!(addr.ip().is_unspecified());
        \\    assert_eq!(local.port(), 2345);
        \\    addr.set_ip(Ipv4Addr::LOCALHOST.into());
        \\    assert!(addr.ip().is_loopback());
        \\    assert_eq!(addr.port(), 1234);
        \\    addr.set_port(local.port());
        \\    assert_eq!(addr.port(), 2345);
        \\    let bytes = addr.ip().octets();
        \\    let expected = local.ip().octets();
        \\    assert_eq!(bytes[0], expected[0]);
        \\    assert_eq!(bytes[3], expected[3]);
        \\}}
    , .{ std.Io.net.Ip4Address.unspecified(1234), std.Io.net.Ip4Address.loopback(2345) });
    defer std.testing.allocator.free(src);
    try run(src);
}

test "swarm21f UDP peek leaves the datagram queued with array buffers" {
    const src = try std.fmt.allocPrint(std.testing.allocator,
        \\use std::net::UdpSocket;
        \\use std::time::Duration;
        \\#[test] fn check() {{
        \\    let socket = UdpSocket::bind("{f}").unwrap();
        \\    socket.set_read_timeout(Some(Duration::from_millis(500))).unwrap();
        \\    let dst = socket.local_addr().unwrap();
        \\    let payload = [41u8, 42, 43];
        \\    assert_eq!(socket.send_to(&payload, dst).unwrap(), 3);
        \\    let mut prefix = [0u8; 2];
        \\    let (n, src) = socket.peek_from(&mut prefix).unwrap();
        \\    assert_eq!(n, 2);
        \\    assert_eq!(src.port(), dst.port());
        \\    assert_eq!(prefix[1], 42);
        \\    let mut buf = [0; 65536];
        \\    let (size, peer) = socket.recv_from(&mut buf).unwrap();
        \\    assert_eq!(size, 3);
        \\    assert_eq!(peer.port(), src.port());
        \\    assert_eq!(buf[2], 43);
        \\}}
    , .{std.Io.net.Ip4Address.loopback(0)});
    defer std.testing.allocator.free(src);
    try run(src);
}

test "swarm21f instant minimum, empty map removal and command arguments" {
    try run(
        \\use std::time::{Instant, Duration};
        \\use std::collections::BTreeMap;
        \\use std::process::Command;
        \\#[test] fn check() {
        \\    let now = Instant::now();
        \\    let later = now.checked_add(Duration::from_secs(1)).unwrap();
        \\    assert!(later > now);
        \\    assert_eq!(later.min(now), now);
        \\    let mut map: BTreeMap<u32, u32> = BTreeMap::new();
        \\    assert!(map.remove(&7u32).is_none());
        \\    let mut cmd = Command::new("example");
        \\    cmd.arg("first").arg("second");
        \\    assert_eq!(cmd.get_args().count(), 2);
        \\}
    );
}

test "swarm21f channel drains before disconnect" {
    try run(
        \\use std::sync::mpsc;
        \\use std::time::Duration;
        \\#[test] fn check() {
        \\    let empty = 0u64;
        \\    let timeout = 0u64;
        \\    let disconnected = 1u64;
        \\    let (tx, rx) = mpsc::channel::<u32>();
        \\    let other = tx.clone();
        \\    tx.send(13u32).unwrap();
        \\    drop(tx);
        \\    assert_eq!(rx.recv().unwrap(), 13);
        \\    assert_eq!(rx.try_recv().unwrap_err().0, empty);
        \\    assert_eq!(rx.recv_timeout(Duration::from_millis(1)).unwrap_err().0, timeout);
        \\    other.send(17u32).unwrap();
        \\    drop(other);
        \\    assert_eq!(rx.try_recv().unwrap(), 17);
        \\    assert_eq!(rx.try_recv().unwrap_err().0, disconnected);
        \\}
    );
}

test "swarm21f seek and existence" {
    try run(
        \\use std::fs::File;
        \\use std::io::{Seek, SeekFrom};
        \\use std::path::Path;
        \\#[test] fn check() {
        \\    assert!(Path::new("src/e2e_tests.zig").try_exists().unwrap());
        \\    assert!(!Path::new("src/swarm21f_missing").try_exists().unwrap());
        \\    let mut file = File::open("src/e2e_tests.zig").unwrap();
        \\    assert_eq!(file.seek(SeekFrom::Start(8)).unwrap(), 8);
        \\    assert_eq!(file.seek(SeekFrom::Current(-3)).unwrap(), 5);
        \\    let end = file.seek(SeekFrom::End(0)).unwrap();
        \\    assert!(end > 8);
        \\    assert_eq!(file.seek(SeekFrom::End(-2)).unwrap(), end - 2);
        \\}
    );
}

test "swarm21f mutex recovery and poison display" {
    try run(
        \\use std::sync::Mutex;
        \\struct PoisonError<T> { data: T }
        \\#[test] fn check() {
        \\    let m = Mutex::new(42u32);
        \\    let guard = m.lock().unwrap_or_else(|e| e.into_inner());
        \\    assert_eq!(*guard, 42);
        \\    let error = PoisonError { data: 9u32 };
        \\    assert_eq!(error.to_string(), "poisoned lock");
        \\}
    );
}

test "swarm21f mutex default initializes inner value" {
    try run(
        \\use std::sync::Mutex;
        \\#[test] fn check() {
        \\    let m: Mutex<u32> = Mutex::default();
        \\    let guard = m.lock().unwrap_or_else(|e| e.into_inner());
        \\    assert_eq!(*guard, 0);
        \\}
    );
}

test "swarm21f env reads a process variable with or without a diagnostic" {
    try run(
        \\use std::env::consts;
        \\use std::env::consts::{ARCH, OS};
        \\#[test] fn check() {
        \\    assert!(ARCH.len() > 0);
        \\    assert!(OS.len() > 0);
        \\    assert_eq!(ARCH, consts::ARCH);
        \\    assert_eq!(OS, consts::OS);
        \\    assert_eq!(ARCH, std::env::consts::ARCH);
        \\    assert_eq!(OS, std::env::consts::OS);
        \\    let value: &'static str = env!("PATH");
        \\    assert!(value.len() > 0);
        \\    assert_eq!(value, env!("PATH", "missing search path"));
        \\}
    );
}

test "swarm21f V6 constructor preserves the unspecified address" {
    try run(
        \\use std::net::{IpAddr, Ipv6Addr};
        \\#[test] fn check() {
        \\    let addr = IpAddr::V6(Ipv6Addr::from([0u8; 16]));
        \\    assert!(addr.is_unspecified());
        \\}
    );
}

test "swarm21f command lends stderr to a reader" {
    try run(
        \\use std::process::{Command, Stdio};
        \\use std::io::{BufRead, BufReader};
        \\#[test] fn check() {
        \\    let mut cmd = Command::new("/bin/sh");
        \\    cmd.arg("-c").arg("echo x >&2").stderr(Stdio::piped());
        \\    let mut child = cmd.spawn().unwrap();
        \\    drop(cmd);
        \\    let mut reader = BufReader::new(child.stderr.as_mut().unwrap());
        \\    let mut line = String::new();
        \\    let n = reader.read_line(&mut line).unwrap();
        \\    assert!(child.wait().unwrap().success());
        \\    assert_eq!(n, 2usize);
        \\    assert_eq!(line.as_str(), "x\n");
        \\}
    );
}

test "swarm21f slice reader advances" {
    try run(
        \\fn take(input: &mut &[u8]) -> u8 {
        \\    let mut bytes = [0u8; 2];
        \\    std::io::Read::read_exact(input, &mut bytes).unwrap();
        \\    bytes[1]
        \\}
        \\#[test] fn check() {
        \\    let mut s: &[u8] = &[1u8, 2, 3];
        \\    assert_eq!(take(&mut s), 2u8);
        \\    assert_eq!(s.len(), 1usize);
        \\    assert_eq!(s[0], 3u8);
        \\    let mut buf = [0u8; 2];
        \\    assert!(std::io::Read::read_exact(&mut s, &mut buf).is_err());
        \\    assert!(s.is_empty());
        \\}
    );
}

test "swarm21f UDP receives into inferred arrays through borrowed tuple loop bindings" {
    const addr = std.Io.net.Ip4Address.loopback(0);
    const src = try std.fmt.allocPrint(std.testing.allocator,
        \\use std::net::UdpSocket;
        \\use std::time::Duration;
        \\#[test] fn check() {{
        \\    let a = UdpSocket::bind("{f}").unwrap();
        \\    let b = UdpSocket::bind("{f}").unwrap();
        \\    let mut total = 0usize;
        \\    for (src, dst, bytes) in [(&a, &b, vec![11u8, 12]), (&b, &a, vec![21u8, 22, 23])] {{
        \\        dst.set_read_timeout(Some(Duration::from_millis(500))).unwrap();
        \\        src.send_to(&bytes, dst.local_addr().unwrap()).unwrap();
        \\        let mut buf = [0; 512];
        \\        let (len, from) = dst.recv_from(&mut buf).unwrap();
        \\        assert_eq!(from.port(), src.local_addr().unwrap().port());
        \\        assert_eq!(len, bytes.len());
        \\        assert_eq!(buf[1], bytes[1]);
        \\        total += len;
        \\    }}
        \\    assert_eq!(total, 5);
        \\}}
    , .{ addr, addr });
    defer std.testing.allocator.free(src);
    try run(src);
}

test "swarm21f TCP listener operations lower with a typed descriptor parameter" {
    const gpa = std.testing.allocator;
    // Enqueue the parameterized function as an IR root without invoking it.
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "listener",
        \\use std::net::TcpListener;
        \\#[test] fn check(listener: TcpListener) {
        \\    listener.set_nonblocking(true).unwrap();
        \\    let addr = listener.local_addr().unwrap();
        \\    let (stream, peer) = listener.accept().unwrap();
        \\    stream.set_nodelay(true).unwrap();
        \\    let mut peek_buf = [0u8; 8];
        \\    let _ = stream.peek(&mut peek_buf).unwrap();
        \\    let ports = (addr.port(), peer.port());
        \\    let copy = listener.try_clone().unwrap();
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    var out = try lowerWorkspace(gpa, &ws, &res, &tc, .{ .test_mode = true });
    defer out.deinit(gpa);
    try std.testing.expectEqual(1, out.test_fns.items.len);
    try std.testing.expectEqual(0, out.diagnostics.items.len);
    try @import("../../../ir/opt.zig").validateModule(gpa, &out.module);
}

test "swarm21f channel infers String from send" {
    try run(
        \\use std::sync::mpsc;
        \\#[test] fn check() {
        \\    let (tx, rx) = mpsc::channel();
        \\    tx.send(String::from("ping")).unwrap();
        \\    assert_eq!(rx.recv().unwrap(), "ping");
        \\}
    );
}

test "swarm21f IP constants agree with constructors" {
    try run(
        \\use std::net::{Ipv4Addr, Ipv6Addr};
        \\#[test] fn check() {
        \\    assert_eq!(Ipv4Addr::LOCALHOST, Ipv4Addr::new(127, 0, 0, 1));
        \\    assert_eq!(Ipv4Addr::from([127, 0, 0, 1]), Ipv4Addr::LOCALHOST);
        \\    assert_eq!(Ipv4Addr::UNSPECIFIED.octets(), [0u8; 4]);
        \\    assert_eq!(Ipv6Addr::LOCALHOST.octets()[15], 1);
        \\    assert_eq!(Ipv6Addr::LOCALHOST.octets()[0], 0);
        \\}
    );
}

test "swarm21f TCP connects to an ephemeral loopback listener" {
    try run(
        \\use std::net::{Ipv4Addr, SocketAddr, TcpListener, TcpStream};
        \\#[test] fn check() {
        \\    let listener = TcpListener::bind(SocketAddr::from((Ipv4Addr::LOCALHOST, 0))).unwrap();
        \\    let addr = listener.local_addr().unwrap();
        \\    assert_ne!(addr.port(), 0);
        \\    let stream = TcpStream::connect(addr);
        \\    assert!(stream.is_ok());
        \\}
    );
}

test "swarm21f Cursor advances between reads" {
    try run(
        \\use std::io::Read;
        \\#[test] fn check() {
        \\    let mut cur = std::io::Cursor::new(vec![10u8, 20, 30, 40]);
        \\    let mut buf = [0u8; 2];
        \\    assert_eq!(cur.read(&mut buf).unwrap(), 2);
        \\    assert_eq!(buf, [10, 20]);
        \\    assert_eq!(cur.read(&mut buf).unwrap(), 2);
        \\    assert_eq!(buf, [30, 40]);
        \\}
    );
}

test "swarm21f mapped address preserves both octet order and port" {
    try run(
        \\use std::net::{Ipv4Addr, SocketAddr};
        \\#[test] fn check() {
        \\    let v4 = Ipv4Addr::LOCALHOST;
        \\    let mapped = v4.to_ipv6_mapped();
        \\    let bytes = mapped.octets();
        \\    assert_eq!(bytes[9], 0);
        \\    assert_eq!(bytes[10], 255);
        \\    assert_eq!(bytes[11], 255);
        \\    assert_eq!(bytes[12], v4.octets()[0]);
        \\    assert_eq!(bytes[15], v4.octets()[3]);
        \\    let addr = SocketAddr::from((mapped, 42u16));
        \\    assert_eq!(addr.port(), 42);
        \\    assert_eq!(SocketAddr::from((bytes, 42u16)), addr);
        \\}
    );
}

test "swarm21f mutable stream suffix leaves the prefix intact" {
    try run(
        \\use std::io::{Read, Write};
        \\use std::net::{Ipv4Addr, SocketAddr, TcpListener, TcpStream};
        \\#[test] fn check() {
        \\    let listener = TcpListener::bind(SocketAddr::from((Ipv4Addr::LOCALHOST, 0))).unwrap();
        \\    let mut tx = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        \\    let (mut rx, _) = listener.accept().unwrap();
        \\    tx.write_all(&[7u8, 8]).unwrap();
        \\    drop(tx);
        \\    let mut buf = [3u8; 3];
        \\    let start = 1usize;
        \\    rx.read_exact(&mut buf[start..]).unwrap();
        \\    assert_eq!(buf, [3u8, 7, 8]);
        \\}
    );
}

test "swarm21f child working directory is local to the command" {
    try run(
        \\use std::process::Command;
        \\#[test] fn check() {
        \\    let before = std::env::current_dir().unwrap();
        \\    let mut cmd = Command::new("/bin/sh");
        \\    cmd.current_dir("/").arg("-c").arg("test \"$PWD\" = /");
        \\    let mut child = cmd.spawn().unwrap();
        \\    assert!(child.wait().unwrap().success());
        \\    assert_eq!(std::env::current_dir().unwrap(), before);
        \\}
    );
}

test "swarm21f returning a file inside a record preserves its descriptor" {
    try run(
        \\use std::fs::File;
        \\use std::io::Read;
        \\struct Reader { file: File }
        \\fn reader() -> Reader {
        \\    let file = File::open("/dev/null").unwrap();
        \\    let owner = Reader { file };
        \\    return owner;
        \\}
        \\#[test] fn check() {
        \\    let mut owner = reader();
        \\    let mut buf = [0u8; 1];
        \\    assert_eq!(owner.file.read(&mut buf).unwrap(), 0);
        \\}
    );
}

test "swarm21f file cleanup releases locks on scope exits and replacement" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const io = std.testing.io;
    var buf: [96]u8 = undefined;
    const path = try std.fmt.bufPrint(&buf, "/tmp/blaze_scope_lock_{d}", .{std.c.getpid()});
    const file = try std.Io.Dir.createFileAbsolute(io, path, .{ .exclusive = true });
    file.close(io);
    defer std.Io.Dir.deleteFileAbsolute(io, path) catch |err| std.debug.panic("cleanup {s}: {s}", .{ path, @errorName(err) });
    const src = try std.fmt.allocPrint(std.testing.allocator,
        \\use std::fs::File;
        \\fn open_file() -> File {{ File::open("{s}").unwrap() }}
        \\fn fail() -> Result<(), u32> {{ Err(9) }}
        \\fn leave(early: bool) -> Result<(), u32> {{
        \\    let file = open_file();
        \\    file.try_lock().unwrap();
        \\    if early {{ return Ok(()); }}
        \\    fail()?;
        \\    Ok(())
        \\}}
        \\#[test] fn check() {{
        \\    {{
        \\        let file = open_file();
        \\        file.try_lock().unwrap();
        \\    }}
        \\    assert!(leave(true).is_ok());
        \\    assert_eq!(leave(false).unwrap_err(), 9);
        \\    let mut count = 0;
        \\    loop {{
        \\        let file = open_file();
        \\        file.try_lock().unwrap();
        \\        count += 1;
        \\        if count < 2 {{ continue; }}
        \\        break;
        \\    }}
        \\    let mut slot = open_file();
        \\    slot.try_lock().unwrap();
        \\    slot = open_file();
        \\    slot.try_lock().unwrap();
        \\}}
    , .{path});
    defer std.testing.allocator.free(src);
    try run(src);
}

test "swarm21f datagram descriptors survive record construction and IPv6 round trips" {
    try run(
        \\use std::net::UdpSocket;
        \\struct Endpoint { socket: UdpSocket }
        \\fn wrap(socket: UdpSocket) -> Endpoint { Endpoint { socket } }
        \\#[test] fn check() {
        \\    assert!(UdpSocket::bind("[::1]:65536").is_err());
        \\    let a = UdpSocket::bind("[::1]:0").map(wrap).unwrap();
        \\    let addr = a.socket.local_addr().unwrap();
        \\    assert!(addr.is_ipv6());
        \\    assert_eq!(a.socket.send_to(b"z", addr).unwrap(), 1);
        \\    let mut buf = [0u8; 1];
        \\    let (n, from) = a.socket.recv_from(&mut buf).unwrap();
        \\    assert_eq!(n, 1);
        \\    assert_eq!(from, addr);
        \\    assert_eq!(buf[0], b'z');
        \\}
    );
}

test "swarm21f mixed address families preserve predicates across array storage" {
    try run(
        \\use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
        \\#[test] fn check() {
        \\    let ips = [IpAddr::V4(Ipv4Addr::new(127,0,0,1)), IpAddr::V6(Ipv6Addr::from([0u8;16]))];
        \\    assert!(ips[0].is_loopback());
        \\    assert!(ips[1].is_unspecified());
        \\    assert_eq!(ips[1], IpAddr::V6(Ipv6Addr::from([0u8;16])));
        \\    assert!(!ips[1].is_loopback());
        \\}
    );
}

test "swarm21f idle datagram and stream reads honor short timeouts" {
    try run(
        \\use std::io::Read;
        \\use std::net::{Ipv4Addr, SocketAddr, TcpListener, TcpStream, UdpSocket};
        \\use std::time::Duration;
        \\#[test] fn check() {
        \\    let addr = SocketAddr::from((Ipv4Addr::LOCALHOST, 0));
        \\    let mut buf = [0u8; 1];
        \\    let udp = UdpSocket::bind(addr).unwrap();
        \\    udp.set_read_timeout(Some(Duration::from_millis(25))).unwrap();
        \\    assert!(udp.recv_from(&mut buf).is_err());
        \\    let listener = TcpListener::bind(addr).unwrap();
        \\    let tx = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        \\    let (mut rx, _) = listener.accept().unwrap();
        \\    rx.set_read_timeout(Some(Duration::from_millis(25))).unwrap();
        \\    assert!(rx.read(&mut buf).is_err());
        \\    drop(tx);
        \\}
    );
}

test "absent environment value can be formatted in a match arm" {
    try run(
        \\#[test] fn check() {
        \\    let label = "version";
        \\    let text = match option_env!("OPTIONAL_REVISION") {
        \\        None => label.to_string(),
        \\        Some(rev) => format!("{label} ({rev})"),
        \\    };
        \\    assert_eq!(text, label);
        \\}
    );
}
