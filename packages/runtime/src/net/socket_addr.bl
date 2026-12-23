//! An [`Addr`] from a `core::net::SocketAddr` ([`Addr::tcp_of`], [`Addr::udp_of`]): what a
//! program that already holds a parsed address hands runtime, with nothing printed through
//! `core::fmt`. The IP is written as text into a stack buffer (IPv4 dotted; IPv6 in RFC 5952's
//! form, lowercase, the longest run of zero groups as `::`, an IPv4-mapped one as
//! `::ffff:a.b.c.d`, in brackets) and checked by [`HostPort::new`], so
//! [`HostPort::socket_addr`] gives the same address back.
//!
//! What a [`HostPort`] cannot hold is refused by name, never dropped: an IPv6 scope id or flow
//! label ([`AddrOfError::Scoped`]), and port 0 ([`AddrOfError::Port`]).

use core::net::{Ipv4Addr, Ipv6Addr, SocketAddr};

use blaze_text::{Put, PutDisplay as _, Show, Writes as _};

use super::{Addr, HostPort, HostPortError};

/// Why [`Addr::tcp_of`] or [`Addr::udp_of`] made no address.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub enum AddrOfError {
    /// An IPv6 address with a scope id or a flow label, which a [`HostPort`] has no place for.
    Scoped { scope_id: u32, flowinfo: u32 },
    /// Port 0, which asks the system to choose: no address to connect to.
    Port,
    /// The text made was refused by [`HostPort::new`] (a bug in this writer, named).
    Host(HostPortError),
}

impl Show for AddrOfError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("blaze_runtime::net Addr from a SocketAddr: ");
        match self {
            AddrOfError::Scoped { scope_id, flowinfo } => {
                out.str("an IPv6 address with scope id ").int(*scope_id).str(" and flow label ").int(*flowinfo).str(", which a HostPort cannot hold");
            }
            AddrOfError::Port => {
                out.str("port 0, which names no address to reach");
            }
            AddrOfError::Host(error) => {
                // `HostPortError` has no `Show` yet (blaze-url): its `Display`, the named costly path.
                out.str("its host text was refused: ").put_display(error);
            }
        }
    }
}

/// The most bytes an IP's text takes here: `[` + 39 + `]`, or 45 for a mapped one, bracketed.
const IP_TEXT_MOST: usize = 48;

/// An IP's text in a stack buffer.
struct IpText {
    bytes: [u8; IP_TEXT_MOST],
    len: usize,
}

impl IpText {
    fn push(&mut self, byte: u8) {
        self.bytes[self.len] = byte;
        self.len += 1;
    }

    fn decimal(&mut self, value: u8) {
        if value >= 100 {
            self.push(b'0' + value / 100);
        }
        if value >= 10 {
            self.push(b'0' + value / 10 % 10);
        }
        self.push(b'0' + value % 10);
    }

    fn hex(&mut self, group: u16) {
        let [high, low] = group.to_be_bytes();
        let mut started = false;
        for (at, nibble) in [high >> 4, high & 0xf, low >> 4, low & 0xf].into_iter().enumerate() {
            if nibble != 0 || started || at == 3 {
                started = true;
                self.push(blaze_hex::digit(nibble));
            }
        }
    }

    fn v4(&mut self, ip: Ipv4Addr) {
        for (i, octet) in ip.octets().into_iter().enumerate() {
            if i > 0 {
                self.push(b'.');
            }
            self.decimal(octet);
        }
    }

    fn v6(&mut self, ip: Ipv6Addr) {
        self.push(b'[');
        let groups = ip.segments();
        if let Some(v4) = ip.to_ipv4_mapped() {
            self.push_str("::ffff:");
            self.v4(v4);
            self.push(b']');
            return;
        }
        // The longest run of two or more zero groups, the first of equal ones (RFC 5952 4.2).
        let (mut best_at, mut best_len) = (0usize, 0usize);
        let mut i = 0;
        while i < groups.len() {
            if groups[i] == 0 {
                let start = i;
                while i < groups.len() && groups[i] == 0 {
                    i += 1;
                }
                if i - start > best_len {
                    (best_at, best_len) = (start, i - start);
                }
            } else {
                i += 1;
            }
        }
        if best_len < 2 {
            best_len = 0;
        }
        let mut i = 0;
        while i < groups.len() {
            if best_len > 0 && i == best_at {
                self.push_str("::");
                i += best_len;
                continue;
            }
            if i > 0 && !(best_len > 0 && i == best_at + best_len) {
                self.push(b':');
            }
            self.hex(groups[i]);
            i += 1;
        }
        self.push(b']');
    }

    fn push_str(&mut self, text: &str) {
        for &byte in text.as_bytes() {
            self.push(byte);
        }
    }

    fn as_str(&self) -> &str {
        // Digits, hex, `.`, `:` and brackets: ASCII.
        core::str::from_utf8(&self.bytes[..self.len]).expect("an IP's text is ASCII")
    }
}

/// `at`'s host and port, checked.
fn host_port(at: SocketAddr) -> Result<HostPort, AddrOfError> {
    let mut text = IpText { bytes: [0; IP_TEXT_MOST], len: 0 };
    match at {
        SocketAddr::V4(v4) => text.v4(*v4.ip()),
        SocketAddr::V6(v6) => {
            if v6.scope_id() != 0 || v6.flowinfo() != 0 {
                return Err(AddrOfError::Scoped { scope_id: v6.scope_id(), flowinfo: v6.flowinfo() });
            }
            text.v6(*v6.ip());
        }
    }
    if at.port() == 0 {
        return Err(AddrOfError::Port);
    }
    HostPort::new(text.as_str(), at.port()).map_err(AddrOfError::Host)
}

impl Addr {
    /// A TCP address of `at`. Free: the IP's text is written on the stack and checked once.
    /// What a [`HostPort`] cannot hold is [`AddrOfError`], naming it.
    pub fn tcp_of(at: SocketAddr) -> Result<Addr, AddrOfError> {
        host_port(at).map(Addr::Tcp)
    }

    /// A UDP address of `at`, as [`Addr::tcp_of`].
    pub fn udp_of(at: SocketAddr) -> Result<Addr, AddrOfError> {
        host_port(at).map(Addr::Udp)
    }
}

/// Known answers: RFC 5952's examples come out in its form, every address comes back whole
/// through [`HostPort::socket_addr`], and a scope id or port 0 is refused by name.
#[cfg(test)]
mod tests {
    use core::net::{Ipv6Addr, SocketAddr, SocketAddrV6};

    use super::{Addr, AddrOfError};

    fn tcp(text: &str) -> (std::string::String, SocketAddr) {
        let at: SocketAddr = match text.parse() {
            Ok(at) => at,
            Err(_) => panic!("{text} is a socket address"),
        };
        match Addr::tcp_of(at) {
            Ok(Addr::Tcp(host_port)) => {
                assert_eq!(host_port.socket_addr(), Some(at), "{text} comes back whole");
                (host_port.host().to_owned(), at)
            }
            Ok(Addr::Udp(_) | Addr::Unix(_)) | Err(_) => panic!("{text} is a TCP address"),
        }
    }

    #[test]
    fn hosts_are_written_in_their_one_form() {
        assert_eq!(tcp("127.0.0.1:80").0, "127.0.0.1");
        assert_eq!(tcp("255.0.10.200:1").0, "255.0.10.200");
        assert_eq!(tcp("[2001:db8:0:0:0:0:2:1]:443").0, "[2001:db8::2:1]");
        assert_eq!(tcp("[2001:db8:0:1:1:1:1:1]:443").0, "[2001:db8:0:1:1:1:1:1]", "one zero group is not compressed");
        assert_eq!(tcp("[2001:0:0:1:0:0:0:1]:443").0, "[2001:0:0:1::1]", "the longest run");
        assert_eq!(tcp("[2001:db8:0:0:1:0:0:1]:443").0, "[2001:db8::1:0:0:1]", "the first of equal runs");
        assert_eq!(tcp("[::1]:8080").0, "[::1]");
        assert_eq!(tcp("[::]:8080").0, "[::]");
        assert_eq!(tcp("[1::]:8080").0, "[1::]");
        assert_eq!(tcp("[::ffff:192.0.2.1]:53").0, "[::ffff:192.0.2.1]");
        for at in ["[2001:DB8::ABCD]:1", "[fe80::1:2:3:4]:9"] {
            let (host, parsed) = tcp(at);
            assert_eq!(std::format!("{}", parsed.ip()).to_lowercase(), host.trim_matches(['[', ']']), "core's form, lowercase");
        }
    }

    #[test]
    fn what_a_host_port_cannot_hold_is_refused() {
        let scoped = SocketAddr::V6(SocketAddrV6::new(Ipv6Addr::LOCALHOST, 80, 0, 3));
        assert_eq!(Addr::tcp_of(scoped), Err(AddrOfError::Scoped { scope_id: 3, flowinfo: 0 }));
        let zero: SocketAddr = match "10.0.0.1:0".parse() {
            Ok(at) => at,
            Err(_) => panic!("a socket address"),
        };
        assert_eq!(Addr::udp_of(zero), Err(AddrOfError::Port));
        assert!(matches!(Addr::udp_of(SocketAddr::from(([10, 0, 0, 1], 53))), Ok(Addr::Udp(_))));
    }
}
