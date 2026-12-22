//! ipnet = "=2.12.3"
use ipnet::*;
use std::net::*;
fn main() {
    for s in ["10.1.2.3/8", "192.168.0.0/30", "0.0.0.0/0", "255.255.255.255/32", "fe80::1/64", "::/0", "1.2.3.4/33", "x", "::1/129"] {
        match s.parse::<IpNet>() { Ok(n) => println!("{n} {n:?} {} {} {} {} {} {:?} {:?}", n.network(), n.broadcast(), n.netmask(), n.hostmask(), n.trunc(), n.supernet(), n.hosts().take(3).collect::<Vec<_>>()), Err(e) => println!("{s} {e}") }
    }
    let n: Ipv4Net = "10.0.0.0/22".parse().unwrap(); println!("{:?} {:?} {:?}", n.subnets(24).unwrap().collect::<Vec<_>>(), n.subnets(20).is_err(), n.hosts().count());
    println!("{} {}", n.contains(&Ipv4Addr::new(10, 0, 3, 255)), n.contains(&"10.0.1.0/24".parse::<Ipv4Net>().unwrap()));
    println!("{:?}", Ipv4Net::aggregate(&["10.0.0.0/24", "10.0.1.0/24", "10.0.3.0/24", "10.0.3.128/25"].map(|s| s.parse().unwrap()).to_vec()));
    println!("{:?}", Ipv6AddrRange::new("::fffe".parse().unwrap(), "::1:1".parse().unwrap()).collect::<Vec<_>>()); println!("{:?}", Ipv4Subnets::new([10, 0, 0, 1].into(), [10, 0, 0, 9].into(), 26).collect::<Vec<_>>());
    println!("{:?} {:?}", Ipv4Net::with_netmask([1, 2, 3, 4].into(), [255, 240, 0, 0].into()), ip_mask_to_prefix(IpAddr::from([255, 0, 255, 0])));
}
