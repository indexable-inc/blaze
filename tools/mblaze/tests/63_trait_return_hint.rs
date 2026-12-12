// The same receiver and method name must resolve separately at each call site.
struct Obj { value: u32 }
struct InnerRet { value: u32 }
struct OuterRet { value: u32 }
trait ToOuter { fn convert(&self) -> OuterRet; }
trait ToInner { fn convert(&self) -> InnerRet; }
impl ToOuter for Obj {
    fn convert(&self) -> OuterRet { OuterRet { value: self.value + 10 } }
}
impl ToInner for Obj {
    fn convert(&self) -> InnerRet { InnerRet { value: self.value + 1 } }
}

fn check_inner(x: InnerRet) { assert_eq!(x.value, 4); }

fn outer(obj: Obj) -> OuterRet {
    let x: InnerRet = obj.convert();
    check_inner(x);
    check_inner(obj.convert());
    obj.convert()
}

fn explicit(obj: Obj) -> InnerRet {
    return obj.convert();
}

fn main() {
    assert_eq!(read_plain(Obj { value: 3 }), 3);
    assert_eq!(read_wrapped(Obj { value: 3 }), 23);
    assert_eq!(outer(Obj { value: 3 }).value, 13);
    assert_eq!(explicit(Obj { value: 3 }).value, 4);
}

// A bare expected type must never select a method returning Result<T, E>.
trait Wrapped { fn read(&self) -> Result<u32, u8>; }
trait Plain { fn read(&self) -> u32; }
impl Wrapped for Obj {
    fn read(&self) -> Result<u32, u8> { Ok(self.value + 20) }
}
impl Plain for Obj {
    fn read(&self) -> u32 { self.value }
}

fn read_plain(obj: Obj) -> u32 { obj.read() }

fn read_wrapped(obj: Obj) -> u32 {
    match obj.read() {
        Ok(value) => value,
        Err(_) => 0,
    }
}
