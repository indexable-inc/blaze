struct Marker { armed: bool }
impl Drop for Marker {
    fn drop(&mut self) { assert!(!self.armed); }
}

fn consume(value: Option<Marker>) {
    let mut marker = value.unwrap_or_else(|| Marker { armed: true });
    marker.armed = false;
}

fn main() {
    consume(Some(Marker { armed: true }));
    consume(None);
}
