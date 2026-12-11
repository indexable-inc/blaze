struct Capability {
    value: u64,
}

struct Reader {}

impl Reader {
    fn read(&self) -> u64 using cap: Capability {
        cap.value
    }
}

fn read() -> u64 using cap: Capability {
    cap.value
}

fn read_ref() -> u64 using cap: &Capability {
    cap.value
}

fn prefer_using() -> u64 using cap: Capability {
    let cap = Capability { value: 9u64 };
    read()
}

fn main() {
    let cap = Capability { value: 3u64 };
    let closure = move || {
        with cap = cap {
            let outer = read();
            let replacement = Capability { value: 5u64 };
            let inner = with cap = replacement {
                let reader = Reader {};
                reader.read() + read_ref()
            };
            assert_eq!(inner, 10u64);
            assert_eq!(outer, read());
            {
                let (cap, _) = (replacement, 0u64);
                assert_eq!(read(), 5u64);
            }
            prefer_using()
        }
    };
    assert_eq!(closure(), 3u64);
}
