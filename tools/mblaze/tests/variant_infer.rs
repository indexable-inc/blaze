use Rename::Same;

enum Rename<T> {
    Same,
    To(T),
}

enum Form<T> {
    Named { rename: Rename<T>, visible: bool },
}

struct Decl<T> {
    leaf: Form<T>,
}

struct Sink<T> {
    item: T,
}

impl<T> Sink<T> {
    fn push(&mut self, item: T) {
        self.item = item;
    }
}

fn insert(sink: &mut Sink<Decl<u16>>) {
    let leaf = Form::Named { rename: Rename::Same, visible: true };
    sink.push(Decl { leaf });
}

struct Pair<T> {
    tag: Rename<T>,
    value: T,
}

struct P<T> {
    leaf: Form<T>,
    n: T,
}

struct Siblings<T> {
    a: Form<T>,
    b: Form<T>,
}

struct Group<A, B> {
    first: Rename<A>,
    second: Rename<B>,
}

struct Groups<T> {
    a: Group<T, T>,
    b: Group<T, T>,
}

struct Split<A, B> {
    a: Group<A, B>,
    b: Group<A, B>,
}

struct Shared<T> {
    a: T,
    b: T,
}

struct Sinks<T> {
    a: Sink<T>,
    b: Sink<T>,
}

struct Wrap<X, Y> {
    x: Option<X>,
    y: Y,
}

enum Choice<A, B> {
    Left { x: A },
    Right { y: B },
    First(A),
    Second(B),
}

struct Choices<A, B> {
    a: Choice<A, B>,
    b: Choice<A, B>,
}

enum Envelope<T> {
    Val(T),
}

struct Payload<T>(T);

enum Packet<T> {
    Data { bytes: [u8; 3], tag: T },
}

fn filled<const N: usize>() -> [u8; N] {
    [7u8; N]
}

fn main() {
    let bytes = filled();
    let packet = Packet::Data { bytes, tag: 42u16 };
    match packet {
        Packet::Data { bytes, tag } => {
            assert_eq!(bytes.len(), 3);
            assert_eq!(tag, 42u16);
        }
    }

    // Neither variant mentions both arguments, even without unit variants.
    let choices = Choices {
        a: Choice::Left { x: 42u8 },
        b: Choice::Right { y: 513u16 },
    };
    assert!(matches!(choices.a, Choice::Left { x: 42u8 }));
    assert!(matches!(choices.b, Choice::Right { y: 513u16 }));

    // Tuple constructors must carry partial payload types to their siblings.
    let tags = Shared {
        a: Envelope::Val(Rename::Same),
        b: Envelope::Val(Rename::To(513u16)),
    };
    assert!(matches!(tags.a, Envelope::Val(Rename::Same)));
    assert!(matches!(tags.b, Envelope::Val(Rename::To(513u16))));
    let labels = Shared { a: Payload(Same), b: Payload(Rename::To(42u8)) };
    assert!(matches!(labels.a.0, Rename::Same));
    assert!(matches!(labels.b.0, Rename::To(42u8)));

    let envelopes = Shared {
        a: Envelope::Val(Choice::Left { x: 42u8 }),
        b: Envelope::Val(Choice::Right { y: 513u16 }),
    };
    assert!(matches!(envelopes.a, Envelope::Val(Choice::Left { x: 42u8 })));
    assert!(matches!(envelopes.b, Envelope::Val(Choice::Right { y: 513u16 })));
    let payloads = Shared {
        a: Payload(Choice::Left { x: 42u8 }),
        b: Payload(Choice::Right { y: 513u16 }),
    };
    assert!(matches!(payloads.a.0, Choice::Left { x: 42u8 }));
    assert!(matches!(payloads.b.0, Choice::Right { y: 513u16 }));

    // A bare T must retain both the constructor and its known slots.
    let wrapped = Shared {
        a: Wrap { x: None, y: 1u8 },
        b: Wrap { x: Some(2u16), y: 3u8 },
    };
    assert!(wrapped.a.x.is_none());
    assert!(matches!(wrapped.b.x, Some(2u16)));

    let shared = Shared {
        a: Choice::Right { y: 513u16 },
        b: Choice::Left { x: 42u8 },
    };
    assert!(matches!(shared.a, Choice::Right { y: 513u16 }));
    assert!(matches!(shared.b, Choice::Left { x: 42u8 }));
    let sinks = Shared {
        a: Sink { item: Choice::Left { x: 42u8 } },
        b: Sink { item: Choice::Right { y: 513u16 } },
    };
    assert!(matches!(sinks.a.item, Choice::Left { x: 42u8 }));
    assert!(matches!(sinks.b.item, Choice::Right { y: 513u16 }));
    let projected = Sinks {
        a: Sink { item: Choice::Second(513u16) },
        b: Sink { item: Choice::First(42u8) },
    };
    assert!(matches!(projected.a.item, Choice::Second(513u16)));
    assert!(matches!(projected.b.item, Choice::First(42u8)));
    let tuple = Shared { a: Choice::First(7u8), b: Choice::Second(300u16) };
    assert!(matches!(tuple.a, Choice::First(7u8)));
    assert!(matches!(tuple.b, Choice::Second(300u16)));
    let bare = Shared {
        a: Group { first: Same, second: Rename::To(513u16) },
        b: Group { first: Rename::To(42u8), second: Same },
    };
    assert!(matches!(bare.a.second, Rename::To(513u16)));
    assert!(matches!(bare.b.first, Rename::To(42u8)));

    let siblings = Siblings {
        a: Form::Named { rename: Rename::Same, visible: false },
        b: Form::Named { rename: Rename::To(42u8), visible: true },
    };
    assert!(matches!(siblings.a, Form::Named { rename: Rename::Same, visible: false }));
    assert!(matches!(siblings.b, Form::Named { rename: Rename::To(42u8), visible: true }));

    // Both siblings contain a unit variant, so neither gets priority.
    let groups = Groups {
        a: Group { first: Same, second: Same },
        b: Group { first: Same, second: Rename::To(13u16) },
    };
    assert!(matches!(groups.a.first, Rename::Same));
    assert!(matches!(groups.b.second, Rename::To(13u16)));

    // Neither literal can instantiate until the other supplies its missing slot.
    let split = Split {
        a: Group { first: Rename::To(42u8), second: Same },
        b: Group { first: Same, second: Rename::To(513u16) },
    };
    assert!(matches!(split.a.first, Rename::To(42u8)));
    assert!(matches!(split.b.second, Rename::To(513u16)));

    let p = P { leaf: Form::Named { rename: Rename::Same, visible: false }, n: 42u8 };
    assert!(p.n == 42u8);
    assert!(matches!(p.leaf, Form::Named { rename: Rename::Same, visible: false }));
    let mut sink = Sink { item: Decl { leaf: Form::Named { rename: Rename::To(7u16), visible: false } } };
    insert(&mut sink);
    assert!(matches!(sink.item.leaf, Form::Named { rename: Rename::Same, visible: true }));

    let pair = Pair { tag: Same, value: 42u8 };
    assert!(matches!(pair.tag, Rename::Same));
    assert!(pair.value == 42u8);

    let nested = Sink { item: Pair { tag: Same, value: 13u16 } };
    assert!(nested.item.value == 13u16);

    let leaf = Form::Named { rename: Rename::Same, visible: false };
    let decl: Decl<u32> = Decl { leaf };
    assert!(matches!(decl.leaf, Form::Named { rename: Rename::Same, visible: false }));
}
