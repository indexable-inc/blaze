//! Real parent and single-use launcher, including the inherited channel and OS exit.
#![cfg(all(windows, target_arch = "aarch64"))]

use std::ffi::OsStr;

use blaze_core::linked::channel::{Channel, Message};
use blaze_core::linked::run::{ParentDeath, RunLink, Streams, start_served};
use blaze_core::linked::{Exit, LinkedChild, Waited};
use blaze_core::wait::{Clock, Deadline, Monotonic};
use blaze_core::{Command, Sandbox};
use blaze_launch::wire::run::{Declared, Down, Needed, Symbol, Up};
use blaze_launch::wire::{LONGEST_FRAME, List, RecordId, split};
use blaze_launch::{Slot, Tier, WINDOWS_ENTRY_VAR};
use blaze_launch_rt::stub_wait::STUB_BOUND;
use blaze_tier::record::{Emitted, encode, seal};

const ENTRY: Symbol = Symbol([0x42; 32]);

fn launch(form: &str) -> (LinkedChild, Channel) {
    let token = format!("v1:{form}:{}", blaze_hex::Hex(&ENTRY.0));
    let command = Command {
        program: env!("CARGO_BIN_EXE_blaze-launcher").into(),
        args: vec!["bootstrap".into(), "* two".into()],
        env: vec![(WINDOWS_ENTRY_VAR.into(), token.into())],
        dir: std::env::current_dir().expect("working directory"),
        stdin: Vec::new(),
        sandbox: Sandbox::Off,
        memory: None,
    };
    let link = RunLink {
        own_group: true,
        streams: Streams::PIPED,
        arg0: Some(OsStr::new("guest")),
        parent_death: ParentDeath::STRONGEST,
    };
    let (started, parent) = start_served(command, &link).expect("start Windows guest");
    (started.child, parent)
}

fn need(parent: &mut Channel, clock: &Monotonic) {
    let mut inbox = blaze_own::Vec::new_in(blaze_own::Alloc::global());
    let by = Deadline::after(clock.now(), STUB_BOUND);
    let message = parent.recv_message(&mut inbox, LONGEST_FRAME, by, clock).expect("read entry request");
    let Message::Whole { len } = message else { panic!("no request: {message:?}") };
    let (frame, used) = split(&inbox).expect("valid frame").expect("whole request");
    assert_eq!(len, used);
    assert!(matches!(Up::decode(frame), Ok((_, Up::Need { need: Needed::Symbol(name), .. })) if name == ENTRY));
}

fn exited(child: LinkedChild, code: i32, clock: &Monotonic) {
    let by = Deadline::after(clock.now(), STUB_BOUND);
    match child.wait_until_on(by, clock).expect("wait for Windows guest") {
        Waited::Ended(exit) => assert_eq!(exit, Exit::Exited(code)),
        Waited::Running(_) => panic!("Windows guest failed to exit"),
    }
}

#[test]
fn windows_served_argv_status_and_closure() {
    let clock = Monotonic::new();
    let alloc = blaze_own::Alloc::global();
    let (child, mut parent) = launch("c");
    need(&mut parent, &clock);
    let mut main = Emitted::new_in(alloc);
    // argc + argv[0][0] + argv[2][0] - (3 + 'g') == '*'. The argument
    // "bootstrap" must reach the guest and the space in argv[2] is quoted.
    for instruction in [
        0xf940_0022u32, // ldr x2, [x1]
        0x3940_0042, // ldrb w2, [x2]
        0x0b02_0000, // add w0, w0, w2
        0xf940_0822, // ldr x2, [x1, #16]
        0x3940_0042,
        0x0b02_0000,
        0x5101_a800, // sub w0, w0, #106
        blaze_code::a64::RET,
    ] {
        main.code.extend_from_slice(&instruction.to_le_bytes());
    }
    let mut bytes = blaze_own::Vec::new_in(alloc);
    encode(&seal(main).expect("seal guest"), &mut bytes);
    let record = RecordId(blaze_blake3::hash(&bytes));
    let total = u64::try_from(bytes.len()).expect("record length");
    let mut reply = blaze_own::Vec::new_in(alloc);
    let pairs = [Declared { symbol: ENTRY, slot: Slot(7) }];
    Down::Declare { pairs: List::of(&pairs) }.encode(1, &mut reply).expect("declare");
    Down::Bytes { record, at: 0, total, part: &bytes }.encode(2, &mut reply).expect("inline code");
    Down::Publish { slot: Slot(7), tier: Tier::Zero, record }.encode(3, &mut reply).expect("publish");
    parent.send(&reply, Deadline::after(clock.now(), STUB_BOUND), &clock).expect("write code");
    exited(child, 42, &clock);
    let mut inbox = blaze_own::Vec::new_in(alloc);
    assert_eq!(parent.recv_message(&mut inbox, LONGEST_FRAME, Deadline::PASSED, &clock), Ok(Message::Closed));
}

#[test]
fn windows_served_rejects_bad_entry_and_lost_parent() {
    let clock = Monotonic::new();
    let (child, _channel) = launch("hosted");
    exited(child, 127, &clock);
    let (child, mut channel) = launch("c");
    need(&mut channel, &clock);
    let mut reply = blaze_own::Vec::new_in(blaze_own::Alloc::global());
    Down::Personality { slot: Slot(1) }.encode(1, &mut reply).expect("unsupported personality");
    channel.send(&reply, Deadline::after(clock.now(), STUB_BOUND), &clock).expect("send unsupported frame");
    exited(child, 127, &clock);
    let (child, mut channel) = launch("u");
    need(&mut channel, &clock);
    drop(channel);
    exited(child, 127, &clock);
}
