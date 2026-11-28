//! The collector of `Spawner::output` on a scripted child (its sans-IO core: known answers, a
//! refusal, a planted bug its oracle catches) and the spec's checks. The native driver needs a
//! real child, which the simulation does not offer (`Host::spawner` is missing there).

use blaze_own::{HostPath, OsStr, RootedPath, planted::Planted};

use super::{Collect, CollectPlant, Collector, Got, OutStream, OutputFault, OutputOpts, OutputSpec, Part, PartFault, Step};
use crate::procs::{Exit, Input};

/// A scripted child: the chunk sizes each stream has written (all already in its pipe), and
/// how many looks pass before it has ended. A pipe closes once its chunks are read and the
/// child has ended (and its group was killed, where it leads one).
struct Script {
    chunks: [&'static [usize]; 2],
    ends_at_look: u32,
}

/// What a run of a collector on a script came to: the bytes kept of each stream, the end, the
/// steps taken.
#[derive(Debug, PartialEq, Eq)]
struct Came {
    kept: [usize; 2],
    exit: Result<Exit, OutputFault>,
    steps: u32,
}

/// The collector driven over `script`, as `Spawner::collect` drives it over a real child.
fn run<P: Planted<CollectPlant>>(script: &Script, stdout: Collect, stderr: Collect, own_group: bool, plant: P) -> Came {
    let mut core = Collector::new(stdout, stderr, own_group, plant);
    let mut next = [0usize; 2];
    let mut looks = 0;
    let mut ended = false;
    let mut kept = [0usize; 2];
    for steps in 1..=1_000 {
        match core.next() {
            Step::Read(stream) => {
                let at = stream as usize;
                let got = match script.chunks[at].get(next[at]) {
                    Some(&len) => {
                        next[at] += 1;
                        Got::Bytes(len)
                    }
                    None if ended => Got::Closed,
                    None => Got::Nothing,
                };
                if let Err(fault) = core.read(stream, got) {
                    return Came { kept, exit: Err(fault), steps };
                }
                if let Got::Bytes(len) = got {
                    kept[at] += len;
                }
            }
            Step::Look => {
                looks += 1;
                ended = looks >= script.ends_at_look;
                core.ended(ended.then_some(Exit::Exited(0)));
            }
            Step::Wait => {
                ended = true;
                core.ended(Some(Exit::Exited(0)));
            }
            Step::KillGroup => core.killed(),
            Step::Done(exit) => return Came { kept, exit: Ok(exit), steps },
        }
    }
    panic!("the collector did not finish in 1000 steps")
}

const KEEP: Collect = Collect::Keep { most: 1 << 20 };

/// Both streams kept, the child ending at its second look: every byte of both is kept, then
/// its end. Prints the steps it took.
#[test]
fn both_streams_are_kept_whole_and_the_end_comes_after_both_close() {
    let script = Script { chunks: [&[3, 5, 7], &[2]], ends_at_look: 2 };
    let came = run(&script, KEEP, KEEP, true, CollectPlant::None);
    assert_eq!(came.kept, [15, 2]);
    assert_eq!(came.exit, Ok(Exit::Exited(0)));
    std::println!("collector: kept 15 and 2 bytes in {} steps", came.steps);
}

/// The first steps alternate the pipes and then look, in that order.
#[test]
fn the_turns_are_stdout_stderr_look() {
    let core = Collector::new(KEEP, KEEP, true, CollectPlant::None);
    assert_eq!(core.next(), Step::Read(OutStream::Stdout));
    let mut core = core;
    core.read(OutStream::Stdout, Got::Nothing).expect("nothing is no refusal");
    assert_eq!(core.next(), Step::Read(OutStream::Stderr));
    core.read(OutStream::Stderr, Got::Nothing).expect("nothing is no refusal");
    assert_eq!(core.next(), Step::Look);
    core.ended(Some(Exit::Exited(3)));
    // Ended with both pipes open, its own group: what it left is killed before more reads.
    assert_eq!(core.next(), Step::KillGroup);
}

/// No stream kept: nothing is read, the end is waited for.
#[test]
fn with_no_stream_kept_the_end_is_waited_for() {
    let mut core = Collector::new(Collect::Null, Collect::Inherit, false, CollectPlant::None);
    assert_eq!(core.next(), Step::Wait);
    core.ended(Some(Exit::Signaled(9)));
    assert_eq!(core.next(), Step::Done(Exit::Signaled(9)));
}

/// A stream past its most is refused, naming the stream and the most, never cut.
#[test]
fn a_stream_past_its_most_is_refused() {
    let script = Script { chunks: [&[], &[3, 3]], ends_at_look: 9 };
    let came = run(&script, Collect::Null, Collect::Keep { most: 5 }, true, CollectPlant::None);
    assert_eq!(came.exit, Err(OutputFault::TooMuch { stream: OutStream::Stderr, most: 5 }));
    assert_eq!(came.kept, [0, 3]);
}

/// The oracle: every byte the script wrote is kept, and a most is held exactly. Each plant
/// trips it; the code as it is holds it.
fn oracle<P: Planted<CollectPlant>>(plant: P) -> Result<(), &'static str> {
    // Ends at its first look, with bytes still in both pipes: they must still be read.
    let late = Script { chunks: [&[4, 4], &[1, 1, 1]], ends_at_look: 1 };
    let came = run(&late, KEEP, KEEP, true, plant);
    if came.kept != [8, 3] || came.exit != Ok(Exit::Exited(0)) {
        return Err("bytes written before the end were lost");
    }
    let exact = Script { chunks: [&[5, 1], &[]], ends_at_look: 1 };
    let came = run(&exact, Collect::Keep { most: 5 }, Collect::Null, false, plant);
    if came.exit != Err(OutputFault::TooMuch { stream: OutStream::Stdout, most: 5 }) {
        return Err("a stream passed its most");
    }
    Ok(())
}

#[test]
fn the_oracle_holds_and_catches_each_plant() {
    assert_eq!(oracle(CollectPlant::None), Ok(()));
    assert_eq!(oracle(blaze_own::planted::NoPlant), Ok(()));
    assert_eq!(oracle(CollectPlant::DoneAtExit), Err("bytes written before the end were lost"));
    assert_eq!(oracle(CollectPlant::MostOffByOne), Err("a stream passed its most"));
}

fn dir() -> &'static RootedPath {
    RootedPath::new(HostPath::from_text("/tmp")).ok().expect("rooted")
}

fn opts<'a>(args: &'a [&'a OsStr], env: &'a [(&'a OsStr, &'a OsStr)]) -> OutputOpts<'a> {
    OutputOpts {
        program: HostPath::from_text("/bin/echo"),
        args,
        env,
        dir: dir(),
        stdin: Input::Null,
        stdout: KEEP,
        stderr: Collect::Null,
        ..
    }
}

/// A spec of plain parts is made; its program is the one given.
#[test]
fn a_plain_spec_is_made() {
    let args = [OsStr::from_text("hi"), OsStr::from_bytes(&[0xff, b'x'])];
    let env = [(OsStr::from_text("PATH"), OsStr::from_text("/bin"))];
    let spec = OutputSpec::new(opts(&args, &env)).expect("a plain spec");
    assert_eq!(spec.program().as_bytes(), b"/bin/echo");
}

/// Each refusal names its part.
#[test]
fn a_spec_refuses_a_nul_an_equals_and_an_empty_name() {
    let nul = [OsStr::from_text("ok"), OsStr::from_bytes(b"a\0b")];
    let refused = OutputSpec::new(opts(&nul, &[])).err().expect("a NUL refused");
    assert_eq!(refused.fault, OutputFault::Part { part: Part::Arg(1), why: PartFault::Nul });

    let equals = [(OsStr::from_text("A=B"), OsStr::from_text("c"))];
    let refused = OutputSpec::new(opts(&[], &equals)).err().expect("an `=` refused");
    assert_eq!(refused.fault, OutputFault::Part { part: Part::EnvName(0), why: PartFault::Equals });

    let empty = [(OsStr::from_text("A"), OsStr::from_text("1")), (OsStr::from_text(""), OsStr::from_text("2"))];
    let refused = OutputSpec::new(opts(&[], &empty)).err().expect("an empty name refused");
    assert_eq!(refused.fault, OutputFault::Part { part: Part::EnvName(1), why: PartFault::Empty });
}

/// A part that is not UTF-8 is refused at the run, naming where it stops being text.
#[test]
fn a_part_not_text_is_named() {
    let got = super::text(OsStr::from_bytes(&[b'a', 0xff]), Part::Arg(0));
    assert_eq!(got, Err(OutputFault::Part { part: Part::Arg(0), why: PartFault::NotText { valid_up_to: 1 } }));
}
