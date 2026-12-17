//! Spawn record, guest memory and Linux ABI invariants.

use core::fmt::Write as _;

use blaze_ids::ContentId;
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith};
use blaze_sim::{Config, Tape, check};

use crate::guarded::{GuardedString, GuardedVec};
use crate::{
    Executor, Files, Input, MACHINE_V1, Machine, Malformed, NoSandbox, Off, Personality, RequestError, Seen,
    SpawnAnswer, SpawnRefused, SpawnRequest, Status, Tool, Written, fixed_env,
};

fn g() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// Construct fields for the public records shared with the proc-macro executor.
pub(super) fn s(text: &str) -> String {
    with alloc = g() { String::from_str(text) }
}

fn named(prefix: &str, n: u32) -> String {
    let mut name = GuardedString::from_str_in(prefix, g());
    write!(name, "{n}").expect("blaze-spawn tests: writing a number into a String does not fail");
    s(name.as_str())
}

fn id(n: u64) -> ContentId {
    ContentId::of("blaze-spawn test", &n.to_le_bytes())
}

fn tool(name: &str) -> Tool {
    let mut guest_path = s("/t/");
    with alloc = g() { guest_path.push_str(name) }
    let len = u64::try_from(name.len()).expect("tool name length fits in u64");
    Tool { name: s(name), digest: id(len).0, guest_path }
}

pub(super) fn list<T>(items: impl IntoIterator<Item = T>) -> Vec<T> {
    with alloc = g() {
        let mut out = Vec::new();
        out.extend_from_iter(items);
        out
    }
}

/// The 13 fields in declared order, as `base` changes them.
const FIELDS: [&str; 13] = [
    "step",
    "personality",
    "machine",
    "userland",
    "program",
    "tools",
    "args",
    "env",
    "cwd",
    "stdin",
    "reads",
    "writes",
    "present",
];

/// One fixed request (a `perl` run), with field `change` (an index into `FIELDS`) given another
/// value.
fn base(change: Option<usize>) -> SpawnRequest {
    let c = |field: usize| change == Some(field);
    with alloc = g() {
        SpawnRequest::new(
            id(if c(0) { 1 } else { 0 }),
            if c(1) { Personality::Linux } else { Personality::Xnu },
            if c(2) { Machine { cpus: 2, ..MACHINE_V1 } } else { MACHINE_V1 },
            id(if c(3) { 11 } else { 10 }),
            tool(if c(4) { "cc" } else { "perl" }),
            list([tool(if c(5) { "make" } else { "sh" })]),
            list([s(if c(6) { "-x" } else { "-e" })]),
            list([(s("CC"), s(if c(7) { "clang" } else { "cc" }))]),
            s(if c(8) { "/w/sub" } else { "/w" }),
            list(if c(9) { *b"b" } else { *b"a" }),
            list([Input::File { path: s("/r/a"), digest: id(if c(10) { 2 } else { 1 }) }]),
            list([s(if c(11) { "/out" } else { "/w" })]),
            list([(s("/w/a"), id(if c(12) { 4 } else { 3 }))]),
        )
    }
    .expect("blaze-spawn tests: the base request is well formed")
}

/// A request around `env` and `writes`, every other field fixed.
fn request_with(
    #[blaze::consumes] env: Vec<(String, String)>,
    #[blaze::consumes] writes: Vec<String>,
) -> Result<SpawnRequest, RequestError> {
    with alloc = g() {
        SpawnRequest::new(
            id(0),
            Personality::Xnu,
            MACHINE_V1,
            id(10),
            tool("perl"),
            list([tool("sh"), tool("cc")]),
            list([s("-e")]),
            env,
            s("/w"),
            list([]),
            list([]),
            writes,
            list([]),
        )
    }
}

/// A short text, non-ASCII and the separators among its letters.
fn draw_text(tape: &Tape) -> String {
    const LETTERS: [char; 7] = ['a', 'z', '=', ' ', '/', 'é', '\u{1F600}'];
    let mut text = s("");
    for _ in 0..tape.int_in(0u32..=6, "text length") {
        with alloc = g() { text.push(LETTERS[tape.index(LETTERS.len(), "letter")]) }
    }
    text
}

/// A drawn environment: unique names, any values, in a drawn order.
fn draw_env(tape: &Tape) -> Vec<(String, String)> {
    let mut env = list((0..tape.int_in(0u32..=6, "env length")).map(|n| (named("V", n), draw_text(tape))));
    if tape.coin("restate TZ") {
        with alloc = g() { env.push((s("TZ"), s("UTC0"))) }
    }
    tape.shuffle(&mut env, "env order");
    env
}

/// A drawn request: every list unique by its key and in a drawn order.
fn draw_request(tape: &Tape) -> SpawnRequest {
    let mut tools = list((0..tape.int_in(0u32..=4, "tools")).map(|n| {
        let name = named("t", n);
        let entry = tool(&name);
        name.drop_with(g());
        entry
    }));
    tape.shuffle(&mut tools, "tools order");
    let args = list((0..tape.int_in(0u32..=4, "args")).map(|_| draw_text(tape)));
    let mut stdin = list(core::iter::repeat_n(0u8, tape.int_in(0usize..=16, "stdin length")));
    tape.fill(&mut stdin, "stdin");
    let mut reads = list((0..tape.int_in(0u32..=4, "reads")).map(|n| {
        let (path, digest) = (named("/r/", n), id(tape.int::<u64>("read digest")));
        if tape.coin("tree") { Input::Tree { path, digest } } else { Input::File { path, digest } }
    }));
    tape.shuffle(&mut reads, "reads order");
    let mut writes = list((0..tape.int_in(0u32..=3, "writes")).map(|n| named("/w/", n)));
    tape.shuffle(&mut writes, "writes order");
    let mut present = list((0..tape.int_in(0u32..=3, "present")).map(|n| {
        (named("/w/p", n), id(tape.int::<u64>("present digest")))
    }));
    tape.shuffle(&mut present, "present order");
    with alloc = g() {
        SpawnRequest::new(
            id(tape.int::<u64>("step")),
            if tape.coin("linux") { Personality::Linux } else { Personality::Xnu },
            Machine { cpus: tape.int_in(1u16..=64, "cpus"), page: 16384, memory: tape.int::<u64>("memory").max(16384) },
            id(tape.int::<u64>("userland")),
            tool("perl"),
            tools,
            args,
            draw_env(tape),
            s("/w"),
            stdin,
            reads,
            writes,
            present,
        )
    }
    .expect("blaze-spawn tests: a drawn request is well formed")
}

fn encoded_request(request: &SpawnRequest) -> GuardedVec<'static, u8> {
    let mut out = GuardedVec::new_in(g());
    request.encode(&mut out).expect("encode request");
    out
}

fn encoded_answer(answer: &SpawnAnswer) -> Vec<u8> {
    let mut out = Vec::new();
    with alloc = g() { answer.encode(&mut out) }
    out
}

/// Prints `test tests::a_request_round_trips ... ok`. Any request through `new`, `encode`,
/// `decode`, `encode` gives equal bytes and an equal request; a decode that drops or reorders a
/// field fails it.
#[test]
fn a_request_round_trips() {
    check(Config::cases(64), |tape| {
        let request = draw_request(tape);
        let first = encoded_request(&request);
        assert_eq!(request.key(g()), ContentId::of("blaze v2 spawn request 1", first.as_slice()));
        let decoded = with alloc = g() { SpawnRequest::decode(first.as_slice()) }.expect("blaze-spawn: a canonical request decodes");
        assert_eq!(decoded, request, "the decoded request is the request");
        assert_eq!(encoded_request(&decoded), first, "the decoded request encodes to the same bytes");
        decoded.drop_with(g());
        request.drop_with(g());
    });
}

#[test]
fn guest_machine_needs_a_cpu_and_at_least_one_power_of_two_page() {
    let mut request = base(None);
    request.machine.memory = u64::from(request.machine.page);
    let decoded = with alloc = g() { SpawnRequest::decode(encoded_request(&request).as_slice()) }
        .expect("a guest with one page has valid geometry");
    assert_eq!(decoded.machine, request.machine);
    decoded.drop_with(g());

    for machine in [
        Machine { cpus: 0, ..MACHINE_V1 },
        Machine { page: 0, ..MACHINE_V1 },
        Machine { page: 4095, ..MACHINE_V1 },
        Machine { memory: 16383, ..MACHINE_V1 },
    ] {
        request.machine = machine;
        let err = with alloc = g() { SpawnRequest::decode(encoded_request(&request).as_slice()) }
            .expect_err("invalid geometry must be refused");
        assert_eq!(err, Malformed::NotCanonical { field: "machine" });
    }
    request.drop_with(g());
}

#[test]
fn exec_strings_preserve_guest_argument_and_environment_boundaries() {
    for (name, value) in [("", "x"), ("A=B", "x"), ("A\0B", "x"), ("A", "x\0y")] {
        let invalid = request_with(list([(s(name), s(value))]), list([]))
            .expect_err("the constructor must reject ambiguous environment entries");
        assert!(matches!(&invalid, RequestError::Path { what: "env", .. }));
        invalid.drop_with(g());

        let mut request = request_with(list([]), list([])).expect("fixed environment");
        with alloc = g() { request.env.insert_shift(0, (s(name), s(value))) }
        let err = with alloc = g() { SpawnRequest::decode(encoded_request(&request).as_slice()) }
            .expect_err("ambiguous environment entry");
        assert_eq!(err, Malformed::NotCanonical { field: "env" });
        request.drop_with(g());
    }

    let mut request = base(None);
    with alloc = g() { request.args.push(s("x\0y")) }
    let err = with alloc = g() { SpawnRequest::decode(encoded_request(&request).as_slice()) }
        .expect_err("an argument cannot contain an interior NUL");
    assert_eq!(err, Malformed::NotCanonical { field: "args" });
    request.drop_with(g());
}

/// The first field whose change leaves `key` unchanged, or `None` when every field moves it.
fn missed(key: impl Fn(&mut SpawnRequest) -> ContentId) -> Option<&'static str> {
    let key_of = |change| {
        let mut request = base(change);
        let digest = key(&mut request);
        request.drop_with(g());
        digest
    };
    let of_base = key_of(None);
    (0..FIELDS.len()).find(|&field| key_of(Some(field)) == of_base).map(|field| FIELDS[field])
}

/// Prints `test tests::the_key_covers_every_field ... ok`. Each of the 13 fields changed alone
/// gives another key (rule 21: a key covers every input). The control: a key function written
/// here that skips `stdin` is caught, naming `stdin`.
#[test]
fn the_key_covers_every_field() {
    assert_eq!(missed(the_key), None, "every field is in the key");
    assert_eq!(missed(planted_key_without_stdin), Some("stdin"), "the planted key that skips stdin is caught");
}

fn the_key(request: &mut SpawnRequest) -> ContentId {
    request.key(g())
}

/// PLANTED: a key function that skips `stdin`.
fn planted_key_without_stdin(request: &mut SpawnRequest) -> ContentId {
    request.stdin.clear();
    request.key(g())
}

/// Prints `test tests::env_order_does_not_change_the_key ... ok`. An environment given in any
/// order is one request with one key (rule 25: no key holds the caller's order).
#[test]
fn env_order_does_not_change_the_key() {
    check(Config::cases(64), |tape| {
        let env = draw_env(tape);
        let mut shuffled = list(env.iter().map(|(name, value)| (s(name), s(value))));
        tape.shuffle(&mut shuffled, "shuffled env");
        let one = request_with(env, list([])).expect("blaze-spawn: a drawn env is well formed");
        let other = request_with(shuffled, list([])).expect("blaze-spawn: a drawn env is well formed");
        assert_eq!(one.key(g()), other.key(g()), "a shuffled env gives one key");
        one.drop_with(g());
        other.drop_with(g());
    });
}

/// Prints `test tests::fixed_env_is_always_there ... ok`. A request made with no environment
/// holds `LANG=C`, `LC_ALL=C`, `SOURCE_DATE_EPOCH=0` and `TZ=UTC0` (READINESS.md 1d); restating
/// one is allowed; `TZ=Europe/Berlin` is refused as `FixedEnv`.
#[test]
fn fixed_env_is_always_there() {
    let request = request_with(list([]), list([])).expect("blaze-spawn: an empty env is well formed");
    let held = request.env.iter().map(|(name, value)| (name.as_str(), value.as_str()));
    assert!(held.eq(fixed_env()), "an empty env holds the four fixed entries, sorted");
    request.drop_with(g());
    request_with(list([(s("TZ"), s("UTC0"))]), list([]))
        .expect("restating TZ=UTC0 is allowed")
        .drop_with(g());
    let berlin = request_with(list([(s("TZ"), s("Europe/Berlin"))]), list([])).expect_err("TZ is fixed");
    assert!(matches!(&berlin, RequestError::FixedEnv { name: "TZ" }), "another time zone is refused");
    berlin.drop_with(g());
}

/// Prints `test tests::an_unsorted_record_is_refused ... ok`. A record whose writable folders or
/// environment are out of order is refused, naming the field: a record is canonical or refused.
#[test]
fn an_unsorted_record_is_refused() {
    let request = request_with(list([]), list([s("/b"), s("/a")])).expect("blaze-spawn: two folders");
    let canonical = with alloc = g() { SpawnRequest::decode(encoded_request(&request).as_slice()) };
    let mut writes_swapped = canonical.expect("the canonical record decodes");
    writes_swapped.writes.swap(0, 1);
    let unsorted = with alloc = g() { SpawnRequest::decode(encoded_request(&writes_swapped).as_slice()) }.expect_err("writes order");
    assert_eq!(unsorted, Malformed::Unsorted { field: "writes" });

    writes_swapped.drop_with(g());
    let mut env_reversed = request;
    env_reversed.env.reverse();
    let unsorted = with alloc = g() { SpawnRequest::decode(encoded_request(&env_reversed).as_slice()) }.expect_err("env order");
    assert_eq!(unsorted, Malformed::Unsorted { field: "env" });
    env_reversed.drop_with(g());
}

/// A model executor: replays one recorded answer for any request (rule 78's other strategy).
struct Scripted<'b> {
    answer: &'b [u8],
}

impl Executor for Scripted<'_> {
    fn name(&self) -> &'static str {
        "scripted"
    }

    fn answer(
        &self,
        _request: &SpawnRequest,
        _files: &dyn Files,
    ) -> Result<SpawnAnswer, SpawnRefused> using alloc: Alloc<'_> {
        let decoded = SpawnAnswer::decode(self.answer);
        match decoded {
            Ok(answer) => Ok(answer),
            Err(malformed) => {
                let mut what = GuardedString::from_str("its recorded answer is malformed: ");
                write!(what, "{malformed}").expect("blaze-spawn tests: writing into a String does not fail");
                Err(SpawnRefused::Refused { program: String::from_str("scripted"), what: String::from_str(what.as_str()) })
            }
        }
    }
}

/// The bytes of no file.
struct NoFiles;

impl Files for NoFiles {
    fn bytes(&self, _path: &str) -> Option<&[u8]> {
        None
    }
}

/// Prints `test tests::an_answer_round_trips_and_its_digest_ignores_order ... ok`. An answer made
/// from shuffled lists (and a repeated read-list row) has the digest of the one made in order;
/// it round-trips through its encoding, and through the scripted executor.
#[test]
fn an_answer_round_trips_and_its_digest_ignores_order() {
    check(Config::cases(64), |tape| {
        let written = list((0..tape.int_in(0u32..=4, "written")).map(|n| {
            let bytes = if tape.coin("removed") {
                None
            } else {
                let mut bytes = list(core::iter::repeat_n(0u8, tape.int_in(0usize..=8, "file length")));
                tape.fill(&mut bytes, "file bytes");
                Some(bytes)
            };
            Written { path: named("/w/", n), bytes }
        }));
        let mut seen = list((0..tape.int_in(0u32..=4, "seen")).map(|n| {
            let path = named("/r/", n / 2);
            match tape.index(3, "kind") {
                0 => Seen::Read { path, digest: id(u64::from(n / 2)) },
                1 => Seen::Miss { path },
                _ => Seen::List { path, digest: id(100 + u64::from(n / 2)) },
            }
        }));
        if let Some(row) = seen.first() {
            with alloc = g() {
                let copy = row.with_path(String::from_str(row.path()));
                seen.push(copy);
            }
        }
        let status = if tape.coin("signal") { Status::Signal(tape.int("signal")) } else { Status::Code(tape.int("code")) };

        let mut written_shuffled = list(written.iter().map(|file| Written {
            path: s(&file.path),
            bytes: file.bytes.as_ref().map(|bytes| with alloc = g() { bytes.clone_in() }),
        }));
        tape.shuffle(&mut written_shuffled, "written order");
        let mut seen_shuffled = list(seen.iter().map(|row| with alloc = g() { row.with_path(String::from_str(row.path())) }));
        tape.shuffle(&mut seen_shuffled, "seen order");
        // Two rows of one path and kind with different digests are refused; the drawn rows can
        // hold such a pair, and then both orders must refuse it alike.
        let ordered = with alloc = g() { SpawnAnswer::new(status, list(*b"out"), list(*b"err"), written, seen) };
        let shuffled = with alloc = g() {
            SpawnAnswer::new(status, list(*b"out"), list(*b"err"), written_shuffled, seen_shuffled)
        };
        let (ordered, shuffled) = match (ordered, shuffled) {
            (Ok(ordered), Ok(shuffled)) => (ordered, shuffled),
            (Err(one), Err(other)) => {
                one.drop_with(g());
                other.drop_with(g());
                return;
            }
            (one, other) => panic!("one order refused and the other did not: {one:?} / {other:?}"),
        };
        assert_eq!(ordered, shuffled, "the answer does not hold its lists' order");
        assert_eq!(ordered.digest(g()), shuffled.digest(g()), "the digest does not hold its lists' order");

        let bytes = encoded_answer(&ordered);
        assert_eq!(ordered.digest(g()), ContentId::of("blaze v2 spawn answer 1", &bytes));
        let decoded = with alloc = g() { SpawnAnswer::decode(&bytes) }.expect("blaze-spawn: a canonical answer decodes");
        assert_eq!(decoded, ordered, "the decoded answer is the answer");
        let encoded = encoded_answer(&decoded);
        assert_eq!(encoded, bytes, "the decoded answer encodes to the same bytes");
        encoded.drop_with(g());
        decoded.drop_with(g());

        let scripted = Scripted { answer: &bytes };
        let request = base(None);
        let replayed = with alloc = g() { scripted.answer(&request, &NoFiles) }.expect("blaze-spawn: the scripted executor answers");
        assert_eq!(replayed.digest(g()), ordered.digest(g()), "the scripted executor gives the recorded answer");
        replayed.drop_with(g());
        request.drop_with(g());
        bytes.drop_with(g());
        ordered.drop_with(g());
        shuffled.drop_with(g());
    });
}

/// Prints `test tests::off_refuses_naming_the_program ... ok`. With no sandbox, a `perl` spawn is
/// refused by name, saying why (D94), and is never run natively (rule 3).
#[test]
fn off_refuses_naming_the_program() {
    let off = Off { why: NoSandbox::OwnerHasNotAllowed };
    let request = base(None);
    let result = with alloc = g() { off.answer(&request, &NoFiles) };
    request.drop_with(g());
    let refused = match result {
        Ok(answer) => panic!("blaze-spawn: `Off` answered a spawn: {answer:?}"),
        Err(refused) => refused,
    };
    assert!(
        matches!(&refused, SpawnRefused::NoSandbox { program, why: NoSandbox::OwnerHasNotAllowed } if program.as_str() == "perl"),
        "the refusal is NoSandbox for perl: {refused:?}"
    );
    let mut text = GuardedString::new_in(g());
    write!(text, "{refused}").expect("blaze-spawn tests: writing into a String does not fail");
    assert!(text.as_str().starts_with("perl"), "the refusal names the program first: {text}");
    assert!(text.as_str().contains("D94"), "the refusal says why: {text}");
    refused.drop_with(g());
}

#[test]
fn clone_args_zero_extends_partial_fields_and_refuses_unknown_data() {
    use crate::linux_abi::LinuxCloneArgs;

    let mut bytes = [0u8; 89];
    bytes[64] = 1;
    let partial = LinuxCloneArgs::from_le_bytes(&bytes[..65]).expect("partial set_tid");
    assert_eq!(partial.set_tid, 1);
    assert_eq!(LinuxCloneArgs::from_le_bytes(&bytes), Some(partial));
    bytes[88] = 1;
    assert_eq!(LinuxCloneArgs::from_le_bytes(&bytes), None);
}

#[test]
fn statx_splits_device_numbers_and_leaves_birth_time_unset() {
    use crate::linux_abi::LinuxStat;

    let stat = LinuxStat {
        st_dev: 0x1234,
        st_rdev: 0x0010_5678,
        st_ctime: 42,
        ..LinuxStat::default()
    };
    let bytes = stat.to_statx_le_bytes();
    assert_eq!(&bytes[80..96], &[0u8; 16]);
    assert_eq!(&bytes[128..132], &0x56u32.to_le_bytes());
    assert_eq!(&bytes[132..136], &0x178u32.to_le_bytes());
    assert_eq!(&bytes[136..140], &0x12u32.to_le_bytes());
    assert_eq!(&bytes[140..144], &0x34u32.to_le_bytes());
}

#[test]
fn empty_writes_and_refused_renames_preserve_files() {
    use crate::linux_abi::EROFS;
    use crate::linux_vm::CowVfs;

    let mut fs = CowVfs::new(g());
    fs.seed_base_file("/tmp/src", b"source", 0o644, false);
    fs.seed_base_file("/tmp/dst", b"original", 0o444, true);
    assert_eq!(fs.pwrite_file("/tmp/src", usize::MAX, &[], 10), Ok(0));
    assert_eq!(fs.rename("/tmp/src", "/tmp/dst", 20), Err(EROFS));
    let src = fs.lookup_raw("/tmp/src").expect("source preserved");
    assert_eq!(src.mtime_ns, 0);
    assert_eq!(src.bytes.as_slice(), b"source");
    assert_eq!(fs.lookup_raw("/tmp/dst").expect("destination preserved").bytes.as_slice(), b"original");
}

#[test]
fn intermediate_symlink_is_resolved_before_parent_component() {
    use crate::linux_vm::CowVfs;

    let mut fs = CowVfs::new(g());
    fs.seed_base_dir("/bin/dir", true);
    fs.seed_base_file("/bin/tool", b"tool", 0o555, true);
    fs.seed_base_symlink("/tmp/link", "/bin/dir");
    let path = fs.resolve_path("/", "/tmp/link/../tool", false).expect("resolve intermediate link");
    assert_eq!(path.as_str(), "/bin/tool");
}

#[test]
fn refused_page_allocation_and_cow_keep_the_live_snapshot() {
    use crate::elf64::LINUX_PAGE_SIZE;
    use crate::linux_abi::{ENOMEM, MAP_FIXED, MAP_PRIVATE, PROT_READ, PROT_WRITE};
    use crate::linux_vm::GuestAddressSpace;

    let failures = blaze_own::testing::FailAt::never(blaze_own::testing::Counting::new(g()));
    let erased = blaze_own::Erased::new(&failures);
    {
        let mut vm = GuestAddressSpace::new(erased.handle());
        let page = LINUX_PAGE_SIZE;
        vm.map_region(page, page, PROT_READ | PROT_WRITE, MAP_FIXED | MAP_PRIVATE, "data")
            .expect("map page");
        failures.fail_at(failures.seen());
        assert_eq!(vm.write_u32(page, 7), Err(ENOMEM));
        assert_eq!(vm.resident_pages(), 0);
        vm.write_u32(page, 7).expect("seed frame");
        let snapshot = vm.clone();
        failures.fail_at(failures.seen());
        assert_eq!(vm.write_u32(page, 8), Err(ENOMEM));
        assert_eq!(vm.read_u32(page), Ok(7));
        assert_eq!(vm.cow_splits, 0);
        vm.write_u32(page, 9).expect("retry COW");
        assert_eq!(vm.cow_splits, 1);
        assert_eq!(vm.read_u32(page), Ok(9));
        assert_eq!(snapshot.read_u32(page), Ok(7));
    }
    failures.inner().assert_empty();
}

#[test]
fn failed_cross_page_write_preserves_the_first_page() {
    use crate::elf64::LINUX_PAGE_SIZE;
    use crate::linux_abi::{EFAULT, ENOMEM, MAP_FIXED, MAP_PRIVATE, PROT_READ, PROT_WRITE};
    use crate::linux_vm::GuestAddressSpace;

    let mut vm = GuestAddressSpace::new(g());
    let page = LINUX_PAGE_SIZE;
    let prot = PROT_READ | PROT_WRITE;
    let flags = MAP_PRIVATE | MAP_FIXED | crate::linux_abi::MAP_DENYWRITE | crate::linux_abi::MAP_EXECUTABLE;
    vm.map_region(page, page, prot, flags, "first").expect("map first page");
    let last = 2 * page - 1;
    vm.write_bytes(last, &[7], true).expect("seed last byte");
    assert_eq!(vm.write_bytes(last, &[8, 9], true), Err(EFAULT));
    vm.map_region(2 * page, page, prot, flags, "second").expect("map second page");
    vm.max_resident_pages = 1;
    assert_eq!(vm.write_bytes(last, &[8, 9], true), Err(ENOMEM));
    let mut bytes = [0u8; 2];
    vm.read_bytes(last, &mut bytes).expect("read across both pages");
    assert_eq!(bytes, [7, 0]);
}

#[test]
fn elf_loader_checks_entry_extent_and_load_alignment() {
    use crate::elf64::{EM_AARCH64, ET_EXEC, ElfError, LINUX_PAGE_SIZE, PF_R, PF_X, PT_LOAD, load_elf64};

    // One RX segment contains both headers and a single AArch64 instruction.
    let base = 0x400000u64;
    let mut elf = [0u8; 124];
    elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
    elf[18..20].copy_from_slice(&EM_AARCH64.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&(base + 120).to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&1u16.to_le_bytes());
    elf[64..68].copy_from_slice(&PT_LOAD.to_le_bytes());
    elf[68..72].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
    elf[80..88].copy_from_slice(&base.to_le_bytes());
    elf[96..104].copy_from_slice(&124u64.to_le_bytes());
    elf[104..112].copy_from_slice(&124u64.to_le_bytes());
    elf[112..120].copy_from_slice(&LINUX_PAGE_SIZE.to_le_bytes());
    elf[120..124].copy_from_slice(&0xd503201fu32.to_le_bytes());
    let image = with alloc = g() { load_elf64(&elf, 0, LINUX_PAGE_SIZE) }.expect("minimal ELF");
    assert_eq!(image.phdr_va, base + 64);
    assert_eq!(image.entry_va, base + 120);

    for (offset, value, error) in [
        (24usize, u64::MAX - 3, ElfError::AddressOverflow),
        (104, u64::MAX, ElfError::AddressOverflow),
        (112, 3, ElfError::BadPhdrTable),
    ] {
        let mut invalid = elf;
        invalid[offset..offset + 8].copy_from_slice(&value.to_le_bytes());
        let result = with alloc = g() { load_elf64(&invalid, 0, LINUX_PAGE_SIZE) };
        assert_eq!(result.expect_err("invalid ELF"), error);
    }
}

#[test]
fn initial_stack_refuses_embedded_nuls_and_underflow() {
    use crate::elf64::{
        DEFAULT_USER_STACK_TOP, InitialStackParams, LINUX_PAGE_SIZE, build_initial_stack,
    };

    let mut params = InitialStackParams {
        stack_top: DEFAULT_USER_STACK_TOP,
        page_size: LINUX_PAGE_SIZE,
        phdr_va: 0x400040,
        phent: 56,
        phnum: 1,
        entry_va: 0x400100,
        interp_base: 0,
        uid: 1000,
        gid: 1000,
        random_bytes: [7; 16],
        exec_path: "/bin/tool",
        argv: &["tool", "arg"],
        envp: &["LANG=C"],
    };
    let (sp, bytes) = with alloc = g() { build_initial_stack(&params) }.expect("valid stack");
    let bytes = bytes.as_slice();
    assert_eq!(sp & 15, 0);
    assert_eq!(params.stack_top - sp, u64::try_from(bytes.len()).expect("stack length fits"));
    assert_eq!(&bytes[..8], &2u64.to_le_bytes());
    assert_eq!(&bytes[24..32], &[0u8; 8]);
    assert_eq!(&bytes[40..48], &[0u8; 8]);

    params.argv = &["tool", "arg\0extra"];
    let embedded_nul = with alloc = g() { build_initial_stack(&params) };
    assert!(embedded_nul.is_err());
    let arg = core::str::from_utf8(&[b'x'; 512]).expect("ASCII argument");
    let oversized = [arg; 512];
    params.argv = &oversized;
    let too_large = with alloc = g() { build_initial_stack(&params) };
    assert!(too_large.is_err());
    params.argv = &["tool", "arg"];
    params.stack_top = 16;
    let underflow = with alloc = g() { build_initial_stack(&params) };
    assert!(underflow.is_err());
}
