//! Tests of c_tasks.rs: a script's deferred C requests run as object and archive tasks.
//!
//! The compiler is a fake ([`Fake`]): an object is bytes derived from what it is given (its
//! cooked argv, the source's text and each file the source says it reads), so a key that
//! misses an input shows as an object that should have changed and did not. The store is
//! written once per key (other bytes at a held key are refused, as blaze-cli's), the file
//! area is in memory, and today's files are a list ([`World`]).
//!
//! (a) three requests and an `ar`: a `run` runs 3 objects and 1 archive, a `check` between
//!     runs nothing and leaves the script's record as it was, a second `run` runs 0;
//! (b) one source edited: 1 object and the archive; a header edited: the objects that read it;
//! (c) control: the compiler's identity changed: all 3 objects again;
//! (d) a failing compile is one error naming the crate and the source; another crate's tasks
//!     are run and recorded;
//! (e) two checkouts at different host folders give equal archive bytes; control: a compiler
//!     that lets the host folder into its output makes them differ.

use crate::tests::Required;
use blaze_ids::ContentId;
use blaze_own::Alloc;
use crate::guarded::{GuardedString, GuardedVec, Scratch, guard};

use crate::c_tasks::{
    Area, CCompiler, CStore, CompilerKind, Compile, Compiled, FactError, FileRef, GuestRoots, PlanError, Refused, RequestWhy, StoreFailed, TaskError, Today, Todays, Toolchain, plan,
    run_crate, script_demand, write_archive,
};
use crate::instr::SearchKind;
use crate::outputs::{CRequest, CState, Outputs, OutputsRef, Snap, snap_digest};

const OUT: &str = "/target/debug/build/foo-1/out";

fn roots() -> GuestRoots<'static> {
    GuestRoots { package: "/package", out: OUT, builds: "/target/debug/build", deps: "/deps", sysroot: "/sdk" }
}

pub(crate) fn request<'a>(argv: &[&str], state: u32) -> CRequest<'a> using alloc: Alloc<'a> {
    let len = argv.iter().map(|arg| arg.len()).sum::<usize>() + argv.len().saturating_sub(1);
    let mut out = GuardedString::with_capacity(len);
    for (at, arg) in argv.iter().enumerate() {
        if at > 0 {
            out.push('\0');
        }
        out.push_str(arg);
    }
    CRequest { argv: out, state }
}

/// The flag check's source as the script wrote it into `OUT_DIR`.
const FLAG_CHECK_C: &str = "int main(void) { return 0; }\n";

/// A script's record as `check` leaves it: cc-rs's probes, a flag check (an assumption: no
/// `ar` names its object), three compiles, an `ar cq` and an `ar s`; `static=foo` in `OUT_DIR`.
fn script_record(alloc: Alloc<'_>) -> GuardedVec<'_, u8> {
    let mut outputs = Outputs::new_in(OUT, alloc);
    let o = |name: &str| with alloc = alloc {
        let mut path = guard(blaze_own::cap::String::from_str(OUT), alloc);
        path.0.push('/');
        path.0.push_str(name);
        path
    };
    let (detect, check, check_c) = (o("detect_compiler_family.c"), o("flag_check"), o("flag_check.c"));
    let (a, b, c, lib) = (o("a.o"), o("b.o"), o("c.o"), o("libfoo.a"));
    let (detect, check, check_c) = (detect.0.as_str(), check.0.as_str(), check_c.0.as_str());
    let (a, b, c, lib) = (a.0.as_str(), b.0.as_str(), c.0.as_str(), lib.0.as_str());
    let requests: [&[&str]; 7] = [
        &["cc", "-E", detect],
        &["cc", "-Wno-unused-command-line-argument", "-Wlogical-op", "-o", check, "-c", check_c],
        &["cc", "-O2", "-I", "/package/include", "-fPIC", "-o", a, "-c", "/package/src/a.c"],
        &["cc", "-O2", "-I", "/package/include", "-fPIC", "-o", b, "-c", "/package/src/b.c"],
        &["cc", "-O2", "-I", "/package/include", "-fPIC", "-o", c, "-c", "/package/src/c.S"],
        &["ar", "cqD", lib, a, b, c],
        &["ar", "sD", lib],
    ];
    for argv in requests {
        outputs.c_requests.push(with alloc = alloc { request(argv, 0) });
    }
    // The one `OUT_DIR` state the requests saw: the flag check's source, which the script then
    // removed (it is in no file of the record).
    let digest = snap_digest(FLAG_CHECK_C.as_bytes());
    outputs.hold_c_bytes(digest, FLAG_CHECK_C.as_bytes(), alloc);
    let mut entries = GuardedVec::new_in(alloc);
    entries.push((GuardedString::from_str_in("flag_check.c", alloc), Snap::Held(digest)));
    outputs.c_states.push(CState { entries });
    outputs.link_libs.push(GuardedString::from_str_in("static=foo", alloc));
    outputs.link_search.push((SearchKind::Native, GuardedString::from_str_in(OUT, alloc)));
    let mut bytes = GuardedVec::new_in(alloc);
    outputs.encode_into(&mut bytes);
    bytes
}

/// Today's files of one checkout: guest paths and their bytes; `host` is the folder the
/// checkout is at, which only a compiler that leaks it ([`Fake::leaks_host`]) could see.
struct World {
    host: &'static str,
    files: std::vec::Vec<(std::string::String, std::vec::Vec<u8>)>,
}

impl World {
    fn new(host: &'static str) -> World {
        let files = [
            ("/package/include/h.h", "int h(void);\n"),
            ("/package/include/g.h", "int g(void);\n"),
            ("/package/src/a.c", "read /package/include/h.h\nint a(void) { return 1; }\n"),
            ("/package/src/b.c", "read /package/include/g.h\nint b(void) { return 2; }\n"),
            ("/package/src/c.S", "ret\n"),
        ];
        let mut files: std::vec::Vec<(std::string::String, std::vec::Vec<u8>)> = files.iter().map(|(p, t)| (p.to_string(), t.as_bytes().to_vec())).collect();
        // The record's one `OUT_DIR` state, as a driver lays it.
        files.push((format!("{OUT}/flag_check.c"), FLAG_CHECK_C.as_bytes().to_vec()));
        World { host, files }
    }

    fn set(&mut self, path: &str, text: &str) {
        match self.files.iter_mut().find(|(p, _)| p == path) {
            Some((_, bytes)) => *bytes = text.as_bytes().to_vec(),
            None => self.files.push((path.to_string(), text.as_bytes().to_vec())),
        }
    }

    fn bytes(&self, path: &str) -> Option<&[u8]> {
        self.files.iter().find(|(p, _)| p == path).map(|(_, b)| b.as_slice())
    }
}

impl Today for World {
    fn file(&self, path: &str) -> Result<Option<[u8; 32]>, FactError> {
        Ok(self.bytes(path).map(|bytes| ContentId::of("c_tasks test file", bytes).0))
    }

    fn listing(&self, path: &str) -> Result<Option<[u8; 32]>, FactError> {
        let mut names: std::vec::Vec<&str> = self.files.iter().filter_map(|(p, _)| p.strip_prefix(path).filter(|rest| rest.starts_with('/'))).collect();
        if names.is_empty() {
            return Ok(None);
        }
        names.sort_unstable();
        Ok(Some(ContentId::of("c_tasks test listing", names.join("\n").as_bytes()).0))
    }
}

/// The record's one state is laid into the world itself.
impl Todays for World {
    fn of(&self, _state: u32) -> &dyn Today {
        self
    }
}

/// The fake compiler: the object is the cooked argv, the source's text and each read file's
/// text; a source holding `error` fails with clang's form of message.
struct Fake<'w> {
    world: &'w World,
    area: &'w core::cell::RefCell<Files>,
    ran: u32,
    /// Control of (e): the object holds the checkout's host folder (a compile with no prefix map).
    leaks_host: bool,
}

impl CCompiler for Fake<'_> {
    const KIND: CompilerKind = CompilerKind::ShelfClang;

    fn compile<'a>(&mut self, unit: &Compile<'_, '_>, alloc: Alloc<'a>) -> Result<Compiled<'a>, Refused<'a>> {
        self.ran += 1;
        let Some(source) = self.world.bytes(unit.source) else {
            return Err(Refused { words: GuardedString::from_str_in("the fake compiler found no source", alloc) });
        };
        let text = core::str::from_utf8(source).required("c_tasks test: sources are text");
        if text.contains("error") {
            let mut first_lines = GuardedString::from_str_in(unit.source, alloc);
            first_lines.push_str(":1:1: error: expected expression");
            return Ok(Compiled::Failed { status: 1, first_lines });
        }
        let mut object = std::vec::Vec::new();
        object.extend_from_slice(b"FAKEOBJ\n");
        if self.leaks_host {
            object.extend_from_slice(self.world.host.as_bytes());
        }
        for arg in unit.args.iter().chain([&unit.source, &unit.output]) {
            object.extend_from_slice(arg.as_bytes());
            object.push(0);
        }
        object.extend_from_slice(source);
        let mut reads = GuardedVec::new_in(alloc);
        reads.push(GuardedString::from_str_in(unit.source, alloc));
        for line in text.lines() {
            if let Some(path) = line.strip_prefix("read ") {
                object.extend_from_slice(self.world.bytes(path).required("c_tasks test: a read file is there"));
                reads.push(GuardedString::from_str_in(path, alloc));
            }
        }
        let file = self.area.borrow_mut().put(&object).map_err(|StoreFailed| Refused { words: GuardedString::from_str_in("the area refused", alloc) })?;
        Ok(Compiled::Made { object: file, reads })
    }
}

/// The file area: bytes by a digest standing in for sha256.
#[derive(Default)]
struct Files {
    held: std::vec::Vec<(FileRef, std::vec::Vec<u8>)>,
}

impl Files {
    fn put(&mut self, bytes: &[u8]) -> Result<FileRef, StoreFailed> {
        let file = FileRef { sha256: ContentId::of("c_tasks test area", bytes).0, len: crate::wire_len(bytes.len()) };
        if !self.held.iter().any(|(f, _)| *f == file) {
            self.held.push((file, bytes.to_vec()));
        }
        Ok(file)
    }

    fn bytes(&self, file: FileRef) -> Option<&[u8]> {
        self.held.iter().find(|(f, _)| *f == file).map(|(_, b)| b.as_slice())
    }
}

/// The area as the seam sees it (the fake compiler holds the same files).
struct AreaOf<'f>(&'f core::cell::RefCell<Files>);

impl Area for AreaOf<'_> {
    fn put(&mut self, bytes: &[u8]) -> Result<FileRef, StoreFailed> {
        self.0.borrow_mut().put(bytes)
    }

    fn read(&self, file: FileRef, into: &mut blaze_own::cap::Vec<u8>) -> Result<(), StoreFailed> using alloc: Alloc<'_> {
        into.clear();
        into.extend_from_slice(self.0.borrow().bytes(file).ok_or(StoreFailed)?);
        Ok(())
    }

    fn has(&self, file: FileRef) -> bool {
        self.0.borrow().bytes(file).is_some()
    }
}

/// The store: written once per key, equal bytes again left as they are, other bytes refused.
#[derive(Default)]
struct Store {
    held: std::vec::Vec<(ContentId, std::vec::Vec<u8>)>,
    gets: usize,
}

impl CStore for Store {
    fn get(&mut self, key: ContentId, into: &mut blaze_own::cap::Vec<u8>) -> Result<bool, StoreFailed> using alloc: Alloc<'_> {
        self.gets += 1;
        into.clear();
        match self.held.iter().find(|(k, _)| *k == key) {
            Some((_, bytes)) => {
                into.extend_from_slice(bytes);
                Ok(true)
            }
            None => Ok(false),
        }
    }

    fn put(&mut self, key: ContentId, bytes: &[u8]) -> Result<(), StoreFailed> {
        match self.held.iter().find(|(k, _)| *k == key) {
            Some((_, held)) if held == bytes => Ok(()),
            Some(_) => Err(StoreFailed),
            None => {
                self.held.push((key, bytes.to_vec()));
                Ok(())
            }
        }
    }
}

fn toolchain(compiler: u8) -> Toolchain<'static> {
    Toolchain { kind: CompilerKind::ShelfClang, compiler: [compiler; 32], sdk: b"26.1 25B78", target: "aarch64-apple-darwin" }
}

/// One `run`'s C tasks of crate `package` against `world`: (objects run, archives run, the
/// archive's bytes).
fn run(package: &str, record: &[u8], world: &World, files: &core::cell::RefCell<Files>, store: &mut Store, compiler: u8, leaks_host: bool) -> (u32, u32, std::vec::Vec<u8>) {
    let alloc = blaze_own::testing::heap().alloc();
    let outputs = OutputsRef::open(record).required("c_tasks test: the record opens");
    let demand = script_demand(&outputs, alloc);
    let demand: std::vec::Vec<&str> = demand.iter().map(|d| d.as_str()).collect();
    let mut fake = Fake { world, area: files, ran: 0, leaks_host };
    let ran = run_crate(package, &outputs, &roots(), &demand, &toolchain(compiler), &mut fake, world, &mut AreaOf(files), store, alloc).unwrap_or_else(|e| panic!("{package}: {e:?}"));
    assert_eq!(fake.ran, ran.objects_ran, "every miss compiled once, nothing else");
    assert_eq!(ran.made.len(), 1);
    assert_eq!(ran.made[0].name, "libfoo.a");
    let bytes = files.borrow().bytes(ran.made[0].file).required("c_tasks test: the archive is in the area").to_vec();
    (ran.objects_ran, ran.archives_ran, bytes)
}

#[test]
fn archive_demand_keeps_first_mentions_in_link_order() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut outputs = Outputs::new_in(OUT, alloc);
    for name in ["z", "static=a", "static=z", "static:+verbatim=liba.a", "m"] {
        outputs.link_libs.push(GuardedString::from_str_in(name, alloc));
    }
    outputs.link_search.push((SearchKind::Native, GuardedString::from_str_in(OUT, alloc)));
    let mut bytes = GuardedVec::new_in(alloc);
    outputs.encode_into(&mut bytes);
    let opened = OutputsRef::open(&bytes).required("opens");
    let demand = script_demand(&opened, alloc);
    assert!(demand.iter().map(|file| file.as_str()).eq(["libz.a", "liba.a", "libm.a"]));
}

#[test]
fn plan_counts_the_requests() {
    let alloc = blaze_own::testing::heap().alloc();
    let record = script_record(alloc);
    let outputs = OutputsRef::open(&record).required("opens");
    let plan = plan(&outputs, &roots(), &["libfoo.a"], alloc).required("plans");
    assert_eq!((plan.counts.requests, plan.counts.objects, plan.counts.archives, plan.counts.unused, plan.counts.assumed, plan.counts.probes), (7, 3, 1, 0, 1, 2));
    assert_eq!((plan.planned, plan.units.len()), (3, 4), "the archive's three objects, then the flag check");
    assert_eq!(plan.units[3].source, format!("{OUT}/flag_check.c"));
    // Nothing demanded: no archive's objects; the assumption is still the script's.
    let none = crate::c_tasks::plan(&outputs, &roots(), &[], alloc).required("plans");
    assert_eq!((none.counts.objects, none.counts.archives, none.counts.unused, none.counts.assumed), (0, 0, 3, 1));
}

#[test]
fn a_run_then_a_check_then_a_run() {
    let alloc = blaze_own::testing::heap().alloc();
    let record = script_record(alloc);
    let before = record.to_vec();
    let world = World::new("/Users/a/tempo");
    let files = core::cell::RefCell::new(Files::default());
    let mut store = Store::default();
    let (objects, archives, first) = run("foo", &record, &world, &files, &mut store, 1, false);
    assert_eq!((objects, archives), (4, 1), "a first run: three objects, the flag check it assumed, and the archive");
    // `check` asks for no object and no archive: it opens the script's record and stops. The
    // store gains nothing and the record is the bytes it was.
    let held = store.held.len();
    OutputsRef::open(&record).required("check opens the record");
    assert_eq!(store.held.len(), held);
    assert_eq!(record.as_slice(), before.as_slice(), "the script's record is unchanged");
    let (objects, archives, second) = run("foo", &record, &world, &files, &mut store, 1, false);
    assert_eq!((objects, archives), (0, 0), "a second run runs nothing");
    assert_eq!(first, second);
}

#[test]
fn an_edit_runs_what_read_it() {
    let alloc = blaze_own::testing::heap().alloc();
    let record = script_record(alloc);
    let mut world = World::new("/Users/a/tempo");
    let files = core::cell::RefCell::new(Files::default());
    let mut store = Store::default();
    let (_, _, first) = run("foo", &record, &world, &files, &mut store, 1, false);
    world.set("/package/src/b.c", "read /package/include/g.h\nint b(void) { return 3; }\n");
    let (objects, archives, edited) = run("foo", &record, &world, &files, &mut store, 1, false);
    assert_eq!((objects, archives), (1, 1), "one source edited: its object and the archive");
    assert_ne!(first, edited);
    // A header's text: only the object that read it (a.c reads h.h).
    world.set("/package/include/h.h", "int h(void); /* edited */\n");
    assert_eq!(run("foo", &record, &world, &files, &mut store, 1, false).0, 1);
    // The include structure: b.c now reads h.h too; a new path set, b's object alone.
    world.set("/package/src/b.c", "read /package/include/g.h\nread /package/include/h.h\nint b(void) { return 3; }\n");
    assert_eq!(run("foo", &record, &world, &files, &mut store, 1, false).0, 1);
    // Back to the first text: every object's records are held, nothing runs.
    world.set("/package/src/b.c", "read /package/include/g.h\nint b(void) { return 3; }\n");
    world.set("/package/include/h.h", "int h(void);\n");
    assert_eq!(run("foo", &record, &world, &files, &mut store, 1, false), (0, 0, edited));
    // A new file in a searched folder could shadow a header: every compile searching it runs.
    world.set("/package/include/new.h", "int n(void);\n");
    assert_eq!(run("foo", &record, &world, &files, &mut store, 1, false).0, 3);
}

#[test]
fn control_a_new_compiler_runs_every_object() {
    let alloc = blaze_own::testing::heap().alloc();
    let record = script_record(alloc);
    let world = World::new("/Users/a/tempo");
    let files = core::cell::RefCell::new(Files::default());
    let mut store = Store::default();
    run("foo", &record, &world, &files, &mut store, 1, false);
    let (objects, archives, _) = run("foo", &record, &world, &files, &mut store, 2, false);
    assert_eq!((objects, archives), (4, 0), "the compiler's identity is in every object's key");
    // The fake's objects do not hold the compiler's identity, so the archive's key (its
    // members' digests) is the first's: a real compiler's objects differ and so would it.
}

#[test]
fn a_failed_compile_names_the_crate_and_the_source() {
    let alloc = blaze_own::testing::heap().alloc();
    let record = script_record(alloc);
    let mut bad = World::new("/Users/a/tempo");
    bad.set("/package/src/b.c", "int b(void) { return error; }\n");
    let good = World::new("/Users/a/tempo");
    let files = core::cell::RefCell::new(Files::default());
    let mut store = Store::default();
    let outputs = OutputsRef::open(&record).required("opens");
    let mut fake = Fake { world: &bad, area: &files, ran: 0, leaks_host: false };
    let failed = run_crate("bad-sys", &outputs, &roots(), &["libfoo.a"], &toolchain(1), &mut fake, &bad, &mut AreaOf(&files), &mut store, alloc);
    match failed {
        Err(TaskError::Compile { package, source, status, first_lines }) => {
            assert_eq!((package, source, status), ("bad-sys", "/package/src/b.c", 1));
            assert!(first_lines.as_str().contains("error: expected expression"), "{}", first_lines.as_str());
        }
        other => panic!("expected the compile's error, got {other:?}"),
    }
    // Another crate's tasks run and are recorded.
    let (objects, archives, _) = run("good-sys", &record, &good, &files, &mut store, 1, false);
    assert_eq!((objects, archives), (3, 1), "a.c's object was recorded before b.c failed; b, c and the flag check run now");
    assert_eq!(run("good-sys", &record, &good, &files, &mut store, 1, false).0, 0);
}

#[test]
fn two_checkouts_make_equal_bytes() {
    let alloc = blaze_own::testing::heap().alloc();
    let record = script_record(alloc);
    let (here, there) = (World::new("/Users/a/tempo"), World::new("/Volumes/b/tempo-2"));
    let (files_here, files_there) = (core::cell::RefCell::new(Files::default()), core::cell::RefCell::new(Files::default()));
    let (mut store_here, mut store_there) = (Store::default(), Store::default());
    let (_, _, a) = run("foo", &record, &here, &files_here, &mut store_here, 1, false);
    let (_, _, b) = run("foo", &record, &there, &files_there, &mut store_there, 1, false);
    assert_eq!(a, b, "the cooked argv holds guest paths only");
    assert!(a.starts_with(b"!<arch>\n"));
    // Control: a compiler that lets the host folder in makes the archives differ.
    let (_, _, c) = run("foo", &record, &here, &core::cell::RefCell::new(Files::default()), &mut Store::default(), 1, true);
    let (_, _, d) = run("foo", &record, &there, &core::cell::RefCell::new(Files::default()), &mut Store::default(), 1, true);
    assert_ne!(c, d);
}

#[test]
fn a_cl_style_record_is_refused_by_name() {
    // ring's record as today's `check` made it (cc-rs took the compiler for MSVC: `cc -?` was
    // answered with exit 0).
    let alloc = blaze_own::testing::heap().alloc();
    let mut outputs = Outputs::new_in(OUT, alloc);
    let mut obj = GuardedString::from_str_in(OUT, alloc);
    obj.push_str("/x-curve25519.o");
    let mut fo = GuardedString::from_str_in("-Fo", alloc);
    fo.push_str(obj.as_str());
    outputs.c_requests.push(with alloc = alloc { request(&["cc", "-nologo", "-MD", "-Z7", "-Brepro", "-I", "/package/include", fo.as_str(), "-c", "/package/crypto/curve25519/curve25519.c"], 0) });
    let mut lib = GuardedString::from_str_in(OUT, alloc);
    lib.push_str("/libring_core.a");
    outputs.c_requests.push(with alloc = alloc { request(&["ar", "cqD", lib.as_str(), obj.as_str()], 0) });
    outputs.c_states.push(CState { entries: GuardedVec::new_in(alloc) });
    let mut bytes = GuardedVec::new_in(alloc);
    outputs.encode_into(&mut bytes);
    let opened = OutputsRef::open(&bytes).required("opens");
    match plan(&opened, &roots(), &["libring_core.a"], alloc) {
        Err(PlanError::Request { error, .. }) => assert_eq!((error.request, error.arg, error.why), (0, 1, RequestWhy::ClStyle)),
        other => panic!("expected the cl-style refusal, got {other:?}"),
    }
}

#[test]
fn the_archive_is_deterministic_and_reads_as_bsd() {
    let alloc = blaze_own::testing::heap().alloc();
    let members: [(&str, &[u8]); 2] = [("a.o", b"abc".as_slice()), ("a-long-member-name-x.o", b"0123".as_slice())];
    let (one, two) = with alloc = alloc {
        let mut one = Scratch::new();
        let mut two = Scratch::new();
        for name in ["../x.o", "/x.o", "a\0b.o", "C:/x.o"] {
            assert!(write_archive(&[(name, b"abc".as_slice())], &mut one).is_err());
        }
        write_archive(&members, &mut one).required("representable archive");
        write_archive(&members, &mut two).required("representable archive");
        (one, two)
    };
    assert_eq!(one.as_slice(), two.as_slice());
    assert!(one.starts_with(b"!<arch>\n#1/4 "));
    // The first member: a header at 8, the name padded so the data starts at 72 (a multiple of
    // 8), three bytes, one pad byte to the next even offset.
    let head = &one[8..68];
    assert_eq!(&head[58..60], b"`\n");
    assert_eq!(core::str::from_utf8(&head[48..58]).required("text").trim_end(), "7");
    assert_eq!(&one[68..72], b"a.o\0");
    assert_eq!(&one[72..76], b"abc\n");
    // The second's header at 76, its data at a multiple of 8 too.
    let second = core::str::from_utf8(&one[76..92]).required("text").trim_end();
    let padded: usize = second.strip_prefix("#1/").required("a BSD long name").parse().required("a length");
    assert_eq!((76 + 60 + padded) % 8, 0);
    assert_eq!(&one[76 + 60 + padded..76 + 60 + padded + 4], b"0123");
    // Its date, uid and gid are 0 and its mode 644.
    assert_eq!(core::str::from_utf8(&head[16..48]).required("text").split_whitespace().collect::<std::vec::Vec<_>>(), ["0", "0", "0", "644"]);
}

// ---- The C inputs: each compile reads `OUT_DIR` as it was at its spawn ----
//
// The script side (blaze-proc-macro spawn_route_tests.rs, `a_deferred_compile_keeps_*`) holds
// that the record captures each state; these hold that the tasks compile each state's bytes.

/// The version of `x.c` the script wrote first, and the one it overwrote it with.
const X_A: &str = "int x(void) { return 0xA; }\n";
const X_B: &str = "int x(void) { return 0xB; }\n";

/// Today's facts of each state: one [`World`] per state, `OUT_DIR` laid as the state holds it.
struct Worlds(std::vec::Vec<World>);

impl Worlds {
    /// Each state of `outputs` laid by [`crate::c_tasks::laid_state`].
    fn laid(outputs: &OutputsRef<'_>) -> Worlds {
        let alloc = blaze_own::testing::heap().alloc();
        let mut worlds = std::vec::Vec::new();
        for state in 0..outputs.c_state_count() {
            let laid = crate::c_tasks::laid_state(outputs, state, alloc).unwrap_or_else(|e| panic!("c_tasks test: {e}"));
            let files = laid.iter().filter_map(|(name, bytes)| bytes.map(|b| (format!("{OUT}/{name}"), b.to_vec()))).collect();
            worlds.push(World { host: "/Users/a/tempo", files });
        }
        Worlds(worlds)
    }

    /// CONTROL: every state read as the `OUT_DIR` the script left at its end (the record's
    /// files), as a driver that reads `OUT_DIR` at run time would.
    fn final_only(outputs: &OutputsRef<'_>) -> Worlds {
        let worlds = (0..outputs.c_state_count())
            .map(|_| World { host: "/Users/a/tempo", files: outputs.files().map(|(name, bytes)| (format!("{OUT}/{name}"), bytes.to_vec())).collect() })
            .collect();
        Worlds(worlds)
    }
}

impl Todays for Worlds {
    fn of(&self, state: u32) -> &dyn Today {
        &self.0[usize::try_from(state).required("state index")]
    }
}

/// The fake compiler over the world of each unit's state.
struct PerState<'w> {
    worlds: &'w Worlds,
    area: &'w core::cell::RefCell<Files>,
}

impl CCompiler for PerState<'_> {
    const KIND: CompilerKind = CompilerKind::ShelfClang;

    fn compile<'a>(&mut self, unit: &Compile<'_, '_>, alloc: Alloc<'a>) -> Result<Compiled<'a>, Refused<'a>> {
        Fake { world: &self.worlds.0[usize::try_from(unit.state).required("unit state index")], area: self.area, ran: 0, leaks_host: false }.compile(unit, alloc)
    }
}

/// A record whose requests are `requests` (argv, state), its states `states` (name, the bytes
/// the state held, `None` a final file), its files `finals`; `static=x` from `OUT_DIR`.
fn state_record<'a>(requests: &[(&[&str], u32)], states: &[&[(&str, Option<&str>)]], finals: &[(&str, &str)], alloc: Alloc<'a>) -> GuardedVec<'a, u8> {
    let mut outputs = Outputs::new_in(OUT, alloc);
    for (argv, state) in requests {
        outputs.c_requests.push(with alloc = alloc { request(argv, *state) });
    }
    for entries in states {
        let mut held = GuardedVec::new_in(alloc);
        for (name, bytes) in entries.iter() {
            let snap = match bytes {
                Some(text) => {
                    let digest = snap_digest(text.as_bytes());
                    outputs.hold_c_bytes(digest, text.as_bytes(), alloc);
                    Snap::Held(digest)
                }
                None => Snap::Final,
            };
            held.push((GuardedString::from_str_in(name, alloc), snap));
        }
        outputs.c_states.push(CState { entries: held });
    }
    for (name, text) in finals {
        outputs.add_file(name, text.as_bytes(), crate::outputs::FileLimits { bytes: 1 << 20, files: 16 }, alloc).required("c_tasks test: a final file");
    }
    outputs.link_libs.push(GuardedString::from_str_in("static=x", alloc));
    outputs.link_search.push((SearchKind::Native, GuardedString::from_str_in(OUT, alloc)));
    let mut bytes = GuardedVec::new_in(alloc);
    outputs.encode_into(&mut bytes);
    bytes
}

/// One run of `record`'s tasks over `worlds`: the archive's bytes, or the task error's words.
fn run_states(record: &[u8], worlds: &Worlds) -> Result<std::vec::Vec<u8>, std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    let outputs = OutputsRef::open(record).required("c_tasks test: the record opens");
    let demand = script_demand(&outputs, alloc);
    let demand: std::vec::Vec<&str> = demand.iter().map(|d| d.as_str()).collect();
    let files = core::cell::RefCell::new(Files::default());
    let mut compiler = PerState { worlds, area: &files };
    let mut store = Store::default();
    let ran = run_crate("x", &outputs, &roots(), &demand, &toolchain(1), &mut compiler, worlds, &mut AreaOf(&files), &mut store, alloc).map_err(|e| format!("{e:?}"))?;
    assert_eq!(ran.made.len(), 1, "libx.a");
    let bytes = files.borrow().bytes(ran.made[0].file).required("c_tasks test: the archive is in the area").to_vec();
    Ok(bytes)
}

fn times(hay: &[u8], needle: &str) -> usize {
    hay.windows(needle.len()).filter(|w| *w == needle.as_bytes()).count()
}

/// (capture a) The script writes `gone.c` into `OUT_DIR`, defers its compile and the `ar`,
/// then deletes it (aws-lc-sys's `remove_dir_all` of its check folder): the run compiles the
/// state's bytes. CONTROL: reading `OUT_DIR` as the script left it finds no source, a typed
/// `NoSource` naming it.
#[test]
fn a_source_the_script_deleted_is_compiled_from_its_state() {
    let alloc = blaze_own::testing::heap().alloc();
    let (gone, obj, lib) = (format!("{OUT}/gone.c"), format!("{OUT}/gone.o"), format!("{OUT}/libx.a"));
    let (gone, obj, lib) = (gone.as_str(), obj.as_str(), lib.as_str());
    let requests: [(&[&str], u32); 2] = [(&["cc", "-O2", "-o", obj, "-c", gone], 0), (&["ar", "cqD", lib, obj], 0)];
    let record = state_record(&requests, &[&[("gone.c", Some(X_A))]], &[], alloc);
    let outputs = OutputsRef::open(&record).required("opens");
    let archive = run_states(&record, &Worlds::laid(&outputs)).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(times(&archive, X_A), 1, "the deleted source's bytes, from its state");
    let control = run_states(&record, &Worlds::final_only(&outputs));
    let Err(words) = control else { panic!("CONTROL: with OUT_DIR read at run time the deleted source was compiled") };
    assert!(words.starts_with("NoSource") && words.contains("gone.c"), "CONTROL: {words}");
}

/// (capture b) The script writes `x.c` = A, defers its compile, rewrites `x.c` = B, defers
/// again (cc-rs reuses one file name per check): the archive holds an object of A and one of
/// B. The second state's `x.c` is the record's final file (`Snap::Final`), held once. CONTROL:
/// reading `OUT_DIR` at run time compiles B twice, and the property fails.
#[test]
fn a_source_the_script_rewrote_is_compiled_once_per_version() {
    let alloc = blaze_own::testing::heap().alloc();
    let (x, one, two, lib) = (format!("{OUT}/x.c"), format!("{OUT}/x1.o"), format!("{OUT}/x2.o"), format!("{OUT}/libx.a"));
    let (x, one, two, lib) = (x.as_str(), one.as_str(), two.as_str(), lib.as_str());
    let requests: [(&[&str], u32); 3] = [(&["cc", "-o", one, "-c", x], 0), (&["cc", "-o", two, "-c", x], 1), (&["ar", "cqD", lib, one, two], 1)];
    let record = state_record(&requests, &[&[("x.c", Some(X_A))], &[("x.c", None)]], &[("x.c", X_B)], alloc);
    let outputs = OutputsRef::open(&record).required("opens");
    assert_eq!(outputs.c_snap_bytes("x.c", Snap::Final), Some(X_B.as_bytes()), "the final state is the record's own file");
    let archive = run_states(&record, &Worlds::laid(&outputs)).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!((times(&archive, X_A), times(&archive, X_B)), (1, 1), "one object of each version");
    let control = run_states(&record, &Worlds::final_only(&outputs)).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!((times(&control, X_A), times(&control, X_B)), (0, 2), "CONTROL: OUT_DIR read at run time gives B twice");
}

/// hidapi-rusb 1.3.3's compile as tempo's `run` met it (08:27): cc-rs passes the script's
/// relative paths, which clang resolves against the spawn's folder, the package. The record
/// holds them rooted there (`rooted`), and the request reads as an object of `/package` paths.
/// Flag values that are no path (`-D`, `-x`, `--target=`) and absolute paths are kept as
/// spelled. CONTROL: the argv as spawned is refused by `read` (a relative path is no guest
/// path), so the rooting is what makes it a task.
#[test]
fn a_relative_path_is_rooted_at_the_spawns_folder() {
    let alloc = blaze_own::testing::heap().alloc();
    let obj = format!("{OUT}/4a064686e6ebdd3f-hid.o");
    let spawned = [
        "cc", "-O0", "-DX=y/z", "-I", "etc/hidapi/hidapi", "-Isrc/./inc", "-x", "c", "--target=arm64-apple-macosx", "-o", obj.as_str(), "-c", "./etc/hidapi/mac/hid.c",
    ];
    let mut text = std::string::String::new();
    crate::c_tasks::rooted(&spawned, "/package", &mut text).required("writes");
    let want = [
        "cc", "-O0", "-DX=y/z", "-I", "/package/etc/hidapi/hidapi", "-I/package/src/./inc", "-x", "c", "--target=arm64-apple-macosx", "-o", obj.as_str(), "-c", "/package/etc/hidapi/mac/hid.c",
    ];
    assert_eq!(text, want.join("\0"));
    match crate::c_tasks::read(0, 0, &text, &roots(), alloc) {
        Ok(crate::c_tasks::Request::Object(unit)) => {
            assert_eq!(unit.source, "/package/etc/hidapi/mac/hid.c");
            assert_eq!(unit.searched.as_slice(), &["/package/etc/hidapi/hidapi", "/package/src/./inc"]);
        }
        other => panic!("expected an object, got {other:?}"),
    }
    let mut ar = std::string::String::new();
    crate::c_tasks::rooted(&["ar", "cq", "libx.a", "a.o"], "/package/sub", &mut ar).required("writes");
    assert_eq!(ar, "ar\0cq\0/package/sub/libx.a\0/package/sub/a.o");
    let as_spawned = spawned.join("\0");
    match crate::c_tasks::read(0, 0, &as_spawned, &roots(), alloc) {
        Err(error) => assert_eq!(error.why, RequestWhy::HostPath, "CONTROL"),
        other => panic!("CONTROL: the relative argv read as {other:?}"),
    }
}

/// The argument shapes tempo's records hold (the loop home's, 2026-11-21 08:55) read as clang
/// takes them: libusb1-sys's empty defines, aws-lc-sys's `-ffile-prefix-map=/package=`,
/// `--param ssp-buffer-size=4` and `--include=<prefix header>`; `--param`'s value is no path
/// to root. CONTROL: an empty value of a flag that needs one is refused, and the refusal names
/// the request's argv with the argument marked.
#[test]
fn tempos_argument_shapes_read_as_clang_takes_them() {
    let alloc = blaze_own::testing::heap().alloc();
    let obj = format!("{OUT}/285c3a87414af4c4-darwin_usb.o");
    let spawned = [
        "cc", "-DPRINTF_FORMAT(a, b)=", "-DDEFAULT_VISIBILITY=__attribute__((visibility(\"default\")))", "-ffile-prefix-map=/package=", "--param", "ssp-buffer-size=4",
        "--include=/package/generated-include/openssl/boringssl_prefix_symbols_asm.h", "-o", obj.as_str(), "-c", "libusb/os/darwin_usb.c",
    ];
    let mut text = std::string::String::new();
    crate::c_tasks::rooted(&spawned, "/package", &mut text).required("writes");
    assert!(text.contains("\0--param\0ssp-buffer-size=4\0"), "`--param`'s value is kept as spelled: {text:?}");
    assert!(text.ends_with("\0-c\0/package/libusb/os/darwin_usb.c"), "the source is rooted: {text:?}");
    match crate::c_tasks::read(0, 0, &text, &roots(), alloc) {
        Ok(crate::c_tasks::Request::Object(unit)) => assert_eq!(unit.source, "/package/libusb/os/darwin_usb.c"),
        other => panic!("expected an object, got {other:?}"),
    }
    let missing = ["cc", "-mmacosx-version-min=", "-o", obj.as_str(), "-c", "/package/a.c"].join("\0");
    let error = match crate::c_tasks::read(0, 0, &missing, &roots(), alloc) {
        Err(error) => error,
        other => panic!("CONTROL: an empty deployment target read as {other:?}"),
    };
    assert_eq!((error.arg, error.why), (1, RequestWhy::EmptyValue), "CONTROL");
    let words = std::format!("{}", crate::c_tasks::RefusedRequest { error, text: &missing });
    assert!(words.starts_with("request 0, argument 1 `-mmacosx-version-min=`: its value is empty"), "{words}");
    assert!(words.ends_with(&std::format!("cc >>-mmacosx-version-min=<< -o {obj} -c /package/a.c")), "{words}");
}

/// The built record's key (c_tasks_built.rs `built_key`) moves with each input it names, and
/// with nothing else; a built record opens to the payload it was made of, and a deferred
use crate::c_tasks_built::{Pinned, built_key, encode_built, open_built};

/// script record (no magic) does not open as one.
#[test]
fn the_built_key_moves_with_each_input() {
    let pinned = Pinned { source: [1; 32], files: [2; 32] };
    let dep = [("/deps/zstd", [6; 32])];
    let key = |out: u8, tc: &Toolchain<'_>, pinned: Pinned, demand: &[&str], deps: &[(&str, [u8; 32])], tree: Option<[u8; 32]>| built_key(ContentId([out; 32]), tc, pinned, demand, deps, tree);
    let base = key(9, &toolchain(7), pinned, &["static=foo"], &dep, None);
    assert_eq!(base, key(9, &toolchain(7), pinned, &["static=foo"], &dep, None), "a key from equal inputs is equal");
    let sdk = Toolchain { sdk: b"26.2 25C56", ..toolchain(7) };
    let tree = key(9, &toolchain(7), pinned, &["static=foo"], &dep, Some([4; 32]));
    let moved = [
        ("the script's out", key(8, &toolchain(7), pinned, &["static=foo"], &dep, None)),
        ("the compiler", key(9, &toolchain(6), pinned, &["static=foo"], &dep, None)),
        ("the SDK", key(9, &sdk, pinned, &["static=foo"], &dep, None)),
        ("the source", key(9, &toolchain(7), Pinned { source: [3; 32], ..pinned }, &["static=foo"], &dep, None)),
        ("the files", key(9, &toolchain(7), Pinned { files: [3; 32], ..pinned }, &["static=foo"], &dep, None)),
        ("the demand", key(9, &toolchain(7), pinned, &["static=foo", "static=bar"], &dep, None)),
        ("the demand's split", key(9, &toolchain(7), pinned, &["static=fo", "o"], &dep, None)),
        ("a dependency tree's digest", key(9, &toolchain(7), pinned, &["static=foo"], &[("/deps/zstd", [7; 32])], None)),
        ("a dependency tree's spelling", key(9, &toolchain(7), pinned, &["static=foo"], &[("/deps/lz4", [6; 32])], None)),
        ("no dependency tree", key(9, &toolchain(7), pinned, &["static=foo"], &[], None)),
        ("a tree's tools", tree),
    ];
    for (what, moved_key) in moved {
        assert_ne!(moved_key, base, "{what} is not in the built key");
    }
    assert_ne!(tree, key(9, &toolchain(7), pinned, &["static=foo"], &dep, Some([5; 32])), "a changed tool or OS build is another built record");
    let alloc = blaze_own::testing::heap().alloc();
    let record = script_record(alloc);
    let payload = with alloc = alloc {
        let mut payload = Scratch::with_capacity(record.len() + 1);
        payload.push(1);
        payload.extend_from_slice(&record);
        payload
    };
    let built = with alloc = alloc {
        let mut built = Scratch::new();
        encode_built(&payload, &mut built);
        built
    };
    assert_eq!(open_built(&built), Some(&payload[..]));
    assert_eq!(open_built(&payload), None, "CONTROL: a script payload is no built record");
}

/// Every `links` dependency's tree a request names is found (librocksdb-sys's
/// `-I/deps/zstd/zstd/lib`, a producer's `OUT_DIR` whole or after `=`), each once; the
/// package, the script's own `OUT_DIR` and a word that only holds a guest spelling are not.
#[test]
fn the_dependency_trees_a_request_names_are_found() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut outputs = Outputs::new_in(OUT, alloc);
    let requests: [&[&str]; 2] = [
        &["cc", "-I/deps/zstd/zstd/lib", "-I", "/target/debug/build/lz4-sys-2/out/include", "-o", "/target/debug/build/foo-1/out/a.o", "-c", "/package/a.c"],
        &["cc", "-iquote=/deps/zstd/x", "-DP=a/deps/no", "-I/package/i", "-o", "/target/debug/build/foo-1/out/b.o", "-c", "/deps/lz4/b.c"],
    ];
    for argv in requests {
        outputs.c_requests.push(with alloc = alloc { request(argv, 0) });
    }
    outputs.c_states.push(CState { entries: GuardedVec::new_in(alloc) });
    let mut bytes = GuardedVec::new_in(alloc);
    outputs.encode_into(&mut bytes);
    let opened = OutputsRef::open(&bytes).unwrap_or_else(|e| panic!("{e:?}"));
    let found = crate::c_tasks::dep_roots(&opened, &roots(), alloc);
    assert_eq!(found.as_slice(), ["/deps/lz4", "/deps/zstd", "/target/debug/build/lz4-sys-2/out"]);
    assert_eq!(roots().root_of("/deps"), None, "CONTROL: `/deps` itself names no producer");
}

/// When auxiliary GC evicts an archive or object blob from `Area` while the KV store still holds
/// its index record, `c_tasks::run` treats the missing blob as a cache miss and rebuilds it
/// instead of returning a dangling `FileRef`.
#[test]
fn evicted_area_blobs_trigger_clean_rebuild() {
    let alloc = blaze_own::testing::heap().alloc();
    let bytes = script_record(alloc);
    let outputs = OutputsRef::open(&bytes).unwrap_or_else(|e| panic!("{e:?}"));
    let demand = script_demand(&outputs, alloc);
    let demand_strs: std::vec::Vec<&str> = demand.iter().map(|d| d.as_str()).collect();
    let files = core::cell::RefCell::new(Files::default());
    let mut store = Store::default();
    let world = World::new("/host/a");
    let tc = toolchain(7);
    let mut compiler = Fake { world: &world, area: &files, ran: 0, leaks_host: false };

    // Cold run builds 4 units (3 planned + 1 assumption) and 1 archive.
    let cold = run_crate("foo", &outputs, &roots(), &demand_strs, &tc, &mut compiler, &world, &mut AreaOf(&files), &mut store, alloc)
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!((cold.objects_ran, cold.archives_ran), (4, 1));
    let archive_ref = cold.made[0].file;
    assert!(AreaOf(&files).has(archive_ref));

    // Evict ONLY the archive blob from `Area` (simulating auxiliary GC of `v2/build-script/files`).
    files.borrow_mut().held.retain(|(f, _)| *f != archive_ref);
    assert!(!AreaOf(&files).has(archive_ref));
    let re_arch = run_crate("foo", &outputs, &roots(), &demand_strs, &tc, &mut compiler, &world, &mut AreaOf(&files), &mut store, alloc)
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!((re_arch.objects_ran, re_arch.archives_ran), (0, 1), "objects hit, evicted archive rebuilt");
    assert!(AreaOf(&files).has(re_arch.made[0].file));

    // Evict ALL blobs from `Area` (objects + archive) while keeping the KV store intact.
    files.borrow_mut().held.clear();
    let re_all = run_crate("foo", &outputs, &roots(), &demand_strs, &tc, &mut compiler, &world, &mut AreaOf(&files), &mut store, alloc)
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!((re_all.objects_ran, re_all.archives_ran), (4, 1), "evicted objects and archive both rebuilt");
    assert!(AreaOf(&files).has(re_all.made[0].file));
}

#[test]
fn decode_verified_file_record_distinguishes_present_evicted_and_damaged() {
    use crate::c_tasks::{VerifiedRecord, decode_verified_file_record, encode_file_record};

    let files = core::cell::RefCell::new(Files::default());
    let mut area = AreaOf(&files);
    let verified = area.put_verified(b"object bytes").required("put_verified");
    let raw = encode_file_record(verified.file());

    assert_eq!(decode_verified_file_record(&raw, &area), VerifiedRecord::Present(verified));
    assert_eq!(decode_verified_file_record(b"NOT_BCOB1", &area), VerifiedRecord::Damaged);

    files.borrow_mut().held.clear();
    assert_eq!(decode_verified_file_record(&raw, &area), VerifiedRecord::Evicted);
}

/// The same source and directory listings can select many different transitive headers.
/// Changing the selector's contents must route directly to that branch, even after GC.
#[test]
fn header_variants_share_one_pre_key_without_scanning_history() {
    use crate::c_tasks::{Looked, admit, look};

    let alloc = blaze_own::testing::heap().alloc();
    let bytes = script_record(alloc);
    let outputs = OutputsRef::open(&bytes).required("opens");
    let plan = plan(&outputs, &roots(), &["libfoo.a"], alloc).required("plans");
    let unit = &plan.units[0];
    let tc = toolchain(7);
    let files = core::cell::RefCell::new(Files::default());
    let mut area = AreaOf(&files);
    let mut store = Store::default();
    let mut world = World::new("/host/a");
    let selector = "/package/include/h.h";
    for variant in 0..64 {
        world.set(&format!("/deps/lib/header_{variant}.h"), &format!("value {variant}"));
    }

    for variant in 0..64 {
        let header = format!("/deps/lib/header_{variant}.h");
        world.set(selector, &header);
        let Looked::Miss { pre, free_slot } = look("foo", unit, &tc, &world, &area, &mut store, alloc).required("look") else {
            panic!("stale hit for header {variant}");
        };
        let object = area.put(header.as_bytes()).required("object");
        let reads = [unit.source, selector, header.as_str()];
        admit("foo", unit, pre, free_slot, object, reads, &roots(), &world, &mut store, alloc).required("record variant");
    }

    for variant in [0, 31, 32, 63] {
        let header = format!("/deps/lib/header_{variant}.h");
        world.set(selector, &header);
        let before = store.gets;
        let Looked::Hit(found) = look("foo", unit, &tc, &world, &area, &mut store, alloc).required("look again") else {
            panic!("lost header variant {variant}");
        };
        assert!(store.gets - before <= 4, "one selector change must not probe unrelated variants");
        assert_eq!(files.borrow().bytes(found.file()), Some(header.as_bytes()));
    }

    let header = "/deps/lib/header_63.h";
    world.set(header, "changed dependency");
    assert!(matches!(look("foo", unit, &tc, &world, &area, &mut store, alloc), Ok(Looked::Miss { .. })));
    world.set(header, "value 63");
    files.borrow_mut().held.clear();
    let Looked::Miss { pre, free_slot } = look("foo", unit, &tc, &world, &area, &mut store, alloc).required("evicted") else {
        panic!("evicted object hit");
    };
    let rebuilt = area.put_verified(header.as_bytes()).required("rebuild");
    let reads = [header, selector, unit.source, selector];
    admit("foo", unit, pre, free_slot, rebuilt.file(), reads, &roots(), &world, &mut store, alloc).required("re-admit");
    assert_eq!(look("foo", unit, &tc, &world, &area, &mut store, alloc).required("rebuilt"), Looked::Hit(rebuilt));
}

#[test]
fn incomplete_dependency_reports_cannot_publish_objects() {
    use crate::c_tasks::{Looked, admit, look};

    let alloc = blaze_own::testing::heap().alloc();
    let bytes = script_record(alloc);
    let outputs = OutputsRef::open(&bytes).required("opens");
    let plan = plan(&outputs, &roots(), &["libfoo.a"], alloc).required("plans");
    let unit = &plan.units[0];
    let files = core::cell::RefCell::new(Files::default());
    let mut area = AreaOf(&files);
    let mut store = Store::default();
    let world = World::new("/host/a");
    let object = area.put(b"incomplete").required("object");
    let reports: [&[&str]; 2] = [&["/package/include/h.h"], &[unit.source, "/package/include/missing.h"]];
    for report in reports {
        let Looked::Miss { pre, free_slot } = look("foo", unit, &toolchain(7), &world, &area, &mut store, alloc).required("cold") else {
            panic!("incomplete read list was cached");
        };
        let result = admit("foo", unit, pre, free_slot, object, report.iter().copied(), &roots(), &world, &mut store, alloc);
        assert!(result.is_err(), "accepted incomplete report {report:?}");
        assert!(store.held.is_empty(), "published before validating {report:?}");
    }
}

#[test]
fn object_keys_preserve_driver_flags_search_order_and_toolchain() {
    use crate::c_tasks::{Request, pre_key, read};

    let alloc = blaze_own::testing::heap().alloc();
    let obj = format!("{OUT}/a.o");
    let key = |driver: &str, flags: &[&str], tc: &Toolchain<'_>| {
        let joined = flags.join("\0");
        let text = [driver, joined.as_str(), "-o", obj.as_str(), "-c", "/package/src/a.c"].join("\0");
        let Request::Object(unit) = read(0, 0, &text, &roots(), alloc).required("read") else { panic!("expected object") };
        pre_key(&unit, [1; 32], tc)
    };
    let flags = ["-v", "-O2", "-DX=1", "-I/package/include", "-I/deps/lib", "--sysroot=/sdk"];
    let tc = toolchain(1);
    let base = key("cc", &flags, &tc);
    assert_ne!(base, key("c++", &flags, &tc));
    assert_ne!(base, key("cc", &flags, &Toolchain { target: "x86_64-apple-darwin", ..tc }));
    assert_ne!(base, key("cc", &flags, &Toolchain { sdk: b"other sdk", ..tc }));
    assert_ne!(base, key("cc", &flags, &Toolchain { kind: CompilerKind::Cfront, ..tc }));
    for (at, flag) in [(1, "-O3"), (2, "-DX=2"), (3, "-I/package/src"), (5, "--sysroot=/sdk/other")] {
        let mut changed = flags;
        changed[at] = flag;
        assert_ne!(base, key("cc", &changed, &tc), "ignored {flag}");
    }
    let mut reordered = flags;
    reordered.swap(3, 4);
    assert_ne!(base, key("cc", &reordered, &tc));
    let relative = ["cc", "-Irelative", "-o", obj.as_str(), "-c", "/package/src/a.c"].join("\0");
    assert_eq!(read(0, 0, &relative, &roots(), alloc).expect_err("unrooted include").why, RequestWhy::HostPath);
    for flag in [
        "-Wp,-I/other", "-march=native", "-mcpu=native", "@response",
        "-DROOT=/package", "-D\0ROOT=/package", "-D\0-MF",
        "-gsplit-dwarf", "-fno-integrated-as", "-ftest-coverage", "-fmodule-output", "-fdeps-file", "-E\0@response",
    ] {
        let text = ["cc", flag, "-o", obj.as_str(), "-c", "/package/src/a.c"].join("\0");
        assert!(read(0, 0, &text, &roots(), alloc).is_err(), "admitted {flag}");
    }
    let depfile = ["cc", "-MD", "-MF", "/package/deps.d", "-MTtarget", "-o", &obj, "-c", "/package/src/a.c"].join("\0");
    assert!(matches!(read(0, 0, &depfile, &roots(), alloc), Ok(Request::Object(_))));
    for alias in ["/a.o", "./a.o", "dir/./a.o", "a.o/"] {
        let path = format!("{OUT}/{alias}");
        let cc = ["cc", "-o", &path, "-c", "/package/src/a.c"].join("\0");
        let ar = ["ar", "cq", &path, &obj].join("\0");
        let member = ["ar", "cq", &obj, &path].join("\0");
        for text in [cc, ar, member] {
            assert!(read(0, 0, &text, &roots(), alloc).is_err(), "accepted {text:?}");
        }
    }
}

#[test]
fn missing_state_read_preserves_the_next_header() {
    use crate::c_tasks::{PATH_SET_MAGIC, PathSet, StateToday, object_key};

    let alloc = blaze_own::testing::heap().alloc();
    let mut paths = PATH_SET_MAGIC.to_vec();
    paths.extend_from_slice(&3u32.to_le_bytes());
    paths.extend_from_slice(&0u32.to_le_bytes());
    paths.extend_from_slice(format!("{OUT}/a.h\0{OUT}/b.h\0{OUT}/c.h\0").as_bytes());
    let set = PathSet::open(&paths).required("sorted read set");
    let rest = World::new("/host/a");
    let key = |held: &str, final_text: &str| {
        let record = state_record(&[], &[&[("b.h", Some(held)), ("c.h", None)]], &[("c.h", final_text)], alloc);
        let outputs = OutputsRef::open(&record).required("state record");
        let today = StateToday { outputs: &outputs, state: 0, rest: &rest };
        object_key(ContentId([1; 32]), &set, &today).required("dependency facts")
    };
    let base = key("B", "C");
    assert_ne!(base, key("edited", "C"));
    assert_ne!(base, key("B", "edited"));
}

#[test]
fn path_sets_reject_corruption_and_bind_the_file_listing_boundary() {
    use crate::c_tasks::{PATH_SET_MAGIC, PathSet, object_key};

    let record = |reads: u32, listed: u32, paths: &[u8]| {
        let mut bytes = PATH_SET_MAGIC.to_vec();
        bytes.extend_from_slice(&reads.to_le_bytes());
        bytes.extend_from_slice(&listed.to_le_bytes());
        bytes.extend_from_slice(paths);
        bytes
    };
    for bytes in [
        record(u32::MAX, 1, b""),
        record(1, 0, b"/\xff\0"),
        record(1, 0, b"/a"),
        record(1, 0, b"/a\0\0"),
        record(1, 0, b"relative\0"),
        record(1, 0, b"//host/share\0"),
        record(1, 0, b"/package/../other\0"),
        record(1, 0, b"/package/..\\other\0"),
        record(2, 0, b"/a\0/a\0"),
        record(0, 2, b"/b\0/a\0"),
    ] {
        assert!(PathSet::open(&bytes).is_none(), "accepted {bytes:?}");
    }
    // Both facts are absent today, so only the file/listing boundary distinguishes these keys.
    let world = World::new("/host/a");
    let key = |bytes: &[u8]| object_key(ContentId([1; 32]), &PathSet::open(bytes).required("path set"), &world).required("facts");
    assert_ne!(key(&record(1, 0, b"/package/gone\0")), key(&record(0, 1, b"/package/gone\0")));
}

#[test]
fn archive_append_keeps_duplicates_and_replace_uses_member_names() {
    let alloc = blaze_own::testing::heap().alloc();
    let (a, b, new, lib) = (format!("{OUT}/a.o"), format!("{OUT}/b.o"), format!("{OUT}/dir/a.o"), format!("{OUT}/libx.a"));
    let (a, b, new, lib) = (a.as_str(), b.as_str(), new.as_str(), lib.as_str());
    let requests: [(&[&str], u32); 7] = [
        (&["cc", "-c", "/package/a.c", "-o", a], 0),
        (&["cc", "-c", "/package/b.c", "-o", b], 0),
        (&["cc", "-c", "/package/new.c", "-o", new], 0),
        (&["ar", "cq", lib, a, b], 0),
        (&["ar", "q", lib, b], 0),
        (&["ar", "r", lib, new], 0),
        (&["ar", "d", lib, "b.o"], 0),
    ];
    let bytes = state_record(&requests[..6], &[&[]], &[], alloc);
    let outputs = OutputsRef::open(&bytes).required("opens");
    let planned = plan(&outputs, &roots(), &["libx.a"], alloc).required("plans");
    let members = planned.archives[0].members.iter().map(|index| planned.units[usize::try_from(*index).required("archive member index")].output);
    assert!(members.eq([new, b, b]));

    let bytes = state_record(&requests, &[&[]], &[], alloc);
    let outputs = OutputsRef::open(&bytes).required("opens");
    let Err(PlanError::Request { error, .. }) = plan(&outputs, &roots(), &["libx.a"], alloc) else {
        panic!("unsupported archive deletion must stop planning");
    };
    assert_eq!((error.request, error.why), (6, RequestWhy::ArOperation));

    let mut reordered = requests;
    reordered.swap(0, 3);
    let bytes = state_record(&reordered[..6], &[&[]], &[], alloc);
    let outputs = OutputsRef::open(&bytes).required("opens");
    assert_eq!(plan(&outputs, &roots(), &["libx.a"], alloc).expect_err("append before compile"),
        PlanError::MemberNotCompiled { archive: lib, member: a });
}

#[test]
fn snapshots_open_only_under_the_digest_of_their_actual_bytes() {
    use crate::outputs::RecordError;

    let alloc = blaze_own::testing::heap().alloc();
    let mut bytes = state_record(&[], &[&[("a.h", Some("A")), ("b.h", Some("B"))], &[("a.h", Some("B"))]], &[], alloc);
    let opened = OutputsRef::open(&bytes).required("shared held bytes");
    assert_eq!(opened.c_held(&snap_digest(b"B")), Some(b"B".as_slice()));
    // The final section is the concatenated blob area. Keep all paths, lengths,
    // offsets and digest references unchanged while modifying a header.
    *bytes.last_mut().required("held header") ^= 1;
    assert!(matches!(OutputsRef::open(&bytes), Err(RecordError::CInput { .. })));
}

#[test]
fn snapshots_require_a_single_sorted_relative_spelling_for_each_file() {
    use crate::outputs::RecordError;

    let alloc = blaze_own::testing::heap().alloc();
    let bytes = state_record(&[], &[&[("missing.h", None)]], &[], alloc);
    assert!(matches!(OutputsRef::open(&bytes), Err(RecordError::CInput { .. })));
    for name in ["", "/x", "x//y", "x/../y", "x/.", "x\0y"] {
        let bytes = state_record(&[], &[&[(name, Some("A"))]], &[], alloc);
        assert!(matches!(OutputsRef::open(&bytes), Err(RecordError::CInput { .. })), "{name:?}");
    }
    for name in ["b.h", "a.h"] {
        let bytes = state_record(&[], &[&[("b.h", Some("B")), (name, Some("A"))]], &[], alloc);
        assert!(matches!(OutputsRef::open(&bytes), Err(RecordError::CInput { .. })), "{name:?}");
    }
    let bytes = state_record(&[], &[&[("a.h", None), ("b.h", None)]], &[("a.h", "A"), ("b.h", "B")], alloc);
    let mut record = OutputsRef::open(&bytes).required("sorted final files").to_owned(alloc);
    record.files.swap(0, 1);
    let mut broken = GuardedVec::new_in(alloc);
    record.encode_into(&mut broken);
    assert!(matches!(OutputsRef::open(&broken), Err(RecordError::OutDir { .. })));
}

#[test]
fn directive_boundaries_survive_recording() {
    use crate::instr::{Line, Malformed, OutputError, OutputLimits, flags, parse};
    use crate::outputs::RecordError;

    let alloc = blaze_own::testing::heap().alloc();
    let limits = OutputLimits::DEFAULT;
    let printed = b"cargo:rustc-env=KEY=a=b\r\ncargo::rustc-flags=-L native=/foo -lz\r\n";
    let mut out = Outputs::read(printed, OUT, limits, alloc).required("CRLF and embedded equals");
    let mut bytes = GuardedVec::new_in(alloc);
    out.encode_into(&mut bytes);
    let opened = OutputsRef::open(&bytes).required("clean directives");
    assert!(opened.env().eq([("KEY", "a=b")]));
    assert!(opened.link_search().eq([(SearchKind::Native, "/foo")]));
    assert!(opened.link_libs().eq(["z"]));

    for line in ["cargo:rustc-env=A=x\0B=y", "cargo::rustc-flags=-lz\r-L/x", "cargo::error=bad\0"] {
        assert!(matches!(parse(line.as_bytes()), Line::Malformed { why: Malformed::Control, .. }));
        assert_eq!(Outputs::read(line.as_bytes(), OUT, limits, alloc).err(), Some(OutputError::Control { line: 1 }));
    }
    assert_eq!(flags("-l -L").next(), Some(Err(Malformed::Flags)));
    assert_eq!(flags("-lz\0other").next(), Some(Err(Malformed::Control)));
    let failed = Outputs::read(b"cargo::rustc-flags=-lz -O -lother", OUT, limits, alloc).required("diagnostic record");
    assert_eq!(failed.errors.len(), 1);
    assert_eq!(failed.link_libs.len(), 1);
    assert_eq!(Outputs::read(b"\xff\ncargo::error=\xff", OUT, limits, alloc).err(), Some(OutputError::NotUtf8 { line: 2 }));
    assert!(matches!(parse(br#"cargo:rustc-cfg=k="x\""#), Line::Malformed { why: Malformed::Cfg, .. }));
    assert!(matches!(parse(br#"cargo:rustc-cfg=k="x\\""#), Line::Instr(_, _)));

    // A producer bypassing stdout cannot smuggle delimiters into the record either.
    out.env[0].1 = GuardedString::from_str_in("x\0B=y", alloc);
    let mut broken = GuardedVec::new_in(alloc);
    out.encode_into(&mut broken);
    assert!(matches!(OutputsRef::open(&broken), Err(RecordError::Kind { .. })));
    for path in ["/target/../out", "//target/out", "/target/./out", "/target/out/"] {
        let mut bytes = GuardedVec::new_in(alloc);
        Outputs::new_in(path, alloc).encode_into(&mut bytes);
        assert!(matches!(OutputsRef::open(&bytes), Err(RecordError::OutDir { .. })));
    }
}
