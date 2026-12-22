// What the macros of linkme and ctor leave behind. rustc would run them unconfined, so they are written out.
#[repr(transparent)]
struct Word<T>(T);
unsafe impl<T> Sync for Word<T> {}
unsafe extern "Rust" {
    #[link_name = "\x01section$start$__DATA$__words"]
    static FIRST: Word<&'static str>;
    #[link_name = "\x01section$end$__DATA$__words"]
    static LAST: Word<&'static str>;
}
#[used]
#[unsafe(link_section = "__DATA,__words,regular,no_dead_strip")]
static ONE: &str = "one";
const _: () = {
    #[used]
    #[unsafe(link_section = concat!("__DATA,", "__words,regular,no_dead_strip"))]
    static TWO: &str = "two";
};
mod inner {
    pub static HELD: &str = "three";
    #[used]
    #[unsafe(link_section = "__DATA,__words,regular,no_dead_strip")]
    static THREE: &&str = &HELD;
    #[used]
    #[unsafe(link_section = "__DATA,__words,regular,no_dead_strip")]
    static PAD: usize = 5;
}
static mut CALLS: [usize; 3] = [0; 3];
#[used]
#[unsafe(link_section = "__DATA,__mod_init_func,mod_init_funcs")]
static START: extern "C" fn(i32, *const *const u8, *const *const u8) = {
    extern "C" fn start(argc: i32, argv: *const *const u8, env: *const *const u8) {
        unsafe { CALLS = [argc as usize, !(*argv).is_null() as usize, (env == argv.add(argc as usize + 1)) as usize]; }
    }
    start
};
// As defmt does: a segment of its own, and a name that no other linker would take.
#[unsafe(link_section = ".words,end.X")]
static mut OWN: [&str; 2] = ["own", "segment"];
unsafe extern "C" {
    fn _dyld_get_image_header(index: u32) -> *const u8;
    fn getsectiondata(header: *const u8, segment: *const i8, section: *const i8, size: &mut usize) -> *const u8;
}
fn main() {
    unsafe {
        let mut size = 0;
        println!("{:?}", *(&raw const OWN));
        println!("{} {size}", getsectiondata(_dyld_get_image_header(0), c".words".as_ptr().cast(), c"end.X".as_ptr().cast(), &mut size) == (&raw const OWN).cast());
    }
    let (first, last) = (&raw const FIRST as usize, &raw const LAST as usize);
    println!("{} words", (last - first) / 8);
    // The linker chooses the order.
    let mut words: Vec<usize> = (first..last).step_by(8).map(|at| unsafe { *(at as *const usize) }).filter(|w| *w < 100).collect();
    words.sort();
    println!("{words:?} {ONE} {}", inner::HELD);
    println!("{:?}", unsafe { CALLS });
}
