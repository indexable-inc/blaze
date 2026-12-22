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
fn main() {
    let (first, last) = (&raw const FIRST as usize, &raw const LAST as usize);
    println!("{} words", (last - first) / 8);
    // The linker chooses the order.
    let mut words: Vec<usize> = (first..last).step_by(8).map(|at| unsafe { *(at as *const usize) }).filter(|w| *w < 100).collect();
    words.sort();
    println!("{words:?} {ONE} {}", inner::HELD);
    println!("{:?}", unsafe { CALLS });
}
