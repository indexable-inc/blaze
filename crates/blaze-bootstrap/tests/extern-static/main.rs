unsafe extern "C" {
    #[link_name = "optind"]
    static mut TOP_LEVEL_OPTIND: i32;
    fn exit(status: i32) -> !;
}

struct ImportedAddress(*mut i32);

// The wrapper stores an address. Accessing the foreign static still requires unsafe code.
unsafe impl Sync for ImportedAddress {}

static INITIALIZED_ADDRESS: ImportedAddress = ImportedAddress(unsafe { &raw mut TOP_LEVEL_OPTIND });

fn optind() -> *mut i32 {
    unsafe extern "C" {
        static mut optind: i32;
    }
    unsafe { &raw mut optind }
}

fn main() {
    let local_address = optind();
    if local_address != INITIALIZED_ADDRESS.0 || unsafe { *local_address } != 1 {
        unsafe { exit(1) };
    }
}
