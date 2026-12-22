//! rustc-demangle = "=0.1.28"
fn main() {
    for s in ["_ZN4testE", "_ZN13_$LT$T$u20$as$u20$X$GT$3foo17h0123456789abcdefE", "_ZN3foo3barE.llvm.9D1C9369", "_RNvC6_123foo3bar", "_RNvMsr_NtCs3ssYzQotkvD_3std4pathNtB5_7PathBuf3newCs15kBYyAo9fc_7mycrate", "_RNqCs4fqI2P2rA04_11utf8_identsu30____7hkackfecea1cbdathfdh9hlq6y", "_RINbNbCskIICzLVDPPb_5alloc5alloc8box_freeDINbNiB4_5boxed5FnBoxuEp6OutputuEL_ECs1iopQbuBiw2_3std", "_RNvC1a4mainXx", "_RC3foo.llvm.1", "main", "_ZN5", "_R", "_RMC0INtC8arrayvec8ArrayVechKj7b_E", "_RIC0Kan1_E", "_RIC0Kc76_E", "_RIC0Kb1_E", "_RIC0KRe616263_E"] { let d = rustc_demangle::demangle(s); println!("{d} | {d:#} | {} {:?}", d.as_str(), rustc_demangle::try_demangle(s).is_ok()); }
}
