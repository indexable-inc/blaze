fn main() -> Result<(), cc::Error> {
    println!("cargo::rerun-if-changed=two.c");
    cc::Build::new().file("two.c").try_compile("smoketwo")
}
