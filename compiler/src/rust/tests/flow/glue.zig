test "rust.flow a destructor can be the trait's own, beside methods that are none" {
    const traits =
        "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait D {fn alternate(self:&Self){} fn release(&mut self){unsafe{let l=*(self as *mut Self as *mut *mut i32); *l=*l*10+1;}}} #[lang=\"drop_glue\"] unsafe fn drop_glue<T>(_:&mut T) {} ";
    const items =
        "struct R(*mut i32); struct U(*mut i32); impl D for R {fn release(&mut self){unsafe{*self.0=*self.0*10+2;}}} impl D for U {fn alternate(self:&Self){}} fn g(_x:R,_y:U){} fn f()->i32{let mut n=0; let l=&mut n as *mut i32; g(R(l),U(l)); n}";
    try @import("../programs.zig").expectSourceIn(.rust2024, traits ++ items, 12);
}
