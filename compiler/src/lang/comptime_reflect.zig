// zig fmt: off
const std = @import("std");
const lang = @import("mod.zig");
const T = lang.Token;
const E = lang.Error;
const S = []const u8;
const A = std.mem.Allocator;
const Buf = std.ArrayList(u8);

const types=@import("comptime_types.zig");
const Field=types.Field;
const Constructor=struct{param:S,n:?S,body:S};
const Reflect = struct {
    a: A, structs: types.Records = .empty, region: bool = false,

    constructors:std.StringHashMapUnmanaged(Constructor)=.empty,
    instances:std.StringHashMapUnmanaged(S)=.empty,
    generated:Buf=.empty,
    cache:std.AutoHashMapUnmanaged([32]u8,S)=.empty,
    in_type:bool=false,

    // Collect generic declarations before expanding uses (including forward calls).
    fn collect(r:*Reflect,src:S) E!S {
        if(std.mem.indexOf(u8,src,"comptime")==null)return src;
        const ts=try lang.tokenize(r.a,src);
        var out:Buf=.empty;
        var pos:usize=0;
        const bad=error.InvalidBlazeSyntax;
        for(ts,0..) |tok,i|{
            const p=ts[i..];
            if(tok.start<pos or p.len<6 or !tok.is("comptime") or !p[1].is("fn") or !p[3].is("<"))continue;
            const e=try lang.match(p,3);
            if(e+5>=p.len or !p[e+1].is("(") or !p[e+2].is(")") or !p[e+3].is("->") or !p[e+4].is("type") or !p[e+5].is("{"))return bad;
            const n:?S=if(e==5)null else if(e==10 and p[5].is(",") and p[6].is("const") and p[8].is(":") and p[9].is("usize"))p[7].text else return bad;
            const end=try lang.match(p,e+5);
            var b=e+6;
            if(p[b].is("return"))b+=1;
            if(b+1>=end or !p[b].is("struct") or !p[b+1].is("{"))return bad;
            const close=try lang.match(p,b+1);
            if(close+1!=end and !(close+2==end and p[close+1].is(";")))return bad;
            const entry=try r.constructors.getOrPut(r.a,p[2].text);
            if(entry.found_existing)return bad;
            entry.value_ptr.*=.{.param=p[4].text,.n=n,.body=src[p[b+1].start..p[close].end]};
            try out.appendSlice(r.a,src[pos..if(i>0 and ts[i-1].is("pub"))ts[i-1].start else tok.start]);
            pos=p[end].end;
        }
        if(pos==0)return src;
        try out.appendSlice(r.a,src[pos..]);
        return out.items;
    }

    fn instantiate(r:*Reflect,p:[]const T,out:*Buf,depth:usize) E!usize {
        const a=r.a;
        const f=r.constructors.get(p[0].text).?;
        const end:usize=if(f.n==null)4 else 6;
        if(p.len<=end+2 or !p[end].is(">") or !p[end+1].is("(") or !p[end+2].is(")") or (end==6 and !p[4].is(",")))return error.InvalidBlazeSyntax;
        const n=if(f.n!=null)std.fmt.parseInt(usize,p[5].text,0) catch return error.ComptimeEvalError else 0;
        // Names resolve uniquely in this expansion. Normalize const arguments
        // before looking up an already evaluated template.
        const key=try std.fmt.allocPrint(a,"{s}::{s}::{d}",.{p[0].text,p[3].text,n});
        if(r.instances.get(key))|name|{
            try out.appendSlice(a,name);
            return end+2;
        }
        var body:Buf=.empty;
        var pos:usize=0;
        for(try lang.tokenize(a,f.body))|tok|{
            const ty=tok.is(f.param);
            if(!ty and !(f.n!=null and tok.is(f.n.?)))continue;
            try body.appendSlice(a,f.body[pos..tok.start]);
            if(ty)try body.appendSlice(a,p[3].text) else try body.print(a,"{d}",.{n});
            pos=tok.end;
        }
        try body.appendSlice(a,f.body[pos..]);
        const prev=r.in_type;
        r.in_type=true;
        defer r.in_type=prev;
        const fields=try r.expand(body.items,depth+1);
        // Structural ValId: length-delimited tokens exclude trivia and preserve
        // token boundaries. Cache concrete definitions within this expansion.
        var h=std.crypto.hash.Blake3.init(.{});
        h.update("blaze.struct.v1");
        for(try lang.tokenize(a,fields))|tok|{
            var len:[8]u8=undefined;
            std.mem.writeInt(u64,&len,tok.text.len,.little);
            h.update(&len);
            h.update(tok.text);
        }
        var id:[32]u8=undefined;
        h.final(&id);
        const entry=try r.cache.getOrPut(a,id);
        if(!entry.found_existing){
            const name=try std.fmt.allocPrint(a,"__Blaze_{s}",.{std.fmt.bytesToHex(id,.lower)});
            entry.value_ptr.*=name;
            const def=try std.fmt.allocPrint(a,"pub struct {s} {s}\n",.{name,fields});
            try r.describe(def,try lang.tokenize(a,def),0,false,&r.generated);
            try r.generated.appendSlice(a,def);
        }
        try r.instances.put(a,key,entry.value_ptr.*);
        try out.appendSlice(a,entry.value_ptr.*);
        return end+2;
    }

    fn describe(r: *Reflect, src:S, t:[]const T, start:usize, soa:bool, out:*Buf) E!void {
        var i=start;
        while(i<t.len and !t[i].is("struct") and !t[i].is("enum")) : (i+=1) {
            if(t[i].is("{") or t[i].is(";")) return error.InvalidBlazeSyntax;
        }
        if(i+2>=t.len or !t[i+2].is("{")) return error.InvalidBlazeSyntax;
        const name=t[i+1].text;
        const end=try lang.match(t,i+2);
        if(t[i].is("enum")){
            if(soa)return error.InvalidBlazeSyntax;
            return r.structs.put(r.a,name,try types.enumeration(r.a,src,t[i+3..end]));
        }
        i+=3;
        var fields:std.ArrayList(Field)=.empty;
        while(i<end){
            if(t[i].is("pub")) i+=1;
            if(i+2>=end or !t[i+1].is(":")) return error.InvalidBlazeSyntax;
            const f=t[i].text;
            i+=2;
            const from=i;
            var depth:usize=0;
            while(i<end and !(depth==0 and t[i].is(","))) : (i+=1) {
                if(t[i].is("(") or t[i].is("[")) i=try lang.match(t,i)
                else if(t[i].is("<")) depth+=1 else if(t[i].is(">")) depth-|=1 else if(t[i].is(">>")) depth-|=2;
            }
            if(i==from) return error.InvalidBlazeSyntax;
            const suffix:S=for([_]S{"ss","sh","ch","x","z"}) |s| {
                if(f.len>1 and std.mem.endsWith(u8,f,s)) break "es";
            } else "s";
            try fields.append(r.a,.{.name=f,.ty=src[t[from].start..t[i-1].end],.col=try std.mem.concat(r.a,u8,&.{f,suffix})});
            i+=1;
        }
        try r.structs.put(r.a,name,.{.fields=fields.items});
        if(!soa) return;
        if(fields.items.len==0) return error.InvalidBlazeSyntax;
        const a=r.a;
        try out.print(a,"pub struct {s}Soa {{",.{name});
        for(fields.items) |f| try out.print(a,"pub {s}: Vec<{s}>, ",.{f.col,f.ty});
        try out.print(a,"}} impl {s}Soa {{ pub fn new() -> Self {{ Self {{",.{name});
        for(fields.items) |f| try out.print(a,"{s}: Vec::new(), ",.{f.col});
        try out.print(a,"}} }} pub fn push(&mut self, item: {s}) {{",.{name});
        for(fields.items) |f| try out.print(a,"self.{s}.push(item.{s}); ",.{f.col,f.name});
        try out.print(a,"}} pub fn len(&self) -> usize {{ self.{s}.len() }} pub fn is_empty(&self) -> bool {{ self.len() == 0 }} pub fn get(&self, idx: usize) -> {s} {{ {s} {{",.{fields.items[0].col,name,name});
        for(fields.items) |f| try out.print(a,"{s}: self.{s}[idx], ",.{f.name,f.col});
        try out.appendSlice(a,"} } ");
        for(fields.items) |f| try out.print(a,"pub fn {s}_slice(&self) -> &[{s}] {{ self.{s}.as_slice() }} ",.{f.col,f.ty,f.col});
        try out.appendSlice(a,"}\n");
    }
    fn expand(r:*Reflect,src:S,depth:usize) E!S {
        if(depth>64) return error.InvalidBlazeSyntax;
        const a=r.a;
        const t=try lang.tokenize(a,src);
        var out:Buf=.empty;
        var cursor:usize=0;
        var i:usize=0;
        while(i<t.len):(i+=1){
            const p=t[i..];
            if(p.len>=2 and p[0].is(".") and p[1].is("do")){
                try out.appendSlice(a,src[cursor..p[0].start]); try out.appendSlice(a,".next().unwrap()"); i+=1;
            } else if(p.len>=9 and p[0].is("region") and p[2].is("=") and p[3].is("Arena") and p[4].is("::") and p[6].is("(")){
                r.region=true;
                const b=(try lang.match(p,6))+1;
                if(b>=p.len or !p[b].is("{")) return error.InvalidBlazeSyntax;
                const e=try lang.match(p,b);
                try out.appendSlice(a,src[cursor..p[0].start]);
                try out.print(a,"{{ let mut {s} = __BlazeArena{s}; let __blaze_reg = {{ {s} }}; {s}.reset(); __blaze_reg }}",.{p[1].text,src[p[4].start..p[b-1].end],try r.expand(src[p[b].end..p[e].start],depth+1),p[1].text});
                i+=e;
            } else if(p.len>=7 and p[0].is("field_count") and p[1].is("::") and p[2].is("<") and p[4].is(">") and p[5].is("(") and p[6].is(")")){
                const fs=(r.structs.get(p[3].text) orelse return error.ReflectUnknownStruct).fields;
                try out.appendSlice(a,src[cursor..p[0].start]); try out.print(a,"{d}",.{fs.len}); i+=6;
            } else if(p.len>=8 and p[0].is("inline") and p[1].is("for") and p[3].is("in")){
                const q=try types.query(src,p[4..]);
                const fs:?[]const Field=if(q)|info|try info.collection(r.structs,p[4..]) else if(p.len>=12 and p[4].is("fields_of") and p[5].is("::") and p[6].is("<") and p[8].is(">") and p[9].is("(") and p[10].is(")")) (r.structs.get(p[7].text) orelse return error.ReflectUnknownStruct).fields else null;
                const b:usize=if(q)|info|5+info.key else if(fs!=null) 11 else 7;
                if(b>=p.len or !p[b].is("{") or (fs==null and !p[5].is(".."))) return error.InvalidBlazeSyntax;
                const e=try lang.match(p,b);
                const lo=if(fs!=null) 0 else std.fmt.parseInt(usize,p[4].text,10) catch return error.ComptimeEvalError;
                const hi=if(fs) |fields| fields.len else std.fmt.parseInt(usize,p[6].text,10) catch return error.ComptimeEvalError;
                if((hi-|lo)>65536) return error.ComptimeEvalError;
                try out.appendSlice(a,src[cursor..p[0].start]); if(!r.in_type)try out.appendSlice(a,"{ ");
                for(@min(lo,hi)..hi) |idx| {
                    var body:Buf=.empty;
                    var pos=p[b].end;
                    var j=b+1;
                    while(j<e):(j+=1){
                        if(fs!=null and j+2<e and p[j].is("{") and (p[j-1].is(".") or r.in_type) and p[j+1].is(p[2].text) and p[j+2].is("}")){
                            try body.appendSlice(a,src[pos..p[j].start]); try body.appendSlice(a,fs.?[idx].name); j+=2;
                        } else if(p[j].is(p[2].text) and !p[j-1].is(".")){
                            try body.appendSlice(a,src[pos..p[j].start]);
                            if(fs) |fields| {
                                if(j+2>=e or !p[j+1].is(".")) return error.InvalidBlazeSyntax;
                                j+=2;
                                try types.member(a,r.structs,&body,fields,idx,p[j].text);
                            } else try body.print(a,"{d}",.{idx});
                        } else continue;
                        pos=p[j].end;
                    }
                    try body.appendSlice(a,src[pos..p[e].start]);
                    try out.appendSlice(a,try r.expand(body.items,depth+1));
                }
                if(!r.in_type)try out.appendSlice(a," }"); i+=e;
            } else if(try types.query(src,p))|info|{
                try out.appendSlice(a,src[cursor..p[0].start]);
                i+=try info.emit(a,r.structs,p,&out);
            } else if(p.len>=3 and p[1].is("::") and p[2].is("<") and r.constructors.contains(p[0].text)){
                try out.appendSlice(a,src[cursor..p[0].start]);
                i+=try r.instantiate(p,&out,depth);
            } else continue;
            cursor=t[i].end;
        }
        if(cursor==0) return src;
        try out.appendSlice(a,src[cursor..]); return out.items;
    }
};

// Token offsets are stable resume points. A loop's closing token is a
// separate state so a yield immediately before it resumes at the back edge.
const Machine = struct {
    a: A, src: S, t: []const T,
    fields: Buf = .empty, init: Buf = .empty, code: Buf = .empty,
    names: std.StringHashMapUnmanaged(void) = .empty,
    const invalid = error.InvalidBlazeSyntax;
    fn field(m: *Machine, name: S, ty: S, initial: S) E!void {
        if ((try m.names.getOrPut(m.a,name)).found_existing) return invalid;
        try m.fields.print(m.a,", {s}: {s}",.{name,ty});
        try m.init.print(m.a,", {s}: {s}",.{name,initial});
    }
    fn expr(m: *Machine, start: usize, end: usize) E!void {
        if (start >= end) return invalid;
        var pos = m.t[start].start;
        for (m.t[start..end],start..) |tok,i| {
            if (m.names.contains(tok.text) and !m.t[i-1].is(".") and !m.t[i-1].is("::")) {
                try m.code.appendSlice(m.a,m.src[pos..tok.start]);
                try m.code.appendSlice(m.a,"self.");
                pos = tok.start;
            }
        }
        try m.code.appendSlice(m.a,m.src[pos..m.t[end-1].end]);
    }
    fn block(m: *Machine, first: usize, end: usize, result: S, depth: usize) E!void {
        if (depth > 128) return invalid;
        var i = first;
        const t = m.t;
        while (i < end) {
            try m.code.print(m.a,"if self.__pc == {d} {{ ",.{i});
            if (t[i].is("while")) {
                var open = i+1;
                while (open < end and !t[open].is("{")) open+=1;
                if (open >= end) return invalid;
                const close = try lang.match(t,open);
                if (close >= end) return invalid;
                try m.code.appendSlice(m.a,"if ");
                try m.expr(i+1,open);
                try m.code.print(m.a," {{ self.__pc = {d}; }} else {{ self.__pc = {d}; }} }} ",.{open+1,close+1});
                try m.block(open+1,close,result,depth+1);
                try m.code.print(m.a,"if self.__pc == {d} {{ self.__pc = {d}; }} ",.{close,i});
                i = close+1;
                continue;
            }
            var semi = i;
            while (semi < end and !t[semi].is(";")) {
                if (t[semi].is("{") or t[semi].is("(") or t[semi].is("[")) semi = try lang.match(t,semi);
                semi+=1;
            }
            if (semi >= end) return invalid;
            try m.code.print(m.a,"self.__pc = {d}; ",.{semi+1});
            if (t[i].is("let")) {
                const n = i+1+@as(usize,@intFromBool(t[i+1].is("mut")));
                var eq = n+1;
                while (eq < semi and !t[eq].is("=")) eq+=1;
                if (eq+1 >= semi) return invalid;
                const ty = if (eq > n+2 and t[n+1].is(":")) m.src[t[n+2].start..t[eq-1].end]
                    else if (t[eq+1].is("true") or t[eq+1].is("false")) "bool" else result;
                try m.field(t[n].text,ty,if (std.mem.eql(u8,ty,"bool")) "false" else "0");
                try m.code.print(m.a,"self.{s} = ",.{t[n].text});
                try m.expr(eq+1,semi);
            } else if (t[i].is("yield")) {
                try m.code.appendSlice(m.a,"return Some(");
                try m.expr(i+1,semi);
                try m.code.append(m.a,')');
            } else try m.expr(i,semi);
            try m.code.appendSlice(m.a,"; } ");
            i = semi+1;
        }
    }
};

fn machines(a: A, src: S) E!S {
    const t = try lang.tokenize(a,src);
    var out: Buf = .empty;
    var pos: usize = 0;
    for (t,0..) |tok,i| {
        if (!tok.is("machine") or tok.start < pos or i+1 >= t.len or !t[i+1].is("fn")) continue;
        if (i+3 >= t.len or !t[i+3].is("(")) return Machine.invalid;
        const name = t[i+2].text;
        const p = try lang.match(t,i+3);
        if (p+3 >= t.len or !t[p+1].is("->") or !t[p+3].is("{")) return Machine.invalid;
        const result = t[p+2].text;
        const end = try lang.match(t,p+3);
        var m: Machine = .{.a=a,.src=src,.t=t};
        var j = i+4;
        while (j < p) {
            if (t[j].is("mut")) j+=1;
            if (j+2 >= p or !t[j+1].is(":")) return Machine.invalid;
            try m.field(t[j].text,t[j+2].text,t[j].text);
            j+=3;
            if (j < p and !t[j].is(",")) return Machine.invalid;
            j+=1;
        }
        try m.block(p+4,end,result,0);
        const public = i>0 and t[i-1].is("pub");
        try out.appendSlice(a,src[pos..tok.start]);
        try out.print(a,"struct __BlazeMachine_{s} {{ __pc: usize{s} }} impl __BlazeMachine_{s} {{ pub fn next(&mut self) -> Option<{s}> {{ while self.__pc < {d} {{ {s} }} None }} }} ",.{name,m.fields.items,name,result,end,m.code.items});
        if (public) try out.appendSlice(a,"pub ");
        try out.print(a,"fn {s} -> __BlazeMachine_{s} {{ __BlazeMachine_{s} {{ __pc: {d}{s} }} }}",.{src[t[i+2].start..t[p].end],name,name,p+4,m.init.items});
        pos = t[end].end;
    }
    if (pos == 0) return src;
    try out.appendSlice(a,src[pos..]);
    return out.items;
}

// Bounded, checked interpreter. The variable stack is shared by frames but lookup stops at base.
const Eval = struct {
    const bad = error.ComptimeEvalError;
    const Val = struct {
        n:i64, boolean:bool=false,
        fn flag(b:bool) Val { return .{.n=@intFromBool(b),.boolean=true}; }
    };
    const Var = struct { name:S, v:Val, mutable:bool=false };
    const Fn = struct { name:usize, body:usize, end:usize };
    const ops = [_]S{"||","&&","==","!=","<",">","<=",">=","|","^","&","<<",">>","+","-","*","/","%"};
    const prec = [_]u8{1,2,3,3,3,3,3,3,4,5,6,7,7,8,8,9,9,9};
    a:A, t:[]T, i:usize=0, fuel:usize=100000, depth:usize=0, base:usize=0,
    vars:std.ArrayList(Var)=.empty, funcs:std.ArrayList(Fn)=.empty, ret:?Val=null, skip:bool=false,
    fn at(e:*Eval,s:S) bool { return e.i<e.t.len and e.t[e.i].is(s); }
    fn eat(e:*Eval,s:S) bool { if(!e.at(s)) return false; e.i+=1; return true; }
    fn need(e:*Eval,s:S) E!void { if(!e.eat(s)) return bad; }
    fn take(e:*Eval) E!S { if(e.i>=e.t.len) return bad; e.i+=1; return e.t[e.i-1].text; }
    fn tick(e:*Eval) E!void { if(e.fuel==0 or e.depth>=192) return bad; e.fuel-=1; }
    fn lookup(e:*Eval,name:S) E!usize {
        var i=e.vars.items.len; while(i>e.base){i-=1; if(std.mem.eql(u8,e.vars.items[i].name,name))return i;} return bad;
    }
    fn func(e:*Eval,name:S) ?Fn { for(e.funcs.items)|f| if(e.t[f.name].is(name)) return f; return null; }
    fn apply(k:usize,x:i64,y:i64) E!Val {
        const shift:u6=if(k==11 or k==12) std.math.cast(u6,y) orelse return bad else 0;
        return switch(k){
            0=>Val.flag(x!=0 or y!=0),1=>Val.flag(x!=0 and y!=0),2=>Val.flag(x==y),3=>Val.flag(x!=y),
            4=>Val.flag(x<y),5=>Val.flag(x>y),6=>Val.flag(x<=y),7=>Val.flag(x>=y),
            else=>.{.n=switch(k){
                8=>x|y,9=>x^y,10=>x&y,11=>if((x<<shift)>>shift==x) x<<shift else return bad,12=>x>>shift,
                13=>std.math.add(i64,x,y) catch return bad,14=>std.math.sub(i64,x,y) catch return bad,
                15=>std.math.mul(i64,x,y) catch return bad,
                16,17=>if(y==0 or (x==std.math.minInt(i64) and y == -1)) return bad else if(k==16) @divTrunc(x,y) else @rem(x,y),
                else=>return bad,
            }},
        };
    }
    fn expr(e:*Eval,min:u8) E!Val {
        try e.tick(); e.depth+=1; defer e.depth-=1;
        var v=try e.atom();
        while(e.ret==null){
            const k=for(ops,0..) |op,j| {if(e.at(op))break j;}else break;
            if(prec[k]<min or (e.i+1<e.t.len and e.t[e.i+1].is("=")))break;
            e.i+=1; const prev=e.skip;
            e.skip=prev or (k==0 and v.n!=0) or (k==1 and v.n==0);
            const rhs=try e.expr(prec[k]+1); e.skip=prev;
            if(!prev)v=try apply(k,v.n,rhs.n);
        }
        return v;
    }
    fn call(e:*Eval,f:Fn) E!Val {
        const mark=e.vars.items.len; defer e.vars.shrinkRetainingCapacity(mark);
        try e.need("("); var p=f.name+2;
        while(!e.eat(")")){
            if(p>=f.body or e.t[p].is(")"))return bad;
            const mut=e.t[p].is("mut"); if(mut)p+=1; if(p>=f.body)return bad;
            const arg=try e.expr(1);
            try e.vars.append(e.a,.{.name=e.t[p].text,.v=arg,.mutable=mut});
            while(p<f.body and !e.t[p].is(",") and !e.t[p].is(")"))p+=1;
            if(p<f.body and e.t[p].is(","))p+=1;
            if(!e.at(")"))try e.need(",");
        }
        if(p>=f.body or !e.t[p].is(")"))return bad;
        const pos=e.i; const base=e.base; e.i=f.body; e.base=mark;
        defer {e.i=pos;e.base=base;e.ret=null;}
        const v=try e.block(); return e.ret orelse v;
    }
    fn atom(e:*Eval) E!Val {
        if(e.eat("(")){const v=try e.expr(1); try e.need(")");return v;}
        if(e.eat("-"))return if(e.skip) try e.expr(10) else apply(14,0,(try e.expr(10)).n);
        if(e.eat("!")){const v=try e.expr(10);return if(v.boolean) Val.flag(v.n==0) else .{.n=~v.n};}
        if(e.eat("true"))return Val.flag(true); if(e.eat("false"))return Val.flag(false);
        if(e.eat("if")){
            const cond=(try e.expr(1)).n!=0; const prev=e.skip; defer e.skip=prev;
            e.skip=prev or !cond; const yes=try e.block(); if(!e.eat("else"))return yes;
            e.skip=prev or cond; const no=if(e.at("if"))try e.expr(1) else try e.block(); return if(cond)yes else no;
        }
        if(e.at("{"))return e.block();
        const name=try e.take();
        if(e.at("("))return e.call(e.func(name) orelse return bad);
        if(e.skip)return .{.n=0};
        if(std.ascii.isDigit(name[0]))return .{.n=std.fmt.parseInt(i64,name,0) catch return bad};
        return e.vars.items[try e.lookup(name)].v;
    }
    fn block(e:*Eval) E!Val {
        try e.tick(); e.depth+=1; defer e.depth-=1;
        const mark=e.vars.items.len; defer e.vars.shrinkRetainingCapacity(mark);
        const end=(lang.match(e.t,e.i) catch return bad)+1; try e.need("{");
        var v=Val{.n=0}; if(e.skip){e.i=end;return v;}
        while(!e.eat("}")){
            try e.tick();
            if(e.eat("let")){
                const mut=e.eat("mut"); const name=try e.take(); if(e.eat(":"))_=try e.take();
                try e.need("="); const init=try e.expr(1);
                try e.vars.append(e.a,.{.name=name,.v=init,.mutable=mut});
            }else if(e.eat("while")){
                const cond=e.i;
                while(true){e.i=cond; if((try e.expr(1)).n==0){e.i=(lang.match(e.t,e.i) catch return bad)+1;break;}
                    _=try e.block(); if(e.ret!=null)break;}
            }else if(e.eat("for")){
                const name=try e.take(); try e.need("in"); var n=(try e.expr(1)).n; try e.need(".."); const stop=(try e.expr(1)).n;
                const body=e.i; e.i=(lang.match(e.t,body) catch return bad)+1;
                while(n<stop):(n+=1){e.i=body;try e.vars.append(e.a,.{.name=name,.v=.{.n=n}});_=try e.block();_=e.vars.pop();if(e.ret!=null)break;}
            }else if(e.eat("return")){e.ret=try e.expr(1);}
            else if(e.i+1<e.t.len and (e.t[e.i+1].is("=") or (e.i+2<e.t.len and e.t[e.i+2].is("=")))){
                const idx=try e.lookup(try e.take());const old=e.vars.items[idx];if(!old.mutable)return bad;
                const k:?usize=for(ops,0..) |op,j| {if(e.eat(op))break j;}else null;
                try e.need("=");const rhs=try e.expr(1);e.vars.items[idx].v=if(k)|j|try apply(j,old.v.n,rhs.n) else rhs;
            }else v=try e.expr(1);
            if(e.ret!=null){e.i=end;break;} _=e.eat(";");
        }
        return v;
    }
};
fn fold(arena:A,src:S) E!S {
    if(std.mem.indexOf(u8,src,"comptime")==null)return src;
    var e=Eval{.a=arena,.t=try lang.tokenize(arena,src)}; const t=e.t;
    for(t,0..) |tok,i| {
        if(!tok.is("comptime") or i+3>=t.len or !t[i+1].is("fn"))continue;
        var b=i+3;while(b<t.len and !t[b].is("{"))b+=1;if(b==t.len)return Eval.bad;
        if(e.func(t[i+2].text)!=null or !t[i+3].is("("))return Eval.bad;
        try e.funcs.append(arena,.{.name=i+2,.body=b,.end=try lang.match(t,b)});
    }
    var out:Buf=.empty; var last:usize=0;
    while(e.i<t.len){
        const start=e.i;const tok=t[start];const ct=e.eat("comptime");
        if(ct and e.eat("fn")){
            if(e.i>=t.len)return Eval.bad;
            e.i=(e.func(t[e.i].text) orelse return Eval.bad).end+1;
            const begin=if(start>0 and t[start-1].is("pub")) t[start-1].start else tok.start;
            try out.appendSlice(arena,src[last..begin]);
        }else if((ct and e.at("{")) or (!ct and e.func(tok.text)!=null and start+1<t.len and t[start+1].is("("))){
            try out.appendSlice(arena,src[last..tok.start]);const value=try e.expr(10);const v=e.ret orelse value;e.ret=null;
            if(v.boolean)try out.appendSlice(arena,if(v.n!=0)"true" else "false") else try out.print(arena,"{d}",.{v.n});
        }else {if(!ct)e.i+=1;continue;}
        last=t[e.i-1].end;
    }
    if(last==0)return src;
    try out.appendSlice(arena,src[last..]);return out.items;
}

pub fn transform(gpa:A,src:S) E!?[]u8 {
    var arena=std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a=arena.allocator();
    var r:Reflect=.{.a=a};
    const t=try lang.tokenize(a,src);
    var items:Buf=.empty;
    var stripped:Buf=.empty;
    var pos:usize=0;
    for(t,0..) |tok,i| {
        const p=t[i..];
        if(!tok.is("#") or p.len<6 or !p[1].is("[")) continue;
        const soa=p.len>=7 and p[2].is("repr") and p[3].is("(") and p[4].is("soa") and p[5].is(")") and p[6].is("]");
        if(!soa and !(p[2].is("blaze") and p[3].is("::") and p[4].is("reflect") and p[5].is("]"))) continue;
        const n:usize=if(soa) 7 else 6;
        try r.describe(src,t,i+n,soa,&items);
        try stripped.appendSlice(a,src[pos..tok.start]); pos=p[n-1].end;
    }
    if(pos!=0) try stripped.appendSlice(a,src[pos..]);
    const expanded=try r.expand(try r.collect(if(pos==0) src else stripped.items),0);
    try items.appendSlice(a,r.generated.items);
    const result=try machines(a,try fold(a,expanded));
    if(r.region) try items.appendSlice(a,
        "struct __BlazeArena { data: Vec<i64> } impl __BlazeArena { fn new() -> Self { Self { data: Vec::new() } } " ++
        "fn with_capacity(n: usize) -> Self { Self { data: Vec::with_capacity(n) } } " ++
        "fn alloc(&mut self, val: i64) -> usize { let idx = self.data.len(); self.data.push(val); idx } " ++
        "fn get(&self, idx: usize) -> i64 { self.data[idx] } fn used(&self) -> usize { self.data.len() } fn reset(&mut self) { self.data.clear(); } }\n");
    if(items.items.len==0) return if(std.mem.eql(u8,result,src)) null else try gpa.dupe(u8,result);
    const at=lang.findInsertAfterInnerAttrs(result);
    return try std.mem.concat(gpa,u8,&.{result[0..at],items.items,result[at..]});
}
