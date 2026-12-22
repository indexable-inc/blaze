"""Writes recorded.zig: what the Mac's own programs answer to the cases below. Run it by hand after a new case:
python3 -I src/base/record.py > src/base/recorded.zig"""
import subprocess, sys
B = "\\"
sed = [
    (["s/a/b/"], "aaa\nxay"), (["-n", "s/a/b/gp"], "aaa\nxyz\n"), (["-e", "s/(/((/", "-e", "s/,/) 0& (/g"], "f(a, b, c)\n"),
    (["/^X\\(.*[^/]\\)\\/\\/*[^/][^/]*\\/*$/{\n\t s//\\1/\n\t q\n}\ns/.*/./; q"], "X/usr/lib/x/\nmore\n"),
    (["-n", "/^[_a-z]*_cv_[_a-z]*=/p"], "ac_cv_x=1\nac_x=2\n"), (["s|^[^:]*/||;s|:[^:]*/|, |g"], "a/b:c/d:e/f\n"),
    (["h;s/./-/g;s/^.../## /;s/...$/ ##/;p;x;p;x"], "## title. ##\n"), (["10a\\\n1.a\\\n2.b\n"], "\n".join(map(str, range(12))) + "\n"),
    (["$!N;s/\\n/+/"], "1\n2\n3\n4\n5\n"), ([":a\nN\n$!ba\ns/\\n/ /g"], "a\nb\nc\n"), (["t clear\n:clear\ns/^#define //\nt define\nb\n:define\ns/$/!/"], "#define X 1\nno\n"),
    (["/b/,/d/d"], "a\nb\nc\nd\ne\nb\nf\n"), (["2,3!d"], "1\n2\n3\n4\n"), (["2,1d"], "1\n2\n3\n"), (["y/abc/xyz/"], "aabbcc\n"),
    (["s/x*/-/g"], "abc\n"), (["s/b*/-/2"], "abbc\n"), (["s/[/]/x/g"], "a/b/c\n"), (["s,x\\,y,z,"], "x,y\n"), (["s/a\\/b/c/"], "a/b\n"),
    (["-n", "$="], "a\nb\nc\n"), (["G"], "a\nb\n"), (["-n", "H;${x;s/\\n/,/g;p;}"], "a\nb\n"), (["i\\\nfoo"], "a\n"), (["/a/c\\\nfoo"], "a\nb\n"),
    (["s/'/'\\\\\\\\''/g"], "it's\n"), (["s/\\(.\\)\\(.\\)/\\2\\1/g"], "abcde\n"), (["-E", "s/(a|ab)(c|bcd)/[\\1][\\2]/"], "abcd\n"), (["/x/!s/$/ no/"], "x\ny\n"),
    (["s/a/\\\n/g"], "1a2\n"), (["-n", "l"], "a\tb\n"), (["n;d"], "1\n2\n3\n4\n5\n"), (["s/[^\\n]*\\n//;P;D"], "1\n2\n"), (["$!{h;d;}\nx;G"], "1\n2\n3\n"),
    (["s/&/\\&amp;/"], "a&b\n"), (["3q"], "1\n2\n3\n4\n"), (["#n\np"], "a\n"),
    (["/^[ \t]*VPATH[ \t]*=[ \t]*/{\nh\ns///\ns/^/:/\ns/[ \t]*$/:/\ns/:\\$(srcdir):/:/g\ns/^:*//\ns/:*$//\nx\ns/\\(=[ \t]*\\).*/\\1/\nG\ns/\\n//\ns/^[^=]*=[ \t]*$//\n}"], "VPATH = $(srcdir)\nVPATH = a:b\n"),
]
awk = [
    (["{print $2, NF}"], "a b c\n\nd e\n"), (["-F:", "{print $1; n++} END {print n, NR}"], "a:b\nc\n"), (["BEGIN{x[\"a\"]=1; x[\"b\"]=2; for(k in x) n+=x[k]; print n, length(x)}"], ""),
    (["BEGIN { printf \"%5d|%-5s|%05.1f|%x|%c|%c|%%|%e\\n\", 42, \"ab\", 3.14159, 255, 65, \"xyz\", 1234.5 }"], ""), (["BEGIN{print 1e6, 1e20, 0.1, 100/3, 1e-5, 2^10, -7%3, (1==1.0), (\"a\"<\"b\"), (\"10\"<\"9\"), (10<9)}"], ""),
    (["$1 == 10 {print \"num\"} $1 == \"10\" {print \"str\"}"], "10\n10.0\n"), (["/a/,/b/"], "x\na\ny\nb\nz\n"), (["NR==2,NR==3{print NR\": \"$0}"], "p\nq\nr\ns\n"),
    (["{gsub(/o/,\"[&]\"); sub(\"l\",\"\\\\&\"); print}"], "hello world\n"), (["{ $3 = \"X\"; print; print NF; NF=2; print $0 }"], "a b c d\ne\n"),
    (["BEGIN{while((getline l < \"/etc/no-such\")>0) n++; print n+0, (getline l < \"/etc/no-such\")}"], ""), (["function f(a,  i){a[1]=5; i=3; return i*2} BEGIN{print f(z), z[1], i}"], ""),
    (["BEGIN{s=\"a@b@c\"; n=split(s,f,\"@\"); print n, f[1] f[3], substr(s,2,3), index(s,\"b\"), match(s,/b.*/), RSTART, RLENGTH, toupper(s)}"], ""),
    (["-v", "x=a\\tb", "BEGIN{print x; if (!(3 in q)) print \"no\"; q[1,2]=7; if ((1,2) in q) print \"yes\"; delete q; print length(q)}"], ""),
    (["{ line = $0 \"\"; nf = split(line, field, \"@\"); substed = 0; len = length(field[1]); for (i = 2; i < nf; i++) { key = field[i]; keylen = length(key); if (S_is_set[key]) { value = S[key]; line = substr(line, 1, len) \"\" value \"\" substr(line, len + keylen + 3); len += length(value) + length(field[++i]); substed = 1 } else len += 1 + keylen } print line } BEGIN { S[\"CC\"]=\"gcc\"; S_is_set[\"CC\"]=1; S[\"E\"]=\"\"; S_is_set[\"E\"]=1 }"], "cc = @CC@ x@y@E@z @CC@\n@NO@ a@b\n"),
    (["BEGIN{do {i++; if(i==2) continue; if(i>4) break; printf i \" \"} while(1); print \"\"; exit 3} END{print \"end\"}"], ""), (["{a[NR]=$0} END{for(i=NR;i>0;i--)print a[i]}"], "1\n2\n3"),
    (["!/^#/ && NF { print length, $NF; next } { print \"-\" }"], "# x\na bb\n\n"), (["BEGIN{print length(\"a\" \"b\") 1; print 1 \" \" -1; print 1-1, 2 -1; x=5; print x++ + ++x, x--, x^2, !x, -x}"], ""),
    (["BEGIN{print substr(\"hello\",-1) \"|\" substr(\"hello\",4,100) \"|\" substr(\"hello\",9)}"], ""), (["-F", "[ :]+", "{print $2}"], "a:  b c\n"), (["{print > \"/dev/stderr\"} END{print \"x\"}"], "a\n"),
    (["BEGIN{RS=\"\"}{print NR\":\"$1\",\"$NF}"], "a b\nc\n\n\nd e\n"), (["BEGIN { if (\"abc\" ~ /^a.c$/ && \"abc\" !~ \"d\") print ((1>2) ? \"y\" : \"n\") }"], ""), (["BEGIN{print index(\"a\\\\b\",\"\\\\\"), \"\\101\\/\\\"\"; print \"a\" > \"/dev/stdout\"}"], ""),
    (["{ print $1/$2 }"], "4 3\n8 2\n"), (["-f", "/dev/null"], "a\n"), (["BEGIN{getline; print \"got \" $0; getline x; print x, NR}"], "1\n2\n3\n"), (["{print (($1 in a) ? \"dup\" : \"new\"); a[$1]}"], "a\nb\na\n"),
    (["BEGIN{printf \"%s %d\\n\", \"n\", \"12abc\"; print 010+0, 1e3, 123456789, 0.000001234, 3.0, \"3.0\"+0, \"3.0\"}"], ""),
]
grep = [
    (["a"], "abc\nxyz\na\n"), (["-v", "a"], "abc\nxyz\n"), (["-c", "a"], "abc\nxyz\na\n"), (["-q", "z"], "abc\n"), (["-i", "ABC"], "xabc\n"), (["-n", "-e", "x", "-e", "b"], "abc\ny\nx\n"), (["-F", "a.b"], "axb\na.b\n"),
    (["-E", "a|c$"], "abc\nxc\nx\n"), (["-w", "foo"], "foobar\na foo b\nfoo\n"), (["-x", "ab"], "ab\nabc\n"), (["-o", "[0-9][0-9]*"], "a12b3\nx\n45\n"), (["^#define HAVE_"], "#define HAVE_X\n"), (["-l", "a"], "a\n"), (["conftest.$ac_ext\\|x"], "x\n"), (["-m", "1", "a"], "a\na\n"), (["-c", "zz"], "a\n"), (["-E", "a{2}"], "a\naa\n"),
]
core = [
    ("expr", ["a", ":", "\\(.\\)"], ""), ("expr", ["X/usr/lib", ":", "X\\(.*[^/]\\)//*[^/][^/]*/*$", "|", "Xfoo", ":", "X\\(//\\)[^/]"], ""), ("expr", ["1", "+", "2", "*", "3"], ""), ("expr", ["5", "%", "3", "=", "2"], ""), ("expr", ["abc", ":", "b"], ""), ("expr", ["0"], ""), ("expr", ["(", "1", "+", "1", ")", "*", "4"], ""), ("expr", ["", "|", "x"], ""), ("expr", ["a", "<", "b", "&", "7"], ""), ("expr", ["10", ">", "9"], ""), ("expr", ["a", ":", "a*"], ""),
    ("tr", ["a-z", "A-Z"], "hello\n"), ("tr", ["-d", "\\n"], "a\nb\n"), ("tr", ["-s", " "], "a   b  c\n"), ("tr", ["-c", "a-z0-9", "_"], "ab-c.d"), ("tr", ["-cs", "a-z", "\\n"], "ab12cd"), ("tr", [" ", "\\n"], "a b"), ("tr", ["abc", "x"], "aabbcc"), ("tr", ["[:lower:]", "[:upper:]"], "abC"), ("tr", ["-d", "\\015"], "a\r\n"), ("tr", ["=()<>'", "______"], "a=(b)<c>'"), ("tr", ["\"$as_cr_letters\"", "x"], "a_\"\n"),
    ("sort", [], "b\na\nc\na\n"), ("sort", ["-u"], "b\na\nb\n"), ("sort", ["-r", "-n"], "10\n9\n-1\n2.5\n"), ("sort", ["-t:", "-k2,2n"], "a:10\nb:9\nc:9\n"), ("sort", ["-k", "2"], "x b\ny a\n"), ("uniq", [], "a\na\nb\na\n"), ("uniq", ["-c"], "a\na\nb\n"), ("uniq", ["-d"], "a\na\nb\n"),
    ("cut", ["-d:", "-f1,3-"], "a:b:c:d\nxy\n"), ("cut", ["-c2-3"], "abcd\n"), ("cut", ["-d", " ", "-f", "2", "-s"], "a b\nc\n"), ("head", ["-n", "2"], "1\n2\n3\n"), ("head", ["-1"], "1\n2\n"), ("tail", ["-n", "2"], "1\n2\n3\n"), ("tail", ["-n", "+2"], "1\n2\n3\n"), ("tail", ["-1"], "1\n2"), ("wc", ["-l"], "a\nb\n"), ("wc", ["-c"], "a b\n"), ("wc", [], "a b\nc\n"),
    ("basename", ["/a/b.c", ".c"], ""), ("basename", ["/"], ""), ("basename", ["a/"], ""), ("dirname", ["/a/b"], ""), ("dirname", ["a"], ""), ("dirname", ["/a"], ""), ("dirname", ["a//b//"], ""), ("cat", ["-n"], "a\nb\n"), ("cat", [], "x"),
    ("printf", ["%s-%d %x\\n", "a", "12", "255"], ""), ("printf", ["%s\\n", "a", "b"], ""), ("printf", ["%b|", "a\\tb"], ""), ("printf", ["a\\101\\n"], ""), ("printf", ["%5.2s|%-4d|%04d", "abc", "3", "7"], ""), ("printf", ["%%\\\\"], ""), ("printf", ["%d", "'a"], ""),
]
def text(s): return '"' + "".join({"\n": "\\n", "\t": "\\t", "\r": "\\r", '"': '\\"', B: B + B}.get(c, c) if 32 <= ord(c) < 127 or c in "\n\t\r" else "\\x%02x" % ord(c) for c in s) + '"'
def row(program, args, given):
    r = subprocess.run([program, *args], input=given.encode(), capture_output=True, env={"PATH": "/usr/bin:/bin", "LC_ALL": "C"}, cwd="/var/empty")
    out = r.stdout.decode("latin1")
    if r.returncode and r.stderr: print(program, args, r.stderr.decode()[:200], file=sys.stderr)
    print(f"    .{{ .args = &.{{{' ' if args else ''}{', '.join(map(text, args))}{' ' if args else ''}}}, .input = {text(given)}, .output = {text(out)}, .status = {r.returncode} }},")
def table(name, program, cases):
    print(f"\npub const {name} = [_]Case{{")
    for args, given in cases: row(program, args, given)
    print("};")
print("//! Written by record.py from the Mac's own programs.\npub const Case = struct { args: []const []const u8, input: []const u8 = \"\", output: []const u8, status: u8 = 0 };")
table("sed", "/usr/bin/sed", sed)
table("awk", "/usr/bin/awk", awk)
table("grep", "/usr/bin/grep", grep)
print("\npub const core = [_]struct { []const u8, []const Case }{")
import os
for name in dict.fromkeys(c[0] for c in core):
    path = next(p for p in (f"/bin/{name}", f"/usr/bin/{name}") if os.path.exists(p))
    print(f'    .{{ "{name}", &.{{')
    for n, args, given in core:
        if n == name: row(path, args, given)
    print("    } },")
print("};")

print("""
pub fn check(cases: []const Case, name: []const u8, run: anytype) !void {
    const std = @import("std");
    const t = std.testing;
    const tool = @import("tool.zig");
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const env: tool.Env = .empty;
    for (cases) |case| {
        var it: tool.Tool = .{ .a = arena.allocator(), .name = name, .args = case.args, .env = &env, .out = .{ .fd = null }, .input = case.input };
        errdefer std.debug.print("{s} {f} {s}\\n", .{ name, std.json.fmt(case.args, .{}), it.why });
        const status = try run(&it);
        try t.expectEqualStrings(case.output, it.out.text.items);
        try t.expectEqual(case.status, status);
    }
}""")
