//! Written by record.zig from the Mac's own programs.
pub const Case = struct { args: []const []const u8, input: []const u8 = "", output: []const u8, status: u8 = 0 };

pub const sed = [_]Case{
    .{ .args = &.{"s/a/b/"}, .input = "aaa\nxay", .output = "baa\nxby", .status = 0 },
    .{ .args = &.{ "-n", "s/a/b/gp" }, .input = "aaa\nxyz\n", .output = "bbb\n", .status = 0 },
    .{
        .args = &.{ "-e", "s/(/((/", "-e", "s/,/) 0& (/g" },
        .input = "f(a, b, c)\n",
        .output = "f((a) 0, ( b) 0, ( c)\n",
        .status = 0,
    },
    .{
        .args = &.{"/^X\\(.*[^/]\\)\\/\\/*[^/][^/]*\\/*$/{\n\t s//\\1/\n\t q\n}\ns/.*/./; q"},
        .input = "X/usr/lib/x/\nmore\n",
        .output = "/usr/lib\n",
        .status = 0,
    },
    .{
        .args = &.{ "-n", "/^[_a-z]*_cv_[_a-z]*=/p" },
        .input = "ac_cv_x=1\nac_x=2\n",
        .output = "ac_cv_x=1\n",
        .status = 0,
    },
    .{ .args = &.{"s|^[^:]*/||;s|:[^:]*/|, |g"}, .input = "a/b:c/d:e/f\n", .output = "b, d, f\n", .status = 0 },
    .{
        .args = &.{"h;s/./-/g;s/^.../## /;s/...$/ ##/;p;x;p;x"},
        .input = "## title. ##\n",
        .output = "## ------ ##\n## title. ##\n## ------ ##\n",
        .status = 0,
    },
    .{
        .args = &.{"10a\\\n1.a\\\n2.b\n"},
        .input = "0\n1\n2\n3\n4\n5\n6\n7\n8\n9\n10\n11\n",
        .output = "0\n1\n2\n3\n4\n5\n6\n7\n8\n9\n1.a\n2.b\n10\n11\n",
        .status = 0,
    },
    .{ .args = &.{"$!N;s/\\n/+/"}, .input = "1\n2\n3\n4\n5\n", .output = "1+2\n3+4\n5\n", .status = 0 },
    .{ .args = &.{":a\nN\n$!ba\ns/\\n/ /g"}, .input = "a\nb\nc\n", .output = "a b c\n", .status = 0 },
    .{
        .args = &.{"t clear\n:clear\ns/^#define //\nt define\nb\n:define\ns/$/!/"},
        .input = "#define X 1\nno\n",
        .output = "X 1!\nno\n",
        .status = 0,
    },
    .{ .args = &.{"/b/,/d/d"}, .input = "a\nb\nc\nd\ne\nb\nf\n", .output = "a\ne\n", .status = 0 },
    .{ .args = &.{"2,3!d"}, .input = "1\n2\n3\n4\n", .output = "2\n3\n", .status = 0 },
    .{ .args = &.{"2,1d"}, .input = "1\n2\n3\n", .output = "1\n3\n", .status = 0 },
    .{ .args = &.{"y/abc/xyz/"}, .input = "aabbcc\n", .output = "xxyyzz\n", .status = 0 },
    .{ .args = &.{"s/x*/-/g"}, .input = "abc\n", .output = "-a-b-c-\n", .status = 0 },
    .{ .args = &.{"s/b*/-/2"}, .input = "abbc\n", .output = "a-c\n", .status = 0 },
    .{ .args = &.{"s/[/]/x/g"}, .input = "a/b/c\n", .output = "axbxc\n", .status = 0 },
    .{ .args = &.{"s,x\\,y,z,"}, .input = "x,y\n", .output = "z\n", .status = 0 },
    .{ .args = &.{"s/a\\/b/c/"}, .input = "a/b\n", .output = "c\n", .status = 0 },
    .{ .args = &.{ "-n", "$=" }, .input = "a\nb\nc\n", .output = "3\n", .status = 0 },
    .{ .args = &.{"G"}, .input = "a\nb\n", .output = "a\n\nb\n\n", .status = 0 },
    .{ .args = &.{ "-n", "H;${x;s/\\n/,/g;p;}" }, .input = "a\nb\n", .output = ",a,b\n", .status = 0 },
    .{ .args = &.{"i\\\nfoo"}, .input = "a\n", .output = "foo\na\n", .status = 0 },
    .{ .args = &.{"/a/c\\\nfoo"}, .input = "a\nb\n", .output = "foo\nb\n", .status = 0 },
    .{ .args = &.{"s/'/'\\\\\\\\''/g"}, .input = "it's\n", .output = "it'\\\\''s\n", .status = 0 },
    .{ .args = &.{"s/\\(.\\)\\(.\\)/\\2\\1/g"}, .input = "abcde\n", .output = "badce\n", .status = 0 },
    .{ .args = &.{ "-E", "s/(a|ab)(c|bcd)/[\\1][\\2]/" }, .input = "abcd\n", .output = "[a][bcd]\n", .status = 0 },
    .{ .args = &.{"/x/!s/$/ no/"}, .input = "x\ny\n", .output = "x\ny no\n", .status = 0 },
    .{ .args = &.{"s/a/\\\n/g"}, .input = "1a2\n", .output = "1\n2\n", .status = 0 },
    .{ .args = &.{ "-n", "l" }, .input = "a\tb\n", .output = "a\\tb$\n", .status = 0 },
    .{ .args = &.{"n;d"}, .input = "1\n2\n3\n4\n5\n", .output = "1\n3\n5\n", .status = 0 },
    .{ .args = &.{"s/[^\\n]*\\n//;P;D"}, .input = "1\n2\n", .output = "1\n2\n", .status = 0 },
    .{ .args = &.{"$!{h;d;}\nx;G"}, .input = "1\n2\n3\n", .output = "2\n3\n", .status = 0 },
    .{ .args = &.{"s/&/\\&amp;/"}, .input = "a&b\n", .output = "a&amp;b\n", .status = 0 },
    .{ .args = &.{"3q"}, .input = "1\n2\n3\n4\n", .output = "1\n2\n3\n", .status = 0 },
    .{ .args = &.{"#n\np"}, .input = "a\n", .output = "a\n", .status = 0 },
    .{
        .args = &.{"/^[ \t]*VPATH[ \t]*=[ \t]*/{\nh\ns///\ns/^/:/\ns/[ \t]*$/:/\ns/:\\$(srcdir):/:/g\ns/^:*//\ns/:*$//\nx\ns/\\(=[ \t]*\\).*/\\1/\nG\ns/\\n//\ns/^[^=]*=[ \t]*$//\n}"},
        .input = "VPATH = $(srcdir)\nVPATH = a:b\n",
        .output = "\nVPATH = a:b\n",
        .status = 0,
    },
};

pub const awk = [_]Case{
    .{ .args = &.{"{print $2, NF}"}, .input = "a b c\n\nd e\n", .output = "b 3\n 0\ne 2\n", .status = 0 },
    .{
        .args = &.{ "-F:", "{print $1; n++} END {print n, NR}" },
        .input = "a:b\nc\n",
        .output = "a\nc\n2 2\n",
        .status = 0,
    },
    .{
        .args = &.{"BEGIN{x[\"a\"]=1; x[\"b\"]=2; for(k in x) n+=x[k]; print n, length(x)}"},
        .input = "",
        .output = "3 2\n",
        .status = 0,
    },
    .{
        .args = &.{"BEGIN { printf \"%5d|%-5s|%05.1f|%x|%c|%c|%%|%e\\n\", 42, \"ab\", 3.14159, 255, 65, \"xyz\", 1234.5 }"},
        .input = "",
        .output = "   42|ab   |003.1|ff|A|x|%|1.234500e+03\n",
        .status = 0,
    },
    .{
        .args = &.{"BEGIN{print 1e6, 1e20, 0.1, 100/3, 1e-5, 2^10, -7%3, (1==1.0), (\"a\"<\"b\"), (\"10\"<\"9\"), (10<9)}"},
        .input = "",
        .output = "1000000 100000000000000000000 0.1 33.3333 1e-05 1024 -1 1 1 1 0\n",
        .status = 0,
    },
    .{
        .args = &.{"$1 == 10 {print \"num\"} $1 == \"10\" {print \"str\"}"},
        .input = "10\n10.0\n",
        .output = "num\nstr\nnum\n",
        .status = 0,
    },
    .{ .args = &.{"/a/,/b/"}, .input = "x\na\ny\nb\nz\n", .output = "a\ny\nb\n", .status = 0 },
    .{ .args = &.{"NR==2,NR==3{print NR\": \"$0}"}, .input = "p\nq\nr\ns\n", .output = "2: q\n3: r\n", .status = 0 },
    .{
        .args = &.{"{gsub(/o/,\"[&]\"); sub(\"l\",\"\\\\&\"); print}"},
        .input = "hello world\n",
        .output = "he&l[o] w[o]rld\n",
        .status = 0,
    },
    .{
        .args = &.{"{ $3 = \"X\"; print; print NF; NF=2; print $0 }"},
        .input = "a b c d\ne\n",
        .output = "a b X d\n4\na b\ne  X\n3\ne \n",
        .status = 0,
    },
    .{
        .args = &.{"BEGIN{while((getline l < \"/etc/no-such\")>0) n++; print n+0, (getline l < \"/etc/no-such\")}"},
        .input = "",
        .output = "0 -1\n",
        .status = 0,
    },
    .{
        .args = &.{"function f(a,  i){a[1]=5; i=3; return i*2} BEGIN{print f(z), z[1], i}"},
        .input = "",
        .output = "6 5 \n",
        .status = 0,
    },
    .{
        .args = &.{"BEGIN{s=\"a@b@c\"; n=split(s,f,\"@\"); print n, f[1] f[3], substr(s,2,3), index(s,\"b\"), match(s,/b.*/), RSTART, RLENGTH, toupper(s)}"},
        .input = "",
        .output = "3 ac @b@ 3 3 3 3 A@B@C\n",
        .status = 0,
    },
    .{
        .args = &.{
            "-v",
            "x=a\\tb",
            "BEGIN{print x; if (!(3 in q)) print \"no\"; q[1,2]=7; if ((1,2) in q) print \"yes\"; delete q; print length(q)}",
        },
        .input = "",
        .output = "a\tb\nno\nyes\n0\n",
        .status = 0,
    },
    .{
        .args = &.{"{ line = $0 \"\"; nf = split(line, field, \"@\"); substed = 0; len = length(field[1]); for (i = 2; i < nf; i++) { key = field[i]; keylen = length(key); if (S_is_set[key]) { value = S[key]; line = substr(line, 1, len) \"\" value \"\" substr(line, len + keylen + 3); len += length(value) + length(field[++i]); substed = 1 } else len += 1 + keylen } print line } BEGIN { S[\"CC\"]=\"gcc\"; S_is_set[\"CC\"]=1; S[\"E\"]=\"\"; S_is_set[\"E\"]=1 }"},
        .input = "cc = @CC@ x@y@E@z @CC@\n@NO@ a@b\n",
        .output = "cc = gcc x@yz gcc\n@NO@ a@b\n",
        .status = 0,
    },
    .{
        .args = &.{"BEGIN{do {i++; if(i==2) continue; if(i>4) break; printf i \" \"} while(1); print \"\"; exit 3} END{print \"end\"}"},
        .input = "",
        .output = "1 3 4 \nend\n",
        .status = 3,
    },
    .{
        .args = &.{"{a[NR]=$0} END{for(i=NR;i>0;i--)print a[i]}"},
        .input = "1\n2\n3",
        .output = "3\n2\n1\n",
        .status = 0,
    },
    .{
        .args = &.{"!/^#/ && NF { print length, $NF; next } { print \"-\" }"},
        .input = "# x\na bb\n\n",
        .output = "-\n4 bb\n-\n",
        .status = 0,
    },
    .{
        .args = &.{"BEGIN{print length(\"a\" \"b\") 1; print 1 \" \" -1; print 1-1, 2 -1; x=5; print x++ + ++x, x--, x^2, !x, -x}"},
        .input = "",
        .output = "21\n1-1\n0 1\n12 7 36 0 -6\n",
        .status = 0,
    },
    .{
        .args = &.{"BEGIN{print substr(\"hello\",-1) \"|\" substr(\"hello\",4,100) \"|\" substr(\"hello\",9)}"},
        .input = "",
        .output = "hello|lo|\n",
        .status = 0,
    },
    .{ .args = &.{ "-F", "[ :]+", "{print $2}" }, .input = "a:  b c\n", .output = "b\n", .status = 0 },
    .{ .args = &.{"{print > \"/dev/stderr\"} END{print \"x\"}"}, .input = "a\n", .output = "x\n", .status = 0 },
    .{
        .args = &.{"BEGIN{RS=\"\"}{print NR\":\"$1\",\"$NF}"},
        .input = "a b\nc\n\n\nd e\n",
        .output = "1:a,c\n2:d,e\n",
        .status = 0,
    },
    .{
        .args = &.{"BEGIN { if (\"abc\" ~ /^a.c$/ && \"abc\" !~ \"d\") print ((1>2) ? \"y\" : \"n\") }"},
        .input = "",
        .output = "n\n",
        .status = 0,
    },
    .{
        .args = &.{"BEGIN{print index(\"a\\\\b\",\"\\\\\"), \"\\101\\/\\\"\"; print \"a\" > \"/dev/stdout\"}"},
        .input = "",
        .output = "2 A/\"\na\n",
        .status = 0,
    },
    .{ .args = &.{"{ print $1/$2 }"}, .input = "4 3\n8 2\n", .output = "1.33333\n4\n", .status = 0 },
    .{ .args = &.{ "-f", "/dev/null" }, .input = "a\n", .output = "", .status = 0 },
    .{
        .args = &.{"BEGIN{getline; print \"got \" $0; getline x; print x, NR}"},
        .input = "1\n2\n3\n",
        .output = "got 1\n2 2\n",
        .status = 0,
    },
    .{
        .args = &.{"{print (($1 in a) ? \"dup\" : \"new\"); a[$1]}"},
        .input = "a\nb\na\n",
        .output = "new\nnew\ndup\n",
        .status = 0,
    },
    .{
        .args = &.{"BEGIN{printf \"%s %d\\n\", \"n\", \"12abc\"; print 010+0, 1e3, 123456789, 0.000001234, 3.0, \"3.0\"+0, \"3.0\"}"},
        .input = "",
        .output = "n 12\n10 1000 123456789 1.234e-06 3 3 3.0\n",
        .status = 0,
    },
};

pub const grep = [_]Case{
    .{ .args = &.{"a"}, .input = "abc\nxyz\na\n", .output = "abc\na\n", .status = 0 },
    .{ .args = &.{ "-v", "a" }, .input = "abc\nxyz\n", .output = "xyz\n", .status = 0 },
    .{ .args = &.{ "-c", "a" }, .input = "abc\nxyz\na\n", .output = "2\n", .status = 0 },
    .{ .args = &.{ "-q", "z" }, .input = "abc\n", .output = "", .status = 1 },
    .{ .args = &.{ "-i", "ABC" }, .input = "xabc\n", .output = "xabc\n", .status = 0 },
    .{ .args = &.{ "-n", "-e", "x", "-e", "b" }, .input = "abc\ny\nx\n", .output = "1:abc\n3:x\n", .status = 0 },
    .{ .args = &.{ "-F", "a.b" }, .input = "axb\na.b\n", .output = "a.b\n", .status = 0 },
    .{ .args = &.{ "-E", "a|c$" }, .input = "abc\nxc\nx\n", .output = "abc\nxc\n", .status = 0 },
    .{ .args = &.{ "-w", "foo" }, .input = "foobar\na foo b\nfoo\n", .output = "a foo b\nfoo\n", .status = 0 },
    .{ .args = &.{ "-x", "ab" }, .input = "ab\nabc\n", .output = "ab\n", .status = 0 },
    .{ .args = &.{ "-o", "[0-9][0-9]*" }, .input = "a12b3\nx\n45\n", .output = "12\n3\n45\n", .status = 0 },
    .{ .args = &.{"^#define HAVE_"}, .input = "#define HAVE_X\n", .output = "#define HAVE_X\n", .status = 0 },
    .{ .args = &.{ "-l", "a" }, .input = "a\n", .output = "(standard input)\n", .status = 0 },
    .{ .args = &.{"conftest.$ac_ext\\|x"}, .input = "x\n", .output = "x\n", .status = 0 },
    .{ .args = &.{ "-m", "1", "a" }, .input = "a\na\n", .output = "a\n", .status = 0 },
    .{ .args = &.{ "-c", "zz" }, .input = "a\n", .output = "0\n", .status = 1 },
    .{ .args = &.{ "-E", "a{2}" }, .input = "a\naa\n", .output = "aa\n", .status = 0 },
};

pub const core = [_]struct { []const u8, []const Case }{
    .{ "expr", &.{
        .{ .args = &.{ "a", ":", "\\(.\\)" }, .input = "", .output = "a\n", .status = 0 },
        .{
            .args = &.{ "X/usr/lib", ":", "X\\(.*[^/]\\)//*[^/][^/]*/*$", "|", "Xfoo", ":", "X\\(//\\)[^/]" },
            .input = "",
            .output = "/usr\n",
            .status = 0,
        },
        .{ .args = &.{ "1", "+", "2", "*", "3" }, .input = "", .output = "7\n", .status = 0 },
        .{ .args = &.{ "5", "%", "3", "=", "2" }, .input = "", .output = "1\n", .status = 0 },
        .{ .args = &.{ "abc", ":", "b" }, .input = "", .output = "0\n", .status = 1 },
        .{ .args = &.{"0"}, .input = "", .output = "0\n", .status = 1 },
        .{ .args = &.{ "(", "1", "+", "1", ")", "*", "4" }, .input = "", .output = "8\n", .status = 0 },
        .{ .args = &.{ "", "|", "x" }, .input = "", .output = "x\n", .status = 0 },
        .{ .args = &.{ "a", "<", "b", "&", "7" }, .input = "", .output = "1\n", .status = 0 },
        .{ .args = &.{ "10", ">", "9" }, .input = "", .output = "1\n", .status = 0 },
        .{ .args = &.{ "a", ":", "a*" }, .input = "", .output = "1\n", .status = 0 },
    } },
    .{ "tr", &.{
        .{ .args = &.{ "a-z", "A-Z" }, .input = "hello\n", .output = "HELLO\n", .status = 0 },
        .{ .args = &.{ "-d", "\\n" }, .input = "a\nb\n", .output = "ab", .status = 0 },
        .{ .args = &.{ "-s", " " }, .input = "a   b  c\n", .output = "a b c\n", .status = 0 },
        .{ .args = &.{ "-c", "a-z0-9", "_" }, .input = "ab-c.d", .output = "ab_c_d", .status = 0 },
        .{ .args = &.{ "-cs", "a-z", "\\n" }, .input = "ab12cd", .output = "ab\ncd", .status = 0 },
        .{ .args = &.{ " ", "\\n" }, .input = "a b", .output = "a\nb", .status = 0 },
        .{ .args = &.{ "abc", "x" }, .input = "aabbcc", .output = "xxxxxx", .status = 0 },
        .{ .args = &.{ "[:lower:]", "[:upper:]" }, .input = "abC", .output = "ABC", .status = 0 },
        .{ .args = &.{ "-d", "\\015" }, .input = "a\r\n", .output = "a\n", .status = 0 },
        .{ .args = &.{ "=()<>'", "______" }, .input = "a=(b)<c>'", .output = "a__b__c__", .status = 0 },
        .{ .args = &.{ "\"$as_cr_letters\"", "x" }, .input = "a_\"\n", .output = "xxx\n", .status = 0 },
    } },
    .{ "sort", &.{
        .{ .args = &.{}, .input = "b\na\nc\na\n", .output = "a\na\nb\nc\n", .status = 0 },
        .{ .args = &.{"-u"}, .input = "b\na\nb\n", .output = "a\nb\n", .status = 0 },
        .{ .args = &.{ "-r", "-n" }, .input = "10\n9\n-1\n2.5\n", .output = "10\n9\n2.5\n-1\n", .status = 0 },
        .{ .args = &.{ "-t:", "-k2,2n" }, .input = "a:10\nb:9\nc:9\n", .output = "b:9\nc:9\na:10\n", .status = 0 },
        .{ .args = &.{ "-k", "2" }, .input = "x b\ny a\n", .output = "y a\nx b\n", .status = 0 },
    } },
    .{ "uniq", &.{
        .{ .args = &.{}, .input = "a\na\nb\na\n", .output = "a\nb\na\n", .status = 0 },
        .{ .args = &.{"-c"}, .input = "a\na\nb\n", .output = "   2 a\n   1 b\n", .status = 0 },
        .{ .args = &.{"-d"}, .input = "a\na\nb\n", .output = "a\n", .status = 0 },
    } },
    .{ "cut", &.{
        .{ .args = &.{ "-d:", "-f1,3-" }, .input = "a:b:c:d\nxy\n", .output = "a:c:d\nxy\n", .status = 0 },
        .{ .args = &.{"-c2-3"}, .input = "abcd\n", .output = "bc\n", .status = 0 },
        .{ .args = &.{ "-d", " ", "-f", "2", "-s" }, .input = "a b\nc\n", .output = "b\n", .status = 0 },
    } },
    .{ "head", &.{
        .{ .args = &.{ "-n", "2" }, .input = "1\n2\n3\n", .output = "1\n2\n", .status = 0 },
        .{ .args = &.{"-1"}, .input = "1\n2\n", .output = "1\n", .status = 0 },
    } },
    .{ "tail", &.{
        .{ .args = &.{ "-n", "2" }, .input = "1\n2\n3\n", .output = "2\n3\n", .status = 0 },
        .{ .args = &.{ "-n", "+2" }, .input = "1\n2\n3\n", .output = "2\n3\n", .status = 0 },
        .{ .args = &.{"-1"}, .input = "1\n2", .output = "2", .status = 0 },
    } },
    .{ "wc", &.{
        .{ .args = &.{"-l"}, .input = "a\nb\n", .output = "       2\n", .status = 0 },
        .{ .args = &.{"-c"}, .input = "a b\n", .output = "       4\n", .status = 0 },
        .{ .args = &.{}, .input = "a b\nc\n", .output = "       2       3       6\n", .status = 0 },
    } },
    .{ "basename", &.{
        .{ .args = &.{ "/a/b.c", ".c" }, .input = "", .output = "b\n", .status = 0 },
        .{ .args = &.{"/"}, .input = "", .output = "/\n", .status = 0 },
        .{ .args = &.{"a/"}, .input = "", .output = "a\n", .status = 0 },
    } },
    .{ "dirname", &.{
        .{ .args = &.{"/a/b"}, .input = "", .output = "/a\n", .status = 0 },
        .{ .args = &.{"a"}, .input = "", .output = ".\n", .status = 0 },
        .{ .args = &.{"/a"}, .input = "", .output = "/\n", .status = 0 },
        .{ .args = &.{"a//b//"}, .input = "", .output = "a\n", .status = 0 },
    } },
    .{ "cat", &.{
        .{ .args = &.{"-n"}, .input = "a\nb\n", .output = "     1\ta\n     2\tb\n", .status = 0 },
        .{ .args = &.{}, .input = "x", .output = "x", .status = 0 },
    } },
    .{ "printf", &.{
        .{ .args = &.{ "%s-%d %x\\n", "a", "12", "255" }, .input = "", .output = "a-12 ff\n", .status = 0 },
        .{ .args = &.{ "%s\\n", "a", "b" }, .input = "", .output = "a\nb\n", .status = 0 },
        .{ .args = &.{ "%b|", "a\\tb" }, .input = "", .output = "a\tb|", .status = 0 },
        .{ .args = &.{"a\\101\\n"}, .input = "", .output = "aA\n", .status = 0 },
        .{ .args = &.{ "%5.2s|%-4d|%04d", "abc", "3", "7" }, .input = "", .output = "   ab|3   |0007", .status = 0 },
        .{ .args = &.{"%%\\\\"}, .input = "", .output = "%\\", .status = 0 },
        .{ .args = &.{ "%d", "'a" }, .input = "", .output = "97", .status = 0 },
    } },
};

pub fn check(cases: []const Case, name: []const u8, run: anytype) !void {
    const std = @import("std");
    const t = std.testing;
    const tool = @import("tool.zig");
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const env: tool.Env = .empty;
    for (cases) |case| {
        var it: tool.Tool = .{
            .a = arena.allocator(),
            .name = name,
            .args = case.args,
            .env = &env,
            .out = .{ .fd = null },
            .input = case.input,
        };
        errdefer std.debug.print("{s} {f} {s}\n", .{ name, std.json.fmt(case.args, .{}), it.why });
        const status = try run(&it);
        try t.expectEqualStrings(case.output, it.out.text.items);
        try t.expectEqual(case.status, status);
    }
}
