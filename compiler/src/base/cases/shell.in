echo a b  c
x="a  b"; echo $x "$x"
echo 'q"q' "s's" a\ b
set -- 1 "2 3" 4; echo $# "$2"; for i in "$@"; do echo "[$i]"; done; for i in $*; do echo "<$i>"; done
IFS=:; y=a:b::c; for i in $y; do echo "[$i]"; done; echo "$*"; unset IFS
echo ${u-def} ${u:-"d e"} ${x:+set} "${u-a "b"}" ${#x}
f=/a/b/c.tar.gz; echo ${f##*/} ${f#*/} ${f%.*} ${f%%.*} "${f%/*}"
echo $((1+2*3)) $(( (1+2)*3 )) $((7/2)) $((x9=5)) $x9 $((x9>3?1:2)) $((0x10)) $((1<<4|1))
g() { echo "in $1 $#"; return 3; }; g q w; echo $?
if false; then echo n; elif true; then echo y; else echo z; fi
case abc.c in *.h) echo h;; *.c|*.d) echo c;; esac
case "a*" in "a*") echo lit;; esac
i=0; while [ $i -lt 5 ]; do i=`expr $i + 1`; [ $i = 2 ] && continue; [ $i = 4 ] && break; echo $i; done
cat <<EOF
x=$x \$x `echo hi` $(echo "a b") "q"
EOF
cat <<'EOF'
x=$x \n
EOF
	cat <<-EOF
	tab
	EOF
(x=1; echo $x); echo $x
echo a | sed s/a/b/ | cat
{ echo 1; echo 2 >&2; } 2>/dev/null
A=1 sh -c 'echo $A'; echo "[$A]"
eval 'z=5; echo $z'
echo one two | { read a b; echo "$b $a"; }
true && echo t || echo f; false && echo t || echo f; ! false; echo $?
echo $(echo $(echo deep)) `echo \`echo old\``
test -f /nonexistent || echo nofile
echo "a\nb"
printf '%s\n' "a\nb"
exec 5>&1; echo five >&5; exec 5>&-
(exit 4); echo $?
trap 'echo bye' 0
unset q; q=${q=val}; echo $q
echo "$(cat <<X
inner
X
)"
echo a#b # comment
echo x${1+"$@"}x
h() { local v=1; v=2; echo $v; }; v=9; h; echo $v
for w in a b; do for z in 1 2; do [ $z = 2 ] && continue 2; echo $w$z; done; done
echo *.nomatch
export E1=v1; env | grep ^E1
nosuchcommand 2>/dev/null; echo $?
until test "$i" = 9; do i=9; done; echo $i
command -v cd; echo "x${x}y"
set -- -a -b arg r; while getopts ab: o; do echo "$o $OPTARG"; done
echo "'$x'" "\"" '\' "\\" "\q"
[ "a" = a -a -n "b" ] && echo and
as_lineno=$LINENO; echo $as_lineno
(exit 3); r=$?; echo $r; r=`exit 5`; echo $?; r=$(exit 5)$?; echo $r $?
if ! `cmp -s /nonexistent /also`; then echo missing; fi
false; echo "$?$(echo x)$?"
`false`; echo $?; `true`; echo $?; a=1 b=$a; echo $b
set -e; false || echo kept; if false; then :; fi; (set +e; false; echo sub)
set +e
m() { while :; do return 4; done; }; m; echo $?
n=0; while read l; do n=$((n+1)); done <<EOF
1
2
EOF
echo $n
cat <<A; cat <<B
first
A
second
B
printf '%s\n' one two >f.$$ ; cat <f.$$; echo three >>f.$$; wc -l <f.$$ | tr -d ' '; rm -f f.$$; test -f f.$$ || echo gone
case x in x) ;; esac; echo $?
IFS=' 	
'; set x $(echo 'p  q'); shift; echo "$1/$2"
u="a'b"; eval "v='x'\\''y'"; echo "$v$u"
w='*'; echo "$w"; case q in $w) echo star;; esac; case 'a b' in a\ b) echo sp;; esac
echo "${x%"$x"}|${w:=z}|${nn:=z}|$nn"
s=a.b.c; echo "${s%.*}" ${s#*.} "`echo "q $s"`"
{ echo x; } | while read y; do echo "got $y"; done
if test 1 -eq 1 && { test 2 -gt 1 || false; }; then echo num; fi
echo ${10-none} $((010)) $(( 5 % 3 )) $((!0)) $((1&&0))
unset gone; test "${gone+set}" != set && echo "unset is one word"; set -- "${gone+x}" ${gone+x} "${gone:+$x}"; echo $#
(cd /usr; [ "$PWD" = "`pwd`" ] && echo here); PWD=/zz sh -c '[ "$PWD" = "`pwd`" ] && echo own'; env -u PWD sh -c 'echo "${PWD+set}"'
hash sed && echo sed; hash nothere 2>/dev/null || echo not there
unset zz; echo ${zz?} 2>/dev/null || echo; echo unreachable?
echo end; exit 7
