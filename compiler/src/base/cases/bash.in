# What only bash has. Recorded from /bin/bash 3.2, as the others from /bin/sh.
x=; echo "[${!x}]"
s=1.2.3; echo ${s//./ } ${s/./_} ${s/#1/z} ${s/%3/z} ${s//[0-9]} "${s//./\/}" ${s:0:2} ${s:2} ${s: -1} ${s:9:2}"|" ${s//*/w}
t='a b(c)'; echo "${t//[^[:alnum:]]/?}" "${t/ /}" ${#t} "${t:$((1+1)):$(expr 1 + 1)}"
function one { echo "one $*"; return 3; }
function two () { local a="$1"; a+=" more"; echo "$a"; }
one a b; echo $?; two x; declare -f nothing; echo $?
renamed=$(declare -f one); eval "other${renamed#one}"; unset -f one; other z; declare -f one >/dev/null || echo gone
n=3; echo $((n++)) $n $((n--)) $n "id_$(( n++ ))"; a=x; a+=y; echo $a
for e in '"" -ge 0' 'abc < abd && ! ( b < a )' 'a.c =~ "a.c"' 'abc =~ "a.c"' 'abc =~ ^a.c$ || x' '1.2 =~ ^[0-9]+\.[0-9]+$' '-z $x' '$x' '! -z $x' '-f /nothing' '-d /' 'a+b =~ (a|c)(\+b)?$' '"a b" == a*' '$s == 1.*3' '$s == "1.*3"' 'foo(1) == *\(*' 'a = b || c = c' '-n $s && ( -z $s || 1 -lt 2 )' '08x != 8*' 'opt == --*' 'x = *~' 'x~ = *~'; do
    eval "[[ ${e/foo(1)/\"foo(1)\"} ]]"; echo "$? $e"
done
p='*'; [[ abc == $p ]]; echo $?; [[ abc == "$p" ]]; echo $?
if [[ ! ( "12" =~ ^[0-9]+([lL]?[lL][dDuU]?)?$ || \
    "12" =~ ^0x[0-9a-f]+$ ) ]]; then echo word; else echo number; fi
echo "a\tb"; echo -e "a\tb\033[0m"; echo -n x; echo -ne "y\n"; X=1 eval :; echo "x=$X"
export "NAME"="a b"; v=NAME; echo "${!v}"; set -- NAME; echo "${!1}" ${!1}
echo "one  two three" | while read -r n v; do echo "$n:$v"; done
echo body > file; echo "[$(<file)]"; source ./file 2>/dev/null; echo $?
echo $(expr ${BASH_VERSINFO[0]} \* 1000 + ${BASH_VERSINFO[1]})
x=$'a\tb\'c\\d\101\e[0m\q'; echo "$x" $'' "$'no'"; [[ $'\n'TERM == *$'\n'"TERM"* ]] && echo line; (set -- $'one two' ""; echo $#)
trap "{ echo left; }" EXIT; trap - EXIT; trap 'echo end' EXIT
while [[ ! -z $@ ]]; do echo "arg $1"; shift; done
[[ -f file ]] && echo there; [[ a == b ]] || echo no; ( [[ a ]] ; exit $? ); echo $?
