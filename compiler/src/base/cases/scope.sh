# Whose variable it is, and what a command leaves behind.
g() { b=5; }; n() { :; }; k() { echo "k $b"; unset b; echo "${b-u}"; }; e() { env | grep '^b='; }
b=1 n; echo "1 ${b-no}"; unset b
b=1 g; echo "2 ${b-no}"; unset b
b=0; b=1 n; echo "3 $b"; b=1 g; echo "4 $b"
b=0; b=1 k; echo "5 ${b-no}"; b=0; b=7 e; echo "6 $b"; e; echo "7 $?"
b=0; m() { b=2 g; echo "8 $b"; }; m; echo "9 $b"
b=0; b=1 eval 'b=9'; echo "10 $b"; b=0; b=1 eval ':'; echo "11 $b"
u() { local b=3; w; echo "12 ${b-no}"; unset b; echo "13 ${b-no}"; b=4; }; w() { unset b; echo "14 ${b-no}"; }; b=0; u; echo "15 $b"
f() { local a=2; eval "a=\$a\$a"; b=1 g; echo "$a ${b-no} $*"; set -- p q; for i do set -- z$i; echo "$i $1 $#"; done; shift; echo "$#"; }
g() { a=x$a; b=5; echo "in $a $b $1"; a=; unset a; echo "${a-gone}"; }
a=1; f one two; echo "$a ${b-no}"
set -- 1 2 3; for i do set -- "$@" $i; done; echo "$@"; shift 2; set -- "$@" end; echo "$*"
eval 'h() { echo "h $1"; h() { echo "second $1"; }; }'; h 1; h 2; eval 'h 3'
x=1 x=2 sh -c 'echo $x'; echo "${x-none}"
i=0; while test $i -lt 50; do x=`echo a$i`$x; x=${x%???????????}; i=`expr $i + 1`; IFS=$IFS; done; echo "$x$i"
trap 'echo bye $x' 0; trap "echo later $i" 0
y=$x; x=$y$y; x=${x:-$y}; : ${z:=$x}; x=; echo "$z" | cut -c1-20
sh -c 'sh -c "exit 3"'; echo $?; (exit 4); echo $?; (sh -c 'exit 5' && echo no || sh -c 'exit 6'); echo $?
(trap 'echo left' 0; sh -c 'echo in'); sh -c 'trap "echo left $?" 0; sh -c "exit 2"'; echo $?; (set -e; false; echo no); echo $?
echo "`! sh -c 'exit 1'; echo $?`" "$(if true; then sh -c 'echo a'; fi; echo b)" "$( { sh -c 'echo c'; } | cat )"; sh -c 'nothere' 2>/dev/null; echo $?
sh -c 'x=1 sh -c "echo \$x"' > made; cat made; sh -c 'echo to >made'; cat made; echo end
