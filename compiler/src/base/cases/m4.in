# m4 as GNU's 1.4 reads and answers.
t() { m4 "$@"; echo "= $?"; }
cat > a.m4 <<'X'
define(dollarhash,``$#'')ifelse(dollarhash(x),1,`define(t1,Y)',bad)ifelse(eval(89),89,`define(t2,Y)')ifelse(eval(9,9),10,`define(t3,Y)')ifelse(t1`'t2`'t3,YYY,`good
')
X
t a.m4
cat > b.m4 <<'X'
changequote({,})define(x,)m4wrap({x})dnl
changequote`'dnl
define(`f',`[`$0'|$1|$2|$#|$*|$@|$10|$$|$x]')f(a, `b,c' , d) f f() f(1,2,3,4,5,6,7,8,9,ten)
define(`cat',`$1$2')define(`hello',`world')cat(`hel',`lo') cat(hel,lo) `hello' ``hello'' # hello `quoted
eval(1+2*3) eval(2**3**2) eval(-7/2) eval(-7%3) eval(1<<4|1) eval(0x1F) eval(010) eval(0b101) eval(0r36:zz) eval(255,16) eval(-255,16,6) eval(5,2,8)
eval((!0)+1) eval(~5) eval(1==1&&2>3||4) eval(1>=1) eval((1+2)*3) eval(2147483647+1) eval(-1>>1) eval(7&3^1|8)
eval(1/0)|eval(1%0)|eval(1+)|eval()|eval(x)|
pushdef(`p',1)pushdef(`p',2)p popdef(`p')p popdef(`p')p ifdef(`p',yes,no) ifdef(`f',yes)
ifelse(a,b,1,c,c,2,3) ifelse(a,b,1,c,d,2,3) ifelse(a,b,1) ifelse(skipped)
len(`abc,d') index(`hello',`lo') index(`hello',`z') substr(`hello',1,3) substr(`hello',3) substr(`hello',9)| substr(`hello',1,-1)|
translit(`hello',`a-y',`b-z') translit(`hello',`l') translit(`abc-d',`a-c-',`A-C_') translit(`GNUs not Unix',`A-Z',`a-z') translit(`edcba',`e-a',`1-5')
incr(4) decr(4) incr() len()
define(`g',defn(`f'))g(x) define(`l',defn(`len'))l(`four') defn(`nothing')| defn(`hello')
undefine(`hello')hello len define index
divert(2)two
divert(1)one
divert(-1)gone
divert`'zero divnum
undivert(1)mid
define(`count',`ifelse($1,0,,`$1 count(decr($1))')')count(5)
shift(a,`b',c) shift() shift(a)
patsubst(`GNUs not Unix',`\w+',`(\&)') patsubst(`abc',`',`-') patsubst(`a.b.c',`\.') patsubst(`foo(bar)',`(\(.*\))',`<\1>') patsubst(`one two',`\(o\|t\)',`[\1]')
regexp(`GNUs not Unix',`\<[a-z]\w+') regexp(`hello',`l\(.\)',`<\1>') regexp(`hello',`z') regexp(`a+b',`\+')
format(`%05d|%-5s|%x|%s',42,ab,255,str) indir(`l',`abc') builtin(`len',`abcd')
changecom(`/*',`*/')# f(1) /* f(1) */ changecom f(1) # f(1)
changequote([,])[quoted [f(1)]] changequote(<<,>>)<<f(1)>> changequote`'f(1)
f(`a
b',
   c)	__line__ __file__ ifdef(`__gnu__',gnu)
include(`c.m4')after sinclude(`none')|
define(`loop',`ifelse(`$1',,,`<$1>loop(shift($@))')')loop(a,b,c)
f(((a,b)),(c)) f(`)')
m4wrap(`wrapped f(9)
')m4wrap(`and more
')X`'Y
last line without its end f(1
)
X
printf 'define(`inc'"'"',`included $1'"'"')inc(__file__,__line__)\n' > c.m4
t b.m4 2>/dev/null; mkdir -p d; echo 'from d' > d/e.m4
echo 'NAME VAL include(`e.m4'"'"')m4exit(3) never' | t -DNAME=1 -D VAL -I d; echo 'NAME' | t -DNAME=2 -UNAME - 2>/dev/null
echo 'f(`open' | m4 2>/dev/null; echo "= $?"; echo 'len(a' | m4 2>/dev/null; echo "= $?"; echo 'include(no)x' | m4 2>/dev/null
echo 'len(ab) m4_len(ab)m4_dnl gone' | t -P; echo 'errprint(a,b)c' | t 2>&1; echo 'define(`a'"'"',1)' > one; echo a | t one -
