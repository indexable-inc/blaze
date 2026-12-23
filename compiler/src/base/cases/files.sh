mkdir -p a/b/c d; echo one > a/x; echo two > a/b/y; chmod 640 a/x; ln -s x a/l
cp a/x d; cp a/x d/z; cp -p a/x d/p; cat d/x d/z d/p; ls d
cp -R a e; ls -R e 2>/dev/null | sort; ls e/b
cp -f a/x a/b/y d; echo $?; cp a d 2>/dev/null; echo $?; cp nothing d 2>/dev/null; echo $?
mv d/z d/w; mv d/w d/p a/b/c; ls a/b/c; mv nothing d 2>/dev/null; echo $?
mkdir a 2>/dev/null; echo $?; mkdir -p a; echo $?; mkdir q/r 2>/dev/null; echo $?; mkdir -p q/r/s q/t; ls q
rmdir q 2>/dev/null; echo $?; rmdir q/t; echo $?; rm q 2>/dev/null; echo $?; rm -f nothing; echo $?; rm nothing 2>/dev/null; echo $?; rm -rf q; ls
chmod +x a/x; test -x a/x; echo $?; chmod a-x,u+w a/x; test -x a/x; echo $?; chmod 755 a/x; test -x a/x; echo $?; chmod u=rw,go=r a/x; test -x a/x; echo $?
ln a/x hard; echo more >> a/x; cat hard; ln -s a/x soft; ln -sf a/b/y soft; cat soft; readlink soft; ln -s a soft 2>/dev/null; echo $?
touch new; test -f new; echo $?; touch -t 202001010000 old; ls -t new old | head -1; find . -name old -newer new; test new -nt old; echo $?
install -d i/j; install -m 755 a/x i/j/k; test -x i/j/k; echo $?; install -c -m 644 a/x a/b/y i/j; ls i/j
find a -type f | sort; find a -name '*.c' -o -name y; find a -type d -print | sort; find a -maxdepth 1 | sort; find a ! -type d -exec echo got {} \; | sort
find a -name x -exec cat {} +; find i -type f -delete; find i | sort
printf 'p q\nr\n' | xargs echo z; printf '1 2 3 4 5' | xargs -n 2 echo; printf "a 'b c' d" | xargs -n1 echo; printf 'u\nv\n' | xargs -I{} echo '<{}>'
ls -d a; ls -a a; ls -1 a | wc -l | tr -d ' '; ls nothing 2>/dev/null; echo $?
t=`mktemp -d ./tmp.XXXXXX`; test -d "$t"; echo $?; f=$(mktemp ./f.XXXX); test -f $f; echo $?; mktemp -d "./no/x.XXXX" 2>/dev/null; echo $?
echo x > sp\ ace; cp "sp ace" 't w o'; cat 't w o'; rm -- "sp ace" 't w o'; ls | sort | head -3
date -u +%Y >/dev/null; echo end
(uname -X) 2>/dev/null || echo "no system V $?"
for x in cp mkdir sed; do $x --version >/dev/null 2>&1 || echo "$x has no version"; done; echo --version; test --version && echo a word
nm -B /dev/null 2>/dev/null; echo $?; nm -p /dev/null 2>&1 | sed 's/.*error/error/;1q'
ld -v >/dev/null 2>&1; echo $?
nm -V | grep -c GNU; mkdir --help >/dev/null 2>&1 || echo no help
mkdir long; echo abc > long/f; chmod 750 long/f; ln -s f long/l; ls -ld long/l | sed 's/.*-> //'; ls -l long | awk 'NR > 1 { print $1, $2, $5, $9, $10, $11 }'; ls -lLd long/l | cut -c1-10; ls -lLd long/l | grep -c ' -> '
