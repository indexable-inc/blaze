i=1; mkdir -p a/d b/d b/n; while test $i -le 60; do echo $i; i=$((i+1)); done > a/d/x
sed -e 's/^7$/seven/' -e 30d -e '45a\
more' a/d/x > b/d/x
echo new > b/n/f; printf 'no end' > a/e; printf 'an end\nthere\n' > b/e
cat > p <<'EOF'
diff -ruN a/d/x b/d/x
--- a/d/x	2020-01-01 00:00:00
+++ b/d/x	2020-01-01 00:00:00
@@ -4,7 +4,7 @@
 4
 5
 6
-7
+seven
 8
 9
 10
@@ -27,7 +27,6 @@
 27
 28
 29
-30
 31
 32
 33
@@ -43,6 +42,7 @@
 43
 44
 45
+more
 46
 47
 48
--- a/e	2020-01-01 00:00:00
+++ b/e	2020-01-01 00:00:00
@@ -1 +1,2 @@
-no end
\ No newline at end of file
+an end
+there
--- /dev/null	2020-01-01 00:00:00
+++ b/n/f	2020-01-01 00:00:00
@@ -0,0 +1 @@
+new
EOF
cp -R a c; cd c; patch -s -p1 < ../p; echo $?; cat e n/f; cmp d/x ../b/d/x; cmp e ../b/e; echo $?
{ echo 0; echo 00; cat ../a/d/x; } > d/x; rm -r n; cp ../a/e e; patch -s -p1 -i ../p; echo $?; head -n 12 d/x
