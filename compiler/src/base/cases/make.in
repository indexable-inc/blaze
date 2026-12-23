mkdir src sub
for f in a b c; do echo "int $f(void){return 1;}" > src/$f.c; done
echo 'all: ; @echo sub $(X) $(MAKELEVEL)' > sub/Makefile
cat > Makefile <<'EOF'
.SUFFIXES :
SHELL := /bin/sh
srcroot :=
objroot := out/
O := o
X = 1
export X
CFLAGS := $(strip  -O1   $(EXTRA)  )
PIC = -DPIC
SRCS := $(srcroot)src/a.c \
	$(srcroot)src/b.c \
	src/c.c
OBJS := $(SRCS:$(srcroot)%.c=$(objroot)%.$(O))
P := $(SRCS:$(srcroot)%.c=$(objroot)%.pic.$(O))
SYMS := $(SRCS:%.c=$(objroot)%.sym)
RP = $(if $(1),-r$(1),none)
define greet
echo hello $(1)
@echo second
endef
ifeq (macho, $(X))
Y := no
else
ifeq (1, $(X))
Y := one
endif
endif
ifdef NOPE
Z=1
else ifneq ($(Y),one)
Z=2
else
Z=3
endif
.PHONY: all info
all: lib info
$(OBJS): $(objroot)src/%.$(O): $(srcroot)src/%.c
$(P): $(objroot)src/%.pic.$(O): $(srcroot)src/%.c
$(P): CFLAGS += $(PIC)
$(SYMS): $(objroot)src/%.sym: $(objroot)src/%.$(O)
$(OBJS) $(P): %.$(O):
	@mkdir -p $(@D)
	echo cc $(CFLAGS) -c $< -o $@ stem=$* && cp $< $@
$(SYMS): %.sym:
	@cat $< > $@; echo sym $(<F) $(@F)
$(objroot)ns.gen.h: $(SYMS)
	echo $(words $^) $(^F) > $@
%.h: %.gen.h
	@if ! `cmp -s $< $@` ; then echo "cp $< $@"; cp $< $@ ; fi
lib: $(objroot)ns.h $(P)
	$(call greet,world)
	-@false
	-false
	@for l in $(notdir $+); do \
	echo "item $$l"; \
done
info:
	@echo "$(call RP,x) $(call RP,) $(Y) $(Z) $(sort c b a b) $(filter-out %.b,x.a y.b) $(foreach i,1 2,<$(i)>)"
	@echo '$(patsubst %.c,%.x,a.c b.d) $(subst a,b,banana) $(wordlist 2,3,a b c d) $(dir a/b c) $(basename a/b.c) $(suffix x.y) $(addsuffix .o,a b) $(join a b,1 2)'
	@echo $(shell echo a; echo b) $(firstword $(wildcard src/*.c)) $(origin X) $(flavor CFLAGS) $(or ,q) $(and a,b)
	@$(MAKE) -C sub X=7
EOF
make 2>&1; echo $?
make lib 2>&1; echo $?
sleep 1.1; touch src/b.c; make lib 2>&1; echo $?
make EXTRA=-g -s out/src/a.o; echo $?
make nothing 2>/dev/null; echo $?
make -n -B out/src/a.o; echo $?
find out -type f | sort | xargs cat
mkdir t; cd t; mkdir src; echo x > src/a.c
cat > two.mk <<'EOF'
include made.mk
A ?= 1
B = $(A)$(C)
C := c
B += d
VPATH = src
%.o: %.c ; @echo rule $< $@
.SUFFIXES: .c .x
.c.x:
	@echo suffix $<
all: a.o a.x $(W)
	@echo $(B) $(W) $(notdir $(CURDIR)) $@ $(words $^)
	@echo $$HOME_ $(findstring b,abc) $(patsubst %,<%>,x y) $(strip  a  b )
one two: ; @echo $@
made.mk: ; @echo W := one two > $@
EOF
make -f two.mk 2>/dev/null; echo $?; make -f two.mk A=7 one; echo $?; printf 'a:\n  x\n' > bad; make -f bad 2>/dev/null; echo $?
printf 'T=$(B$(V))\nB0=false\nB1=true\nV=1\ninclude made.mk\nall:\n\t@$(T) && echo $(X) from words\nmade.mk:\n\t@echo X=again > $@\n' | make -f - 2>/dev/null; echo $?
printf 'a b: ; @echo $@\n' | make -f - b
printf 'all:\n\t@echo "[$(MAKELEVEL)] $$MAKELEVEL"; test $(MAKELEVEL) = 2 || $(MAKE) -s -f level all\n' > level; make -s -f level all
