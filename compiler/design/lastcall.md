# Calls in last place

**Correction to the speed table.** A destructor is only one reason to keep a
frame. Even a number with no destructor can have an address that the next
state reads. A program cannot rely on bounded stack use for arbitrary last
calls in Blaze today.

## The rule to aim for

Use the ordinary call. A last call passes the result straight to the caller's
caller on success and has no local work on failure. This includes either arm
of a returned match. Count implicit work too, including conversion, cleanup,
unwind handlers and the lifetime of storage reachable by the callee.

For instance, consider a function whose last expression is `visit(&node)`.
If `node` is local, its storage must survive the call. If the caller was
handed a reference and passes it on, that storage belongs to someone else.
Similarly, in `let guard = lock(); next(input)`, releasing the guard after
the call is observable. Releasing it early could change synchronization.

For a sequence of eligible transfers the stack bound should depend on the
largest live activation and argument area, independent of the number of
transfers. This requires a compiler calling convention or a shared loop.
A library cannot change how an arbitrary caller returns or unwinds. No
keyword is needed. A hard guarantee would require every build mode to
provide that bound, including indirect calls and targets with more stack
arguments. Until then use an explicit loop for unbounded input.

A physical stack trace loses transferred callers. A fused loop can show
only its entry function even while executing a different state. Source
mapping can identify the current arm. Recovering all earlier transitions
would require a separate log whose storage grows with execution.

## What the optimizer handles

The speed pass recognizes groups of direct calls that return immediately,
through an empty continuation, or through the corresponding input to a
return phi. It requires a cycle back to the entry. It copies at most 16
states with 512 source instructions in total per entry. Each state gets a
block and each used parameter a phi. Edges transfer arguments simultaneously,
so even a swap reads both old values. Different arities need no common
argument list. No call or return is executed on those edges.

The pass declines groups with local stack objects, argument areas, indirect
calls, unwind edges, ordinary calls with work left, incompatible signatures,
pair returns, cold or never-inline bodies, or unsupported conventions.
A declined group retains ordinary call semantics. Registers can spill.
The allocator counts moves saved across incoming edges weighted by loop
depth. Layout puts exits after the paths that keep running. These are
static estimates.

A separate rewrite distributes a binary branch over incoming jumps when
the only instruction at the join is a selector phi used by that branch.
Neither target may require phi moves. This still leaves general multiway
matches and loops with other live state at the join.

## Diagnostics still needed

Record pending drops and live local addresses before lowering erases their
names. Associate the reason, declaration and call site with each retained
return address. Both a future `blaze why` query and the stack overflow
report should use that record. For example, “guard is released after next
returns” or “visit still reads node in this frame”. Conditional drops need
their condition. An optimizer limit must be reported separately, without
blaming a value. The overflow path needs a bounded, allocation-free lookup
on a safe stack. The current optimization trace records pass boundaries
only. It cannot explain these source lifetimes.

[Benchmark sources and protocol](/compiler/design/lastcall-bench.md)
