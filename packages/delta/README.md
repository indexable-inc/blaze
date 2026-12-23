# Changes to typed rows

A batch is one instant in a total order on one machine. This gives up processing
partially ordered times out of order across machines. Equal rows consolidate by
adding signed counts. Zero disappears. Union adds weights and minus subtracts
them. Distinct keeps positive support. Groups require nonnegative contents.

Following [DBSP §3](https://arxiv.org/pdf/2203.16684), integrate changes, evaluate,
then differentiate. Linear steps see just the batch. A join uses
`dL join newR + oldL join dR`. Its callback returns just the columns to keep
or None for a mismatch. For multiple sources use variants of one input enum
and submit simultaneous changes in one batch. Callbacks must be deterministic
and preserve the meaning of equality. Row clones must use caller storage.

`input().filter(predicate).run(&facts)` starts empty. Calling `keep(allocator)`
on the same plan instead starts an empty stream. Feed initial facts as the first
`apply`. An error leaves the input unchanged. Use a reference to an allocator.
The vector representation scans for equality and retained input is copied per
batch. Group and distinct revisit touched keys. Fix reuses its previous result on
insertions and restarts after a support disappears. A fresh fix iterates from
empty through positive Reach operations with a caller-supplied round budget
including the final stable round. A recursive value has no minus or group.
