#ifndef MBLAZE_PROCESS_POOL_H
#define MBLAZE_PROCESS_POOL_H

#include <stdio.h>

/* Zero selects the online CPU count (at most eight). */
unsigned pool_jobs(unsigned jobs);

typedef int (*PoolWork)(void *ctx, size_t index, FILE *payload);
typedef int (*PoolConsume)(void *ctx, size_t index, int status, FILE *payload);

/* The calling CLI owns all child processes during this call. Each worker
 * returns an exit code (0..255) and may write a private binary payload.
 * The parent replays stdout and stderr, then calls consume (if supplied)
 * with the rewound payload, in index order even on failure. Return nonzero
 * on any worker, consumer or infrastructure failure. Windows runs inline. */
int pool_run(size_t count, unsigned jobs, void *ctx, PoolWork work, PoolConsume consume);

#endif
