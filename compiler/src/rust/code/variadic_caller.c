// Keep argument placement independent of both Zig's caller and Blaze's lowering.
typedef unsigned long long Word;
typedef Word (*Variadic)(Word, ...);

Word variadic_gp_first(Word ptr, Word seed, const int *i, const double *d) {
    return ((Variadic)ptr)(seed, i[0], d[0], i[1], d[1], i[2], d[2],
                           i[3], d[3], i[4], d[4], i[5], d[5], d[6],
                           d[7], d[8], i[6], d[9]);
}

Word variadic_fp_first(Word ptr, Word seed, const int *i, const double *d) {
    return ((Variadic)ptr)(seed, (float)d[0], d[1], d[2], d[3], d[4], d[5],
                           d[6], d[7], (float)d[8], (short)i[0], i[1], i[2],
                           i[3], i[4], (short)i[5], d[9], i[6]);
}
