/* Wave 10C exact exhaustive first-excursion scan for the Collatz shortcut map
 *     T(n) = n/2 (n even),  T(n) = (3n+1)/2 (n odd)
 * over all 2 <= n < 6^Lmax, organised by base-6 digit length.
 *
 * EXACTNESS: every orbit value is an unsigned __int128; before every odd step we
 * check x <= (2^128-2)/3 and ABORT (exit 2) otherwise.  No floats anywhere.
 *
 * For each n we follow the first excursion (until T^t(n) < n) and record
 *     sigma(n) = least t >= 1 with T^t(n) < n          (stopping time, shortcut steps)
 *     peak(n)  = max_{0<=t<sigma} T^t(n)
 *     dL(n)    = len6(peak(n)) - len6(n)                (base-6 digit-length gain)
 * Order-independent statistics (so that OpenMP chunking cannot change them):
 *     minN_sigma[s] = least n with sigma(n) = s ;  minN_dl[d] = least n with dL(n) = d
 *     per digit length L: (max sigma, least argmax), (max dL, least argmax),
 *                         (max peak/n by exact cross-multiplication, least argmax)
 * Output (plain text, parsed and re-verified in arbitrary precision by wave10_10c.py):
 *     MINSIGMA s n      MINDL d n      PERLEN L nsig sig ndl dl nrat peak
 *
 * build:  gcc -O2 -fopenmp -o /tmp/wave10_10c_scan scripts/wave10_10c_scan.c
 * run:    /tmp/wave10_10c_scan 11
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef unsigned __int128 u128;
#define MAXS 4096
#define MAXD 64
#define MAXL 20

static void pr128(u128 v, char *buf) {
    char tmp[64]; int i = 0;
    if (v == 0) { buf[0] = '0'; buf[1] = 0; return; }
    while (v) { tmp[i++] = (char)('0' + (int)(v % 10)); v /= 10; }
    int j = 0; while (i) buf[j++] = tmp[--i]; buf[j] = 0;
}

typedef struct {
    uint64_t minsig[MAXS], mindl[MAXD];
    uint64_t Lsig_n[MAXL], Ldl_n[MAXL], Lrat_n[MAXL];
    uint32_t Lsig[MAXL], Ldl[MAXL];
    u128 Lrat_peak[MAXL];
} stats_t;

static void stats_init(stats_t *s) {
    memset(s, 0, sizeof *s);
}

int main(int argc, char **argv) {
    int Lmax = argc > 1 ? atoi(argv[1]) : 9;
    if (Lmax < 1 || Lmax > 15) { fprintf(stderr, "Lmax out of range\n"); return 1; }
    u128 pw[50]; pw[0] = 1;
    for (int i = 1; i < 50; i++) pw[i] = pw[i - 1] * 6;      /* 6^49 < 2^127 */
    const uint64_t N = (uint64_t)pw[Lmax];
    const u128 GUARD = ((~(u128)0) - 1) / 3;
    const u128 RATGUARD = ((u128)1) << 80;                   /* peak*n must fit in 128 bits */
    const uint64_t CHUNK = 1u << 22;
    const uint64_t nchunks = (N + CHUNK - 1) / CHUNK;
    stats_t G; stats_init(&G);

    #pragma omp parallel
    {
        stats_t *S = malloc(sizeof(stats_t)); stats_init(S);
        #pragma omp for schedule(dynamic, 4)
        for (uint64_t ch = 0; ch < nchunks; ch++) {
            uint64_t lo = ch * CHUNK, hi = lo + CHUNK;
            if (lo < 2) lo = 2;
            if (hi > N) hi = N;
            int L = 1;
            while ((u128)lo >= pw[L]) L++;
            for (uint64_t n = lo; n < hi; n++) {
                while ((u128)n >= pw[L]) L++;
                u128 x = n, peak = n; uint32_t sig = 0;
                do {
                    if (x & 1) {
                        if (x > GUARD) { fprintf(stderr, "OVERFLOW GUARD at n=%llu\n", (unsigned long long)n); exit(2); }
                        x = (3 * x + 1) >> 1;
                        if (x > peak) peak = x;
                    } else x >>= 1;
                    sig++;
                    if (sig >= MAXS) { fprintf(stderr, "SIGMA CAP at n=%llu\n", (unsigned long long)n); exit(3); }
                } while (x >= (u128)n);
                if (peak >= RATGUARD) { fprintf(stderr, "RATIO GUARD at n=%llu\n", (unsigned long long)n); exit(4); }
                int dl = 0;
                while (peak >= pw[L + dl]) dl++;
                if (S->minsig[sig] == 0 || n < S->minsig[sig]) S->minsig[sig] = n;
                if (S->mindl[dl] == 0 || n < S->mindl[dl]) S->mindl[dl] = n;
                if (S->Lsig_n[L] == 0 || sig > S->Lsig[L] || (sig == S->Lsig[L] && n < S->Lsig_n[L])) { S->Lsig[L] = sig; S->Lsig_n[L] = n; }
                if (S->Ldl_n[L] == 0 || (uint32_t)dl > S->Ldl[L] || ((uint32_t)dl == S->Ldl[L] && n < S->Ldl_n[L])) { S->Ldl[L] = (uint32_t)dl; S->Ldl_n[L] = n; }
                if (S->Lrat_n[L] == 0) { S->Lrat_n[L] = n; S->Lrat_peak[L] = peak; }
                else {
                    u128 a = peak * (u128)S->Lrat_n[L], b = S->Lrat_peak[L] * (u128)n;
                    if (a > b || (a == b && n < S->Lrat_n[L])) { S->Lrat_n[L] = n; S->Lrat_peak[L] = peak; }
                }
            }
        }
        #pragma omp critical
        {
            for (int s = 0; s < MAXS; s++)
                if (S->minsig[s] && (G.minsig[s] == 0 || S->minsig[s] < G.minsig[s])) G.minsig[s] = S->minsig[s];
            for (int d = 0; d < MAXD; d++)
                if (S->mindl[d] && (G.mindl[d] == 0 || S->mindl[d] < G.mindl[d])) G.mindl[d] = S->mindl[d];
            for (int L = 1; L < MAXL; L++) {
                if (!S->Lsig_n[L]) continue;
                if (G.Lsig_n[L] == 0 || S->Lsig[L] > G.Lsig[L] || (S->Lsig[L] == G.Lsig[L] && S->Lsig_n[L] < G.Lsig_n[L])) { G.Lsig[L] = S->Lsig[L]; G.Lsig_n[L] = S->Lsig_n[L]; }
                if (G.Ldl_n[L] == 0 || S->Ldl[L] > G.Ldl[L] || (S->Ldl[L] == G.Ldl[L] && S->Ldl_n[L] < G.Ldl_n[L])) { G.Ldl[L] = S->Ldl[L]; G.Ldl_n[L] = S->Ldl_n[L]; }
                if (G.Lrat_n[L] == 0) { G.Lrat_n[L] = S->Lrat_n[L]; G.Lrat_peak[L] = S->Lrat_peak[L]; }
                else {
                    u128 a = S->Lrat_peak[L] * (u128)G.Lrat_n[L], b = G.Lrat_peak[L] * (u128)S->Lrat_n[L];
                    if (a > b || (a == b && S->Lrat_n[L] < G.Lrat_n[L])) { G.Lrat_n[L] = S->Lrat_n[L]; G.Lrat_peak[L] = S->Lrat_peak[L]; }
                }
            }
        }
        free(S);
    }

    char buf[64];
    printf("SCAN Lmax=%d N=%llu\n", Lmax, (unsigned long long)N);
    for (int s = 0; s < MAXS; s++) if (G.minsig[s]) printf("MINSIGMA %d %llu\n", s, (unsigned long long)G.minsig[s]);
    for (int d = 0; d < MAXD; d++) if (G.mindl[d]) printf("MINDL %d %llu\n", d, (unsigned long long)G.mindl[d]);
    for (int L = 1; L <= Lmax; L++) {
        pr128(G.Lrat_peak[L], buf);
        printf("PERLEN %d %llu %u %llu %u %llu %s\n", L,
               (unsigned long long)G.Lsig_n[L], G.Lsig[L],
               (unsigned long long)G.Ldl_n[L], G.Ldl[L],
               (unsigned long long)G.Lrat_n[L], buf);
    }
    return 0;
}
