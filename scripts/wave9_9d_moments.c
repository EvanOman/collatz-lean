/* Wave 9D exact moment sweep.
 *
 *   T(n)   = n/2 (n even), (3n+1)/2 (n odd)            (shortcut map)
 *   o_m(n) = number of odd sources among n, T n, ..., T^(m-1) n
 *   W_m(H) = sum_{n=1}^{H} 2^{o_m(n)}
 *   R_m(H) = 2^m W_m(H) / (3^m H)
 *
 * For each band of heights the program maximizes R_m(H) over every H in the
 * band and every m >= 0.  All orbit arithmetic is 64-bit unsigned with an
 * explicit overflow guard, all masses are fixed-capacity multi-limb integers
 * with checked carries, and every comparison is an integer cross product.
 * No floating point is used anywhere.
 *
 *   sweep CAP WIDTH SUB PERIODSKIP   two-level block pruning, optional period skip
 *   roots CAP                        independent first-entry times into {1,2}
 *   mass  M H                        direct W_m(H) with no pruning at all
 *
 * Build: gcc -O2 -fopenmp -o wave9_9d_moments wave9_9d_moments.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;

#define NL 56   /* 3584-bit capacity; every overflow is fatal */
#define BL 14   /* block masses: 896 bits */
#define MMAX 860

typedef struct { int n; uint64_t w[NL]; } big;

static void die(const char *msg) { fprintf(stderr, "FATAL: %s\n", msg); exit(2); }

static void b_set(big *a, uint64_t v) { memset(a, 0, sizeof *a); if (v) { a->w[0] = v; a->n = 1; } }

static void b_norm(big *a) { while (a->n > 0 && a->w[a->n - 1] == 0) a->n--; }

/* a += c * 2^e */
static void b_addshift(big *a, uint64_t c, unsigned e) {
    unsigned i = e / 64, s = e % 64;
    u128 v = (u128)c << s;
    uint64_t lo = (uint64_t)v, hi = (uint64_t)(v >> 64);
    if (i + 2 >= NL) die("b_addshift capacity");
    u128 t = (u128)a->w[i] + lo;
    a->w[i] = (uint64_t)t;
    t = (u128)a->w[i + 1] + hi + (uint64_t)(t >> 64);
    a->w[i + 1] = (uint64_t)t;
    uint64_t carry = (uint64_t)(t >> 64);
    unsigned k = i + 2;
    while (carry) {
        if (k >= NL) die("b_addshift carry");
        t = (u128)a->w[k] + carry;
        a->w[k] = (uint64_t)t;
        carry = (uint64_t)(t >> 64);
        k++;
    }
    if ((int)k > a->n) a->n = k;
    b_norm(a);
}

static void b_addlimbs(big *a, const uint64_t *w, int n) {
    uint64_t carry = 0;
    int k = 0;
    for (; k < n || carry; k++) {
        if (k >= NL) die("b_addlimbs capacity");
        u128 t = (u128)a->w[k] + (k < n ? w[k] : 0) + carry;
        a->w[k] = (uint64_t)t;
        carry = (uint64_t)(t >> 64);
    }
    if (k > a->n) a->n = k;
    b_norm(a);
}

static void b_mul(big *r, const big *a, const big *b) {
    big t;
    memset(&t, 0, sizeof t);
    if (a->n + b->n > NL) die("b_mul capacity");
    for (int i = 0; i < a->n; i++) {
        uint64_t carry = 0;
        for (int j = 0; j < b->n; j++) {
            u128 v = (u128)a->w[i] * b->w[j] + t.w[i + j] + carry;
            t.w[i + j] = (uint64_t)v;
            carry = (uint64_t)(v >> 64);
        }
        t.w[i + b->n] = carry;
    }
    t.n = a->n + b->n;
    b_norm(&t);
    *r = t;
}

static void b_mul_small(big *r, const big *a, uint64_t m) {
    big t;
    memset(&t, 0, sizeof t);
    uint64_t carry = 0;
    for (int i = 0; i < a->n; i++) {
        u128 v = (u128)a->w[i] * m + carry;
        t.w[i] = (uint64_t)v;
        carry = (uint64_t)(v >> 64);
    }
    t.n = a->n;
    if (carry) {
        if (a->n >= NL) die("b_mul_small capacity");
        t.w[a->n] = carry;
        t.n = a->n + 1;
    }
    b_norm(&t);
    *r = t;
}

static void b_shl(big *r, const big *a, unsigned s) {
    big t;
    memset(&t, 0, sizeof t);
    unsigned q = s / 64, b = s % 64;
    if (a->n + (int)q + 1 > NL) die("b_shl capacity");
    for (int i = 0; i < a->n; i++) {
        t.w[i + q] |= a->w[i] << b;
        if (b) t.w[i + q + 1] |= a->w[i] >> (64 - b);
    }
    t.n = a->n + q + 1;
    b_norm(&t);
    *r = t;
}

static int b_cmp(const big *a, const big *b) {
    if (a->n != b->n) return a->n < b->n ? -1 : 1;
    for (int i = a->n - 1; i >= 0; i--)
        if (a->w[i] != b->w[i]) return a->w[i] < b->w[i] ? -1 : 1;
    return 0;
}

/* sign of  x*a - b*h  */
static int cross(const big *x, const big *a, const big *b, uint64_t h) {
    big l, r;
    b_mul(&l, x, a);
    b_mul_small(&r, b, h);
    return b_cmp(&l, &r);
}

static void b_print(const big *a) {
    big t = *a;
    static char buf[NL * 20 + 8];
    int pos = sizeof buf - 1;
    buf[pos] = 0;
    if (t.n == 0) { fputs("0", stdout); return; }
    while (t.n > 0) {
        uint64_t rem = 0;
        for (int i = t.n - 1; i >= 0; i--) {
            u128 v = ((u128)rem << 64) | t.w[i];
            t.w[i] = (uint64_t)(v / 10);
            rem = (uint64_t)(v % 10);
        }
        b_norm(&t);
        buf[--pos] = (char)('0' + rem);
    }
    fputs(buf + pos, stdout);
}

static inline uint64_t shortcut(uint64_t x, int *odd) {
    if (x & 1) {
        if (x > (UINT64_MAX - 1) / 3) die("orbit exceeds 64 bits");
        *odd = 1;
        return (3 * x + 1) >> 1;
    }
    *odd = 0;
    return x >> 1;
}

#define MAXBANDS 16

typedef struct {
    uint64_t start, end;
    big num, den, W;   /* incumbent R = num/den = 2^m W / (3^m H) */
    uint64_t H;
    int m;
    int root;          /* first m with every state of the band in {1,2}; -1 if open */
    uint64_t seed;     /* least start attaining that entry time */
    uint64_t prev_first;
    big A, B;          /* A = den * 2^m_now,  B = num * 3^m_now */
} band;

static int make_bands(uint64_t cap, band *bands) {
    int nb = 0;
    uint64_t start = 1;
    if (cap >= ((uint64_t)1 << 22) && (cap & (cap - 1)) == 0) {
        for (uint64_t e = (uint64_t)1 << 21; e < cap; e <<= 1) {
            bands[nb].start = start; bands[nb].end = e; nb++;
            start = e + 1;
        }
    }
    bands[nb].start = start; bands[nb].end = cap; nb++;
    return nb;
}

static int sweep(uint64_t cap, uint64_t width, uint64_t sub, int periodskip) {
    band bands[MAXBANDS];
    int nb = make_bands(cap, bands);
    for (int i = 0; i + 1 < nb; i++)
        if (bands[i].end % width) die("interior band ends must be block multiples");
    uint64_t nblocks = (cap + width - 1) / width;
    uint64_t *st = malloc((cap + 1) * sizeof *st);
    uint16_t *cnt = calloc(cap + 1, sizeof *cnt);
    uint64_t (*bm)[BL] = malloc(nblocks * sizeof *bm);
    uint64_t *bfirst = malloc(nblocks * sizeof *bfirst);
    if (!st || !cnt || !bm || !bfirst) die("allocation");
    for (uint64_t n = 0; n <= cap; n++) st[n] = n;
    for (int i = 0; i < nb; i++) {
        band *b = &bands[i];
        b_set(&b->num, b->start); b_set(&b->den, b->start); b_set(&b->W, b->start);
        b->H = b->start; b->m = 0;
        b->root = b->end <= 2 ? 0 : -1;
        b->seed = b->end <= 2 ? b->start : 0;
        b->prev_first = 0;
        for (uint64_t n = b->start; n <= b->end; n++)
            if (n > 2) { b->prev_first = n; break; }
    }
    big threes;
    b_set(&threes, 1);
    uint64_t tested_blocks = 0, open_blocks = 0, open_subs = 0, exact_points = 0;
    for (int m = 1; m <= MMAX; m++) {
        b_mul_small(&threes, &threes, 3);
        #pragma omp parallel
        {
            uint32_t hist[MMAX + 2];
            memset(hist, 0, sizeof hist);
            #pragma omp for schedule(static)
            for (uint64_t j = 0; j < nblocks; j++) {
                uint64_t left = j * width + 1, right = (j + 1) * width;
                if (right > cap) right = cap;
                int lo = MMAX + 1, hi = 0;
                uint64_t first = 0;
                for (uint64_t n = left; n <= right; n++) {
                    int odd;
                    uint64_t x = shortcut(st[n], &odd);
                    st[n] = x;
                    int c = cnt[n] + odd;
                    cnt[n] = (uint16_t)c;
                    hist[c]++;
                    if (c < lo) lo = c;
                    if (c > hi) hi = c;
                    if (x > 2 && !first) first = n;
                }
                bfirst[j] = first;
                uint64_t *w = bm[j];
                memset(w, 0, sizeof bm[j]);
                for (int c = lo; c <= hi; c++) {
                    if (!hist[c]) continue;
                    unsigned i = c / 64, s = c % 64;
                    if (i + 2 >= BL) die("block mass capacity");
                    u128 v = (u128)hist[c] << s;
                    u128 t = (u128)w[i] + (uint64_t)v;
                    w[i] = (uint64_t)t;
                    t = (u128)w[i + 1] + (uint64_t)(v >> 64) + (uint64_t)(t >> 64);
                    w[i + 1] = (uint64_t)t;
                    uint64_t carry = (uint64_t)(t >> 64);
                    for (unsigned k = i + 2; carry; k++) {
                        if (k >= BL) die("block mass carry");
                        t = (u128)w[k] + carry;
                        w[k] = (uint64_t)t;
                        carry = (uint64_t)(t >> 64);
                    }
                    hist[c] = 0;
                }
            }
        }
        big mass;
        b_set(&mass, 0);
        for (int i = 0; i < nb; i++) {
            band *b = &bands[i];
            uint64_t firstblock = (b->start - 1) / width, stopblock = (b->end + width - 1) / width;
            b_shl(&b->A, &b->den, m);
            b_mul(&b->B, &b->num, &threes);
            uint64_t first_open = 0;
            for (uint64_t j = firstblock; j < stopblock; j++) {
                uint64_t left = j * width + 1, right = (j + 1) * width;
                if (right > b->end) right = b->end;
                if (bfirst[j] && !first_open) first_open = bfirst[j];
                big before = mass;
                b_addlimbs(&mass, bm[j], BL);
                /* W_m(H + 2^m) = W_m(H) + 3^m, so R_m(H + 2^m) lies between 1 and R_m(H).
                   The band incumbent is never below R_0 = 1. */
                if (periodskip && m < 63 && left >= b->start + ((uint64_t)1 << m)) continue;
                tested_blocks++;
                /* every W_m(H) <= W_m(right) and every H >= left */
                if (cross(&mass, &b->A, &b->B, left) <= 0) continue;
                open_blocks++;
                big local = before;
                for (uint64_t l = left; l <= right; l += sub) {
                    uint64_t r = l + sub - 1;
                    if (r > right) r = right;
                    big sbefore = local;
                    for (uint64_t h = l; h <= r; h++) b_addshift(&local, 1, cnt[h]);
                    if (cross(&local, &b->A, &b->B, l) <= 0) continue;
                    open_subs++;
                    big point = sbefore;
                    for (uint64_t h = l; h <= r; h++) {
                        b_addshift(&point, 1, cnt[h]);
                        exact_points++;
                        if (cross(&point, &b->A, &b->B, h) > 0) {
                            b_shl(&b->num, &point, m);
                            b_mul_small(&b->den, &threes, h);
                            b->W = point; b->H = h; b->m = m;
                            b_shl(&b->A, &b->den, m);
                            b_mul(&b->B, &b->num, &threes);
                        }
                    }
                    if (b_cmp(&point, &local) != 0) die("sub-block mass mismatch");
                }
                if (b_cmp(&local, &mass) != 0) die("block mass mismatch");
            }
            if (b->root < 0) {
                if (!first_open) { b->root = m; b->seed = b->prev_first; }
                else b->prev_first = first_open;
            }
        }
        int done = 1, maxroot = 0;
        for (int i = 0; i < nb; i++) {
            if (bands[i].root < 0) done = 0;
            else if (bands[i].root > maxroot) maxroot = bands[i].root;
        }
        /* After common entry R_{m+2} = (8/9) R_m; one more level covers both parities. */
        if (done && m > maxroot) {
            for (int i = 0; i < nb; i++) {
                band *b = &bands[i];
                printf("band %llu %llu m %d H %llu W ", (unsigned long long)b->start,
                       (unsigned long long)b->end, b->m, (unsigned long long)b->H);
                b_print(&b->W);
                printf(" root %d seed %llu\n", b->root, (unsigned long long)b->seed);
            }
            printf("last_m %d tested_blocks %llu open_blocks %llu open_subblocks %llu exact_points %llu\n",
                   m, (unsigned long long)tested_blocks, (unsigned long long)open_blocks,
                   (unsigned long long)open_subs, (unsigned long long)exact_points);
            return 0;
        }
        if (m % 16 == 0) { fprintf(stderr, "m=%d\n", m); fflush(stderr); }
    }
    die("common root entry not reached within MMAX");
    return 1;
}

/* Independent per-seed first-entry times: no weights, no blocks. */
static int roots(uint64_t cap) {
    band bands[MAXBANDS];
    int nb = make_bands(cap, bands);
    uint16_t *times = calloc(cap + 1, sizeof *times);
    if (!times) die("allocation");
    for (uint64_t n = 3; n <= cap; n++) {
        uint64_t x = n;
        unsigned steps = 0;
        while (x >= n) {
            int odd;
            x = shortcut(x, &odd);
            if (++steps >= 60000) die("first-drop horizon");
        }
        unsigned total = steps + times[x];
        if (total >= 65535) die("root time counter");
        times[n] = (uint16_t)total;
    }
    for (int i = 0; i < nb; i++) {
        unsigned best = 0;
        uint64_t seed = bands[i].start;
        for (uint64_t n = bands[i].start; n <= bands[i].end; n++)
            if (times[n] > best) { best = times[n]; seed = n; }
        printf("band %llu %llu root %u seed %llu\n", (unsigned long long)bands[i].start,
               (unsigned long long)bands[i].end, best, (unsigned long long)seed);
    }
    return 0;
}

/* Direct W_m(H): one start at a time. */
static int mass(int m, uint64_t H) {
    if (m < 0 || m > MMAX) die("m out of range");
    big total;
    b_set(&total, 0);
    for (uint64_t n = 1; n <= H; n++) {
        uint64_t x = n;
        unsigned c = 0;
        for (int k = 0; k < m; k++) {
            int odd;
            x = shortcut(x, &odd);
            c += odd;
        }
        b_addshift(&total, 1, c);
    }
    printf("mass m %d H %llu W ", m, (unsigned long long)H);
    b_print(&total);
    printf("\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 6 && !strcmp(argv[1], "sweep")) {
        uint64_t cap = strtoull(argv[2], 0, 10), width = strtoull(argv[3], 0, 10);
        uint64_t sub = strtoull(argv[4], 0, 10);
        if (cap < 1 || cap > ((uint64_t)1 << 27) || width < 1 || width > 8192 || sub < 1) die("arguments");
        return sweep(cap, width, sub, atoi(argv[5]));
    }
    if (argc == 3 && !strcmp(argv[1], "roots")) return roots(strtoull(argv[2], 0, 10));
    if (argc == 4 && !strcmp(argv[1], "mass")) return mass(atoi(argv[2]), strtoull(argv[3], 0, 10));
    fprintf(stderr, "usage: %s sweep CAP WIDTH SUB PERIODSKIP | roots CAP | mass M H\n", argv[0]);
    return 1;
}
