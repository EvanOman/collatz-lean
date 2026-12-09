/* Wave 10F exact census of bounded starts that follow unrestricted signed
 * matching words (at most 44 adjacent swaps of the mechanical parity word).
 *
 * All arithmetic is exact: fixed 256-bit two's-complement integers used only
 * as residues modulo 2^256 or 2^d, plus 64-bit sort keys that are proved
 * supersets of the exact test.  No floating point anywhere.
 *
 * Four-list join.  With clean cuts 0 < c1 <= c2 <= c3 <= d the matchings of
 * [0,d) are products of matchings of A=[0,c1), B=[c1,c2), C=[c2,c3),
 * D=[c3,d).  A start x in [lo,hi] follows the word iff
 *     (U_A + v_B + v_C + v_D) mod 2^d <= hi-lo,   x = lo + that residue,
 * where U_A = base - lo + v_A.  Top-64-bit sums a = t_A+t_B, b = t_C+t_D
 * of a solution satisfy (a+b+3) mod 2^64 <= ((hi-lo)>>(d-64)) + 3, so the
 * pairs are found by a range join on b, chunked on the leading key bits and
 * generated with monotone pointers into the two short sorted lists.  Every
 * candidate is re-tested with the exact residues, and its state after d
 * shortcut steps is obtained from the affine identity
 *     2^d * T^d(x) = 3^o x + c(word)          (exactly divisible; checked)
 * and continued bit by bit with the Wave 9F depth rule.
 *
 * Build: gcc -O3 -march=native -pthread -o wave10_10f_scan wave10_10f_scan.c
 */
#define _GNU_SOURCE
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

typedef uint64_t u64;
typedef uint32_t u32;
typedef uint16_t u16;
typedef uint8_t u8;
typedef unsigned __int128 u128;
typedef struct { u64 w[4]; } U;

#define DIE(...) do { fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); exit(2); } while (0)
#define CHECK(c) do { if (!(c)) DIE("exactness check failed: %s (line %d)", #c, __LINE__); } while (0)

static inline U uzero(void) { U r = {{0, 0, 0, 0}}; return r; }
static inline U usmall(u64 v) { U r = {{v, 0, 0, 0}}; return r; }
static inline U uadd(U a, U b) {
    U r; u128 c = 0;
    for (int i = 0; i < 4; i++) { c += (u128)a.w[i] + b.w[i]; r.w[i] = (u64)c; c >>= 64; }
    return r;
}
static inline U usub(U a, U b) {
    U r; u128 br = 0;
    for (int i = 0; i < 4; i++) {
        u128 t = (u128)a.w[i] - b.w[i] - br; r.w[i] = (u64)t; br = (t >> 64) & 1;
    }
    return r;
}
static inline U uneg(U a) { return usub(uzero(), a); }
static U umul(U a, U b) { /* low 256 bits */
    U r = uzero();
    for (int i = 0; i < 4; i++) {
        u128 c = 0;
        for (int j = 0; i + j < 4; j++) {
            c += (u128)a.w[i] * b.w[j] + r.w[i + j]; r.w[i + j] = (u64)c; c >>= 64;
        }
    }
    return r;
}
static U ushl(U a, unsigned n) {
    U r = uzero(); unsigned q = n / 64, s = n % 64;
    for (int i = 3; i >= (int)q; i--) {
        u64 v = a.w[i - q] << s;
        if (s && i - (int)q - 1 >= 0) v |= a.w[i - q - 1] >> (64 - s);
        r.w[i] = v;
    }
    return r;
}
static U ushr(U a, unsigned n) {
    U r = uzero(); unsigned q = n / 64, s = n % 64;
    for (unsigned i = 0; i + q < 4; i++) {
        u64 v = a.w[i + q] >> s;
        if (s && i + q + 1 < 4) v |= a.w[i + q + 1] << (64 - s);
        r.w[i] = v;
    }
    return r;
}
static U umask(U a, unsigned bits) { /* keep the low `bits` bits */
    for (unsigned i = 0; i < 4; i++) {
        if (bits >= 64 * (i + 1)) continue;
        if (bits <= 64 * i) a.w[i] = 0; else a.w[i] &= (((u64)1) << (bits - 64 * i)) - 1;
    }
    return a;
}
static int ucmp(U a, U b) {
    for (int i = 3; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] < b.w[i] ? -1 : 1;
    return 0;
}
static int uiszero(U a) { return !(a.w[0] | a.w[1] | a.w[2] | a.w[3]); }
static U ufromdec(const char *s) {
    U r = uzero(), ten = usmall(10);
    if (!*s) DIE("empty integer");
    for (; *s; s++) {
        if (*s < '0' || *s > '9') DIE("bad decimal digit");
        CHECK(r.w[3] < ((u64)1 << 58)); /* no wrap while parsing */
        r = uadd(umul(r, ten), usmall((u64)(*s - '0')));
    }
    return r;
}
static void utodec(U a, char *out) {
    char buf[90]; int n = 0;
    if (uiszero(a)) { strcpy(out, "0"); return; }
    while (!uiszero(a)) {
        u128 rem = 0;
        for (int i = 3; i >= 0; i--) { u128 cur = (rem << 64) | a.w[i]; a.w[i] = (u64)(cur / 10); rem = cur % 10; }
        buf[n++] = (char)('0' + (int)rem);
    }
    for (int i = 0; i < n; i++) out[i] = buf[n - 1 - i];
    out[n] = 0;
}
static u128 u128fromdec(const char *s) {
    u128 r = 0;
    for (; *s; s++) { CHECK(*s >= '0' && *s <= '9'); CHECK(r < ((u128)1 << 120)); r = r * 10 + (u128)(*s - '0'); }
    return r;
}

/* ---- problem data ---- */
#define MAXPOS 400
#define MAXLIMIT 250
static int LIMIT = 240, BUDGET = 44;
static int cut[5];            /* 0,c1,c2,c3,d */
static int D_;                /* join depth d */
static int O_;                /* odd inputs among the first d shortcut bits */
static int pos[MAXPOS], npos;
static int siteRank[MAXLIMIT + 8];
static int edgeRank[MAXLIMIT + 8], edgeDir[MAXLIMIT + 8]; /* dir 0 = no edge */
static U wres[MAXLIMIT + 8], cwt[MAXLIMIT + 8];
static U LO, HI, WD, P3O, P3OSHL, E0, U0;
static u64 WT, WQ;

typedef struct { u64 E[4]; u64 V[3]; u8 cnt; u8 pad[7]; } Ent;   /* one cache line */
typedef struct { Ent *ent; u64 *top; u32 *rank; size_t n, cap; } List;
static List LA, LB, LC, LD;

static void *big_alloc(size_t bytes) {
    void *p = mmap(NULL, bytes ? bytes : 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) DIE("mmap failed for %zu bytes", bytes);
    madvise(p, bytes, MADV_HUGEPAGE);
    return p;
}
static inline u64 top64(U v) { return ushr(v, (unsigned)(D_ - 64)).w[0]; }

/* class filter for list A */
static u32 *selRanks; static size_t nSel; static int useSel;
static int cmp_u32(const void *a, const void *b) { u32 x = *(const u32 *)a, y = *(const u32 *)b; return x < y ? -1 : x > y; }

typedef struct { List *L; int end; int isA; size_t counter; size_t selpos; } EnumCtx;
static void emit(EnumCtx *c, U v, U cw, int cnt) {
    List *L = c->L; size_t rank = c->counter++;
    if (c->isA && useSel) {
        if (c->selpos >= nSel || selRanks[c->selpos] != rank) return;
        c->selpos++;
    }
    CHECK(L->n < L->cap);
    U val = c->isA ? umask(uadd(U0, v), (unsigned)D_) : v;
    U E = uadd(umul(P3O, val), cw);
    if (c->isA) E = uadd(E, E0);
    Ent *e = &L->ent[L->n];
    memcpy(e->E, E.w, 32); memcpy(e->V, val.w, 24); CHECK(val.w[3] == 0);
    e->cnt = (u8)cnt; L->top[L->n] = top64(val); if (L->rank) L->rank[L->n] = (u32)rank;
    L->n++;
}
/* Omission-first lexicographic order: the rank order of Wave 9F unrank. */
static void enum_seg(EnumCtx *c, int i, U v, U cw, int cnt) {
    while (i < c->end - 1 && !edgeDir[i]) i++;
    if (i >= c->end - 1) { emit(c, v, cw, cnt); return; }
    enum_seg(c, i + 1, v, cw, cnt);
    enum_seg(c, i + 2, umask(uadd(v, wres[i]), (unsigned)D_), uadd(cw, cwt[i]), cnt + 1);
}
static size_t count_seg(int a, int b) {
    size_t prev = 1, cur = 1;
    for (int i = a; i < b - 1; i++) {
        if (!edgeDir[i]) { prev = cur; continue; }
        size_t nxt = cur + prev; prev = cur; cur = nxt;
    }
    return cur;
}
static void build_list(List *L, int a, int b, int isA) {
    size_t total = count_seg(a, b);
    CHECK(total < ((size_t)1 << 32));
    L->cap = (isA && useSel) ? nSel : total; L->n = 0;
    L->ent = big_alloc(L->cap * sizeof(Ent)); L->top = big_alloc(L->cap * 8);
    L->rank = isA ? big_alloc(L->cap * 4) : NULL;
    EnumCtx c = {L, b, isA, 0, 0};
    enum_seg(&c, a, uzero(), uzero(), 0);
    CHECK(c.counter == total); CHECK(L->n == L->cap);
}
/* sort a short list by key (ascending); keys are then L->top */
typedef struct { u64 key; u32 idx; } KI;
static int cmp_ki(const void *a, const void *b) {
    const KI *x = a, *y = b;
    if (x->key != y->key) return x->key < y->key ? -1 : 1;
    return x->idx < y->idx ? -1 : x->idx > y->idx;
}
static void sort_small(List *L, int negate) {
    KI *ki = malloc(L->n * sizeof(KI)); Ent *ne = big_alloc(L->n * sizeof(Ent));
    for (size_t i = 0; i < L->n; i++) { ki[i].key = negate ? (u64)0 - L->top[i] : L->top[i]; ki[i].idx = (u32)i; }
    qsort(ki, L->n, sizeof(KI), cmp_ki);
    for (size_t i = 0; i < L->n; i++) { ne[i] = L->ent[ki[i].idx]; L->top[i] = ki[i].key; }
    L->ent = ne; free(ki);
}

/* ---- join ---- */
static int CB = 13, IB = 10, SB = 14, KB, KS, NTHREADS = 4, JOBCH = 16, LOGD = 180;
static u64 nOuter, chunk0, chunk1;
static int TRACKMIN = 0;
static u8 *trackBit;  /* per rank of A */
static FILE *survF; static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static u64 nextJob;
static u64 gHist[MAXLIMIT + 2], gTrack[MAXLIMIT + 2], gCand, gFalse, gBudget, gLeft, gRight, gDup;

typedef struct { u32 key, a; u16 b; } Item;           /* 12 bytes */
typedef struct { Item *v; u32 n, cap; } Vec;
typedef struct { u32 i, k; u16 j, l; } Cand;
typedef struct {
    Vec *lb, *rb; u16 *pA, *pC; Item *sorted; u32 sortedCap; u32 *off;
    Cand cand[256]; int ncand;
    u64 hist[MAXLIMIT + 2], track[MAXLIMIT + 2], ncandTot, nfalse, nbudget, nleft, nright, ndup;
} Th;

static inline void vpush(Vec *v, Item it) {
    if (__builtin_expect(v->n == v->cap, 0)) {
        v->cap = v->cap ? v->cap * 2 : 1024; v->v = realloc(v->v, (size_t)v->cap * sizeof(Item));
        if (!v->v) DIE("out of memory");
    }
    v->v[v->n++] = it;
}
static inline u32 lower_bound(const u64 *t, u32 n, u64 key) {
    u32 lo = 0, hi = n;
    while (lo < hi) { u32 mid = lo + (hi - lo) / 2; if (t[mid] < key) lo = mid + 1; else hi = mid; }
    return lo == n ? 0 : lo;
}

static int replay(U y, int used) {
    int rank = O_;
    for (int i = D_; i < LIMIT; i++) {
        if (y.w[0] & 1) {
            int e = i - pos[rank];
            if (e) {
                int ei = i < pos[rank] ? i : pos[rank];
                if (!(edgeDir[ei] == e && edgeRank[ei] == rank) || used == BUDGET) return i;
                used++;
            }
            rank++;
            y = uadd(uadd(y, ushl(y, 1)), usmall(1));
        } else {
            int p = pos[rank];
            int pend = (edgeDir[p] == 1 && edgeRank[p] == rank && used < BUDGET);
            if (i >= p + pend) return i;
        }
        y = ushr(y, 1);
    }
    return LIMIT;
}

static void flush_cands(Th *t) {
    for (int c = 0; c < t->ncand; c++) {
        __builtin_prefetch(&LA.ent[t->cand[c].i]); __builtin_prefetch(&LC.ent[t->cand[c].k]);
        __builtin_prefetch(&LB.ent[t->cand[c].j]); __builtin_prefetch(&LD.ent[t->cand[c].l]);
    }
    for (int c = 0; c < t->ncand; c++) {
        const Ent *ea = &LA.ent[t->cand[c].i], *eb = &LB.ent[t->cand[c].j];
        const Ent *ec = &LC.ent[t->cand[c].k], *ed = &LD.ent[t->cand[c].l];
        U s = uzero(), v;
        memcpy(s.w, ea->V, 24);
        v = uzero(); memcpy(v.w, eb->V, 24); s = uadd(s, v);
        v = uzero(); memcpy(v.w, ec->V, 24); s = uadd(s, v);
        v = uzero(); memcpy(v.w, ed->V, 24); s = uadd(s, v);
        U sig = umask(s, (unsigned)D_); u64 wrap = ushr(s, (unsigned)D_).w[0];
        t->ncandTot++;
        if (ucmp(sig, WD) > 0) { t->nfalse++; continue; }
        int cnt = ea->cnt + eb->cnt + ec->cnt + ed->cnt;
        if (cnt > BUDGET) { t->nbudget++; continue; }
        U Y, e2;
        memcpy(Y.w, ea->E, 32);
        memcpy(e2.w, eb->E, 32); Y = uadd(Y, e2);
        memcpy(e2.w, ec->E, 32); Y = uadd(Y, e2);
        memcpy(e2.w, ed->E, 32); Y = uadd(Y, e2);
        for (u64 q = 0; q < wrap; q++) Y = usub(Y, P3OSHL);
        CHECK(uiszero(umask(Y, (unsigned)D_)));       /* 2^d divides 3^o x + c */
        int depth = replay(ushr(Y, (unsigned)D_), cnt);
        t->hist[depth]++;
        u32 rank = LA.rank[t->cand[c].i];
        if (trackBit && trackBit[rank]) t->track[depth]++;
        if (depth >= LOGD) {
            char buf[96]; utodec(uadd(LO, sig), buf);
            pthread_mutex_lock(&mu);
            fprintf(survF, "%s %d %d %u\n", buf, depth, cnt, rank);
            pthread_mutex_unlock(&mu);
        }
    }
    t->ncand = 0;
}

/* One monotone walk over big[i] + small[j] (mod 2^64) for rel in [0,winlen).
 * ptr[i] is the first j, in cyclic order, whose sum is at or after `start`. */
#define WALK(BIG, NBIG, SMALL, NSMALL, PTR, START, WINLEN, STEP, BODY)                      \
    for (size_t i_ = 0; i_ < (NBIG); i_++) {                                               \
        u64 theta = (START) - (BIG)[i_]; u32 j_ = (PTR)[i_], next_ = 0xffffffffu, done_ = 0; \
        for (;;) {                                                                         \
            u64 rel = (SMALL)[j_] - theta;                                                 \
            if (rel >= (STEP) && next_ == 0xffffffffu) next_ = j_;                         \
            if (rel >= (WINLEN)) break;                                                    \
            { u64 sum = (BIG)[i_] + (SMALL)[j_]; BODY }                                    \
            if (++j_ == (NSMALL)) j_ = 0;                                                  \
            if (++done_ == (NSMALL)) { next_ = lower_bound((SMALL), (NSMALL), theta + (STEP)); break; } \
        }                                                                                  \
        (PTR)[i_] = (u16)next_;                                                            \
    }

static void do_chunk(Th *t, u64 n) {
    const u64 delta = (u64)1 << (64 - CB);
    const unsigned bshift = (unsigned)(64 - CB - IB);
    const u32 imask = ((u32)1 << IB) - 1, kmask = KB == 32 ? 0xffffffffu : (((u32)1 << KB) - 1);
    const u32 nIn = (u32)1 << IB;
    for (u32 b = 0; b < nIn; b++) t->lb[b].n = t->rb[b].n = 0;
    /* right items: b64 = -(nC+nD) in outer chunk n */
    u64 startR = (u64)0 - (n + 1) * delta + 1;
    WALK(LC.top, LC.n, LD.top, (u32)LD.n, t->pC, startR, delta, delta, {
        u64 b64 = (u64)0 - sum;
        Item it = {(u32)(b64 >> KS) & kmask, (u32)i_, (u16)j_};
        vpush(&t->rb[(u32)(b64 >> bshift) & imask], it); t->nright++;
    })
    /* left items: probe key lam = -a64-3, window [lam, lam+WQ] */
    u64 startL = (u64)0 - (n + 1) * delta - 2;
    WALK(LA.top, LA.n, LB.top, (u32)LB.n, t->pA, startL, delta + WQ, delta, {
        u64 lam = (u64)0 - sum - 3, lam2 = lam + WQ;
        u64 bk1 = lam >> bshift, bk2 = lam2 >> bshift;
        if ((bk1 >> IB) == n) {
            Item it = {(u32)(lam >> KS) & kmask, (u32)i_, (u16)j_};
            vpush(&t->lb[(u32)bk1 & imask], it); t->nleft++;
        }
        if (bk2 != bk1 && (bk2 >> IB) == n) {
            Item it = {(u32)(lam2 >> KS) & kmask, (u32)i_ | 0x80000000u, (u16)j_};
            vpush(&t->lb[(u32)bk2 & imask], it); t->ndup++;
        }
    })
    /* join inside each inner bucket */
    const u32 nSub = (u32)1 << SB; const unsigned sshift = (unsigned)(KB - SB);
    const u32 span = (u32)((WQ >> KS) + 1);
    for (u32 b = 0; b < nIn; b++) {
        Vec *R = &t->rb[b], *L = &t->lb[b];
        if (!R->n || !L->n) continue;
        if (R->n > t->sortedCap) { t->sortedCap = R->n * 2; t->sorted = realloc(t->sorted, (size_t)t->sortedCap * sizeof(Item)); }
        memset(t->off, 0, (nSub + 1) * sizeof(u32));
        for (u32 q = 0; q < R->n; q++) t->off[(R->v[q].key >> sshift) + 1]++;
        for (u32 q = 0; q < nSub; q++) t->off[q + 1] += t->off[q];
        for (u32 q = 0; q < R->n; q++) { /* stable placement using a moving cursor */
            u32 sbk = R->v[q].key >> sshift; t->sorted[t->off[sbk]++] = R->v[q];
        }
        for (u32 q = nSub; q > 0; q--) t->off[q] = t->off[q - 1];
        t->off[0] = 0;
        for (u32 q = 0; q < L->n; q++) {
            Item it = L->v[q]; u32 lo32, hi32;
            if (it.a & 0x80000000u) { lo32 = 0; hi32 = it.key; }
            else { lo32 = it.key; hi32 = (kmask - lo32 < span) ? kmask : lo32 + span; }
            u32 s0 = lo32 >> sshift, s1 = hi32 >> sshift;
            for (u32 r = t->off[s0], e = t->off[s1 + 1]; r < e; r++) {
                u32 key = t->sorted[r].key;
                if (key >= lo32 && key <= hi32) {
                    Cand c = {it.a & 0x7fffffffu, t->sorted[r].a, it.b, t->sorted[r].b};
                    t->cand[t->ncand++] = c;
                    if (t->ncand == 256) flush_cands(t);
                }
            }
        }
    }
    flush_cands(t);
}

static void *worker(void *arg) {
    Th *t = arg;
    const u64 delta = (u64)1 << (64 - CB);
    for (;;) {
        u64 job = __atomic_fetch_add(&nextJob, 1, __ATOMIC_SEQ_CST);
        u64 hiC = chunk1 - job * (u64)JOBCH;
        if (job * (u64)JOBCH >= chunk1 - chunk0) break;
        u64 loC = hiC - chunk0 > (u64)JOBCH ? hiC - JOBCH : chunk0;
        u64 n = hiC - 1;
        u64 startR = (u64)0 - (n + 1) * delta + 1, startL = (u64)0 - (n + 1) * delta - 2;
        for (size_t i = 0; i < LC.n; i++) t->pC[i] = (u16)lower_bound(LD.top, (u32)LD.n, startR - LC.top[i]);
        for (size_t i = 0; i < LA.n; i++) t->pA[i] = (u16)lower_bound(LB.top, (u32)LB.n, startL - LA.top[i]);
        for (n = hiC; n-- > loC;) do_chunk(t, n);
        pthread_mutex_lock(&mu);
        fprintf(stderr, "chunks [%llu,%llu) done\n", (unsigned long long)loC, (unsigned long long)hiC);
        pthread_mutex_unlock(&mu);
    }
    return NULL;
}

static u32 *parse_list(const char *s, size_t *n) {
    size_t cap = 16; u32 *v = malloc(cap * 4); *n = 0;
    while (*s) {
        char *end; unsigned long long x = strtoull(s, &end, 10);
        if (end == s) DIE("bad list");
        if (*n == cap) { cap *= 2; v = realloc(v, cap * 4); }
        v[(*n)++] = (u32)x; s = *end == ',' ? end + 1 : end;
    }
    return v;
}

int main(int argc, char **argv) {
    if (argc < 10) DIE("usage: %s K S LO HI c1 c2 c3 d SURVIVOR_FILE [--threads N] [--cb N] [--ib N] [--sb N]"
                       " [--limit N] [--logd N] [--chunks FIRST STOP] [--jobch N] [--classes r,..] [--track r,..]", argv[0]);
    u128 K = u128fromdec(argv[1]), S = u128fromdec(argv[2]);
    LO = ufromdec(argv[3]); HI = ufromdec(argv[4]);
    for (int i = 0; i < 4; i++) cut[i + 1] = atoi(argv[5 + i]);
    const char *survPath = argv[9];
    D_ = cut[4];
    const char *classes = NULL, *track = NULL; long long ch0 = -1, ch1 = -1;
    for (int i = 10; i < argc; i++) {
        if (!strcmp(argv[i], "--threads")) NTHREADS = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--cb")) CB = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--ib")) IB = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--sb")) SB = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--limit")) LIMIT = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--logd")) LOGD = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--jobch")) JOBCH = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--chunks")) { ch0 = atoll(argv[++i]); ch1 = atoll(argv[++i]); }
        else if (!strcmp(argv[i], "--classes")) classes = argv[++i];
        else if (!strcmp(argv[i], "--track")) track = argv[++i];
        else DIE("unknown option %s", argv[i]);
    }
    CHECK(0 < cut[1] && cut[1] <= cut[2] && cut[2] <= cut[3] && cut[3] <= D_);
    CHECK(D_ >= 64 && D_ <= 188 && LIMIT <= MAXLIMIT && LIMIT > D_ && LIMIT <= 255);
    CHECK(K < ((u128)1 << 100) && S < ((u128)1 << 100) && K > 0 && S > K);
    CHECK(ucmp(LO, HI) <= 0);
    WD = usub(HI, LO);
    CHECK(ucmp(WD, umask(WD, (unsigned)D_)) == 0 && uiszero(ushr(WD, (unsigned)D_ - 1))); /* window < 2^(d-1) */
    CHECK(HI.w[3] == 0);

    /* mechanical odd positions p_j = floor(j S / K) and the unlike-bit edges */
    for (npos = 0; npos < MAXPOS; npos++) {
        u128 p = ((u128)npos * S) / K;       /* j*S < 2^109: exact */
        pos[npos] = (int)p;
        if (p > (u128)(LIMIT + 6)) { npos++; break; }
    }
    CHECK(pos[npos - 1] > LIMIT + 6);
    for (int i = 0; i < MAXLIMIT + 8; i++) siteRank[i] = -1;
    for (int j = 0; j < npos; j++) if (pos[j] < MAXLIMIT + 8) { CHECK(siteRank[pos[j]] < 0); siteRank[pos[j]] = j; }
    for (int i = 0; i + 1 <= LIMIT + 4; i++) {
        edgeDir[i] = 0;
        if ((siteRank[i] >= 0) != (siteRank[i + 1] >= 0)) {
            if (siteRank[i] >= 0) { edgeRank[i] = siteRank[i]; edgeDir[i] = 1; }
            else { edgeRank[i] = siteRank[i + 1]; edgeDir[i] = -1; }
        }
    }
    for (int c = 1; c <= 4; c++) CHECK(!edgeDir[cut[c] - 1]);   /* clean cuts */
    O_ = 0; while (pos[O_] < D_) O_++;

    /* exact weights */
    U inv3 = {{0xAAAAAAAAAAAAAAABull, 0xAAAAAAAAAAAAAAAAull, 0xAAAAAAAAAAAAAAAAull, 0xAAAAAAAAAAAAAAAAull}};
    CHECK(ucmp(umul(inv3, usmall(3)), usmall(1)) == 0);
    static U inv3p[MAXPOS], p3[MAXPOS];
    inv3p[0] = usmall(1); p3[0] = usmall(1);
    for (int j = 1; j < MAXPOS; j++) { inv3p[j] = umul(inv3p[j - 1], inv3); p3[j] = umul(p3[j - 1], usmall(3)); }
    P3O = p3[O_]; P3OSHL = ushl(P3O, (unsigned)D_);
    U base = uzero(), cbase = uzero();
    for (int j = 0; j < O_; j++) {
        base = usub(base, umul(ushl(usmall(1), (unsigned)pos[j]), inv3p[j + 1]));
        cbase = uadd(cbase, umul(p3[O_ - 1 - j], ushl(usmall(1), (unsigned)pos[j])));
    }
    CHECK(uiszero(umask(uadd(umul(P3O, base), cbase), (unsigned)D_)));
    base = umask(base, (unsigned)D_);
    for (int i = 0; i < D_ - 1; i++) {
        if (!edgeDir[i]) continue;
        int j = edgeRank[i], p = pos[j]; CHECK(j < O_ && j > 0);
        if (edgeDir[i] == 1) {
            wres[i] = umask(uneg(umul(ushl(usmall(1), (unsigned)p), inv3p[j + 1])), (unsigned)D_);
            cwt[i] = umul(p3[O_ - 1 - j], ushl(usmall(1), (unsigned)p));
        } else {
            wres[i] = umask(umul(ushl(usmall(1), (unsigned)(p - 1)), inv3p[j + 1]), (unsigned)D_);
            cwt[i] = uneg(umul(p3[O_ - 1 - j], ushl(usmall(1), (unsigned)(p - 1))));
        }
        CHECK(uiszero(umask(uadd(umul(P3O, wres[i]), cwt[i]), (unsigned)D_)));
    }
    U0 = umask(usub(base, LO), (unsigned)D_);
    E0 = uadd(umul(P3O, LO), cbase);
    WT = ushr(WD, (unsigned)(D_ - 64)).w[0]; WQ = WT + 3; CHECK(WQ > WT);

    if (classes) { selRanks = parse_list(classes, &nSel); useSel = 1; qsort(selRanks, nSel, 4, cmp_u32); }
    build_list(&LA, 0, cut[1], 1); build_list(&LB, cut[1], cut[2], 0);
    build_list(&LC, cut[2], cut[3], 0); build_list(&LD, cut[3], D_, 0);
    CHECK(LB.n <= 65535 && LD.n <= 65535 && LA.n < ((size_t)1 << 31) && LC.n < ((size_t)1 << 32));
    sort_small(&LB, 0);
    for (size_t i = 0; i < LC.n; i++) LC.top[i] = (u64)0 - LC.top[i];
    sort_small(&LD, 1);
    size_t totalA = count_seg(0, cut[1]);
    if (track) {
        size_t nt; u32 *tr = parse_list(track, &nt);
        trackBit = calloc(totalA, 1);
        for (size_t i = 0; i < nt; i++) { CHECK(tr[i] < totalA); trackBit[tr[i]] = 1; }
    }

    /* key geometry */
    int rem = 64 - CB - IB; CHECK(CB >= 1 && IB >= 0 && rem >= 8);
    KB = rem >= 32 ? 32 : rem; KS = rem - KB; if (SB > KB) SB = KB;
    CHECK(WQ < (((u64)1 << rem) >> 1));      /* a window meets at most two buckets */
    nOuter = (u64)1 << CB;
    chunk0 = ch0 < 0 ? 0 : (u64)ch0; chunk1 = ch1 < 0 ? nOuter : (u64)ch1;
    CHECK(chunk0 < chunk1 && chunk1 <= nOuter);
    survF = fopen(survPath, "w"); if (!survF) DIE("cannot open %s", survPath);

    Th *th = calloc((size_t)NTHREADS, sizeof(Th)); pthread_t *tid = malloc((size_t)NTHREADS * sizeof(pthread_t));
    for (int i = 0; i < NTHREADS; i++) {
        th[i].lb = calloc((size_t)1 << IB, sizeof(Vec)); th[i].rb = calloc((size_t)1 << IB, sizeof(Vec));
        th[i].pA = malloc((LA.n + 1) * 2); th[i].pC = malloc((LC.n + 1) * 2);
        th[i].off = malloc((((size_t)1 << SB) + 2) * sizeof(u32));
        pthread_create(&tid[i], NULL, worker, &th[i]);
    }
    for (int i = 0; i < NTHREADS; i++) {
        pthread_join(tid[i], NULL);
        for (int h = 0; h <= MAXLIMIT; h++) { gHist[h] += th[i].hist[h]; gTrack[h] += th[i].track[h]; }
        gCand += th[i].ncandTot; gFalse += th[i].nfalse; gBudget += th[i].nbudget;
        gLeft += th[i].nleft; gRight += th[i].nright; gDup += th[i].ndup;
    }
    fclose(survF);

    char b1[96], b2[96], b3[96];
    utodec(base, b1); utodec(WD, b2); utodec(umask(P3O, 64), b3);
    printf("{\"d\": %d, \"odd\": %d, \"limit\": %d, \"cuts\": [%d, %d, %d, %d], \"sizes\": [%zu, %zu, %zu, %zu],\n",
           D_, O_, LIMIT, cut[1], cut[2], cut[3], cut[4], LA.n, LB.n, LC.n, LD.n);
    printf(" \"classes_total\": %zu, \"base\": \"%s\", \"width\": \"%s\", \"chunks\": [%llu, %llu], \"outer\": %llu,\n",
           totalA, b1, b2, (unsigned long long)chunk0, (unsigned long long)chunk1, (unsigned long long)nOuter);
    printf(" \"left_items\": %llu, \"left_dups\": %llu, \"right_items\": %llu, \"candidates\": %llu,"
           " \"false_candidates\": %llu, \"over_budget\": %llu,\n",
           (unsigned long long)gLeft, (unsigned long long)gDup, (unsigned long long)gRight,
           (unsigned long long)gCand, (unsigned long long)gFalse, (unsigned long long)gBudget);
    for (int pass = 0; pass < 2; pass++) {
        const u64 *h = pass ? gTrack : gHist;
        printf(" \"%s\": {", pass ? "track_hist" : "hist");
        int first = 1;
        for (int i = 0; i <= MAXLIMIT; i++) if (h[i]) { printf("%s\"%d\": %llu", first ? "" : ", ", i, (unsigned long long)h[i]); first = 0; }
        printf("}%s\n", pass ? "}" : ",");
    }
    return 0;
}
