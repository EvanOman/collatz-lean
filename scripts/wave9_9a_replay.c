/* Exact raw descent replay above the Wave 8A floor; all shortcut endpoints
   are also ordinary Collatz iterates. Compile with a C11-compatible GCC/Clang. */
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { SIEVE_BITS = 20, JUMP_BITS = 12, JUMPS = 1 << JUMP_BITS };
static const uint64_t start = UINT64_C(1342185472);
static uint64_t offset[JUMPS], gain[JUMPS];

static uint64_t narrow(__uint128_t x) {
    if (x > UINT64_MAX) {
        fputs("64-bit state overflow; interval unverified\n", stderr);
        exit(2);
    }
    return (uint64_t)x;
}

static uint64_t short_step(uint64_t n) {
    return (n & 1) ? narrow((3 * (__uint128_t)n + 1) / 2) : n / 2;
}

static __uint128_t advance(__uint128_t n) {
    unsigned r = (unsigned)(n & (JUMPS - 1));
    __uint128_t q = n >> JUMP_BITS;
    if (n > UINT64_MAX && q > (~(__uint128_t)0 - offset[r]) / gain[r]) {
        fputs("128-bit state overflow; interval unverified\n", stderr);
        exit(2);
    }
    return gain[r] * q + offset[r];
}

static void init_jumps(void) {
    for (unsigned r = 0; r < JUMPS; ++r) {
        uint64_t v = r, g = 1;
        for (unsigned j = 0; j < JUMP_BITS; ++j) {
            if (v & 1) g *= 3;
            v = short_step(v);
        }
        offset[r] = v;
        gain[r] = g;
        /* Cross-check a translated argument independently of the seed. */
        uint64_t t = JUMPS * UINT64_C(54321) + r, y = t;
        for (unsigned j = 0; j < JUMP_BITS; ++j) y = short_step(y);
        if (advance(t) != y) abort();
    }
}

enum { ANCHOR_DEPTH = 36, WEIGHT_BITS = 20 };
static const uint64_t anchor_limit = UINT64_C(7216102493);
static uint64_t visited[ANCHOR_DEPTH + 1], classes[ANCHOR_DEPTH + 1], anchors[ANCHOR_DEPTH + 1];

/* At depth d, initial n = r + mod*q has current shortcut value b + g*q.
   A surviving anchor must stay above start and have nonnegative reciprocal
   excess at each odd prefix. The integer weight rounds every coefficient UP. */
static void filter_anchor(uint64_t r, uint64_t mod, uint64_t b, uint64_t g,
                          unsigned odds, uint64_t weight, uint64_t low,
                          uint64_t high, unsigned d) {
    const uint64_t scale = UINT64_C(1) << WEIGHT_BITS;
    ++visited[d];
    if (b < start) {
        __uint128_t bound = r + ((__uint128_t)(start - b) * mod + g - 1) / g;
        if (bound > high) return;
        if (bound > low) low = (uint64_t)bound;
    }
    uint64_t first = low + ((r - low) & (mod - 1));
    if (first > high) return;
    ++classes[d];
    anchors[d] += 1 + (high - first) / mod;
    if (d == ANCHOR_DEPTH) return;
    for (unsigned bit = 0; bit < 2; ++bit) {
        uint64_t v = b + bit * g, rr = r + bit * mod;
        if (v & 1) {
            uint64_t w = weight + (scale * mod + g - 1) / g;
            __uint128_t limit = (__uint128_t)anchor_limit * w / (scale * (odds + 1));
            uint64_t hi = limit < high ? (uint64_t)limit : high;
            filter_anchor(rr, 2*mod, short_step(v), 3*g, odds+1, w, low, hi, d+1);
        } else if (d != 0) {
            filter_anchor(rr, 2*mod, v/2, g, odds, weight, low, high, d+1);
        }
    }
}

static int anchor_replay(void) {
    filter_anchor(0, 1, 0, 1, 0, 0, start, anchor_limit, 0);
    for (unsigned d = 12; d <= ANCHOR_DEPTH; d += 4) {
        printf("depth %u: %" PRIu64 " nodes, %" PRIu64 " classes, %" PRIu64 " anchors\n",
               d, visited[d], classes[d], anchors[d]);
    }
    return anchors[36] == UINT64_C(38430185) ? 0 : 2;
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--anchor") == 0) return anchor_replay();
    uint64_t limit = UINT64_C(5208144696);
    if (argc == 2) {
        char *end;
        errno = 0;
        uintmax_t parsed = strtoumax(argv[1], &end, 0);
        if (errno || end == argv[1] || *end || argv[1][0] == '-' || parsed > UINT64_MAX)
            return 2;
        limit = (uint64_t)parsed;
    } else if (argc > 2) {
        return 2;
    }
    if (limit <= start) return 2;
    init_jumps();
    const uint64_t mod = UINT64_C(1) << SIEVE_BITS;
    uint64_t cut = 0, live = 0, cut_classes = 0, live_classes = 0;
    uint64_t worst = 0, worst_start = 0, jumps = 0, wide = 0;
    for (uint64_t r = 0; r < mod; ++r) {
        uint64_t first = start + ((r - start) & (mod - 1));
        if (first >= limit) continue;
        uint64_t slots = 1 + (limit - 1 - first) / mod;
        uint64_t y = first, g = 1, den = 1;
        unsigned j;
        for (j = 0; j < SIEVE_BITS; ++j) {
            if (y & 1) g *= 3;  /* bounded by 3^SIEVE_BITS */
            y = short_step(y);
            den *= 2;
            if (g <= den && y < first) break;
        }
        if (j < SIEVE_BITS) {
            /* At this common parity prefix the image of the t-th start is
               y + (mod/den)*g*t < first + mod*t, for every t >= 0. */
            ++cut_classes;
            cut += slots;
            continue;
        }
        ++live_classes;
        live += slots;
        for (uint64_t t = 0; t < slots; ++t) {
            uint64_t n = first + mod * t;
            __uint128_t v = (__uint128_t)g * t + y;
            uint64_t h = 0;
            while (v >= n) {
                if (++h > 10000) {
                    fprintf(stderr, "descent timeout at %" PRIu64 "\n", n);
                    return 2;
                }
                if (v > UINT64_MAX) ++wide;
                v = advance(v);
            }
            jumps = narrow((__uint128_t)jumps + h);
            if (h > worst) { worst = h; worst_start = n; }
        }
    }
    if (cut + live != limit - start) abort();
    printf("[%" PRIu64 ", %" PRIu64 "): %" PRIu64 " starts\n", start, limit, cut + live);
    printf("forward sieve %" PRIu64 " classes / %" PRIu64 " starts; "
           "survivors %" PRIu64 " classes / %" PRIu64 " starts\n",
           cut_classes, cut, live_classes, live);
    printf("%" PRIu64 " twelve-step jumps; maximum %" PRIu64
           " after initial %u steps at %" PRIu64 "\n",
           jumps, worst, SIEVE_BITS, worst_start);
    printf("%" PRIu64 " jumps from states exceeding 64 bits\n", wide);
    return 0;
}
