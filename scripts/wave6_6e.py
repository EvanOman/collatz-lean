#!/usr/bin/env python3
"""Wave 6E. Run with python3 -B; every orbit, bound, and congruence is exact."""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod

from wave5_5e import scan_christoffel, scan_log_bounds

FLOOR = 1 << 71
PREFIX = 121
SIGNATURES = (
    (137528045312, 217976794617),
    (3149971404836, 4992586555009),
    (5409303924479, 8573543875303),
    (11571718688839, 18340740190704),
)


def small_primes(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p+1)
    return [p for p, bit in enumerate(sieve) if bit]


def floor_positions(k, s, width):
    return tuple(i*s//k for i in range((width*k+s-1)//s))


def lift(positions, width):
    modulus = 1 << width
    # In the inverse map, the i-th odd term is -2^e / 3^(i+1).
    return -sum((1 << e)*pow(3, -i-1, modulus)
                for i, e in enumerate(positions)) % modulus


def checked_prefix(x, width):
    """Collect the chronological odd positions, failing as soon as the floor breaks."""
    if x < FLOOR:
        return None
    positions = []
    minimum = x
    for j in range(width):
        if x % 2:
            positions.append(j)
            x = (3*x+1)//2
        else:
            x //= 2
        if x < FLOOR:
            return None
        minimum = min(minimum, x)
    return tuple(positions), minimum, x


def subset_sums(weights, mod):
    values = [0]
    for w in weights:
        values += [(v+w) % mod for v in values]
    return values


def bounded_sparse_prefixes(es, cap):
    """Exhaust ≤3 changed ranks in [-3,1], fixing the initial valley and weight."""
    modulus = 1 << PREFIX
    baseline = lift(es, PREFIX)
    inv = [pow(3, -i-1, modulus) for i in range(len(es))]
    options = {i: [(e, -((1 << e)-(1 << es[i]))*inv[i] % modulus)
                   for e in range(max(1, es[i]-3), min(PREFIX, es[i]+2)) if e != es[i]]
               for i in range(1, len(es))}
    counts = Counter({0: 1})
    minima = {0: baseline}
    hits = set()
    if FLOOR <= baseline <= cap:
        hits.add(baseline)
    # A moved rank may occupy its original neighbour's site if that rank moves too.
    # Advance in order, validating its left neighbour now and its right neighbour
    # when the next rank is either kept or displaced.
    def walk(i, prev, changes, residue):
        if i == len(es):
            if changes:
                counts[changes] += 1
                minima[changes] = min(minima.get(changes, modulus), residue)
                if FLOOR <= residue <= cap:
                    hits.add(residue)
            return
        if es[i] > prev:
            walk(i+1, es[i], changes, residue)
        if changes < 3:
            for e, delta in options[i]:
                if e > prev:
                    walk(i+1, e, changes+1, (residue+delta) % modulus)
    walk(1, 0, 0, baseline)
    return counts, minima, hits


def cube_prefixes(es, cap):
    """Exact interval MITM for all choices of 36 independent 10→01 mutations."""
    modulus = 1 << PREFIX
    base = lift(es, PREFIX)
    ranks = [i for i in range(1, len(es)) if es[i]+1 < PREFIX
             and (i+1 == len(es) or es[i+1] > es[i]+1)][:36]
    assert len(ranks) == 36
    weights = [-(1 << es[i])*pow(3, -i-1, modulus) % modulus for i in ranks]
    left = sorted(subset_sums(weights[:18], modulus))
    hits = set()
    for v in subset_sums(weights[18:], modulus):
        shift = (base+v) % modulus
        for wrap in (0, modulus):
            a = bisect_left(left, FLOOR-shift+wrap)
            b = bisect_right(left, cap-shift+wrap)
            for value in left[a:b]:
                hits.add(shift+value-wrap)
    return hits


def directed_prefixes(es, cap):
    """First 1024 in-range lifts of a shorter baseline cylinder; accept only [-6,1]."""
    width = cap.bit_length()-14
    step = 1 << width
    residue = lift([e for e in es if e < width], width)
    start = residue + ((FLOOR-residue+step-1)//step)*step
    hits = set()
    count = 0
    for x in range(start, min(start+1024*step, cap+1), step):
        count += 1
        replay = checked_prefix(x, PREFIX)
        if replay:
            changed = replay[0]
            if len(changed) == len(es) and all(-6 <= e-b <= 1 for e,b in zip(changed, es)):
                hits.add(x)
    return width, count, hits


def suffix_ranks(k, s, n):
    ranks = []
    for j in range(1, n+1):
        i = j*k//(n+1)
        while (i+1)*s//k-i*s//k < 2:
            i += 1
        ranks.append(i)
    assert len(set(ranks)) == n and ranks[0]*s//k > 250
    return ranks


def offset_after_edits(k, s, edits, modulus):
    """Recompute whole-word numerator modulo modulus without constructing D or N."""
    _, _, baseline = scan_christoffel(k, s-k, modulus)
    return (baseline + sum((pow(2, new, modulus)-pow(2, i*s//k, modulus)) *
                           pow(3, k-i-1, modulus) for i, new in edits)) % modulus


def conserved_suffix(k, s, x):
    """First mismatching bit (or immediately a floor drop) before any suffix patch."""
    for j in range(PREFIX, 250):
        expected = (j*k+s-1)//s < ((j+1)*k+s-1)//s
        if (x % 2) != expected:
            return j, 'parity'
        x = ((3*x+1) if x % 2 else x)//2
        if x < FLOOR:
            return j+1, 'floor'
    raise AssertionError("no uniform obstruction in 250 bits; extend the common suffix")


def terminal_obstruction(k, s, cap):
    """Compute the least fixed-start residue imposed by the unchanged final odd ranks."""
    depth = 64
    mod = 3**depth
    # Divide D*x=N modulo 3^depth by the unit 2^S. Read ranks from the end.
    gaps = [((j+1)*s+k-1)//k for j in range(depth)]
    residue = sum(3**j*pow(2,-g,mod) for j,g in enumerate(gaps)) % mod
    a,b,c = scan_christoffel(k,s-k,mod)
    assert ((a-b)*residue-c) % mod == 0
    # Both marked suffix grids leave the whole terminal cylinder intact.
    assert all(k-max(suffix_ranks(k,s,n))-1 >= depth for n in (28,56))
    first = next(h for h in range(1,depth+1) if residue % (3**h) > cap)
    prev, least = residue % (3**(first-1)), residue % (3**first)
    return first, gaps[first-1], prev, least, residue


def suffix_engine(k, s, primes):
    """One exact 14+14 join, and a subgroup-filtered 4-tree of 14-bit leaves."""
    short = prod(primes[:-1]) if len(primes) > 1 else prod(primes)
    full = prod(primes)
    subgroup = primes[-1]

    def weights(ranks, modulus):
        return [pow(2, i*s//k, modulus)*pow(3, k-i-1, modulus) % modulus for i in ranks]

    ranks28 = suffix_ranks(k, s, 28)
    w28 = weights(ranks28, short)
    lm = defaultdict(list)
    for m, a in enumerate(subset_sums(w28[:14], short)):
        lm[a].append(m)
    rv = subset_sums(w28[14:], short)

    ranks56 = suffix_ranks(k, s, 56)
    w56 = weights(ranks56, full)
    rows = [subset_sums(w56[i:i+14], full) for i in range(0, 56, 14)]
    buckets = []
    for row in (rows[1], rows[3]):
        bucket = defaultdict(list)
        for m, val in enumerate(row):
            bucket[val % subgroup].append((val, m))
        buckets.append(bucket)
    left = defaultdict(list)
    for m, a in enumerate(rows[0]):
        for b, n in buckets[0][-a % subgroup]:
            left[(a+b) % full].append(m | (n << 14))

    def force(edits, x):
        target = -offset_after_edits(k, s, edits, short) % short
        hit28 = [(m | (n << 14)) for n, a in enumerate(rv) for m in lm.get((target-a) % short, ())]
        target = -offset_after_edits(k, s, edits, full) % full
        hit56 = []
        for m, a in enumerate(rows[2]):
            for b, n in buckets[1][(target-a) % subgroup]:
                for z in left.get((target-a-b) % full, ()):
                    hit56.append(z | (m << 28) | (n << 42))
        def certify(masks, ranks, modulus):
            if not masks:
                return ()
            # The common suffix obstruction already covers *every* mask.
            # Separately reconstruct the first hit and compare D*x-N in both adic rings.
            mask = masks[0]
            changes = edits + [(i, i*s//k+1) for j,i in enumerate(ranks) if (mask >> j) & 1]
            assert offset_after_edits(k, s, changes, modulus) == 0
            assert pow(2, s, modulus) == pow(3, k, modulus)
            residual = []
            for mod in (1 << 250, 3**64):
                d = (pow(2, s, mod)-pow(3, k, mod)) % mod
                residual.append((d*x-offset_after_edits(k, s, changes, mod)) % mod)
            assert residual[0]
            return (mask, *residual)
        return (len(hit28), certify(hit28, ranks28, short),
                len(hit56), certify(hit56, ranks56, full))
    return short, full, force


def attack1():
    primes = small_primes(10**6)
    assert len(primes) == 78498
    ln2lo, ln2hi = scan_log_bounds(Fraction(1, 3))
    ln3lo, ln3hi = scan_log_bounds(Fraction(1, 2))
    # This intermediate fraction satisfies the elementary product strip below
    # the period cutoff. Hercher's additional argument supplies the cutoff.
    strip_lo, _ = scan_log_bounds(Fraction(1, 6*FLOOR+1))
    k_test, s_test = 72057431991, 114208327604
    assert 0 < s_test*ln2lo-k_test*ln3hi
    assert s_test*ln2hi-k_test*ln3lo < k_test*strip_lo
    cases = []
    for k,s in SIGNATURES:
        lo, hi = s*ln2lo-k*ln3hi, s*ln2hi-k*ln3lo
        assert 0 < lo <= hi < 1
        cap = 2*k*(1+lo)//(3*lo)
        # In any rotation retain only untouched ranks. Its anchor moves right by at
        # most one. Each retained exponent is > j*S/K-2, even across the wrap.
        # At most 77 early ranks and 56 later ranks change.
        lower = (k-133)*(1-hi)//(12*hi)
        assert lower >= FLOOR and cap < (1 << PREFIX)
        cases.append((k,s,cap,lower))
    es = floor_positions(*SIGNATURES[-1], PREFIX)
    assert all(floor_positions(k,s,PREFIX) == es for k,s in SIGNATURES)
    largest_cap = max(c[2] for c in cases)
    counts, minima, sparse = bounded_sparse_prefixes(es, largest_cap)
    cube = cube_prefixes(es, largest_cap)
    print("Attack 1; low-order prefixes by number of moves", sorted(counts.items()),
          "minimum lifts", sorted(minima.items()), "36 independent moves", 1 << 36)
    admissions = {}
    for k,s,cap,lower in cases:
        divisors = [p for p in primes if pow(2,s,p) == pow(3,k,p)]
        width, tested, directed = directed_prefixes(es, cap)
        a = {x for x in sparse if x <= cap}
        b = {x for x in cube if x <= cap}
        candidates = sorted(a | b | directed)
        passed = []
        for x in candidates:
            replay = checked_prefix(x, PREFIX)
            if replay:
                positions, minimum, endpoint = replay
                assert lift(positions, PREFIX) == x and len(positions) == len(es)
                edits = [(i,e) for i,(e,old) in enumerate(zip(positions,es)) if e != old]
                assert all(-6 <= e-es[i] <= 1 for i,e in edits)
                cut, reason = conserved_suffix(k, s, endpoint)
                passed.append((x, edits, minimum, endpoint, cut, reason))
        admissions[k,s] = passed
        print("terminal cut (odd depth, bits, preceding lift, first lift above cap, lift at 64)",
              terminal_obstruction(k,s,cap))
        print("signature", (k,s), "cap", cap, "all-state lower bound", lower,
              "prime divisors", divisors, "dyadic passes (sparse,cube,directed)",
              (len(a),len(b),len(directed)), "directed width,tests", (width,tested),
              "distinct, floor-passed", (len(candidates),len(passed)), "common suffix failures",
              sorted(Counter((p[4],p[5]) for p in passed).items()))
        if not divisors:
            # With P=1 all suffixes pass the empty prime screen. Test a concrete
            # member modulo 3^64, as well as the common 2-adic obstruction.
            mod = 3**64
            d = (pow(2,s,mod)-pow(3,k,mod)) % mod
            ternary = sum((d*x-offset_after_edits(k,s,edits,mod)) % mod == 0
                          for x,edits,*_ in passed)
            print("empty prime product; unchanged suffix ternary passes", ternary)
            continue
        short, full, force = suffix_engine(k, s, divisors)
        totals = Counter()
        first = None
        for x, edits, minimum, endpoint, cut, _ in passed:
            n28, w28, n56, w56 = force(edits,x)
            totals.update(dict(mitm=n28, tree=n56, prefixes28=int(n28>0),
                               prefixes56=int(n56>0),
                               ternary28=int(bool(w28) and w28[2]==0),
                               ternary56=int(bool(w56) and w56[2]==0)))
            if w56 and first is None:
                first = (x, minimum, endpoint, cut, w28, w56)
        print("products & forcing", (short,full), dict(totals), "first full witness", first)
    # After the symbolic joins, follow each unique in-window integer from its
    # verified endpoint even if every subsequent parity constraint is removed.
    for signature, passed in admissions.items():
        drops = []
        for x, _, _, endpoint, _, _ in passed:
            z = endpoint
            for j in range(PREFIX+1, 251):
                z = ((3*z+1) if z % 2 else z)//2
                if z < FLOOR:
                    drops.append((x,j,z))
                    break
            else:
                raise AssertionError("a survivor needs a deeper floor test")
        print("arbitrary suffix, first drops (signature, min/max time, latest row)",
              signature, (min(v[1] for v in drops),max(v[1] for v in drops)),
              max(drops, key=lambda v: v[1]))
    return admissions

# Small-height algebraic block-twist diagnostics and independent integer controls.
# A block mask stores the chronological first letter in its low bit.
def twist_catalog(s, k, valleys=False):
    powers = [3**i for i in reversed(range(k))]
    choices = (combinations(range(1, s-1), k-1) if valleys else combinations(range(s), k))
    for chosen in choices:
        positions = (0,) + chosen if valleys else chosen
        mask = sum(1 << p for p in positions)
        offset = sum(b << p for b, p in zip(powers, positions))
        yield mask, offset


def twist_primitive(word):
    return all(word[x:] + word[:x] != word for x in range(1, len(word))
               if len(word) % x == 0)


def twist_controls():
    """Join three or five attainable blocks, with their individual odd counts."""
    for d, s, r in [(5, 9, 3), (13, 8, 3), (29, 13, 5)]:
        a = 1 << s
        edges = {}
        for k in range(s + 1):
            b = 3**k
            inv = pow(b, -1, a)
            for mask, c in twist_catalog(s, k):
                residue = -d * c * inv % a
                assert residue not in edges
                edges[residue] = (b, c, mask)
        assert len(edges) == a
        found = {}
        for start in range(1, 8193):
            y = start
            masks = []
            for _ in range(r):
                b, c, mask = edges[y % a]
                numerator = b * y + d * c
                assert numerator % a == 0
                y = numerator // a
                masks.append(mask)
                if y <= start:
                    break
            if y != start or len(masks) != r or gcd(start, d) != 1:
                continue
            word = tuple((mask >> j) & 1 for mask in masks for j in range(s))
            if not twist_primitive(word):
                continue
            orbit = []
            y = start
            for bit in word:
                assert bit == y % 2
                orbit.append(y)
                y = (3*y+d)//2 if bit else y//2
            assert y == start and len(set(orbit)) == s*r
            found[min(orbit)] = (len(orbit), sum(word))
        expected = {5: {187, 347}, 13: {131}, 29: {3811, 7055}}
        assert expected[d] <= found.keys()
        print("control", d, "block width", s, "primitive minima", sorted(found.items()))


def twist_scan(first_s, last_s, valleys=False):
    """All fixed-slope words, anchoring the least *block* boundary quotient."""
    from math import comb

    count = Counter()
    slopes = 0
    anchors = 0
    max_g = None
    min_d = None
    max_r = None
    best_triple = None
    valley = None
    threshold_count = 0
    for s in range(first_s, last_s + 1):
        a = 1 << s
        for k in range(1, s):
            b = 3**k
            q = a - b
            if q <= 0:
                continue
            slopes += 1
            nwords = comb(s-2, k-1) if valleys else comb(s, k)
            # A*c_(i+1) = B*c_i + C_i - t, c_0=c_r=0.
            # y_i=t+q*c_i has y_i = C_i mod A.
            alphabet = {c % a: (c, mask) for mask, c in twist_catalog(s, k, valleys)}
            assert len(alphabet) == nwords
            low = min(c for c, mask in alphabet.values())
            for offset, _ in alphabet.values():
                for up in range(1, (offset - low)//a + 1):
                    anchors += 1
                    start = offset - a*up
                    if start % q == 0 and start//q < (1 << 71):
                        continue
                    chain = []
                    masks = []
                    y = start
                    for _ in range(12):
                        edge = alphabet.get(y % a)
                        if edge is None:
                            break
                        c, mask = edge
                        chain.append(c)
                        masks.append(mask)
                        y, rem = divmod(b*y + q*c, a)
                        assert rem == 0
                        if y <= start:
                            break
                    r = len(chain)
                    if y != start or r < 3 or len(set(chain)) < 3:
                        continue
                    word = tuple((mask >> j) & 1 for mask in masks for j in range(s))
                    if not twist_primitive(word):
                        continue
                    d_raw = a**r - b**r
                    e = d_raw // q
                    total = sum(a**i * b**(r-1-i)*c for i,c in enumerate(chain))
                    assert total == e*start
                    g = gcd(q, start)
                    assert gcd(total, d_raw) == e*g
                    spacing = gcd(*(c-chain[0] for c in chain))
                    # Remove the largest divisor of the common spacing coprime to E.
                    unit = spacing
                    while (common := gcd(unit, e)) > 1:
                        unit //= common
                    width = (max(chain)-min(chain))//unit
                    assert width >= a+b
                    info = (s,k,r,start,tuple(chain),tuple(masks),unit,width,q,g,q//g)
                    count[r] += 1
                    if r == 3 and (best_triple is None or q//g < best_triple[-1]):
                        best_triple = info
                    if max_g is None or g > max_g[-2]:
                        max_g = info
                    if min_d is None or q//g < min_d[-1]:
                        min_d = info
                    if max_r is None or r > max_r[2]:
                        max_r = info
                    if all(mask & 1 and mask < a//2 for mask in masks):
                        count['valley'] += 1
                        if valley is None or g > valley[-2]:
                            valley = info
                    if (s,k) == (11,6):
                        threshold_count += 1
    print("algebraic diagnostics: slopes", slopes, "nonzero first carry anchors", anchors,
          "primitive aligned necklaces by block count", dict(count))
    for label, info in [("strongest triple by residual",best_triple), ("largest base gcd",max_g), ("smallest residual",min_d),
                        ("longest excursion",max_r), ("largest valley base gcd",valley)]:
        print(label, info)
    if first_s <= 11 <= last_s:
        print("11/6 threshold slope, primitive >=3 distinct labels", threshold_count)
    return max_g, min_d, count


def attack2():
    twist_controls()
    best, smallest, _ = twist_scan(4, 20)
    assert best == smallest and best[-3:] == (203095, 1345, 151)
    _, _, valleys = twist_scan(21, 23, valleys=True)
    assert valleys[3] == valleys["valley"] == 18


# Dyadic intervals are integer pairs in units of 2^-384. Outward rounding applies
# at every operation, including signed pulse corrections.
_PHASE_SCALE = 1 << 384


def _phase_fraction(x):
    f = Fraction(x) * _PHASE_SCALE
    return f.numerator // f.denominator, -(-f.numerator // f.denominator)


def _phase_add(x, y):
    return x[0] + y[0], x[1] + y[1]


def _phase_sub(x, y):
    return x[0] - y[1], x[1] - y[0]


def _phase_mul(x, y):
    corners = [a*b for a in x for b in y]
    return min(corners) // _PHASE_SCALE, -(-max(corners) // _PHASE_SCALE)


def _phase_div(x, y):
    assert y[0] > 0
    corners = [Fraction(_PHASE_SCALE*a, b) for a in x for b in y]
    lower, upper = min(corners), max(corners)
    return lower.numerator // lower.denominator, -(-upper.numerator // upper.denominator)


def _phase_join(left, right):
    m, c = left
    n, d = right
    return _phase_mul(n, m), _phase_add(_phase_mul(n, c), d)


def _phase_repeat(block, count):
    result = _phase_fraction(1), (0, 0)
    while count:
        if count & 1:
            result = _phase_join(result, block)
        block = _phase_join(block, block)
        count //= 2
    return result


def _phase_christoffel(k, falls):
    """Shortcut affine map x -> m*x+c by bounded-precision Euclidean composition."""
    half = _phase_fraction(Fraction(1, 2))
    odd, even = (_phase_fraction(Fraction(3, 2)), half), (half, (0, 0))
    while k and falls:
        if falls >= k:
            q, falls = divmod(falls, k)
            odd = _phase_join(odd, _phase_repeat(even, q))
        else:
            q, k = divmod(k, falls)
            even = _phase_join(_phase_repeat(odd, q), even)
    return _phase_repeat(odd if k else even, k or falls)


def check_compressed_arithmetic():
    """Small algebraic controls for both Euclidean substitutions and pulse phases."""
    for k in range(1, 10):
        for falls in range(1, 10):
            s = k + falls
            positions = [i*s//k for i in range(k)]
            a, b = 1 << s, 3**k
            c = sum((1 << pos)*3**(k-i-1) for i, pos in enumerate(positions))
            slope, offset = _phase_christoffel(k, falls)
            for value, interval in ((b, slope), (c, offset)):
                assert interval[0]*a <= value*_PHASE_SCALE <= interval[1]*a
            for modulus in (256, 729, 1907):
                assert scan_christoffel(k, falls, modulus) == (a%modulus, b%modulus, c%modulus)
    # Compare a signed pulse expansion with the direct numerator of a short
    # abstract block schedule. These are algebraic-block-twist diagnostics.
    a, b, c = 32, 27, 25
    for periods in [(6, 10), (6, 9, 15)]:
        from math import lcm
        r = lcm(*periods)
        digits = [c + sum((-1)**j*(j+1) for j, h in enumerate(periods) if i%h == j)
                  for i in range(r)]
        total = sum(a**i*b**(r-1-i)*digit for i, digit in enumerate(digits))
        expanded = Fraction(c, a-b) + sum(
            Fraction((-1)**j*(j+1)*a**j*b**(h-1-j), a**h-b**h)
            for j,h in enumerate(periods))
        assert Fraction(total, a**r-b**r) == expanded


def attack3():
    check_compressed_arithmetic()
    k, s = 11571718688839, 18340740190704
    assert gcd(k, s) == 1
    R = 178129629262943253195626535
    trace = checked_prefix(R, 121)
    assert trace is not None
    early, early_min, endpoint = trace
    assert lift(early, 121) == R
    assert len(early) == len(floor_positions(k, s, 121)) == 77
    def e(i):
        return i*s//k
    edits = {i: pos - e(i) for i, pos in enumerate(early) if pos != e(i)}

    # Open a three-slot gap at rank a in the plain alphabet. All four variants
    # keep strictly increasing odd positions; the plateau tapers at 2-step gaps.
    a = next(i for i in range(128, 200) if 10*(i*s % k) < k)
    edits[a] = -1
    j, shift = a + 1, 2
    while shift:
        edits[j] = shift
        shift = max(0, shift - (e(j+1)-e(j)-1))
        j += 1
    b = next(i for i in range(j+3, j+20) if e(i)-e(i-1) == 2)
    c = next(i for i in range(b+5, b+20) if e(i+1)-e(i) == 2)
    # Each tuple identifies one rank and its new displacement from floor(i*s/k).
    variants = ((a, 2), (b, -1), (c, 1))
    for change in (None, *variants):
        local = edits.copy()
        if change is not None:
            local[change[0]] = change[1]
        positions = [e(i)+local.get(i, 0) for i in range(c+3)]
        assert all(y > x for x, y in zip(positions, positions[1:]))
        assert min(local.values()) == -7 and max(local.values()) == 2
        assert positions[0] == 0

    l2, u2 = scan_log_bounds(Fraction(1, 3))
    l3, u3 = scan_log_bounds(Fraction(1, 2))
    lo, hi = s*l2-k*u3, s*u2-k*l3
    assert 0 < lo < hi < 1
    # A cyclic odd origin loses < 1 plus the displacement span in its
    # exponent. Summing the geometric series cancels the total-period gap.
    bound = (k-hi) // (3*(1 << 10)*hi)
    cap = (4*k) // (3*lo)
    assert FLOOR <= bound and FLOOR <= early_min <= R <= cap < (1 << 121)
    assert lo / (1+lo) > Fraction(1, 1 << 64)

    m, plain = _phase_christoffel(k, s-k)
    def correction(rank, old, new):
        return Fraction((1 << (e(rank)+new))-(1 << (e(rank)+old)), 3**(rank+1))

    plain_change = sum(correction(i, 0, d) for i, d in edits.items())
    plain = _phase_add(plain, _phase_mul(m, _phase_fraction(plain_change)))
    pulses = [_phase_mul(m, _phase_fraction(correction(i, edits.get(i, 0), d)))
              for i, d in variants]
    posset = {e(i)+edits.get(i, 0) for i in range(202)}
    z = endpoint
    for n in range(121, 180):
        if z < FLOOR or z % 2 != int(n in posset):
            break
        z = (3*z+1)//2 if z % 2 else z//2
    else:
        raise AssertionError("expected a prefix obstruction in the tested window")
    print("compression prefix (R,min,U,all-state lower,first failed offset,ranks)",
          R, early_min, cap, bound, n, variants)

    one = _phase_fraction(1)
    for primes in ((1009, 1013), (1009, 1013, 1019)):
        g = len(primes)
        periods = [g*p for p in primes]
        r = g*prod(primes)
        # Geometric coefficients, computed without constructing A or B.
        # At start zero, a pulse at block j last fired h-1-j slopes ago.
        phase = _phase_div(plain, _phase_sub(one, m))
        for j, h in enumerate(periods):
            tail, _ = _phase_repeat((m, (0, 0)), h-1-j)
            mh, _ = _phase_repeat((m, (0, 0)), h)
            phase = _phase_add(phase, _phase_div(_phase_mul(pulses[j], tail),
                                                  _phase_sub(one, mh)))
        phase1 = _phase_add(_phase_add(_phase_mul(m, phase), plain), pulses[0])
        witness_int = phase[1] // _PHASE_SCALE + 1
        assert phase[0] // _PHASE_SCALE == phase[1] // _PHASE_SCALE
        assert phase1[0] // _PHASE_SCALE == phase1[1] // _PHASE_SCALE
        assert bound < phase[0] // _PHASE_SCALE
        assert phase[1] < witness_int*_PHASE_SCALE < phase1[0]
        assert R < phase[0] // _PHASE_SCALE <= cap

        # F_j = (A^h_j-B^h_j)/(A^g-B^g); pulse 0's extra odd factor is 7.
        # Its numerator is (2^3-1)2^(e(a)-1)3^(k-1-a); pulses 1,2 are units.
        ag, bg = pow(2, s*g, 7), pow(3, k*g, 7)
        f0 = sum(pow(ag, j, 7)*pow(bg, primes[0]-1-j, 7)
                 for j in range(primes[0])) % 7
        assert f0 != 0
        # prod F_j | d | (A^g-B^g)*prod F_j. Bound F_j between
        # A^(h_j-g) and p_j*A^(h_j-g); also 2^(r*s-64)<D<2^(r*s).
        dbits_lo = (sum(periods)-g*len(primes))*s
        dbits_hi = dbits_lo+g*s+sum(p.bit_length() for p in primes)
        billion = 10**9
        cancel_lo = billion + (-billion*dbits_hi // (r*s-64))
        cancel_hi = billion - (billion*dbits_lo // (r*s))
        assert cancel_lo < cancel_hi < billion
        print("compression (periods,primitive S,phase0 floor,phase1 floor,integer between,"
              "F0 mod 7,log2 d bounds,cancellation per billion bounds)",
              periods, r*s, phase[0] // _PHASE_SCALE, phase1[0] // _PHASE_SCALE,
              witness_int, f0, (dbits_lo, dbits_hi), (cancel_lo, cancel_hi))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    attack2()
    attack1()
    attack3()
