"""Exact experiments for the Wave 3D red team."""

import argparse
from collections import Counter
from pprint import pprint
from statistics import median


# Basin counts


def basin_experiment(limit=1_000_000, table=False, ceiling=2**80):
    """Count all raw-map hits of 1..500. An exit preserves an unknown suffix."""
    if not 1 <= limit < ceiling or ceiling <= 500:
        raise ValueError("require 1 <= limit < ceiling and 500 < ceiling")
    cutoffs = sorted({c for c in (6, 1000, 10_000, 100_000, limit) if c <= limit})
    markers = [0] + [1 << (a - 1) for a in range(1, 501)]
    for slope, shift in ((3, 1), (3, -1), (5, 1)):
        cache = {}
        patterns = Counter()
        first_hit = [None]*501
        previously_seen = 0

        def follow(start):
            x, path, at = start, [], {}
            while x <= ceiling and x not in cache and x not in at:
                at[x] = len(path)
                path.append(x)
                x = slope*x + shift if x % 2 else x // 2
            if x in cache:
                mask, closed = cache[x]
            elif x > ceiling:
                mask, closed = 0, False
            else:
                mask, closed = 0, True
                for y in path[at[x]:]:
                    if y <= 500:
                        mask |= markers[y]
            for y in reversed(path):
                if y <= 500:
                    mask |= markers[y]
                if y <= 2 * limit:
                    cache[y] = (mask, closed)
            return mask, closed

        for n in range(1, limit + 1):
            outcome = follow(n)
            patterns[outcome] += 1
            new = outcome[0] & ~previously_seen
            previously_seen |= new
            while new:
                bit = new & -new
                first_hit[bit.bit_length()] = n
                new ^= bit
            if n not in cutoffs:
                continue
            lo, unresolved_hits = [0]*501, [0]*501
            unknown = sum(count for (_, closed), count in patterns.items() if not closed)
            for (bits, closed), count in patterns.items():
                while bits:
                    bit = bits & -bits
                    a = bit.bit_length()
                    lo[a] += count
                    if not closed:
                        unresolved_hits[a] += count
                    bits ^= bit
            hi = [count + unknown - seen for count, seen in zip(lo, unresolved_hits)]
            # A visited multiple of the slope has only doubling ancestors.
            for a in range(slope, 501, slope):
                exact = (n // a).bit_length()
                assert lo[a] == exact
                hi[a] = exact
            if slope == 3 and shift == -1:
                assert lo[1] + lo[5] + lo[17] <= n
            print(f"raw {slope}n{shift:+} X={n} unresolved={unknown} ceiling={ceiling}")
            chosen = range(1, 501) if table else (1, 5, 7, 11, 13, 17, 19, 23, 25, 97, 251, 499, 500)
            print("a:lower..upper", " ".join(f"{a}:{lo[a]}..{hi[a]}" for a in chosen))
            if unknown == 0 and n == limit:
                for left, right in ((5, 31), (32, 63), (64, 127), (128, 255), (256, 500)):
                    eligible = [a for a in range(left, right+1) if a % 2 and a % slope]
                    masses = [a * lo[a] for a in eligible]
                    print(f"a*count / {n}, odd units in {left}..{right}: "
                          f"{min(masses)} {median(masses)} {max(masses)} (min median max numerators)")
                    minimal = [a for a in eligible if first_hit[a] == a]
                    if minimal and n >= right:
                        scaled = [a*lo[a] for a in minimal]
                        print(f"  {len(minimal)} targets with no smaller predecessor: "
                              f"{min(scaled)} {median(scaled)} {max(scaled)}")


# Joint valuations


def joint_experiment():
    """Replay the finite shadow certificate and independently search bounded joins."""
    from wave2_2c import inverse_join, shortcut

    hits, tested_states, peak, last = [], 0, 0, 0
    for m in range(137):
        z, u = m, 0
        while True:
            tested_states += 1
            peak, last = max(peak, z), max(last, u)
            e = (z // 229).bit_length() - 1
            if e >= 0 and z < 230 * 2**e:
                hits.append((m, u, e, z))
            if z <= 2:
                break
            assert u < 77
            z, u = shortcut(z), u + 1
    assert hits == [(135, 3, 1, 458), (135, 4, 0, 229)]
    witnesses = {}
    for h in (12, 24, 36, 48, 56, 64):
        modulus = 3**(2*h + 4)
        k = modulus * ((-230 * pow(27*modulus, -1, 2**h)) % 2**h)
        n = 135 + 16*k
        assert n % 16 == 7 and n % 81 == 54
        assert (230 + 27*k) % 2**h == 0
        assert inverse_join(n, h) is None
        witnesses[h] = n
    return {"shadow_seeds": 137, "tested_states": tested_states, "maximum_state": peak,
            "maximum_clock_before_cycle": last, "all_strip_hits": hits,
            "exhaustively_checked_shortcut_witnesses": witnesses}


# Cycle search

def cycle_minimum_cap(k, s, d):
    """Largest odd-phase numerator consistent with the telescoping product."""
    if 2**s <= 3**k:
        raise ValueError("no positive closed orbit for this determinant")
    def possible(p):
        return (3*p+d)**k >= (p**k << s)
    lo, hi = 0, 1
    while possible(hi):
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if possible(mid):
            lo = mid
        else:
            hi = mid
    return lo


def minimum_numerator_search(k, s, d, block=14):
    """Exhaust all reduced (k,s) cycles of denominator d, with unrestricted gaps."""
    from math import gcd
    assert gcd(k,s) == 1 and (2**s-3**k) % d == 0
    cap = cycle_minimum_cap(k,s,d)
    modulus = 1 << block
    coeff, offset, weight, cutoff = [], [], [], []
    for residue in range(modulus):
        state, a, b, o, limit = residue, 1, 0, 0, cap
        for step in range(block):
            if state % 2:
                state = 3*state + d
                a, b, o = 3*a, 3*b+(d << step), o+1
            state //= 2
            scale = 2 << step
            if scale > a:
                limit = min(limit, b//(scale-a))
        coeff.append(a)
        offset.append(b)
        weight.append(o)
        cutoff.append(limit)
    hits, tested = [], 0
    for r in range(1, modulus, 2):
        for p in range(r, cutoff[r]+1, modulus):
            if p%3 == 0 or gcd(p,d) != 1:
                continue
            tested += 1
            x, o = p, 0
            for _ in range(s//block):
                i = x % modulus
                x = (coeff[i]*x+offset[i]) >> block
                o += weight[i]
                if x < p or o > k:
                    break
            else:
                for _ in range(s % block):
                    if x%2:
                        x, o = 3*x+d, o+1
                    x //= 2
                if (x,o) == (p,k):
                    phases, bits = [], []
                    for _ in range(s):
                        phases.append(x)
                        bits.append(str(x%2))
                        x = (3*x+d if x%2 else x)//2
                    if min(phases) == p:
                        assert x == p and len(set(phases)) == s
                        hits.append((p, ''.join(bits)))
    print("minimum search", (k,s), "d", d, "cap", cap,
          "after initial sieve", tested, "cycles", hits)
    return hits


def first_crt_miss(p, d, bits):
    """Try every split of increasing total gap depth, at every odd phase."""
    x, odd, times = p, [], []
    for i, bit in enumerate(bits):
        assert x%2 == int(bit)
        if x%2:
            odd.append(x)
            times.append(i)
            x = 3*x+d
        x //= 2
    assert x == p
    k, period = len(odd), len(bits)
    gaps = [(times[(i+1)%k]-t)%period for i,t in enumerate(times)]
    lo, hi = (min(odd)+d-1)//d, max(odd)//d
    for depth in range(period+1):
        misses = []
        for t in range(depth+1):
            h = depth-t
            for i,x in enumerate(odd):
                s = sum(gaps[(i+j)%k] for j in range(t))
                mod = (2 << s)*3**h
                r = x*pow(d,-1,mod)%mod
                if lo+(r-lo)%mod > hi:
                    misses.append((i,t,h,s,mod,r))
        if misses:
            print("CRT", p, d, "odd interval", (lo,hi), "first depth", depth,
                  "misses (phase,t,h,s,M,r)", misses)
            return
    raise AssertionError("no miss in the tested range")


def four_list_cycle_search(k, s, target, sample_size, bits, trials):
    """Join four fixed-weight chunks modulo a factor of D via intermediate buckets."""
    from itertools import combinations
    from collections import defaultdict
    from random import Random
    from math import comb, gcd, prod
    from wave2_2d import parity_numerator
    D = 2**s-3**k
    assert D > 0 and D % target == 0
    rng = Random(365 + k)
    ends = [i*s//4 for i in range(5)]
    counts = [i*k//4 for i in range(5)]
    lists, sizes = [], []
    for i in range(4):
        size, weight = ends[i+1]-ends[i], counts[i+1]-counts[i]
        if comb(size, weight) <= sample_size:
            masks = (sum(1 << j for j in positions) for positions in combinations(range(size),weight))
        else:
            chosen = set()
            while len(chosen) < sample_size:
                chosen.add(sum(1 << j for j in rng.sample(range(size),weight)))
            masks = sorted(chosen)
        scale = (1 << ends[i])*3**(k-counts[i+1])
        if i >= 2:
            scale = -scale
        chunk = [(parity_numerator(mask)*scale % target, mask << ends[i]) for mask in masks]
        lists.append(chunk)
        sizes.append(len(chunk))
    base = 1 << bits
    def bucket_join(left, right, bucket):
        table = defaultdict(list)
        for a, mask in left:
            table[a%base].append((a,mask))
        for b, mask_b in right:
            for carry in (0,target):
                for a, mask_a in table.get((bucket+carry-b)%base, ()):
                    total = a+b-carry
                    if 0 <= total < target:
                        yield total, mask_a|mask_b
    matches, counts_lr, tested, best = 0, [0,0], 0, None
    for bucket in range(trials):
        previous = counts_lr.copy()
        left = defaultdict(list)
        for val, mask in bucket_join(*lists[:2],bucket):
            left[val].append(mask)
            counts_lr[0] += 1
        for val, right in bucket_join(*lists[2:],bucket):
            counts_lr[1] += 1
            for mask in left.get(val,()):
                w = mask|right
                N = parity_numerator(w)
                assert w.bit_count() == k and N%target == 0
                den = D//gcd(D,N)
                x = start = N//gcd(D,N)
                for i in range(s):
                    assert x%2 == (w>>i)&1
                    x = (3*x+den if x%2 else x)//2
                assert x == start
                matches += 1
                if best is None or (den,w) < best:
                    best = den,w
        tested += (counts_lr[0]-previous[0])*(counts_lr[1]-previous[1])
    print("four-list", (k,s), "target", target, "chunks", sizes, "ambient", prod(sizes),
          "buckets", (trials,base), "pair counts", counts_lr, "tested combinations", tested,
          "target hits", matches,
          "best (d, parity mask, low bit first)", (best[0],hex(best[1])) if best else None)
    return best


def check_cycle_factorization():
    """Lucas certificates for the two prime factors of the positive (53,85) determinant."""
    from math import gcd, isqrt, prod
    certificates = {
        963226723: (2,[2,3,61,2631767]), 2631767: (5,[2,19,69257]),
        69257: (3,[2,2,2,11,787]), 787: (2,[2,3,131]), 131: (2,[2,5,13]),
        20039290957242383: (5,[2,7,29,29,682289,2494537]), 682289: (3,[2,2,2,2,42643]),
        42643: (2,[2,3,3,23,103]), 103: (5,[2,3,17]), 2494537: (5,[2,2,2,3,11,11,859]),
        859: (2,[2,3,11,13]),
    }
    def verify(n):
        if n < 100:
            assert n >= 2 and all(n%a for a in range(2,isqrt(n)+1))
            return
        a, factors = certificates[n]
        assert prod(factors) == n-1 and pow(a,n-1,n) == 1
        for p in set(factors):
            verify(p)
            assert gcd(n,pow(a,(n-1)//p,n)-1) == 1
    for p in (963226723,20039290957242383):
        verify(p)
    assert 2**85-3**53 == 963226723*20039290957242383


def high_minimum_crt_certificate():
    """Check the compressed word 1^(A-1),2,1,2^(B-1), without expanding its orbit."""
    from fractions import Fraction
    def log_bounds(n):
        x = Fraction(n-1,n+1)
        term, lower = x,Fraction(0)
        for j in range(100):
            lower += 2*term/(2*j+1)
            term *= x*x
        return lower, lower+2*term/(201*(1-x*x))
    k = 4*31150961018190238869556
    s = 4*49373105075258054570781
    a,b = 2*k-s,s-k
    assert min(a,b) > 2 and a+b == k and a+2*b == s
    # One changed prefix exponent at offset a. Unit and double-gap blocks
    # have numerators 3^a-2^a and 4^b-3^b respectively.
    unswapped = pow(3,b,5)*(pow(3,a,5)-pow(2,a,5)) + pow(2,a,5)*(pow(4,b,5)-pow(3,b,5))
    assert (pow(2,s,5)-pow(3,k,5))%5 == 0 and unswapped%5 == 0
    assert (unswapped + pow(3,b-1,5)*pow(2,a,5))%5 != 0
    l2,u2 = log_bounds(2)
    l3,u3 = log_bounds(3)
    lo,hi = s*l2-k*u3,s*u2-k*l3
    assert 0 < lo <= hi < 1
    # e^hi < 1/(1-hi). Every rotated odd numerator is at least 3^(k-1).
    lower = (1-hi)//(3*hi)
    horizon = ((a-1)//2-1)//2
    assert lower > 2**77
    print("compressed rational cycle", (k,s), "odd phases above", lower,
          "all split depths through", horizon, "5 divides reduced denominator")


def cycle_experiment():
    high_minimum_crt_certificate()
    for k,s,cap in [(41,65,29),(306,485,929)]:
        D = 2**s-3**k
        for d in range(1,cap+1):
            if D % d == 0:
                for p,word in minimum_numerator_search(k,s,d):
                    first_crt_miss(p,d,word)
    # All divisors of D below this least cofactor divisor are 1 and 929.
    cofactor = (2**485-3**306)//929
    assert cofactor%2 and cofactor%3 and cofactor%84958721 == 0
    assert all(cofactor%a and cofactor%(a+2) for a in range(5,84958721,6))
    print("(306,485) unrestricted reduced denominator lower bound", 84958721)
    print("negative determinant (53,84)", 2**84-3**53)
    check_cycle_factorization()
    minimum_numerator_search(53,85,1)
    assert four_list_cycle_search(53,85,20039290957242383,300000,17,4)[0] == 963226723
    assert four_list_cycle_search(306,485,929*84958721,8192,13,4)[0] == (2**485-3**306)//(929*84958721)


# Matrix search


def matrix_lp(rows):
    """Dual simplex for min sum(x), A x >= b, x >= 0; check both outcomes exactly.

    A basic variable is its row's constant plus the row dotted with the
    nonbasic variables. Bland tie breaking uses original variable indices.
    A negative basic row with nonpositive coefficients certifies infeasibility.
    The certificate is reconstructed as an integer polynomial identity among
    inputs and slacks, independent of the floating point pivot history.
    """
    from fractions import Fraction
    from math import lcm
    rows = sorted(set(rows))
    n = len(rows[0][0])
    nonbasic = list(range(n))
    basic = list(range(n, n+len(rows)))
    tableau = [list(map(float, a)) + [-float(b)] for a,b in rows]
    cost = [1.] * n
    eps = 1e-9
    while True:
        bad = [i for i,r in enumerate(tableau) if r[-1] < -eps]
        if not bad:
            values = [Fraction(0) for _ in range(n)]
            for i,j in enumerate(basic):
                if j < n:
                    values[j] = Fraction(tableau[i][-1]).limit_denominator(100000)
            scale = lcm(*(v.denominator for v in values))
            v = [int(x*scale) for x in values]
            assert min(v) >= 0 and all(sum(a*x for a,x in zip(row,v)) >= b for row,b in rows)
            return v
        leave = min(bad, key=basic.__getitem__)
        row = tableau[leave]
        choices = [j for j in range(n) if row[j] > eps]
        if not choices:
            rational = [Fraction(x).limit_denominator(100000) for x in row]
            scale = lcm(*(v.denominator for v in rational))
            cert = [int(v*scale) for v in rational]
            assert cert[-1] < 0 and max(cert[:-1]) <= 0
            # scale * V_basic - sum(cert[j] * V_nonbasic[j]) - cert[-1] = 0
            # identically, with V either an input or a slack A_i*x-b_i.
            ident = [0]*n + [-cert[-1]]
            for j,weight in [(basic[leave],scale), *zip(nonbasic,(-a for a in cert[:-1]))]:
                if j < n:
                    ident[j] += weight
                elif weight:
                    coefficients, rhs = rows[j-n]
                    for col,a in enumerate(coefficients):
                        ident[col] += weight*a
                    ident[-1] -= weight*rhs
            assert not any(ident)
            return None
        ratio = min(cost[j]/row[j] for j in choices)
        enter = min((j for j in choices if cost[j]/row[j] <= ratio+eps), key=nonbasic.__getitem__)
        pivot = row[enter]
        row[enter] = -1.
        new = [-x/pivot for x in row]
        for i,other in enumerate(tableau):
            if i != leave and abs(other[enter]) > eps:
                a = other[enter]
                other[enter] = 0.
                tableau[i] = [v+a*w for v,w in zip(other,new)]
        a = cost[enter]
        cost[enter] = 0.
        cost = [v+a*w for v,w in zip(cost,new)]
        tableau[leave] = new
        basic[leave],nonbasic[enter] = nonbasic[enter],basic[leave]


def matrix_rows(multipliers, rule):
    """All-context score inequalities for one rule (MSB first)."""
    from math import prod
    digits = "ft012"
    def vector(word, first):
        row = [0]*10
        for i, digit in enumerate(word):
            j = digits.index(digit)
            row = [x * multipliers[j] for x in row]
            row[j if first and i == 0 else j+5] += 1
        return row
    def slope(word):
        return prod(multipliers[digits.index(d)] for d in word)
    if rule.kind != "left" and slope(rule.lhs) < slope(rule.rhs):
        return None
    contexts = [True] if rule.kind == "left" else [True, False]
    return [(tuple(x-y for x,y in zip(vector(rule.lhs, first),
                                      vector(rule.rhs, first))), 1) for first in contexts]


def colored_rows(k, color, rule, separate_start=True):
    """State is the color of the preceding (more significant) digit, or start.

    For a swap or leading rule compare both the empty suffix and all five
    one-digit suffixes. Reading that digit synchronizes the color, and every
    remaining multiplier is positive. Dynamic rules have no suffix.
    """
    digits = "ft012"
    start = max(color) + int(separate_start)
    width = 5 * (start+1)
    def expression(word, state):
        row, slope = [0]*width, 1
        for d in word:
            j = digits.index(d)
            row = [k[j]*a for a in row]
            row[5*state+j] += 1
            state = color[j]
            slope *= k[j]
        return slope, row
    states = [start] if rule.kind == "left" else range(start+1)
    rows = set()
    for state in states:
        for suffix in ([""] if rule.kind == "right" else ["", *digits]):
            a,va = expression(rule.lhs + suffix, state)
            b,vb = expression(rule.rhs + suffix, state)
            if rule.kind != "left" and (state != start or not separate_start) and a < b:
                return None
            rows.add((tuple(p-q for p,q in zip(va,vb)),1))
    return sorted(rows)


def matrix_experiment():
    """First-position and one-hot-color matrix searches, retaining the six old rules."""
    from itertools import combinations, product
    from wave2_2c import digit_rules, six_rules
    rules = digit_rules(3, 1)
    base = six_rules(rules)
    extra = [r for r in rules if r not in base]
    first_ge_later = [(tuple((j == i) - (j == i+5) for j in range(10)), 0)
                      for i in range(5)]
    checks = {n: 0 for n in range(7,12)}
    hits = dict(checks)
    witnesses = {}
    for k in product(range(1,5), repeat=5):
        constraints = {r: matrix_rows(k,r) for r in rules}
        if any(constraints[r] is None for r in base):
            continue
        for size in range(1,6):
            for selection in combinations(extra, size):
                sub = base + list(selection)
                if any(constraints[r] is None for r in selection):
                    continue
                checks[len(sub)] += 1
                v = matrix_lp(first_ge_later + [row for r in sub for row in constraints[r]])
                if v is not None:
                    hits[len(sub)] += 1
                    key = ",".join(r.label for r in selection)
                    cert = (max(v), k, v[:5], v[5:])
                    if key not in witnesses or cert < witnesses[key]:
                        witnesses[key] = cert
    # Restricted growth strings list every partition of the five symbols into
    # one, two, or three colors once, with one additional dedicated initial state.
    colors = [((0,0,0,0,0), False)]
    for tail in product(range(3), repeat=4):
        c = (0, *tail)
        if all(c[i] <= 1+max(c[:i]) for i in range(1,5)):
            colors.append((c, True))
    colors_hit = {}
    colors_tried = {}
    named = {r.label: r for r in extra}
    f2, t0, l1 = (named[name] for name in ("f2->1f","t0->1t","L1->Lff"))
    ks = [(1,1,1,1,1), (1,1,2,2,1), (2,2,4,4,2)]
    for c,separate in colors:
        dim = 2 + max(c) + int(separate)
        for k in ks:
            for label,selection in [("f2+L1", [f2,l1]), ("f2+t0", [f2,t0])]:
                key = f"{dim}D {label}"
                colors_tried[key] = 1+colors_tried.get(key,0)
                constraints = [colored_rows(k,c,r,separate) for r in base+selection]
                if None not in constraints:
                    v = matrix_lp([row for group in constraints for row in group])
                    if v is not None:
                        colors_hit[key] = 1+colors_hit.get(key,0)

    # Independent checks of the literal matrices used in Lean. A one-symbol
    # context suffices on the trailing side because it synchronizes the color.
    for k,c,sub,v in [
        ((2,2,4,4,2),(0,0,0,0,0),[r for r in rules if r != f2],
         [7,1,18,10,0, 7,17,18,22,16]),
        ((1,1,1,1,1),(0,1,1,2,0),base+[f2,l1],
         [8,19,23,24,18, 1,1,8,15,0, 1,12,16,17,11, 1,22,23,17,21])
    ]:
        assert all(sum(a*x for a,x in zip(row,v)) >= b for r in sub
                   for row,b in colored_rows(k,c,r))
    # Here k, c, sub and v still name the eight-rule additive certificate.
    margins = {r.label: min(sum(a*x for a,x in zip(row,v)) for row,b in colored_rows(k,c,r))
               for r in rules}
    assert min(margins.values()) == -18 and all(margins[r.label] == 1 for r in sub)
    rows_by_rule = {r: colored_rows(k,c,r) for r in rules}
    for penalty in range(19):
        possible = matrix_lp([(row, 1 if r in sub else -penalty) for r in rules
                              for row,b in rows_by_rule[r]]) is not None
        assert possible == (penalty == 18)
    return {"template": "3D homogeneous (score, first flag, constant)",
            "multipliers": 1024, "LPs_after_slope_filter": checks,
            "integer_verified_certificates": hits, "least_max_weight": witnesses,
            "color_templates_by_dimension": colors_tried,
            "color_verified_certificates": colors_hit, "eight_minimum_margins": margins,
            "least_integer_uniform_penalty": 18}


# Command line


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("experiment", choices=("all", "basins", "cycles", "joint", "matrix"),
                        nargs="?", default="all")
    parser.add_argument("--limit", type=int, default=1_000_000,
                        help="largest start for the raw-map census")
    parser.add_argument("--table", action="store_true", help="print all 500 target counts at each cutoff")
    parser.add_argument("--ceiling", type=int, default=2**80,
                        help="censor a trajectory on its first visit above this height")
    args = parser.parse_args()
    if args.experiment in ("all", "basins"):
        basin_experiment(args.limit, args.table, args.ceiling)
    if args.experiment in ("all", "cycles"):
        cycle_experiment()
    if args.experiment in ("all", "joint"):
        pprint(joint_experiment(), sort_dicts=False)
    if args.experiment in ("all", "matrix"):
        pprint(matrix_experiment(), sort_dicts=False)
