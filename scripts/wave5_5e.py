#!/usr/bin/env python3
"""Wave 5E. All divisibility, sign bounds, parity and closure tests are exact."""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod


def scan_primes(limit):
    """Trial division is cheap at the small-prime bounds used here."""
    primes = []
    for n in range(2, limit + 1):
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
    return primes


def scan_upper_candidates(limit):
    """All upper Farey mediants on the branch to log_2(3), bounded by S."""
    lo_s, lo_k = 1, 1
    hi_s, hi_k = 2, 1
    yield hi_k, hi_s
    while lo_s + hi_s <= limit:
        s, k = lo_s + hi_s, lo_k + hi_k
        if 1 << s > 3**k:
            hi_s, hi_k = s, k
            yield k, s
        else:
            lo_s, lo_k = s, k


def scan_finite(primes):
    limit = 65536
    pool = set()
    for k0, s0 in scan_upper_candidates(limit):
        for r in (1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 24, 32, 48, 64, 92, 96, 128, 192):
            if 100 <= r * s0 <= limit:
                pool.add((r * k0, r * s0))
    rich = None
    common = None
    near = None
    passes = 0
    max_s = 0
    for k, s in sorted(pool):
        d = (1 << s) - 3**k
        assert d > 0
        max_s = max(max_s, s)
        passes += d * (3 * (1 << 71) + 1) <= k << s
        smooth, factors = 1, []
        for p in primes:
            if pow(2, s, p) != pow(3, k, p):
                continue
            power, e = p, 1
            while d % (power * p) == 0:
                power *= p
                e += 1
            smooth *= power
            factors.append((p, e))
        assert d % smooth == 0
        row = (smooth.bit_length(), smooth, k, s, d.bit_length(), factors)
        rich = row if rich is None or row > rich else rich
        # Larger gap score means a smaller positive relative determinant.
        row = (s - (d - 1).bit_length(), s, k, d.bit_length())
        near = row if near is None or row > near else near
        if s - k < 92:
            continue
        divisors = {v for a in range(1, isqrt(k) + 1) if k % a == 0 for v in (a, k // a)}
        for g in divisors:
            if g * 92 > k:
                continue
            a = 3**g - (1 << g)
            m = gcd(a, pow(2, s - k, a) - 1) if a > 1 else 1
            assert gcd(a, d) == m
            row = (m.bit_length(), m, k, s, g, (d // m).bit_length())
            common = row if common is None or row > common else common
    print("farey-composite", len(pool), "max_S", max_s, "floor-pass", passes,
          "nearest (gap bits,S,K,bits D)", near,
          "richest (bits,P,K,S,bits D,factors)", rich,
          "common (bits,M,K,S,g,bits residual)", common)


def scan_structured():
    # Exact order-directed search for FULL local-factor saturation.
    best, tested, compatible = None, 0, 0
    for g in range(2, 97):
        a = 3**g - (1 << g)
        t, rem = 1, 2 % a
        while rem != 1 and t < 24000:
            t, rem = t + 1, (2 * rem) % a
        if rem != 1:
            continue
        step = 3**g
        b = step**91
        for k in range(92 * g, 37001, g):
            # Smallest S with positive determinant; reject nonresonant L cheaply.
            # Advance 3^K by an exact fixed ratio along this arithmetic progression.
            b *= step
            s = b.bit_length()
            tested += 1
            if (s - k) % t or s - k < 92:
                continue
            compatible += 1
            d = (1 << s) - b
            assert gcd(a, d) == a and gcd(k, g) == g
            row = (a.bit_length(), a, s - (d-1).bit_length(), k, s, g, t,
                   (d // a).bit_length())
            best = row if best is None or row > best else best
    print("saturated-order tested,hits", tested, compatible,
          "best (bits,M,gap bits,K,S,g,ord,bits residual)", best)

    # A+B = x^4+4*y^4 = (x²−2xy+2y²)(x²+2xy+2y²).
    best, count = None, 0
    b = 1
    for u in range(1, 4801):
        b *= 81
        k0 = 4*u
        s0 = b.bit_length()
        if s0 % 4 != 2:
            continue
        count += 1
        a, x, y = 1 << s0, 3**u, 1 << ((s0 - 2) // 4)
        f, h = x*x - 2*x*y + 2*y*y, x*x + 2*x*y + 2*y*y
        assert (a - b) * f * h == (1 << (2*s0)) - 3**(2*k0)
        d = a*a - b*b
        row = (2*s0 - (d-1).bit_length(), 2*s0, 2*k0,
               (a-b).bit_length(), f.bit_length(), h.bit_length(), d.bit_length())
        best = row if best is None or row > best else best
    print("Sophie-Germain exact split", count, "best (gap bits,S,K,bits of 3 factors,D)", best)


def scan_join(left, right, modulus):
    a, b, c = left
    aa, bb, cc = right
    return a*aa % modulus, b*bb % modulus, (bb*c + a*cc) % modulus


def scan_repeat(block, n, modulus):
    acc = (1, 1, 0)
    while n:
        if n & 1:
            acc = scan_join(acc, block, modulus)
        block = scan_join(block, block, modulus)
        n //= 2
    return acc


def scan_christoffel(k, l, modulus):
    """Upper mechanical word with ith one at floor(i*(K+L)/K), zero-based.
    The Euclidean substitutions append zeros after ones or prepend ones to zeros.
    Each column is (2^length,3^odd_count,offset) in Z/modulus.
    """
    odd, even = (2, 3, 1), (2, 1, 0)
    while k and l:
        if l >= k:
            q, l = divmod(l, k)
            odd = scan_join(odd, scan_repeat(even, q, modulus), modulus)
        else:
            q, k = divmod(k, l)
            even = scan_join(scan_repeat(odd, q, modulus), even, modulus)
    return scan_repeat(odd if k else even, k or l, modulus)


def scan_log_bounds(z):
    """Certified endpoints for ln((1+z)/(1-z)) from a positive geometric tail."""
    n = 80
    z2 = z*z
    total = Fraction(0)
    term = z
    for j in range(n):
        total += 2 * term / (2*j + 1)
        term *= z2
    return total, total + 2*term/((2*n+1)*(1-z2))


def scan_prefix_cut(k, s, t_lo):
    # e_i <= floor(i*S/K)+1 implies x <= 2*K/[3*(1-exp(-t))].
    # exp(t)>=1+t makes this rational ceiling safe (rounded down for integral x).
    cap = (2*k*(1+t_lo)) // (3*t_lo)
    length = cap.bit_length() + 32
    mod = 1 << length
    a, b, c = 1, 1, 0
    positions = {i*s//k for i in range(length) if i*s//k < length}
    for j in range(length):
        a, b, c = scan_join((a, b, c), (2, 3, 1) if j in positions else (2, 1, 0), mod)
    residue = -c * pow(b, -1, mod) % mod
    assert a == 0
    return length, cap, residue


def scan_force_sparse(k, s, modulus, prefix):
    """Toggle 28 disjoint 10 -> 01 moves beyond a fixed exact prefix."""
    n = 28
    exponents = []
    weights = []
    for j in range(1, n+1):
        i = j*k//(n+1)
        while (i+1)*s//k-i*s//k < 2:
            i += 1
        e = i*s//k
        assert prefix < e < s-1 and (not exponents or e > exponents[-1]+1)
        exponents.append(e)
        weights.append(pow(2, e, modulus)*pow(3, k-1-i, modulus) % modulus)
    _, _, initial = scan_christoffel(k, s-k, modulus)
    def sums(values):
        vals = [0]
        for v in values:
            vals += [(a+v) % modulus for a in vals]
        return vals
    half = n//2
    left = {v: mask for mask, v in enumerate(sums(weights[:half]))}
    for right, value in enumerate(sums(weights[half:])):
        match = left.get((-initial-value) % modulus)
        if match is not None:
            mask = match | (right << half)
            assert mask and (initial + sum(w for i, w in enumerate(weights) if mask >> i & 1)) % modulus == 0
            return mask
    return None


def scan_astronomical(primes):
    for k in range(1, 17):
        for l in range(1, 18):
            positions = {i*(k+l)//k for i in range(k)}
            acc = (1, 1, 0)
            for j in range(k+l):
                acc = scan_join(acc, (2, 3, 1) if j in positions else (2, 1, 0), 1009)
            assert acc == scan_christoffel(k, l, 1009)
    ln2_lo, ln2_hi = scan_log_bounds(Fraction(1, 3))
    ln3_lo, ln3_hi = scan_log_bounds(Fraction(1, 2))
    lower, upper = Fraction(1), Fraction(2)
    cases = rejected = 0
    examples = []
    hits = cuts = multiple = 0
    best = None
    while True:
        k = lower.denominator + upper.denominator
        s = lower.numerator + upper.numerator
        if k > 10**22:
            break
        t_lo, t_hi = s*ln2_lo-k*ln3_hi, s*ln2_hi-k*ln3_lo
        assert t_lo > 0 or t_hi < 0
        if t_hi < 0:
            lower = Fraction(s, k)
            continue
        upper = Fraction(s, k)
        if k < 10**12:
            continue
        # All cyclic odd starts have offset at least K*3^(K-1)/2.
        # exp(t)-1 <= t/(1-t) for 0<t<1; all comparisons exact.
        min_bound = (k*(1-t_hi)) // (6*t_hi)
        assert min_bound > 1 << 71
        # A shifted odd position is floor(i*S/K)+delta_i, delta_i in {0,1}.
        # From a shifted odd phase h its offset is > i*S/K-2, losing at most
        # one further factor of two in the lower bound for this rational phase.
        displaced_min_bound = (k * (1 - t_hi)) // (12 * t_hi)
        assert displaced_min_bound > 1 << 77
        cases += 1
        prefix, cap, residue = scan_prefix_cut(k, s, t_lo)
        cuts += residue > cap
        cert = []
        mod = 1
        for p in primes:
            if pow(2, s, p) != pow(3, k, p):
                continue
            a, b, c = scan_christoffel(k, s-k, p)
            assert a == b == pow(2, s, p)
            assert c  # exact coprime balanced-word control (Wave 2A)
            cert.append((p, c))
            pp = p
            while pow(2, s, pp*p) == pow(3, k, pp*p):
                pp *= p
            if mod * pp < 1 << 26:
                mod *= pp
        rejected += bool(cert)
        if mod > 1:
            mask = scan_force_sparse(k, s, mod, prefix)
            if mask is not None:
                assert residue > cap
                hits += 1
                multiple += sum(mod % p == 0 for p, _ in cert) > 1
                row = (mod, s, k, mask, prefix, cap, residue)
                best = row if best is None or row > best else best
        if cert:
            examples.append((s, k, min_bound.bit_length()-1, cert))
    print("astronomical balanced words,count,modular exclusions,unresolved",
          cases, rejected, cases-rejected, "first,last (S,K,floor-bound bits,p/residue)",
          examples[:1], examples[-1:])
    print("post-prefix sparse shifts: prefix-cap exclusions, MITM hits, multi-prime hits",
          cuts, hits, multiple, "largest (mod,S,K,mask,T,cap,least lift)", best)


def scan_common_forcing(primes):
    """Apply CRT after removing the common rise from 100 run numerators."""
    k, s, m, g = 25600, 40576, 100, 256
    l = s - k
    a = 3**g - (1 << g)
    det = (1 << s) - 3**k
    common = gcd(a, det)
    resid = det // common
    assert common == gcd(a, (1 << l) - 1) and gcd(a//common, resid) == 1
    factors = []
    modulus = 1
    for p in primes:
        if resid % p:
            continue
        pp = p
        while resid % (p*pp) == 0:
            pp *= p
        if pp * modulus < 1 << 26:
            factors.append(pp)
            modulus *= pp
    # A transfer between neighboring falls changes only the intervening term.
    falls = [(i+1)*l//m-i*l//m for i in range(m)]
    terms = []
    pos = 0
    for i in range(m):
        terms.append(3**(k-(i+1)*g) << pos)
        pos += g + falls[i]
    base = sum(terms)
    slots = list(range(1, 65, 2))
    def sums(seq):
        vals = [0]
        for i in seq:
            vals += [(x+terms[i]) % modulus for x in vals]
        return vals
    left = {v: i for i, v in enumerate(sums(slots[:16]))}
    for j, value in enumerate(sums(slots[16:])):
        i = left.get((-base-value) % modulus)
        if i is None:
            continue
        mask = i | j << 16
        if not mask:
            continue
        moves = [slot for n, slot in enumerate(slots) if (mask >> n) & 1]
        raw = a * (base+sum(terms[t] for t in moves))
        assert raw % (modulus * common) == 0
        cancel = gcd(raw, det)
        scale = det // cancel
        x = start = raw // cancel
        lens = falls.copy()
        for t in moves:
            lens[t-1] += 1
            lens[t] -= 1
        minimum = x
        first = time = 0
        for length in lens:
            for bit, count in [(1,g),(0,length)]:
                for _ in range(count):
                    assert x % 2 == bit
                    x = (3*x + scale if bit else x)//2
                    minimum = min(x, minimum)
                    time += 1
                    if not first and x == start:
                        first = time
        assert x == start and time == s and first == s and start % 2
        if scale == 1 and minimum > 1:
            assert det > 0 and start > 1
            raise RuntimeError(("INTEGER COUNTEREXAMPLE", start, k, s, tuple(lens)))
        print("common+MITM first primitive K,S,g,m", k,s,g,m, "M,extra,CRT", common,
              factors, modulus, "mask", hex(mask), "gcd", cancel,
              "bits d", scale.bit_length(), "floor(min)", minimum//scale,
              "basis points", ratio_basis_points(cancel, det))
        return
    raise AssertionError("no common-rise CRT hit")


def resonance_scan():
    primes = scan_primes(2000)
    scan_finite(primes)
    scan_structured()
    scan_common_forcing(primes)
    scan_astronomical(primes)


def word_numerator(word):
    """Chronological bit i is bit i of the integer mask. Leading zero steps are implicit."""
    acc = 0
    while word:
        bit = word & -word
        acc = 3 * acc + bit
        word ^= bit
    return acc


def replay(mask, s, k, offset):
    """Solve the complete signed affine equation, then replay the reduced fraction."""
    d_raw = (1 << s) - 3**k
    assert d_raw != 0 and mask >> s == 0 and mask.bit_count() == k
    start = Fraction(offset * word_numerator(mask), d_raw)
    x, d = start.numerator, start.denominator
    first = None
    minimum = x
    runs = sum((mask >> j) & 1 and not (mask >> ((j - 1) % s)) & 1 for j in range(s))
    for j in range(s):
        bit = (mask >> j) & 1
        assert x % 2 == bit
        x = (3 * x + offset * d if bit else x) // 2
        minimum = min(minimum, x)
        if first is None and x == start.numerator:
            first = j + 1
    assert x == start.numerator and first is not None
    if offset == 1 and d == 1 and minimum > 1:
        assert d_raw > 0 and minimum % 2 and k > 0
        # Replay from the minimum, including every intermediate phase.
        z = minimum
        odds = 0
        for _ in range(s):
            assert z > 1
            odds += z & 1
            z = (3 * z + 1 if z & 1 else z) // 2
        assert odds == k and z == minimum
        raise RuntimeError(("INTEGER COUNTEREXAMPLE", minimum, k, s, mask))
    return start, minimum, first, runs


def weighted_rows(groups, modulus):
    """Each group's words have one width and weight, hence the scale is independent."""
    total = sum(k for width, k, words in groups)
    pos = 0
    rows = []
    for width, k, words in groups:
        total -= k
        scale = pow(2, pos, modulus) * pow(3, total, modulus) % modulus
        row = []
        for mask in words:
            assert mask >> width == 0 and mask.bit_count() == k
            row.append((scale * word_numerator(mask) % modulus, mask << pos))
        rows.append(row)
        pos += width
    return rows


def join_rows(left, right, test_mod, modulus):
    """All complementary residues, retaining collisions and full choice masks."""
    assert modulus % test_mod == 0
    by_residue = defaultdict(list)
    for b, mask in right:
        by_residue[b % test_mod].append((b, mask))
    for a, mask in left:
        for b, other in by_residue.get(-a % test_mod, ()):
            yield (a + b) % modulus, mask | other


def wagner(rows, modulus, intermediate):
    """Nested subgroup Wagner tree. The final complement lookup is exact modulo M."""
    assert len(rows) == 1 << (len(intermediate) + 1)
    for divisor in intermediate:
        rows = [list(join_rows(rows[i], rows[i + 1], divisor, modulus))
                for i in range(0, len(rows), 2)]
    return (mask for residue, mask in join_rows(*rows, modulus, modulus))


def mitm(rows, modulus):
    """A complete meet in the middle within the Cartesian product of input rows."""
    mid = len(rows) // 2

    def half(parts):
        for choices in product(*parts):
            yield (sum(a for a, mask in choices) % modulus,
                   sum(mask for a, mask in choices))

    return (mask for residue, mask in join_rows(half(rows[:mid]), half(rows[mid:]),
                                                modulus, modulus))


def block_catalog(width):
    cat = defaultdict(list)
    for mask in range(1 << width):
        cat[mask.bit_count()].append(mask)
    return cat


def control_words(c, s, branches):
    widths = [(i + 1) * s // branches - i * s // branches for i in range(branches)]
    catalogs = [block_catalog(w) for w in widths]
    hits = set()
    for counts in product(*(cat.keys() for cat in catalogs)):
        k = sum(counts)
        determinant = (1 << s) - 3**k
        if not k or c * determinant <= 0:
            continue
        modulus = abs(determinant) // gcd(determinant, c)
        groups = [(w, k_i, cat[k_i]) for w, k_i, cat in zip(widths, counts, catalogs)]
        rows = weighted_rows(groups, modulus)
        if branches == 2:
            answers = mitm(rows, modulus)
        else:
            # For small controls preserve all choices. The mock CRT test below
            # exercises nontrivial filters and compares against a brute oracle.
            answers = wagner(rows, modulus, [1] * (branches.bit_length() - 2))
        hits.update(answers)
    return hits


def snippet_catalog(c, width, seed_cap):
    """Independently generate a half-word dictionary without a prescribed full orbit."""
    masks = set()
    for x in range(1, seed_cap + 1):
        mask = 0
        for j in range(width):
            if x & 1:
                mask |= 1 << j
                x = 3 * x + c
            x //= 2
        masks.add(mask)
    catalog = defaultdict(list)
    for mask in sorted(masks):
        catalog[mask.bit_count()].append(mask)
    return catalog


def controls():
    # Tune the algebra against an exhaustive word-space oracle on four maps.
    expected_minima = {-1: 17, 5: 19, 13: 211, 29: 29}
    for c in (-1, 5, 13, 29):
        nontrivial = set()
        for s in (2, 3, 5, 8, 11):
            brute = set()
            for mask in range(1, 1 << s):
                k = mask.bit_count()
                det = (1 << s) - 3**k
                if det * c > 0 and c * word_numerator(mask) % det == 0:
                    brute.add(mask)
            for branches in (2, 4, 8):
                assert control_words(c, s, branches) == brute
            for mask in brute:
                k = mask.bit_count()
                start, minimum, period, _ = replay(mask, s, k, c)
                assert start.denominator == 1
                if minimum > 1 and s == period:
                    nontrivial.add((minimum, s, k))
        assert any(m == expected_minima[c] for m, _, _ in nontrivial)
        print("control", c, "primitive integer (min,S,K)", sorted(nontrivial), flush=True)

    # Compare a genuinely pruned tree with exhaustive filtered combinations.
    modulus = 5 * 7 * 13
    groups = [(5, 2, block_catalog(5)[2])] * 4
    rows = weighted_rows(groups, modulus)
    truth = {sum(choice[1] for choice in picked) for picked in product(*rows)
             if sum(x[0] for x in picked) % modulus == 0
             and (picked[0][0] + picked[1][0]) % 5 == 0
             and (picked[2][0] + picked[3][0]) % 5 == 0}
    assert truth and set(wagner(rows, modulus, [5])) == truth
    print("control synthetic CRT subgroup oracle", len(truth), flush=True)

    modulus = 5 * 7 * 11
    groups = [(6, 3, [7, 13, 19, 22, 26, 35, 38]) for _ in range(8)]
    rows = weighted_rows(groups, modulus)
    truth = set()
    # Direct independent eight-choice enumeration with both pruning predicates.
    for a, b, c1, d, e, f, h, j in product(*rows):
        ab, cd = a[0] + b[0], c1[0] + d[0]
        if ab % 5 or cd % 5 or (ab + cd) % 35:
            continue
        ef, hj = e[0] + f[0], h[0] + j[0]
        if ef % 5 or hj % 5 or (ef + hj) % 35 or (ab + cd + ef + hj) % modulus:
            continue
        truth.add(sum(z[1] for z in (a, b, c1, d, e, f, h, j)))
    assert truth and set(wagner(rows, modulus, [5, 35])) == truth
    print("control synthetic 8-tree subgroup oracle", len(truth), flush=True)

    # Known count signatures. No starting state or parity word is supplied to the join.
    for c, k, s, cap, expected_count, expected in (
        (5, 17, 27, None, 54, {187, 347}),
        (13, 15, 24, None, 24, {131}),
        (29, 41, 65, 150000, 24, {3811, 7055}),
    ):
        u, v = s // 2, s - s // 2
        if cap is None:
            left, right = block_catalog(u), block_catalog(v)
        else:
            left, right = (snippet_catalog(c, width, cap) for width in (u, v))
        determinant = (1 << s) - 3**k
        modulus = determinant // gcd(determinant, c)
        minima = set()
        matches = repeated = 0
        for i, masks in left.items():
            if k - i not in right:
                continue
            groups = [(u, i, masks), (v, k - i, right[k - i])]
            for mask in mitm(weighted_rows(groups, modulus), modulus):
                start, least, period, _ = replay(mask, s, k, c)
                assert start.denominator == 1 and s % period == 0
                if period < s:
                    repeated += 1
                    continue
                matches += 1
                minima.add(least)
        assert matches == expected_count and minima == expected
        scope = "complete half-word catalogs" if cap is None else f"partial seed cap {cap}"
        print("control", c, "signature K,S", k, s, scope,
              "marked primitive matches", matches, "repeated", repeated,
              "primitive minima", sorted(minima), flush=True)


def ratio_basis_points(factor, determinant):
    """Rigorous outward integer bounds on 10^4 log(factor)/log(D), no logarithms."""
    assert determinant > 1 and 0 < factor <= determinant
    if factor == 1:
        return 0, 0
    power = 16 if determinant.bit_length() < 10000 else 1
    a, b = (factor**power).bit_length(), (determinant**power).bit_length()
    return (10000 * (a - 1) // b, min(10000, (10000 * a + b - 2) // (b - 1)))


def move_groups(k, s, branches, cap):
    """Replace a 12-bit interior patch per segment with any fixed-weight permutation."""
    base = [((j + 1) * k + s - 1) // s - (j * k + s - 1) // s for j in range(s)]
    groups = []
    for i in range(branches):
        part = base[i * s // branches:(i + 1) * s // branches]
        width = len(part)
        start = (width - 12) // 2
        skeleton = sum(b << j for j, b in enumerate(part)
                       if j < start or j >= start + 12)
        weight = sum(part[start:start + 12])
        patches = [sum(1 << j for j in subset) for subset in combinations(range(12), weight)]
        take = min(cap, len(patches))
        # Spread choices across the lexicographic list without seeding a solution.
        words = [skeleton | (patches[t * len(patches) // take] << start) for t in range(take)]
        assert len(set(words)) == take
        groups.append((width, sum(part), words))
    return groups


def forcing():
    # Boundary case for the repeated-block width obstruction in the Lean file.
    words = [sum(1 << i for i in positions)
             for positions in ((0, 1, 2, 5, 7, 8), (0, 5, 6, 7, 8, 9))]
    assert [word_numerator(w) for w in words] == [1441, 6995]
    small_start, small_minimum, small_period, _ = replay(words[0] | (words[1] << 11), 22, 12, 1)
    assert (small_start, small_minimum, small_period) == (Fraction(5537, 1319), 313, 22)
    print("width threshold primitive start, minimum", small_start, Fraction(small_minimum, 1319),
          flush=True)
    k, s = 376, 596
    determinant = (1 << s) - 3**k
    primes = (5, 7, 17, 37, 149)
    assert all(all(p % j for j in range(2, isqrt(p) + 1)) for p in primes)
    small = prod(primes)
    larger = small * 7**2
    assert determinant % larger == 0
    for name, branches, size, modulus, filters in [
        ("MITM CRT", 4, 128, small, None),
        ("MITM full D", 4, 128, determinant, None),
        ("4-tree CRT", 4, 384, small, [149]),
        ("4-tree full D", 4, 384, determinant, [149]),
        ("8-tree CRT", 8, 256, larger, [149, 149 * 37]),
        ("8-tree full D", 8, 256, determinant, [149, 149 * 37]),
    ]:
        groups = move_groups(k, s, branches, size)
        rows = weighted_rows(groups, modulus)
        answers = mitm(rows, modulus) if filters is None else wagner(rows, modulus, filters)
        best = None
        count = repeated = 0
        min_runs = s
        for mask in answers:
            numerator = word_numerator(mask)
            assert numerator % modulus == 0
            cancel = gcd(numerator, determinant)
            frac, minimum, period, runs = replay(mask, s, k, 1)
            assert frac.denominator == determinant // cancel
            assert runs >= 92 and minimum > frac.denominator
            count += 1
            if period < s:
                repeated += 1
                continue
            min_runs = min(min_runs, runs)
            if best is None or cancel > best[0]:
                best = (cancel, frac.denominator, mask)
        if modulus != determinant:
            assert count > 0
        print(name, "K S", k, s, "M", modulus if modulus != determinant else "D",
              "sizes", [len(row) for row in rows], "filters", filters, "hits", count,
              "repetitions", repeated, "min primitive m", min_runs if best else None,
              "best (g,d,marked-mask hex,ratio basis points)",
              (best[0], best[1], hex(best[2]), ratio_basis_points(best[0], determinant))
              if best else None, flush=True)


def interlace(p, q):
    """Disjoint long periodic defect trains. Divisor cancellation survives primitivity."""
    assert min(p, q) >= 3 and p != q and p % 2 and q % 2 and gcd(p, q) == 1
    a, b = 256, 243
    normal = (1, 1, 1, 1, 1, 0, 0, 0)
    defect = (1, 1, 1, 1, 0, 1, 0, 0)
    offsets = [word_numerator(sum(bit << i for i, bit in enumerate(w))) for w in (normal, defect)]
    assert offsets == [211, 227]
    r = 2 * p * q
    u, v = a**(2 * p) - b**(2 * p), a**(2 * q) - b**(2 * q)
    start = (Fraction(211, a - b) + 16 * (Fraction(b**(2 * p - 1), u) +
             Fraction(a * b**(2 * q - 2), v)))
    determinant = a**r - b**r
    # Independent closed-form evaluation of the raw N using complete geometric sums.
    assert determinant % u == 0 and determinant % v == 0
    raw = (211 * (determinant // (a - b))
           + 16 * (b**(2 * p - 1) * (determinant // u)
                   + a * b**(2 * q - 2) * (determinant // v)))
    assert start == Fraction(raw, determinant) and lcm(u, v) % start.denominator == 0
    assert 16 < Fraction(211, 13) < start <= Fraction(157811, 9477) < 17
    if (p, q) in ((3, 5), (257, 263)):
        assert start.denominator == lcm(u, v)
    scale, x = start.denominator, start.numerator
    minimum = x
    position = odds = runs = prev = 0
    for j in range(r):
        word = defect if j % (2 * p) == 0 or j % (2 * q) == 1 else normal
        for bit in word:
            assert x % 2 == bit and x > scale
            runs += bit and not prev
            prev = bit
            odds += bit
            position += 1
            x = (3 * x + scale if bit else x) >> 1
            minimum = min(x, minimum)
            assert x != start.numerator or position == 8 * r
    assert x == start.numerator and odds == 5 * r and runs == r + p + q
    if r < 100:
        mask = sum(bit << (8 * j + i) for j in range(r)
                   for i, bit in enumerate(defect if j % (2*p) == 0 or j % (2*q) == 1 else normal))
        assert word_numerator(mask) == raw
    g = gcd(determinant, raw)
    assert g == determinant // scale and scale > 1
    print("primitive interlace p q", p, q, "K S m", odds, position, runs, "D,g,d bits",
          [n.bit_length() for n in (determinant, g, scale)],
          "min floor", minimum // scale, "cancellation basis points",
          ratio_basis_points(g, determinant), flush=True)


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", nargs="?", default="all",
                        choices=("all", "controls", "force", "scan", "interlace"))
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable Python assertions for this experiment")
    controls()
    if args.mode in ("all", "force"):
        forcing()
    if args.mode in ("all", "interlace"):
        for p, q in ((3, 5), (257, 263)):
            interlace(p, q)
    if args.mode in ("all", "scan"):
        resonance_scan()


if __name__ == "__main__":
    main()

