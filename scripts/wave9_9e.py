"""Exact Wave 9E cycle-forcing experiments. Run from any directory."""

import sys
from fractions import Fraction
from math import gcd, prod

sys.dont_write_bytecode = True

# ATTACK ONE

import wave7_7e as two_ends


def lock_terminal(k, s):
    """Chronological odd positions of the last 74 mechanical gaps."""
    depth = s - (k - 74) * s // k
    pos = [i * s // k - (s - depth) for i in range(k - 74, k)]
    assert depth == 118 and pos[10] == depth - 102
    return pos


def lock_origin(pos):
    c = sum((1 << e) * 3**(73-i) for i, e in enumerate(pos))
    modulus = 3**74
    return c, c * pow(2, -118, modulus) % modulus


def lock_compact_family(k, s, floor, cap):
    """All odd seam endpoints in [floor,cap] from the declared 36-bit cube."""
    from bisect import bisect_left, bisect_right

    pos = lock_terminal(k, s)
    _, r = lock_origin(pos)
    modulus = 3**74
    slots = [i for i in range(11, 73) if pos[i] + 1 < pos[i+1]]
    assert len(slots) == 36 and cap < modulus
    weights = [(1 << pos[i]) * 3**(73-i) * pow(2, -118, modulus) % modulus for i in slots]
    lhs = sorted((v, m) for m, v in enumerate(two_ends.w6.subset_sums(weights[:18], modulus)))
    rhs = two_ends.w6.subset_sums(weights[18:], modulus)
    hits = []
    for right, v in enumerate(rhs):
        shift = (v+r) % modulus
        for wrap in (0, modulus):
            lo = bisect_left(lhs, (floor-shift+wrap, -1))
            hi = bisect_right(lhs, (cap-shift+wrap, 1 << 18))
            for u, left in lhs[lo:hi]:
                seam = u+shift-wrap
                if seam % 2:
                    tail = pos.copy()
                    mask = left | (right << 18)
                    for j, i in enumerate(slots):
                        tail[i] += (mask >> j) & 1
                    assert lock_origin(tail)[1] == seam and tail[10] == 16
                    hits.append((seam, tail, mask))
    return sorted(hits)


def lock_cylinder(residue, width):
    """Use negative representatives of dyadic classes to determine parity alone."""
    positions = []
    modulus = 1 << width
    residue = residue % modulus - modulus
    for j in range(width):
        if residue & 1:
            positions.append(j)
            residue = 3*residue+1
        modulus >>= 1
        residue = (residue >> 1) % modulus - modulus
    return positions


def lock_middle(k, s, edits, fifth=False):
    """Vary seven extra interior bits between four-prime joins, then test prime 5."""
    primes = two_ends.END_PRIMES + ((5,) if fifth else ())
    modulus = prod(primes)
    assert pow(2, s, modulus) == pow(3, k, modulus)
    for extra in range(128 if fifth else 1):
        trial = edits.copy()
        for j in range(7):
            if extra & (1 << j):
                i = k // 7 + 16*j
                while (i+1)*s//k - i*s//k < 2:
                    i += 1
                assert all(i+h not in trial for h in (-1, 0, 1))
                trial[i] = i*s//k+1
        bucket, count, mask, word = two_ends.endpoint_middle_join(k, s, trial, fifth)
        if two_ends.endpoint_numerator(k, s, word, modulus) == 0:
            return (extra, bucket, count, mask), word
    raise ArithmeticError("no joint hit in the extra-mask search")


def lock_replay(start, floor, stop=None):
    """All actual shortcut states, stopping immediately on first drop or return."""
    x = low = start
    odds = step = 0
    seen = {}
    while x >= floor and (stop is None or step < stop):
        seen[x] = step
        odd = x & 1
        odds += odd
        x = (3*x+1)//2 if odd else x//2
        step += 1
        if x in seen:
            raise RuntimeError(("positive integer return", x, step-seen[x]))
        low = min(low, x)
    return step, x, low, odds


def lock_freeze(k, s, hi, family, width, fifth):
    floor = 1 << 71
    # Freeze both cylinders and clear the determinant primes before evaluating heights.
    frozen = []
    for seam, tail, label in family:
        c, residue = lock_origin(tail)
        assert seam % 3**74 == residue
        z = ((seam << 118) - c) // 3**74
        assert (seam << 118) == 3**74*z+c
        pos = lock_cylinder(seam, width)
        edits = two_ends.splice_endpoints(k, s, width, pos, 118, tail)
        join, word = lock_middle(k, s, edits, fifth)
        excess = sum((1 << max(0, e-i*s//k))-1 for i,e in word.items())
        right = max([0]+[e-i*s//k for i,e in word.items()])
        assert excess <= k and s-k-2*len(word) >= 92
        lower = (k-len(word))*(1-hi)//(3*(1 << (right+1))*hi)
        if fifth:
            assert lower > floor
        frozen.append((seam, tail, label, z, pos, join, word))
    return frozen


def lock_screen(k, s, frozen, width):
    floor = 1 << 71
    results = []
    for seam, tail, label, z, pos, join, word in frozen:
        # Replay chronologically from the locked predecessor, including even phases.
        steps, end, low, odds = lock_replay(z, floor, 118)
        if low < floor:
            print("pruned incoming tail", seam, label, steps, end)
            continue
        assert (steps, end, odds) == (118, seam, 74) and lock_cylinder(z, 118) == tail
        step, drop, _, _ = lock_replay(seam, floor)
        assert drop < floor
        match = None
        if step > width:
            assert two_ends.screen_endpoint(seam, width)[0] == pos
            # A valuation is an algebraic property of the two-ended word. The independent
            # backward trace check can encounter the floor on a rejected compact endpoint.
            v2, v3, back = two_ends.endpoint_depths(k, s, word, seam, width, 74, 118)
            actual = set(lock_cylinder(seam, v2+1))
            n = len(actual) + 1
            expected = {word.get(i,i*s//k) for i in range(n)}
            assert all((e in actual) == (e in expected) for e in range(v2))
            assert (v2 in actual) != (v2 in expected)
            for p, e in ((2, v2), (3, v3)):
                modulus = p**(e+1)
                det = pow(2, s, modulus) - pow(3, k, modulus)
                residual = (det*seam - two_ends.endpoint_numerator(k,s,word,modulus)) % modulus
                assert residual and residual % p**e == 0
            match = (v2, v3, back)
        results.append((label, seam, step, drop, match, join))
    return results


def attack_one():
    floor = 1 << 71
    k, s = two_ends.w6.SIGNATURES[-1]
    l2, u2 = two_ends.w6.scan_log_bounds(Fraction(1, 3))
    l3, u3 = two_ends.w6.scan_log_bounds(Fraction(1, 2))
    lo, hi = s*l2-k*u3, s*u2-k*l3
    assert 0 < lo <= hi and hi*10**26 < k*l2*20367
    cap = 2*k*(1+lo)//(3*lo)
    small = lock_compact_family(k, s, floor, cap)
    rows = lock_screen(k,s,lock_freeze(k,s,hi,small,32,False),32)
    assert len(rows) == len(small) == len({row[1] for row in rows}) == 104
    assert sum(row[2] > 32 for row in rows) == 101
    longest = max(row[2] for row in rows)
    assert [row[1:4] for row in rows if row[2] == longest] == [
        (238195975646065900766710441,252,1353072946922686233010),
        (385262999319743292392407315,252,2188487611580887116455)]
    print("original-cap prejoined admissions; each row gives mask, seam, first drop step/value, valuations/reverse steps, join", len(rows))
    for row in rows:
        print("original cap", row)

    k, s, lo, hi = two_ends.large_endpoint_signature()
    assert 0 < lo <= hi and hi*10**26 < k*l2*20367
    cap = 2*k*(1+lo)//(3*lo)
    print("enlarged K,S (hex), U bit length",hex(k),hex(s),cap.bit_length())
    tail = lock_terminal(k, s)
    assert tail == lock_terminal(*two_ends.w6.SIGNATURES[-1])
    _, residue = lock_origin(tail)
    large = []
    for h in range(64, 225, 32):
        # Least nonnegative representative simultaneously ending in h ones
        # and matching the full 74-odd incoming seam.
        r = (((residue+1)*pow(2,-h,3**74) % 3**74) << h)-1
        assert floor <= r <= cap and r % (1 << h) == (1 << h)-1
        large.append((r,tail,h))
    five1500 = lock_freeze(k,s,hi,large,1500,True)
    five2048 = lock_freeze(k,s,hi,large,2048,True)
    tall = lock_screen(k,s,five1500,1500)
    assert [r[2] for r in tall] == [684,1157,1196,1623,1822,2075]
    print("five-prime 1500-step locks, labels are planted initial odd counts")
    for row in tall:
        print("large signature",row)
    extended = lock_screen(k,s,five2048,2048)
    assert [r[2] for r in extended] == [r[2] for r in tall]
    assert [r[4] for r in extended] == [None]*5 + [(2049,75,120)]
    print("five-prime 2048-step prejoins")
    for row in extended:
        print("extended",row)

# ATTACK TWO

def _carry_signatures(max_width, min_m):
    """Keep every contracting (s,k,d) passing the first-edge and minimum tests."""
    ds = [d for d in range(1, 119, 2) if d % 3]
    assert max(ds) == 115 and 3**3000 > 1 << max_width
    # For every possible k, (3+d/m)^k < 2*3^k. A second contracting
    # width for the same k is already too wide.
    assert (3*min_m + 115)**3000 < 2*(3*min_m)**3000
    signatures = {2: [], 3: []}
    for k in range(1, 3000):
        b = 3**k
        s = b.bit_length()
        if s < 257 or s > max_width:
            continue
        a = 1 << s
        # (1+z)^k <= 1/(1-k*z) for k*z<1, by the binomial theorem.
        if (3*min_m - k*115)*a > 3*min_m*b:
            continue
        rhs = min_m**k << s
        for arity in signatures:
            for d in ds:
                if pow(a, arity, d) != pow(b, arity, d):
                    continue
                if (3*min_m - k*d)*a > 3*min_m*b:
                    continue
                if (3*min_m+d)**k >= rhs:
                    signatures[arity].append((s, k, d))
    return signatures


def _carry_residues(depth, minimum, max_d):
    """Track r = m/d modulo 2^h, defined since d is odd. The unscaled
    class m = d*r (mod 2^h) has current state (a*m+c*d)/2^h.
    """
    def visit(h, modulus, r, a, c):
        for child in (r, r+modulus):
            z, rem = divmod(a*child+c, modulus)
            assert rem == 0
            A, C = (3*a, 3*c+modulus) if z & 1 else (a, c)
            # True for every input m >= minimum and d <= max_d in this
            # cylinder, since (2^(h+1)-A)*m > C*d.
            if (2*modulus-A)*minimum > C*max_d:
                continue
            if h+1 == depth:
                yield child, A, C
            else:
                yield from visit(h+1, 2*modulus, child, A, C)
    return visit(0, 1, 0, 1, 0)


def _carry_jumps(d, bits):
    """For each residue of an actual scaled integer, the exact block endpoint."""
    modulus = 1 << bits
    table = []
    for r in range(modulus):
        y, a = r, 1
        for _ in range(bits):
            if y & 1:
                y, a = (3*y+d)//2, 3*a
            else:
                y //= 2
        table.append((a, modulus*y-a*r))
    return table


def _carry_descent_scan():
    first = 250001
    depth = 22
    modulus = 1 << depth
    residues = list(_carry_residues(depth, first, 115))
    # The cutoff is uniform even when the first-edge divisibility restriction
    # is removed. Scan all odd m, including nonreduced m.
    starts = individual = latest = 0
    for d in range(5, 119, 2):
        if d % 3 == 0:
            continue
        stop = 860564*d
        starts += (stop-first+1)//2
        jumps = _carry_jumps(d, 8)
        for r, a, c in residues:
            lo = first + (d*r-first) % modulus
            for m in range(lo, stop, modulus):
                individual += 1
                y = (a*m+c*d) >> depth
                n = depth
                while y >= m and n < 1024:
                    mult, offset = jumps[y & 255]
                    y = (mult*y+offset) >> 8
                    n += 8
                # A smaller endpoint proves m cannot be globally minimal.
                # If a block ever conceals a possible return, revert to full
                # exact state-by-state playback through its first repeat.
                if y >= m:
                    y, seen = m, set()
                    while y >= m and y not in seen:
                        seen.add(y)
                        y = (3*y+d)//2 if y & 1 else y//2
                    assert y < m, (d,m,y)
                    n = len(seen)
                latest = max(latest,n)
    return len(residues), starts, individual, latest


def _carry_calibrations():
    def replay(x, d):
        start, states, seen = x, [], set()
        while x not in seen:
            seen.add(x)
            states.append(x)
            x = (3*x+d)//2 if x & 1 else x//2
        assert x == start
        return states

    d, x = 2077469, 1701088
    states = replay(x, d)
    assert gcd(x,d) == 1 and len(states) == 42 and min(states) == 53159
    assert [sum(y & 1 for y in states[j:j+7]) for j in range(0,42,7)] == [2,3,4]*2
    A, B = 2**21, 3**9
    digits = [5895392,1661722]
    assert A-B == d
    carries = [0,2,0]
    for j, digit in enumerate(digits):
        y = states[21*j]
        z = states[(21*j+21)%42]
        assert A*z-B*y == d*digit
        assert A*carries[j+1] == B*carries[j]+digit-x
    print("Three-weight control: width 7, d, x, digits, carries:",d,x,digits,carries)

    s, k = 257, 162
    A, B = 1 << (3*s), 3**(3*k)
    words, digits = [], []
    for j in range(3):
        odds = [h*s+i*s//w for h,w in enumerate([k-1,k,k+1]) for i in range(w)]
        if j:
            movable = [i for i in range(k-2) if odds[i]+1 < odds[i+1]]
            odds[movable[j]] += 1
        word = set(odds)
        words.append(word)
        digits.append(sum((1 << t)*3**(3*k-i-1) for i,t in enumerate(odds)))
    assert len(set(digits)) == 3
    for r in (1,3):
        N = sum(digits[i]*A**i*B**(r-1-i) for i in range(r))
        D = A**r-B**r
        red = gcd(N,D)
        x, d = N//red, D//red
        states = replay(x,d)
        assert len(states) == 3*s*r and min(states) > 250000
        assert all((v & 1) == (t%(3*s) in words[t//(3*s)]) for t,v in enumerate(states))
        assert [sum(v & 1 for v in states[j:j+s]) for j in range(0,len(states),s)] == [k-1,k,k+1]*r
        assert ((A-B)%d == 0) == (r == 1)
        print("Width-257 calibration (superblocks, period, reduced d bits, minimum bits,",
              "first-edge divisor test):", r, len(states), d.bit_length(), min(states).bit_length(),
              (A-B)%d == 0)


def attack_two():
    signatures = _carry_signatures(4700, 250001)
    print("Two-/three-block signatures at m=250001:", {a: len(v) for a,v in signatures.items()})
    assert (298,188,85) in signatures[2] and (298,188,103) in signatures[3]
    assert all((1368,863,107) in signatures[a] for a in (2,3))
    assert (250355**863 << 1368) <= (3*250355+107)**863
    assert (250356**863 << 1368) > (3*250356+107)**863
    longest = 0
    for m in range(250001,250356):
        v, n = m, 0
        while v >= m and n < 74:
            v = (3*v+107)//2 if v & 1 else v//2
            n += 1
        assert v < m
        if n > longest:
            longest, record = n, m
    assert (longest, record) == (73,250185)
    # Exact arithmetic specializes the all-width cap to d=1 before replay.
    assert 2**1054 < 3**665 and 3647*665-1054*2301 == 1
    assert (3*860564+1)**2301 < (860564**2301 << 3647)
    assert (3*860563+1)**2301 >= (860563**2301 << 3647)
    assert 860564 < 1 << 71
    stats = _carry_descent_scan()
    assert [len(signatures[a]) for a in (2,3)] == [929,911]
    assert stats == (93222, 976292960, 43397818, 406)
    # First unexcluded width and its next Farey mediant.
    s, k = 4701, 2966
    assert 3**k < 2**s
    for arity, expected in ((2, [17]), (3, [7, 17])):
        eligible = [d for d in range(5, 119) if gcd(d, 6) == 1
                    and pow(2, arity*s, d) == pow(3, arity*k, d)]
        assert eligible == expected
        for d in eligible:
            threshold = 860564*d
            assert (3*threshold+d)**k >= (threshold**k << s)
    _carry_calibrations()
    print("Carry descent at 257..4700: depth-22 classes retained, odd minima,",
          "individually tested, maximum certified descent endpoint:", *stats)


# ATTACK THREE

# Wave 8E's coprime block signature. All sizes and residues below are Python integers.
_PULSE_S, _PULSE_K = 18340740190704, 11571718688839
_PULSE_PRIMES = (1009, 1013, 1019)
_CORE_MARKS = (
    ((13, 47, 54), (10, 30, 63)),
    ((3,), (292,)),
    ((5,), (916,)),
)


def check_slope_strip():
    import wave7_7e as w7

    l2, u2 = w7.directed_ln(3, 256)
    l3, u3 = w7.directed_ln(2, 256)
    lo, hi = Fraction(l3, u2), Fraction(u3, l2)
    floor = 2**71
    upper = Fraction(1 << 256, 3*floor*l2)
    # ln(1+x) >= x/(1+x), so this also enters the exact floor strip.
    lower = Fraction(1 << 256, (3*floor+1)*u2)
    left, right = Fraction(103768467013, 65470613321), Fraction(10439860591, 6586818670)
    assert right.numerator*left.denominator - left.numerator*right.denominator == 1
    first = Fraction(left.numerator+right.numerator, left.denominator+right.denominator)
    convergent = Fraction(217976794617, 137528045312)
    assert left < lo < hi < convergent < first < lo+lower
    next_right = Fraction(first.numerator+right.numerator, first.denominator+right.denominator)
    assert hi+upper < next_right < right and upper < Fraction(20367, 10**26)
    # On the two sides of "first" we now have adjacent Farey pairs.
    assert first.numerator*left.denominator-left.numerator*first.denominator == 1
    assert next_right.numerator*first.denominator-first.numerator*next_right.denominator == 1
    assert left.denominator+first.denominator == convergent.denominator
    assert first.denominator+next_right.denominator > convergent.denominator
    assert first.denominator < 137500000000 < convergent.denominator < 2*first.denominator
    print("floor strip first numerator/denominator and later upper convergent", first, convergent)


def _amplitude(on, off, s=_PULSE_S, k=_PULSE_K):
    """Strip common 2- and 3-powers from the difference of actual delayed-rank digits."""
    ranks = tuple(on)+tuple(off)
    assert ranks and len(set(ranks)) == len(ranks)
    assert all(0 < a < k and a*s//k+1 < (a+1)*s//k for a in ranks)
    first_position, last_rank = min(ranks)*s//k, max(ranks)
    def term(a):
        return 3**(last_rank-a) << (a*s//k-first_position)
    value = abs(sum(map(term, on))-sum(map(term, off)))
    assert value
    while value % 2 == 0:
        value //= 2
    while value % 3 == 0:
        value //= 3
    return value


def _phi_coefficients(p, h):
    """Phi_(hp) = Phi_h(X^p)/Phi_h(X), for the coprime indices used here."""
    from wave8_8e import _pulse_divmod

    if h == 1:
        return [1]*p
    assert h in (3, 5, 7, 9) and p % h
    small = [1, 0, 0, 1, 0, 0, 1] if h == 9 else [1]*h
    stretched = [0]*((len(small)-1)*p+1)
    stretched[::p] = small
    quotient, rem = _pulse_divmod(stretched, small)
    assert rem == []
    return quotient


def _phi_gcd(p, h, amplitude):
    """Exact gcd with a huge homogeneous cyclotomic by reducing modulo the amplitude."""
    if amplitude == 1:
        return 1
    a, b = pow(2, _PULSE_S, amplitude), pow(3, _PULSE_K, amplitude)
    ratio = a * pow(b, -1, amplitude) % amplitude
    residue = 0
    for c in reversed(_phi_coefficients(p, h)):
        residue = (residue*ratio+c) % amplitude
    return gcd(amplitude, residue)


def _short_factor_gcd(p, h, amplitude):
    # (A^(hp)-B^(hp))/(A^h-B^h) after removing the invertible power of B.
    v = pow(2, _PULSE_S, amplitude)*pow(pow(3, _PULSE_K, amplitude), -1, amplitude)
    v = pow(v, h, amplitude)
    residue = 0
    for _ in range(p):
        residue = (residue*v+1) % amplitude
    return gcd(residue, amplitude)


def _find_signed_collision(modulus, unavailable, limit):
    """Equal modular sums on two disjoint triples of actually movable odd ranks."""
    from itertools import combinations

    s, k = _PULSE_S, _PULSE_K
    ranks = [a for a in range(1, limit+1) if a not in unavailable and a*s//k+1 < (a+1)*s//k]
    weights = {a: pow(2, a*s//k, modulus)*pow(3, -a, modulus) % modulus for a in ranks}
    seen = {}
    for i, b in enumerate(ranks):
        for a, c in combinations(ranks[:i], 2):
            total = (weights[a]+weights[c]+weights[b]) % modulus
            previous = seen.get(total)
            if previous is None:
                seen[total] = (a, c, b)
            elif a not in previous and c not in previous and b not in previous:
                return previous, (a, c, b)
    raise AssertionError("signed collision missing in declared search window")


def _pct_interval(raw_lo, raw_hi, d_lo, d_hi):
    # Integer endpoints in units of one trillionth of a percent.
    scale = 100 * 10**12
    return scale*(raw_lo-d_hi)//raw_lo, -((-scale*(raw_hi-d_lo))//raw_hi)


def _pulse_interval(marker, multipliers, factors, separate_marker):
    from math import lcm

    s = _PULSE_S
    periods = [h*p for h, p in zip(multipliers, _PULSE_PRIMES, strict=True)]
    r = lcm(marker, *periods)
    hprod = prod(factors)
    if separate_marker:
        # The marker's G and all three G_p are pairwise coprime.
        degree = marker-1 + sum(t-1 for t in periods)
        lo = degree*s - (hprod-1).bit_length()
        hi = (degree+1)*s + (r-1).bit_length() - (hprod.bit_length()-1)
    else:
        # The three F_i = D_(hp)/D_h have no common factor with any other clock.
        # D_marker contains every D_h. Its contribution can be bounded from above.
        degree = sum(t-h for t,h in zip(periods, multipliers, strict=True))
        lo = degree*s - (hprod-1).bit_length()
        hi = (degree+marker)*s + (prod(_PULSE_PRIMES)-1).bit_length() - (hprod.bit_length()-1)
    percent = _pct_interval((r-1)*s, r*s, lo, hi)
    print("marker, clocks, primitive steps, log2 d bounds, percent x 10^12",
          marker, periods, r*s, (lo, hi), percent)
    return percent


def _signed_control():
    """Check a complete small primitive signed schedule against its independent rational formula."""
    s, k = 29, 16
    clocks = (5, 7, 11, 3)
    places = [a*s//k for a in range(k)]
    free = [a for a in range(1,k-1) if places[a]+1 < places[a+1]]
    on, off = free[:4], free[4:7]
    a, b = 2**s, 3**k
    u = [2**e * 3**(k-1-i) for i,e in enumerate(places)]
    d1 = a-b
    origin = Fraction(sum(u)+sum(u[i] for i in off), d1)
    for j,t in enumerate(clocks):
        amp = u[on[j]] - (u[off[j]] if j < len(off) else 0)
        origin += Fraction(amp*b**(t-1), a**t-b**t)
    x, d = origin.as_integer_ratio()
    start = minimum = x
    steps = s*prod(clocks)
    for j in range(prod(clocks)):
        marked = places.copy()
        for col,t in enumerate(clocks):
            marked[on[col]] += int(j % t == 0)
            if col < len(off):
                marked[off[col]] += int(j % t != 0)
        assert len(set(marked)) == k
        for e in range(s):
            assert bool(x & 1) == (e in marked)
            x = (3*x+d)//2 if x & 1 else x//2
            minimum = min(minimum,x)
            assert (x == start) == (j*s+e+1 == steps)
    print("signed 3n+d calibration: primitive steps, reduced denominator bits, minimum numerator",
          steps, d.bit_length(), minimum)


def attack_three():
    from math import lcm

    s, k = _PULSE_S, _PULSE_K
    assert gcd(s,k) == 1 and (2**77+1)*3072 <= k*2**46
    _signed_control()
    # The Wave 8E directed gap proof bounds 2^s-3^k; rank displacements stay in {0,1}.
    marker = 315
    for t in (marker, *_PULSE_PRIMES):
        assert gcd(pow(2,s,t)-pow(3,k,t), t) == 1
    core = []
    seen_ranks = {8}
    for p, marks in zip(_PULSE_PRIMES, _CORE_MARKS, strict=True):
        assert seen_ranks.isdisjoint((*marks[0], *marks[1]))
        seen_ranks.update((*marks[0], *marks[1]))
        amplitude = _amplitude(*marks)
        factor = _phi_gcd(p, 1, amplitude)
        core.append(factor)
        print("single phase: p, ranks on/off, normalized amplitude bits, exact G_p gcd",
              p, marks, amplitude.bit_length(), factor)
    assert core == [22993093, 2027, 2039]
    # A small independent obstruction to an integer origin for both marker choices.
    q = 38723
    assert all(q % a for a in range(2,197))
    a, b = pow(2,s,q), pow(3,k,q)
    assert (a,b) == (35694,28021) and pow(a,1019,q) == pow(b,1019,q)
    assert _amplitude(*_CORE_MARKS[2]) % q and gcd(q,core[2]) == 1
    assert _phi_gcd(1019,1,q) == q
    old = _pulse_interval(3, (1,1,1), core, True)
    new = _pulse_interval(marker, (1,1,1), core, True)
    assert old[1] < 9999995*10**7 and new[0] > 9999999*10**7

    # Arbitrary signed local rank sets at ONE phase per prime, original period:
    # G_p > A^(p-1), and each nonzero amplitude has magnitude < k*A.
    # Unit rank weights obey 2^floor(as/k)*3^(k-1-a) <= A/3 because B<A.
    # Even discarding the entire marker and D1 leaves this denominator lower bound.
    r = 3*prod(_PULSE_PRIMES)
    min_den_bits = s*sum(p-2 for p in _PULSE_PRIMES) - 3*k.bit_length()
    universal_hi = _pct_interval((r-1)*s, r*s, min_den_bits, r*s)[1]
    assert universal_hi < 9999995*10**7
    print("fixed-period one-phase universal cancellation upper bound x 10^12", universal_hi)

    # Rotate each prime-clock support into its shortest cyclic interval L_p.
    # Its nonzero weighted numerator, up to units at G_p, is <= L_p*k*A^L_p.
    # Every signed rank term has a distinct 2-valuation, so this numerator cannot vanish.
    size_cost = (prod(_PULSE_PRIMES)*k**3).bit_length()
    spans = []
    for inverse_residual in (2_000_000,10_000_000):
        threshold = sum(p-1 for p in _PULSE_PRIMES) - Fraction(r,inverse_residual) - Fraction(size_cost,s)
        spans.append(1 + threshold.numerator//threshold.denominator)
    assert spans == [1476,2726]
    print("fixed-period necessary sums of occupied phase spans for 99.99995%, 99.99999%", spans)

    # Also fire genuinely mixed clocks hp. Find attainable amplitudes removing a factor
    # of both Phi_p and Phi_(hp) in each of the three channels simultaneously.
    multipliers = (5, 9, 7)
    extra = (10091, 36469, 85597)
    occupied = {8}
    all_divisors = []
    for p,h,q0,q1,limit in zip(_PULSE_PRIMES,multipliers,core,extra,(266,102,88),strict=True):
        assert marker % h == 0 and gcd(p,marker) == 1
        # F_i is coprime to D_h, hence to D_marker and to the other channels.
        assert (pow(2,s*h,p)-pow(3,k*h,p)) % p
        marks = _find_signed_collision(q0*q1, occupied, limit)
        occupied.update((*marks[0],*marks[1]))
        amplitude = _amplitude(*marks)
        core_factor = _phi_gcd(p,1,amplitude)
        mixed_factor = _phi_gcd(p,h,amplitude)
        common = _short_factor_gcd(p,h,amplitude)
        assert core_factor % q0 == mixed_factor % q1 == 0
        assert common % lcm(core_factor,mixed_factor) == 0
        all_divisors.append(common)
        print("mixed p,h, on/off ranks, gcds Phi_p/Phi_hp/F_i",
              p,h,marks,(core_factor,mixed_factor,common))
    assert _pulse_interval(marker,multipliers,all_divisors,False)[0] > 9999999*10**7


if __name__ == "__main__":
    check_slope_strip()
    attack_one()
    attack_two()
    attack_three()
