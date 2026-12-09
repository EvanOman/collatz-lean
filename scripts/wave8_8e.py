#!/usr/bin/env python3
"""Exact Wave 8E cycle-forcing experiments. Run with python3 -B."""
import sys
from fractions import Fraction
from math import gcd, prod

sys.dont_write_bytecode = True
import wave7_7e as w7


# The last branch_bits of the first 64 reverse edges admit two independent choices each.
def reverse_continuations(start, k, s, fixed=7, branch_bits=12):
    """Count every leaf at depth 64 and survivors of each fixed gap, before joining."""
    floor = w7.w6.FLOOR
    assert start >= floor and start % 2 and start % 3
    offsets = [(k-j+1)*s//k - (k-j)*s//k for j in range(65, 65+fixed)]
    counts = [0]*(fixed+1)
    survivors = []

    def visit(x, gaps):
        if len(gaps) < 64:
            # Independent binary choices at the last branch_bits free ranks.
            # Both choices leave a 3-unit. Each full edge increases x for m >= 2.
            choices = 2 if len(gaps) >= 64-branch_bits else 1
            m = 2
            while choices:
                n = (x << m)-1
                if n % 9 in (3, 6):
                    predecessor = n // 3
                    assert predecessor > x
                    visit(predecessor, gaps+(m,))
                    choices -= 1
                m += 1
            return
        counts[0] += 1
        for j, m in enumerate(offsets, 1):
            n = (x << m)-1
            if n % 3:
                return
            x = n // 3
            if x < floor:
                return
            counts[j] += 1
        survivors.append((gaps+tuple(offsets), x))

    visit(start, ())
    assert counts[0] == 1 << branch_bits
    return offsets, counts, survivors


def reverse_word(gaps):
    depth = sum(gaps)
    remaining = depth
    positions = []
    for gap in gaps:
        remaining -= gap
        positions.append(remaining)
    return depth, list(reversed(positions))


def join_constrained_ray(start, width, replay, k, s, lo, hi, gaps, predecessor):
    """Recompute each accepted word and both valuations using only modular powers."""
    pos = replay[0]
    depth, tail = reverse_word(gaps)
    terminal = w7.screen_endpoint(predecessor, depth)
    assert terminal is not None and terminal[0] == tail and terminal[2] == start
    edits = w7.splice_endpoints(k, s, width, pos, depth, tail)
    subgroup, count, mask, joined = w7.endpoint_middle_join(k, s, edits, False)
    # Recheck the full residual independently at one more digit than each valuation.
    v2, v3, reverse_bits = w7.endpoint_depths(k, s, joined, start, width, len(gaps), depth)
    for prime, power in ((2, v2), (3, v3)):
        modulus = prime**(power+1)
        D = (pow(2, s, modulus)-pow(3, k, modulus)) % modulus
        N = w7.endpoint_numerator(k, s, joined, modulus)
        residual = (D*start-N) % modulus
        assert residual and residual % (modulus//prime) == 0
    excess = sum((1 << max(0, e-i*s//k))-1 for i, e in joined.items())
    assert excess <= k and s-k-2*len(joined) >= 92
    right = max([0] + [e-i*s//k for i, e in joined.items()])
    rational_floor = edited_orbit_floor(k, s, joined, hi)
    assert w7.w6.FLOOR <= start <= 2*k*(1+lo)//(3*lo)
    return {
        "tail_steps": depth, "tail_odds": len(tail), "tail_min": terminal[1],
        "tail_start": predecessor, "tail_mask": hex(sum(1 << e for e in tail)),
        "bucket": subgroup, "hits": count, "mask": mask, "v2": v2, "v3": v3,
        "reverse_bits": reverse_bits, "max_right": right, "rational_floor": rational_floor,
    }


def edited_orbit_floor(k, s, edits, hi):
    """Uniform odd-rotation floor from the actual maximum displacement and base phases."""
    assert gcd(k, s) == 1 and 0 < hi < 1
    bins, precision = 256, 52
    scale = 1 << precision

    # Find a lower 52-bit approximation to 2^(-1/256), then round each
    # multiplication down. This also bounds 2^(-f) on every phase bin.
    rhs = 1 << (precision*bins-1)
    low, high = 0, scale
    while high-low > 1:
        mid = (low+high)//2
        if mid**bins <= rhs:
            low = mid
        else:
            high = mid
    grid = [scale]
    for _ in range(bins):
        grid.append(grid[-1]*low//scale)

    def lower_power(units):
        whole, index = divmod(units, bins)
        return Fraction(grid[index], scale << whole)

    displacement = max([0] + [e*k-i*s for i, e in edits.items()])
    units = (bins*displacement+k-1)//k
    phase_sum = Fraction(0)
    for j in range(bins):
        count = ((j+1)*k+bins-1)//bins - (j*k+bins-1)//bins
        phase_sum += count * lower_power(j+1)
    return lower_power(units)*(phase_sum-len(edits))*(1-hi)//(3*hi)


def beam_starts(cap):
    """Inverse beam from an above-floor phase of a published high-glide seed."""
    floor = w7.w6.FLOOR
    # Phase 220 of 2602714556700227743 (Roosendaal's glide table). Derive
    # the phase via a high dyadic lift. The screen starts only at actual in-range R.
    record, phase = 2602714556700227743, 220
    lift = record + (1 << (phase+71))
    replay = w7.screen_endpoint(lift, phase)
    assert replay is not None
    anchor = replay[2] - (3**len(replay[0]) << 71)
    assert anchor == 63499922241527840277887 and anchor >= floor
    frontier = [anchor]
    starts = []
    for depth in range(1, 311):
        # Exclude 3-multiples, which cannot have another odd predecessor.
        # The even inverse is always admissible. The odd inverse is admissible
        # at residues 2 and 8 mod 9, with residue 5 producing a 3-multiple.
        next_level = [2*x for x in frontier]
        next_level.extend(z for x in frontier if x % 9 in (2, 8)
                          if (z := (2*x-1)//3) >= floor)
        if anchor in next_level:
            raise RuntimeError(("exact above-floor integer return", anchor, depth))
        next_level.sort()
        frontier = next_level[:8192]
        if depth >= 270:
            starts.extend(x for x in frontier if x & 1 and x <= cap)
    return starts


def absolute_rank_counts(starts, depth, odds):
    """All natural incoming tails with exactly these steps/odd gaps; no beam here."""
    from functools import cache

    @cache
    def minimum_steps(r, h):
        # Mod 3^h determines legal paths through h odd inversions, even when
        # the final state is a multiple of 3. Dropping the floor relaxes this bound.
        if not h:
            return 0
        if not r % 3:
            return 10**6
        # For any 3-unit there is a unit-preserving gap <= 4 (check mod 9).
        best = 4*h
        for m in range(1 if r % 3 == 2 else 2, best+1, 2):
            if m+h-1 >= best:
                break
            z = ((r << m)-1)//3
            best = min(best, m + minimum_steps(z % (3**(h-1)), h-1))
        return best

    def count(start):
        visits = accepted = 0

        def visit(x, h, remaining):
            nonlocal visits, accepted
            visits += 1
            if not h:
                accepted += int(remaining == 0)
                return
            look = min(8, h)
            if not x % 3 or minimum_steps(x % (3**look), look) + h-look > remaining:
                return
            for gap in range(1 if x % 3 == 2 else 2, remaining-h+2, 2):
                z = ((x << gap)-1)//3
                if z < w7.w6.FLOOR:
                    continue
                if z == start:
                    raise RuntimeError(("exact above-floor integer return", start, depth-remaining+gap))
                visit(z, h-1, remaining-gap)

        visit(start, odds, depth)
        return visits, accepted

    return [count(start) for start in starts]


def attack1():
    k, s = w7.w6.SIGNATURES[-1]
    l2, u2 = w7.w6.scan_log_bounds(Fraction(1, 3))
    l3, u3 = w7.w6.scan_log_bounds(Fraction(1, 2))
    lo, hi = s*l2-k*u3, s*u2-k*l3
    cap = 2*k*(1+lo)//(3*lo)
    assert cap == 598175459583703669648434071
    assert 0 < lo <= hi < 1 and hi*3*10**25 < 2*k*2037
    starts = beam_starts(cap)
    passing = [x for x in starts if w7.screen_endpoint(x, 1000) is not None]
    # Choose the strongest survivor of a second screen, before constructing any join.
    width = 1034
    finalists = [(x, replay) for x in passing if (replay := w7.screen_endpoint(x, width))]
    assert len(starts) == 15 and len(passing) == 9 and len(finalists) == 1
    start, replay = finalists[0]
    assert start == 265018359932733518646446239
    assert (len(replay[0]), replay[1], replay[2]) == (642, 2951929461439537719034,
                                                        2951929461439537719034)
    depth64 = s - (k-64)*s//k
    exact = absolute_rank_counts(passing, depth64, 64)
    assert depth64 == 102 and all(not c for _, c in exact)
    print("original-cap starts, passing 1000, passing 1034, R", len(starts), len(passing),
          len(finalists), start)
    print("absolute rank-64 target, complete DFS (start, visits, matches)", depth64,
          [(x, *result) for x, result in zip(passing, exact)])

    # The 1000-step screen uses a smaller free family before extending both ends.
    prefix = w7.screen_endpoint(start, 1000)
    assert (len(prefix[0]), prefix[1], prefix[2]) == (
        625, 4404743204817999183359, 392703252108539078879963)
    fixed7, counts7, short = reverse_continuations(start, k, s, fixed=7, branch_bits=12)
    assert counts7 == [4096, 2048, 670, 246, 105, 37, 11, 3]
    print("1000-step reverse gaps and prejoin survivor counts", fixed7, counts7)
    short_results = [join_constrained_ray(start, 1000, prefix, k, s, lo, hi, gaps, z)
                     for gaps, z in short]
    assert [(x["v2"], x["v3"], x["reverse_bits"]) for x in short_results] == [
        (1002, 71, 214), (1002, 71, 220), (1002, 72, 221)]
    assert all(x["rational_floor"] > w7.w6.FLOOR for x in short_results)
    for result in short_results:
        print("1000-step four-prime join", result)

    fixed, counts, survivors = reverse_continuations(start, k, s, fixed=10, branch_bits=16)
    assert counts == [65536,32768,10912,3645,1207,422,154,53,11,4,2]
    print("baseline reverse gaps and prejoin survivor funnel", fixed, counts)
    joined = []
    for gaps, predecessor in survivors:
        result = join_constrained_ray(start, width, replay, k, s, lo, hi, gaps, predecessor)
        assert result["rational_floor"] > w7.w6.FLOOR
        assert (result["v2"], result["v3"]) == (1034, 74)
        result["rank64_distance"] = sum(gaps[:64])
        assert result["reverse_bits"] == result["tail_steps"]
        joined.append(result)
        print("four-prime join", result)
    assert [r["mask"] for r in joined] == [2179013766729066,5994541343263185]
    x, steps = replay[2], width
    while x >= w7.w6.FLOOR:
        x = (3*x+1)//2 if x & 1 else x//2
        steps += 1
        if x == start:
            raise RuntimeError(("exact above-floor integer return", start, steps))
    assert (steps, x) == (1035, 1475964730719768859517)
    print("first floor drop (step, state)", steps, x)
    return joined


def carry_minimum_bound(s, k, d):
    """Greatest m with 2^s m^k <= (3m+d)^k. Monotonicity follows after dividing by m^k."""
    lo, hi = 0, 1
    while (3 * hi + d)**k >= (hi**k << s):
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if (3 * mid + d)**k >= (mid**k << s):
            lo = mid
        else:
            hi = mid
    return lo


def alternating_alignments(orbit, d, allowed):
    """All orientations, with the prescribed first-edge test at the least pair boundary."""
    period = len(orbit)
    assert len(set(orbit)) == period
    total_weight = sum(x & 1 for x in orbit)
    common = gcd(period, total_weight)
    odd_counts = [0]
    for x in orbit * 2:
        odd_counts.append(odd_counts[-1] + (x & 1))
    for r in range(1, common // 2 + 1):
        if common % (2 * r):
            continue
        s, k = period // (2 * r), total_weight // (2 * r)
        if (s, k, d) not in allowed:
            continue
        A, B = 4**s, 9**k
        b, rem = divmod(A - B, d)
        assert b > 0 and rem == 0
        for cut in range(2*s):
            indices = list(range(cut, period + cut, 2*s))
            first = min(indices, key=lambda t: orbit[t % period])
            indices = [t % period for t in range(first, first+period, 2*s)]
            x = orbit[indices[0]]
            digits, carries = [], [0]
            for t in indices:
                if (odd_counts[t+s] - odd_counts[t] != k-1 or
                        odd_counts[t+2*s] - odd_counts[t+s] != k+1):
                    break
                z, y = orbit[t], orbit[(t+2*s) % period]
                digit, rem = divmod(A*y - B*z, d)
                carry, rem_carry = divmod(y - x, d)
                if rem or rem_carry:
                    break
                if not digits and digit - A*carry != b*x:
                    break
                assert A*carry == B*carries[-1] + digit - b*x
                digits.append(digit)
                carries.append(carry)
            else:
                assert carries[-1] == 0 and gcd(x, d) == 1
                if r > 1:
                    assert carries[1] > 0
                yield (s, k, d, x, r, tuple(digits), tuple(carries))


def carry_control_orbit(m, d):
    """Returns a full primitive cycle or an empty list when m cannot be its minimum."""
    assert d > 1 and m > 0 and m & 1
    x, seen, states = m, set(), []
    while x >= m and x not in seen:
        states.append(x)
        seen.add(x)
        x = (3*x + d) // 2 if x & 1 else x // 2
    return (states if x == m else []), len(states)


def alternating_carries():
    """Exhaust the positive reduced 3n+d controls with 2<=s<=256 and d<119."""
    closest, allowed = {}, set()
    signature_count = 0
    for s in range(2, 257):
        for k in range(1, s):
            A, B = 4**s, 9**k
            if B >= A:
                break
            signature_count += 1
            for d in range(1, 119, 2):
                if (A - B) % d:
                    continue
                allowed.add((s, k, d))
                if d not in closest or s * closest[d][1] < k * closest[d][0]:
                    closest[d] = (s, k)
    floor_bound = carry_minimum_bound(*closest[1], 1)
    assert floor_bound == 6724 < 1 << 71
    # Every d=1 signature is excluded by its global minimum before any orbit traversal.
    starts = cycles = longest = largest_bound = 0
    all_starts = all_cycles = all_longest = largest_period = 0
    assert closest.keys() == {d for d in range(1, 119, 2) if d % 3}
    hits = []
    for d, (s, k) in closest.items():
        if d == 1:
            continue
        bound = carry_minimum_bound(s, k, d)
        largest_bound = max(largest_bound, bound)
        assert bound <= 250000
        for m in range(1, 250001, 2):
            if gcd(m, d) != 1:
                continue
            all_starts += 1
            orbit, length = carry_control_orbit(m, d)
            all_longest = max(all_longest, length)
            if m <= bound:
                starts += 1
                longest = max(longest, length)
                cycles += bool(orbit)
            if orbit:
                all_cycles += 1
                largest_period = max(largest_period, len(orbit))
                # Any pair inside such an orbit has 2s <= period. Thus every
                # possible width is tested even in the extended minimum sweep.
                assert len(orbit) <= 512
                hits.extend(alternating_alignments(orbit, d, allowed))
    assert (signature_count, len(allowed), starts, cycles, largest_bound) == (
        20626, 83938, 598645, 102, 208458)
    assert (all_starts, all_cycles, all_longest, largest_period) == (4329827, 102, 240, 106)
    assert len(hits) == 180 and all(row[4] == 1 for row in hits)
    print("All widths with d>1 and global minimum <=250000: minima, cycles, max walk,"
          " max primitive period:", all_starts, all_cycles, all_longest, largest_period)
    print("Alternating 3n+d calibrations: signatures, divisor choices, d=1 minimum cap,"
          " tested coprime minima, primitive cycles, max walk, valid one-pair cuts:",
          signature_count, len(allowed), floor_bound, starts, cycles, longest, len(hits))
    print("One-pair cuts with 18<=s<=28:", sum(18 <= row[0] <= 28 for row in hits))
    # Positive multi-pair controls run the same first-edge and cyclic alignment checks.
    for s, k, d, m, aligned, r in [(30, 15, 427, 67, 781, 2), (45, 23, 16187, 527, 10771, 3)]:
        orbit, _ = carry_control_orbit(m, d)
        hit = next(row for row in alternating_alignments(orbit, d, {(s, k, d)})
                   if row[3] == aligned)
        assert len(set(hit[5])) == r and hit[4] == r
        print("Primitive alternating 3n+d calibration (s,k,d,x,r,digits,carries):", hit)
    return hits


def _pulse_divmod(coefficients, divisor):
    """Integer polynomial long division in ascending degree, with a monic divisor."""
    assert divisor and divisor[-1] == 1
    rem = list(coefficients)
    quotient = [0] * max(0, len(rem) - len(divisor) + 1)
    while len(rem) >= len(divisor):
        at = len(rem) - len(divisor)
        lead = rem.pop()
        if lead:
            quotient[at] = lead
            for i, coefficient in enumerate(divisor[:-1]):
                rem[at+i] -= lead*coefficient
    while rem and rem[-1] == 0:
        rem.pop()
    return quotient, rem


def _pulse_polynomials(primes):
    """Check the symbolic remainders before specializing either coordinate."""
    for p in primes:
        pulse = [0] * (2*p+1)
        pulse[0] = pulse[p] = pulse[2*p] = 1
        h, rem = _pulse_divmod(pulse, [1, 1, 1])
        assert rem == [] and len(h)-1 == 2*(p-1)
        # A distinct rank marked at multiples of three supplies the other clock.
        marker = [int(j % 3 == 0) for j in range(3*p-2)]
        assert _pulse_divmod(pulse, h)[1] == _pulse_divmod(marker, h)[1] == []
        assert _pulse_divmod(pulse, [1]*p)[1] == [3]
        assert _pulse_divmod(marker, [1]*p)[1] == []
        # A true second difference leaves -3 X^p modulo the same H.
        pulse[p] = -2
        assert _pulse_divmod(pulse, h)[1] == [0]*p+[-3]


def _pulse_control(primes, direct_cycle):
    """Bounded algebraic calibration only. No integer 3n+1 candidate is used."""
    a, b = 32, 27
    clocks = (3, *primes)
    amplitude = (27, 18, 12, 8)
    baseline = 11
    closed = Fraction(baseline, a-b)
    replay = Fraction(baseline, a-b)
    for n, u in zip(clocks, amplitude, strict=True):
        closed += Fraction(u*b**(n-1), a**n-b**n)
        width = n if n == 3 else 3*n
        # Exact homogeneous value from the chronological edits at 0,n,2n.
        num = sum(u*a**j*b**(width-1-j) for j in range(0, width, n))
        replay += Fraction(num, a**width-b**width)
    assert replay == closed
    if direct_cycle:
        r = prod(clocks)
        num = 0
        power = 1
        for j in range(r):
            digit = baseline+sum(u for n, u in zip(clocks, amplitude, strict=True) if j % n == 0)
            num = b*num+power*digit
            power *= a
        assert Fraction(num, power-b**r) == closed
    factors = [(a**n-b**n)//(a-b) for n in clocks]
    surviving = prod(factors)
    assert closed.denominator % surviving == 0 and ((a-b)*surviving) % closed.denominator == 0
    for p in primes:
        ap, bp = a**p, b**p
        h, rem = divmod(ap*ap+ap*bp+bp*bp, a*a+a*b+b*b)
        assert rem == 0 and gcd(h, closed.denominator) == 1
    return closed.denominator.bit_length()


def _pulse_parity_calibration():
    """Replay a complete bounded, attainable 3n+d control in chronological order."""
    s, k = 11, 6
    clocks = (3, 7, 11, 13)
    ranks = (1, 2, 3, 4)
    a, b = 2**s, 3**k
    places = [i*s//k for i in range(k)]
    digits = [2**e * 3**(k-1-i) for i, e in enumerate(places)]
    origin = Fraction(sum(digits), a-b)
    for i, period in zip(ranks, clocks, strict=True):
        assert places[i]+1 < places[i+1]
        origin += Fraction(digits[i] * b**(period-1), a**period-b**period)
    x, d = origin.as_integer_ratio()
    assert d > 1
    blocks = prod(clocks)
    m = x
    for j in range(blocks):
        marks = places.copy()
        for i, period in zip(ranks, clocks, strict=True):
            marks[i] += int(j % period == 0)
        for e in range(s):
            assert (x % 2 == 1) == (e in marks)
            x = (3*x+d)//2 if x & 1 else x//2
            m = min(m, x)
            assert (x == origin.numerator) == (j == blocks-1 and e == s-1)
    return blocks*s, d.bit_length(), m.bit_length()


def triple_pulses():
    primes = (1009, 1013, 1019)
    _pulse_polynomials(primes)
    direct_bits = _pulse_control((7, 11, 13), direct_cycle=True)
    short_bits = _pulse_control(primes, direct_cycle=False)
    parity_control = _pulse_parity_calibration()
    k, s = 11571718688839, 18340740190704
    clocks = (3, *primes)
    r = prod(clocks)
    assert gcd(k, s) == 1 and (2**77+1)*3072 <= k*2**46
    assert all((i+1)*s//k - i*s//k == 2 for i in (1, 3, 5, 8))
    assert all(all(n % q for q in range(2, n) if q*q <= n) for n in clocks)
    residues = []
    for t in clocks:
        a, b = pow(2, s, t), pow(3, k, t)
        assert a != b
        assert all(gcd(t, n) == 1 for n in clocks if n != t)
        if t != 3:
            det3 = (a**3-b**3) % t
            assert det3 and all(gcd(3*t, n) == 1 for n in primes if n != t)
            residues.append((t, a, b, det3))
    # For each t, G_t = A^(t-1) sum_{i<t} (B/A)^i, where A=2^s>B=3^k>0.
    # The product divides the reduced denominator, which divides (A-B) prod G_t.
    # The report derives these facts using pairwise gcds and the smooth amplitudes.
    log_d_lo = s*sum(t-1 for t in clocks)
    log_d_hi = log_d_lo + s + r.bit_length()
    raw_lo, raw_hi = (r-1)*s, r*s
    scale = 10**12
    pct_lo = (100*scale*(raw_lo-log_d_hi))//raw_lo
    pct_hi = -(100*scale*(log_d_lo-raw_hi)//raw_hi)
    assert pct_lo > 999998055*10**5  # 99.9998055 percent in units 1e-12
    print("pulse polynomial H remainders zero; prime residues (p,A,B,D3)", residues)
    print("bounded algebraic denominator bits (full small clocks, original short clocks)",
          (direct_bits, short_bits))
    print("attainable 3n+d calibration (primitive steps, denominator bits, minimum bits)",
          parity_control)
    print("primitive period, log2 d outward endpoints, cancellation percent in units 1e-12",
          r*s, (log_d_lo, log_d_hi), (pct_lo, pct_hi))

if __name__ == "__main__":
    attack1()
    alternating_carries()
    triple_pulses()
