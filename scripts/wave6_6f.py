#!/usr/bin/env python3
"""Exact Wave 6F gluing, quotient repair and affine sphere experiments."""


def front_exclusion():
    """Outgoing dyadic obstruction for an overfamily of Wave 5F boundary flags."""
    from itertools import product
    from wave5_5f import _g_arc

    cap = 5296673413428764729312537490
    result = {}
    for m, rises in [(169, (8, 8, 9, 9, 10, 11, 12, 14, 17)),
                     (200, (9, 9, 11, 11, 12, 14, 17))]:
        residues = []
        for flags in product((0, 1), repeat=len(rises)-4):
            boundary = (0,)*5 + flags
            prefix = [(r, 2 + boundary[i+1] - boundary[i]) for i, r in enumerate(rises)]
            a, b, c = _g_arc(prefix)
            # Integrality suffices. Requiring the endpoint to be odd would strengthen this.
            r = -c*pow(a, -1, b) % b
            assert cap <= r < b and (a*r+c) % b == 0
            residues.append(r)
        result[m] = dict(circuits=len(rises), flag_cases=len(residues),
                         least_dyadic_residue=min(residues), minimum_cap=cap)
    return result


def tail_raw_floor(x):
    """Return the first ordinary tick below the floor, stopping at that state."""
    floor = 1 << 71
    y = x
    for tick in range(8193):
        if y < floor:
            return tick, y
        if tick and y == x:
            raise RuntimeError(("fully replayed high-floor integer cycle", x, tick))
        y = 3*y+1 if y % 2 else y//2
    return None


def tail_rises(m, k):
    p, q = {169: (3, 2), 200: (7, 5)}[m]
    weights = [p**i*q**(m-1-i) for i in range(m)]
    total = sum(weights)
    result = []
    taken = prior = 0
    for w in weights:
        taken += w
        now = (k-8*m)*taken//total
        result.append(8+now-prior)
        prior = now
    assert sum(result) == k
    return result


def tail_depth(x, ell, digits=86):
    """Number of passing incoming digits, truncated at digits."""
    rem = (pow(2, ell, 3**digits)*x+1) % (3**digits)
    if rem == 0:
        return digits
    depth = 0
    while rem % 3 == 0:
        rem //= 3
        depth += 1
    return depth


def tail_log_table(digits):
    """Successive generators of the ternary principal-unit filtration."""
    modulus = 3**digits
    rows = []
    power, order = 3, 2
    for _ in range(1, digits):
        step = pow(2, order, modulus)
        unit = ((step-1)//power) % 3
        assert unit in (1, 2)
        rows.append((power, order, unit, (1, step, step*step % modulus)))
        power *= 3
        order *= 3
    return modulus, rows


def tail_lift(x, table):
    """Solve 2^ell*x = -1 by lifting, with all residues reduced exactly."""
    modulus, rows = table
    assert x % 3
    exponent = int(x % 3 == 1)
    residue = (2**exponent*x) % modulus
    for power, order, inverse_unit, steps in rows:
        digit = (((residue+1)//power)*inverse_unit) % 3
        exponent += digit*order
        residue = residue*steps[digit] % modulus
    assert residue == modulus-1
    return exponent


def tail_start_residue(rises, length):
    return tail_start_residue_from_arcs([(k, 2) for k in rises[:length]])


def tail_reference_grid(x, seed_last, seed_penultimate, budget, size, rises):
    """All positive allocations >=2 on the old 58-digit incoming residue grid.

    The penultimate fall preserves its Wave 5F local arriving class. On the
    four-tail grid the antepenultimate fall is 2 mod period, preserving its
    own reference class; the earliest editable fall absorbs the residual.
    These are comparisons with word residues, not second integer witnesses.
    """
    period = 2*3**57
    from collections import Counter
    from math import comb

    joint = Counter()
    counts = Counter()
    witness = None
    for last in range(2+(seed_last-2) % period, budget-2*(size-1)+1, period):
        d0 = tail_depth(x, last)
        assert 58 <= d0 < rises[-1]
        # Two-cut exact linkage would require
        #   2^P 2^k(2^L x+1) + 3^k(1-2^P) = 0 mod 3^(k+h).
        # The first failure is already below k; multiplying by a unit preserves it.
        mod = 3**(d0+1)
        defect = (pow(2, last, mod)*x+1) % mod
        assert defect and defect % (mod//3) == 0
        for pen in range(2+(seed_penultimate-2) % period,
                         budget-last-2*(size-2)+1, period):
            assert pow(2, pen, 3**58) == pow(2, seed_penultimate, 3**58)
            rem = budget-last-pen
            ways = 1 if size == 3 else (rem-4)//period+1
            assert ways > 0
            counts["allocations"] += ways
            assert (pow(2, pen+rises[-1], mod)*defect) % mod
            if pen == seed_penultimate:
                counts["same_penultimate"] += ways
                continue
            diff = abs(pen-seed_penultimate)
            dp = 1
            assert diff % 2 == 0
            while diff % 3 == 0:
                diff //= 3
                dp += 1
            assert pow(2, pen, 3**dp) == pow(2, seed_penultimate, 3**dp)
            assert pow(2, pen, 3**(dp+1)) != pow(2, seed_penultimate, 3**(dp+1))
            joint[min(d0, dp)] += ways
            row = min(d0, dp), d0, dp, last, pen
            if witness is None or row > witness:
                witness = row
    # Independent stars-and-bars count on the 58-digit grid. The first tail
    # absorbs the leftover (<period) and all nonnegative multiples of period.
    slack = budget - (2+(seed_last-2) % period) - (2+(seed_penultimate-2) % period) - 2*(size-2)
    assert counts["allocations"] == comb(slack//period+size-1, size-1)
    assert sum(joint.values()) + counts["same_penultimate"] == counts["allocations"]
    return dict(counts=sorted(counts.items()), changed_penultimate_joint=sorted(joint.items()),
                best_changed=witness, linked_integer_pairs=0)


def tail_closure_cuts(x, last, rises):
    """Exact linked comparison at cut 0 and cut 4, across a short forward arc."""
    from wave5_5f import _g_arc

    a, b, c = _g_arc([(r, 2) for r in rises[:4]])
    y, rem = divmod(a*x+c, b)
    assert not rem and y % 2 and y >= 1 << 71
    d = tail_depth(x, last)
    depth4 = d+sum(rises[:4])
    # Starting after the giant last rise, replace its incoming endpoint by
    # -2^(-last). After the next four circuits the numerator difference is
    # a*(2^last*x+1) exactly. The added digits came from the four rises.
    for h, passes in [(depth4, True), (depth4+1, False)]:
        mod = 3**h
        z = pow(2, last, mod)
        residue = (z*(b*y-c)+a) % mod
        assert (residue == 0) == passes
    return y, d, depth4


def tail_actual_prefix(x, length):
    """Read maximal circuits, checking the floor after every raw step."""
    if x < 1 << 71 or not x % 2:
        return None
    arcs = []
    for _ in range(length):
        rise = fall = 0
        while x % 2:
            x = 3*x+1
            x //= 2
            rise += 1
        while not x % 2:
            x //= 2
            if x < 1 << 71:
                return None
            fall += 1
        arcs.append((rise, fall))
    return arcs


def tail_twin_ramp(length, k0, s0, adjustment, prefix):
    """One side of a two-cut variant, at the fixed total circuit signature."""
    k, s = length*k0, length*s0+adjustment
    count = length-len(prefix)
    weights = [5**i * 2**(count-1-i) for i in range(count)]
    total = sum(weights)
    spare = k-sum(r for r, _ in prefix)-8*count
    arcs = list(prefix)
    seen = old = 0
    for w in weights:
        seen += w
        new = spare*seen//total
        arcs.append((8+new-old, 2))
        old = new
    assert sum(r for r, _ in arcs) == k
    two_budget = s-k-sum(f for _, f in arcs[:-2])
    # Choose any L in [low,high]. All pre-tail slopes then exceed one;
    # the last prefix increases monotonically with L. The origin can
    # be the least valley within this half (up to the next anchor),
    # uniformly in its last fall.
    low = max(2, s-k-(7*(k-arcs[-1][0]))//12)
    high = two_budget-2
    assert low <= high
    pk = pf = 0
    for r, f in arcs[:-2]+[(arcs[-2][0], two_budget-low), (arcs[-1][0], low)]:
        assert 7*pk >= 12*pf
        pk += r
        pf += f
    return arcs, k, s, two_budget, low, high


def tail_deepest_lift(x, table, low, high):
    full = tail_lift(x, table)
    depth, period = len(table[1])+1, 2*(table[0]//3)
    while low+(full-low) % period > high:
        assert depth > 1
        depth -= 1
        period //= 3
    last = low+(full-low) % period
    return depth, last


def tail_twin_test(m, first, stride, cap, upper, k0, s0):
    """Two integer targets, each height-capped, each with its own adjustable arrival.

    The two terminal pairs vary independently while each half keeps its
    step budget. A complete circuit requires both actual transfers as well.
    """
    from wave5_5f import _g_arc

    # New slots lie outside the one-cut search. Fix the first five circuits
    # read from each actual integer. Use a common dyadic class that preserves
    # both traces, even if the x trace is longer.
    y_first = first+8192*stride
    front_y = tail_actual_prefix(y_first, 5)
    front_x = tail_actual_prefix(2*y_first+1, 5)
    assert front_x and front_y
    rx, mx = tail_start_residue_from_arcs(front_x)
    ry, my = tail_start_residue_from_arcs(front_y)
    pair_stride = max(stride, my, mx//2)
    A = tail_twin_ramp(m//2, k0, s0, 1, front_x)
    B = tail_twin_ramp(m-m//2, k0, s0, -1, front_y)
    assert A[1]+B[1] == m*k0 and A[2]+B[2] == m*s0
    # The slopes are (1/2)*exp(-n_A L) > 1/3 and
    # 2*exp(-n_B L) > 1, since exp(-u) >= 1-u. Positivity
    # then forces x < 3y and y < x for any closed orbit.
    assert 3*((1-m//2*upper)) > 2 and 2*(1-(m-m//2)*upper) > 1
    best = None
    checked = clipped = dual_hits = 0
    best_crossings = None
    table = tail_log_table(65)
    period = 2*3**64
    # This period exceeds each half's fall budget. A passing exponent
    # is therefore uniquely determined in the admissible interval.
    assert period > max(A[5], B[5])
    for j in range(131072):
        y = y_first+j*pair_stride
        x = 2*y+1
        assert 1 << 71 <= y < x < cap and y % my == ry and x % mx == rx
        if not (x % 3 and y % 3):
            continue
        checked += 1
        record = None
        la = A[4]+(tail_lift(y, table)-A[4]) % period
        if la <= A[5]:
            lb = B[4]+(tail_lift(x, table)-B[4]) % period
            if lb <= B[5]:
                dual_hits += 1
                dy, dx = tail_depth(y, la), tail_depth(x, lb)
                assert min(dy, dx) >= 65
                # Each representative is unique under the derived common cap.
                assert my*3**dy > 3*cap and mx*3**dx > 3*cap
                record = min(dx, dy), dx+dy, dx, dy, x, y, la, lb
        cx, cy = tail_raw_floor(x), tail_raw_floor(y)
        clipped += int(cx is not None) + int(cy is not None)
        if record is not None and (best is None or record > best):
            best, best_crossings = record, (cx, cy)
    _, _, dx, dy, x, y, la, lb = best
    assert checked in (43690, 43691) and clipped == 2*checked
    assert (dual_hits, dx, dy) == {169: (2, 67, 66), 200: (1, 65, 65)}[m]
    transfers = []
    tails = []
    for arc, last, src, dst in ((A, la, x, y), (B, lb, y, x)):
        word, k, s, budget, low, high = arc
        word = word[:-2]+[(word[-2][0], budget-last), (word[-1][0], last)]
        assert low <= last <= high and sum(r+f for r, f in word) == s
        pk = pf = 0
        for r, f in word:
            assert 7*pk >= 12*pf and r >= 1 and f >= 1
            pk += r
            pf += f
        tails.append((budget-last, last))
        # Full-transfer residue is a separate affine linkage check. Stop
        # upon a nonzero certificate, without materializing 2^s or 3^k.
        for p in (5, 7, 11, 13, 17, 19, 23, 31):
            a, b, c = _g_arc(word, p)
            mismatch = (b*dst-a*src-c) % p
            if mismatch:
                transfers.append((p, mismatch))
                break
        else:
            raise ArithmeticError("Small-prime transfer test was inconclusive.")
    assert transfers == {169: [(5, 1), (5, 1)], 200: [(5, 2), (5, 3)]}[m]
    # A post-search three-tail neighborhood of the four-tail winner.
    # Changing A's two terminal falls by -i-j and i changes its total
    # exponent by -j; B's final fall changes by j. Consequently both
    # slopes are >1/5 and >1/2 respectively, uniformly for |j| <= 1.
    assert 5*(1-(m//2)*upper) > 4 and 2*(1-(m-m//2)*upper) > 1
    assert min(mx*3**dx, my*3**dy) > 5*cap
    neighborhood = []
    for i in (-1, 0, 1):
        for j in (-1, 0, 1):
            pa, qa = tails[0][0]-i-j, la+i
            pb, qb = tails[1][0], lb+j
            assert min(pa, qa, pb, qb) > 0 and pa+qa+pb+qb == sum(map(sum, tails))
            for arc, p, q in ((A, pa, qa), (B, pb, qb)):
                word = arc[0]
                pk = pf = 0
                for r, f in word[:-2]+[(word[-2][0], p), (word[-1][0], q)]:
                    assert 7*pk >= 12*pf
                    pk += r
                    pf += f
            dpair = tail_depth(x, qb), tail_depth(y, qa)
            assert dpair == (dx if j == 0 else 0, dy if i == 0 else 0)
            neighborhood.append((i, j, *dpair))
    return dict(m=m, slots=131072, unit_pairs=checked, floor_hits=clipped, dual_65=dual_hits,
                first_y=y_first, stride=pair_stride,
                x=x, y=y, x_depth=dx, y_depth=dy, x_prefix=front_x, y_prefix=front_y,
                arc_tail_falls=tails, transfer_failures=transfers, first_below=best_crossings,
                three_tail_neighborhood=neighborhood)


def tail_start_residue_from_arcs(arcs):
    from wave5_5f import _g_arc

    a, b, c = _g_arc(arcs)
    return (b-c)*pow(a, -1, 2*b) % (2*b), 2*b


def tail_run():
    from wave5_5f import _g_log_bounds

    k0, s0 = 2438425051595107335801557824, 3864812267597295609689840565
    l2, u2 = _g_log_bounds(2)
    l3, u3 = _g_log_bounds(3)
    lower, upper = s0*l2-k0*u3, s0*u2-k0*l3
    cap = 1//lower+1
    assert 0 < lower < upper and cap == 5296673413428764729312537490
    tables = tail_log_table(80)
    results = []
    for m, seed, seed_last in (
        (169, 38685626227676764676873471, 219887960211551803301356740706),
        (200, 38685626228498017459846655, 272689722141127616182529188322),
    ):
        k, total_falls = m*k0, m*(s0-k0)
        rises = tail_rises(m, k)
        u = m*upper
        odd_floor = (1-u)//(3*u)
        assert 0 < u < 1 and odd_floor > 1 << 82
        two_budget = total_falls-2*(m-2)
        seed_pen = two_budget-seed_last
        assert seed_pen >= 2
        r2, dyadic = tail_start_residue(rises, 4)
        assert seed % dyadic == r2 and 1 << 71 <= seed < cap < dyadic*3**58
        # All pre-tail valleys exceed the starting valley, even allowing a
        # one-place flag displacement. Any remaining potential minimum has
        # a rise requiring a least positive integer above the universal cap.
        prefix = 0
        for i, rise in enumerate(rises):
            if 0 < i <= m-2:
                assert 7*prefix >= 12*(2*i+1)
            if i >= m-3:
                assert rise > cap.bit_length() and 3**12 > 2**19
            prefix += rise
        legacy_all = legacy_strong = 0
        for last in range(2+(seed_last-2) % (2*3**57), two_budget-1, 2*3**57):
            legacy_all += 1
            slope = 7*(k-rises[-1])-12*(total_falls-last+1)
            if slope >= 0 and 12*82+slope >= 12*rises[-1]:
                legacy_strong += 1
        assert (legacy_all, legacy_strong) == {169: (77, 7), 200: (91, 21)}[m]
        grids = {n: tail_reference_grid(seed, seed_last, seed_pen,
                                         two_budget+2*(n-2), n, rises) for n in (3, 4)}

        # Search a new sequence of linked four/five-circuit trials. The
        # compensating falls stay near the end. Require the explicit stronger
        # slope certificate, including at the final large rise.
        v, modulus = tail_start_residue(rises, 5)
        first = v+max(0, (seed-v+modulus-1)//modulus)*modulus
        # Allocate >2 at both early tail positions. The residual penultimate
        # fall absorbs the variable budget left by the final fall.
        low_last = max(2, total_falls+1-(7*(k-rises[-1])+12*(82-rises[-1]))//12)
        high_last = two_budget-6
        # With all other early tail falls set to 3, only the prefix at the
        # very last valley depends on L, monotonically. Check the smallest
        # allowed L; this proves the strong bound throughout the scan.
        for count in (3, 4):
            falls = [2]*m
            falls[-count:-2] = [3]*(count-2)
            falls[-1] = low_last
            falls[-2] = total_falls-low_last-sum(falls[:-2])
            assert min(falls) >= 2 and low_last <= high_last
            pk = pf = 0
            for i, (ki, fi) in enumerate(zip(rises, falls)):
                slope = 7*pk-12*(pf+int(i > 0))
                assert slope >= 0 and 12*82+slope >= 12*ki
                pk += ki
                pf += fi
        from collections import Counter
        distribution = Counter()
        floor_hits = 0
        best = None
        best_crossing = None
        for i in range(8192):
            x = first + i*modulus
            assert 1 << 82 < x < cap
            if x % 3 == 0:
                continue  # A positive integer arrival cannot be 0 modulo 3.
            depth, last = tail_deepest_lift(x, tables, low_last, high_last)
            assert depth == tail_depth(x, last)
            assert modulus*3**depth > cap
            distribution[depth] += 1
            record = depth, x, last
            # The residue measurements above concern local conditions. Gate
            # every integer as soon as its ordinary orbit drops below the floor.
            crossing = tail_raw_floor(x)
            floor_hits += int(crossing is not None)
            if best is None or record > best:
                best, best_crossing = record, crossing
        depth, xbest, last = best
        assert sum(distribution.values()) == floor_hits == 5461
        assert (depth, xbest, last) == {
            169: (70, 38685775015692501557501183, 239165264179970542878163661632),
            200: (68, 38742916479388350846549503, 281747785076041012007821194586),
        }[m]
        allocations = {}
        for count in (3, 4):
            falls = [2]*m
            falls[-count:-2] = [3]*(count-2)
            falls[-1] = last
            falls[-2] = total_falls-last-sum(falls[:-2])
            assert min(falls) >= 2 and sum(falls) == total_falls
            pk = pf = 0
            for i, (ki, fi) in enumerate(zip(rises, falls)):
                slope = 7*pk-12*(pf+int(i > 0))
                assert slope >= 0 and 12*82+slope >= 12*ki
                pk += ki
                pf += fi
            allocations[count] = tuple(falls[-count:])
        results.append(dict(m=m, all_odd_lower=odd_floor, seed=seed, seed_last=seed_last,
                            seed_cut4_y_depth0_depth4=tail_closure_cuts(seed, seed_last, rises),
                            seed_first_below=tail_raw_floor(seed), alternate_cut_excluded=70,
                            legacy_allocations=legacy_all, old_strong_certificates=legacy_strong,
                            reference_grids=grids, seed_search_slots=8192,
                            new_unit_starts=sum(distribution.values()), new_first=first,
                            new_stride=modulus, new_depth_counts=sorted(distribution.items()),
                            new_floor_hits=floor_hits, best_start=xbest, best_depth=depth,
                            best_first_below=best_crossing, best_allocations=allocations,
                            best_cut4_y_depth0_depth4=tail_closure_cuts(xbest, last, rises),
                            twin_ramps=tail_twin_test(m, first, modulus, cap, upper, k0, s0)))
    return results


def repair_mul(f, g):
    """Ascending integer coefficients."""
    out = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            out[i + j] += x * y
    return out


def repair_divmod(f, g):
    from fractions import Fraction

    r = f[:]
    q = [0] * max(0, len(f) - len(g) + 1)
    while r and len(r) >= len(g):
        i = len(r) - len(g)
        q[i] = Fraction(r[-1], g[-1])
        for j, y in enumerate(g):
            r[i + j] -= q[i] * y
        while r and not r[-1]:
            r.pop()
    return q, r


def repair_resultant(f, g):
    """Euclidean resultant over Q. Account for the leading coefficient at every degree drop."""
    m, n = len(f) - 1, len(g) - 1
    if n == 0:
        return g[0] ** m
    _, r = repair_divmod(f, g)
    if not r:
        return 0
    return (-1) ** (m * n) * g[-1] ** (m + 1 - len(r)) * repair_resultant(g, r)


def repair_hom(f, a, b, mod):
    """Degree len(f)-1 homogenization, f evaluated at b/a without division."""
    degree = len(f) - 1
    return sum(c * pow(b, i, mod) * pow(a, degree - i, mod)
               for i, c in enumerate(f)) % mod


def repair_quotients(k, s, mod, even, odd):
    """Return Q=D/F and cR=N/F at the unmarked cut 0, modulo any modulus."""
    a, b = pow(3, k, mod), pow(2, s, mod)
    c = a - pow(2, k, mod)
    z = ((b*b+a*a) * (b**4+a**4)) % mod
    q = sum(pow(b, 2*i, mod) * pow(a, 48-2*i, mod) for i in range(25))
    h8 = sum((1 + (i in even)) * pow(b, i, mod) * pow(a, 7-i, mod) for i in range(8))
    h50 = sum(pow(b, i, mod) * pow(a, 49-i, mod) for i in odd)
    return z * (pow(b, 50, mod) - pow(a, 50, mod)) % mod, c * (q*h8 + z*h50) % mod


def repair_run():
    from itertools import product
    from math import gcd, isqrt
    from wave5_5f import _g_arc, _g_least_period, _g_log_bounds

    k = 2438425051595107335801557824
    s = 3864812267597295609689840565
    even = (2, 4)
    odd = (1, 3, 5, 7, 39)
    flags = [int(i % 8 in even or i % 50 in odd) for i in range(200)]
    word = [(k, s-k + flags[(i+1) % 200] - flags[i]) for i in range(200)]
    assert flags[0] == 0 and _g_least_period(word) == 200
    assert all(x > 0 and y > 0 for x, y in word)
    l2, u2 = _g_log_bounds(2)
    l3, u3 = _g_log_bounds(3)
    low, high = s*l2-k*u3, s*u2-k*l3
    # low/(1+low) < (b-a)/b < high. A cut at any odd input has the
    # first odd summand, x >= 1/(3*(exp(200*L)-1)).
    assert low > 0 and (1 << 93)*low > 1+low and (1 << 92)*high < 1
    assert 1-200*high > (1 << 82)*600*high
    rows = []
    for p in range(5, 20001, 2):
        if any(p % i == 0 for i in range(3, isqrt(p)+1, 2)):
            continue
        q, old = repair_quotients(k, s, p, (2,), (1,))
        if q:
            continue
        q2, new = repair_quotients(k, s, p*p, even, odd)
        assert q2 % (p*p) and q2 % p == 0
        rows.append((p, old, new % p))
    assert [p for p, _, r in rows if not r] == [5, 11, 17, 41, 151, 389, 881]
    assert [r for r in rows if r[-1]] == [(11551, 9678, 4189), (12251, 418, 7890)]
    # Independent direct chronological arc evaluation (also checks the sign and cut).
    for p, _, _ in rows:
        a, b = pow(3, k, p), pow(2, s, p)
        F = 1
        for d in (2, 4):
            F *= sum((-1)**i * pow(a, d*i, p) * pow(b, d*(24-i), p) for i in range(25))
        A, B, N = _g_arc(word, p)
        Q, cR = repair_quotients(k, s, p, even, odd)
        assert ((B-A)-F*Q) % p == (N-F*cR) % p == 0

    # Search the whole one-odd-class-per-residue-mod-10 family. Its universally
    # canceled factors leave three period-25/50 conditions among primes <= 20000.
    trial_primes = (151, 11551, 12251)
    vals = []
    for p in trial_primes:
        t = pow(2, s, p) * pow(pow(3, k, p), -1, p) % p
        vals.append([pow(t, j, p) for j in range(50)])
    counts = [0]*4
    winners = []
    for choice in product(*(range(j, 50, 10) for j in (1, 3, 5, 7, 9))):
        score = sum(sum(row[j] for j in choice) % p == 0 for p, row in zip(trial_primes, vals))
        counts[score] += 1
        if score:
            winners.append(tuple(sorted(choice)))
    assert counts[2:] == [0, 0] and odd in winners
    z = [1, 0, 1, 0, 1, 0, 1]
    q = [int(i % 2 == 0) for i in range(49)]
    Q = repair_mul([-1]+[0]*49+[1], z)
    e = [1 + (i in even) for i in range(8)]
    v = [int(i in odd) for i in range(50)]
    R = [x+y for x, y in zip(repair_mul(e, q), repair_mul(v, z))]
    G = repair_mul([1, 0, 1], [1, 0, 1, 0, 1, 0, 1, 0, 1])
    A, rem = repair_divmod(Q, G)
    B, rem2 = repair_divmod(R, G)
    assert not rem and not rem2 and repair_mul(A, G) == Q and repair_mul(B, G) == R
    # The quotients are monic integer polynomials.
    assert all(x.denominator == 1 for x in A+B) and A[-1] == B[-1] == 1
    A, B = list(map(int, A)), list(map(int, B))
    last_factor = [int(i % 10 == 0) for i in range(41)]
    assert A == repair_mul(repair_mul([-1, 0, 1], [1, 0, 0, 0, 1]), last_factor)
    resultant = abs(repair_resultant(A, B))
    assert resultant == 1846881
    resultant = int(resultant)
    a0, b0 = pow(3, k, resultant), pow(2, s, resultant)
    # A is monic and gcd(a,b)=1, hence gcd(a,A(a,b))=1. Homogenizing
    # the integral resultant Bezout identity bounds the numerical gcd by |Res|.
    h = gcd(resultant, gcd(repair_hom(A, a0, b0, resultant), repair_hom(B, a0, b0, resultant)))
    assert h == 151 and (pow(3, k, h)-pow(2, k, h)) % h != 0
    calibrations = []
    for kc, sc in [(3, 5), (41, 65)]:
        # Small polynomial specializations for decoder calibration only.
        a, b = 3**kc, 2**sc
        d = b**200-a**200
        W = [(kc, sc-kc + flags[(i+1) % 200] - flags[i]) for i in range(200)]
        n = _g_arc(W)[2]
        av = sum(c*b**i*a**(46-i) for i, c in enumerate(A))
        bv = sum(c*b**i*a**(45-i) for i, c in enumerate(B))
        materialized = d // gcd(d, n)
        derived = av // gcd(av, bv*(a-2**kc))
        assert materialized == derived
        calibrations.append((kc, sc, materialized.bit_length(), str(materialized)))
    return dict(residual_prime_rows=rows, tested_residual_primes_up_to=20000,
                balanced_class_scores=counts, resultant=resultant, coefficient_gcd=h,
                denominator_strict_power2_bounds=[45*s-101, 46*s-94],
                polynomial_decoder_calibrations=calibrations)


def repair_cube_optimum():
    """Exhaust all 2^29 even/odd defect masks against each eight-prime subproduct."""
    from collections import defaultdict
    from itertools import combinations
    from math import prod

    k = 2438425051595107335801557824
    s = 3864812267597295609689840565
    primes = (5, 11, 17, 41, 151, 389, 881, 11551, 12251)

    def partial_sums(weights, modulus):
        values = [0]
        for w in weights:
            values.extend([(x+w) % modulus for x in values])
        return values

    def primitive(mask):
        flags = [(mask >> (i//2 % 4 if i%2 == 0 else 4 + i//2 % 25)) & 1
                 for i in range(200)]
        # The maximal proper divisors of 200 are 40 and 100. Periodicity of
        # cyclic first differences implies periodicity of the flags by telescoping.
        return all(any(flags[i] != flags[(i+d)%200] for i in range(200)) for d in (40,100))

    def matches(modulus):
        a, b = pow(3, k, modulus), pow(2, s, modulus)
        c = (a - pow(2, k, modulus)) % modulus
        z = (b*b+a*a)*(b**4+a**4) % modulus
        q = sum(pow(b, 2*i, modulus)*pow(a, 48-2*i, modulus) for i in range(25)) % modulus
        assert (pow(b,50,modulus)-pow(a,50,modulus))*z % modulus == 0
        eight = [c*q*pow(a,7-i,modulus)*pow(b,i,modulus) % modulus for i in range(8)]
        # For a marked origin this additive polynomial is 2^flag(0) * N/F.
        # The multiplier is a unit at every modulus used by this search.
        base = sum(eight) % modulus
        weights = eight[::2] + [c*z*pow(a,49-i,modulus)*pow(b,i,modulus) % modulus
                                for i in range(1,50,2)]
        left = defaultdict(list)
        for mask, value in enumerate(partial_sums(weights[:14], modulus)):
            left[value].append(mask)
        for hi, value in enumerate(partial_sums(weights[14:], modulus)):
            for lo in left.get((-base-value) % modulus, ()):
                yield (hi << 14) | lo

    common = set(matches(prod(primes)))
    assert len(common) == 12 and not any(map(primitive, common))
    for eight_primes in combinations(primes, 8):
        assert set(matches(prod(eight_primes))) == common
    seven = primes[:7]
    witness = sum(1 << (i//2) for i in (2,4)) + sum(1 << (4+i//2) for i in (1,3,5,7,39))
    assert primitive(witness) and witness in matches(prod(seven))
    return dict(primes=primes, masks=2**29, full_hits=len(common),
                hits_per_eight_prime_subset=len(common), primitive_eight_prime_hits=0,
                max_simultaneous_primes=7)


def sphere_decode(weights, target, modulus):
    """Fincke–Pohst on the marker-one translate; its marker costs one squared unit."""
    from math import gcd, isqrt
    import wave5_5f as prior

    t = len(weights)
    if (not t or type(target) is not int or type(modulus) is not int or modulus <= 1
        or any(type(w) is not int for w in weights)):
        raise ValueError("expected weights and a nontrivial modulus")
    pivot = next((j for j,w in enumerate(weights) if gcd(w,modulus)==1),None)
    if pivot is None:
        scale = 1+isqrt(t+1)
        basis = [[2*int(i==j) for j in range(t)] + [scale*(w%modulus)] for i,w in enumerate(weights)]
        basis.append([0]*t+[scale*modulus])
        shift = [-1]*t+[-scale*(target%modulus)]
    else:
        # A unit weight eliminates the slack exactly. Translate the kernel of
        # w dot z modulo M by the particular solution on that pivot coordinate.
        inv = pow(weights[pivot],-1,modulus)
        basis = []
        for i,w in enumerate(weights):
            v = [0]*t
            v[i] = 2
            v[pivot] = 2*modulus if i==pivot else 2*((-w*inv)%modulus)
            basis.append(v)
        shift = [-1]*t
        shift[pivot] += 2*((target*inv)%modulus)
    rows, det, gram, swaps = prior.exact_lll(basis)
    rank = len(rows)
    centers = []
    for j, row in enumerate(rows):
        value = prior._dot(shift, row)
        for h in range(j):
            value = prior._divide(det[h+1]*value - centers[h]*gram[j][h], det[h])
        centers.append(value)

    # Babai centering is a lattice translation. Keep both representatives in sync.
    for j in reversed(range(rank)):
        step = det[j+1]
        coefficient = (step-2*centers[j]) // (2*step)
        if coefficient:
            shift = [a+coefficient*b for a,b in zip(shift, rows[j], strict=True)]
            centers[j] += coefficient*step
            for h in range(j):
                centers[h] += coefficient*gram[j][h]

    # Pack the remaining integer centers in mixed power-of-two lanes. Adding
    # one integer multiple of a packed Gram row updates every earlier center.
    # The projection bound yields a rigorous coefficient bound at each level.
    maxima = [0]*rank
    widths = [0]*rank
    for i in reversed(range(rank)):
        offset_max = abs(centers[i])+sum(maxima[j]*abs(gram[j][i]) for j in range(i+1,rank))
        maxima[i] = (offset_max+isqrt(t*det[i]*det[i+1]))//det[i+1]
        widths[i] = offset_max.bit_length()+2
    shifts, biases, lane_masks, packed_rows, packed = [], [], [], [], 0
    bits = 0
    for i in range(rank):
        shifts.append(bits)
        lane_masks.append((1<<bits)-1)
        bias = 1<<(widths[i]-1)
        biases.append(bias)
        packed += (centers[i]+bias)<<bits
        packed_rows.append(sum(gram[i][h]<<shifts[h] for h in range(i)))
        bits += widths[i]

    z = [0]*rank
    nodes = [0]*rank
    masks = []
    def walk(i, budget, offsets):
        nodes[i] += 1
        # budget = det[i+1] times the remaining squared radius. The next
        # projected cost is (offset + z_i*det[i+1])^2 / (det[i]*det[i+1]).
        step = det[i+1]
        offset = (offsets >> shifts[i])-biases[i]
        available = det[i]*budget
        width = isqrt(available)
        low, high = -((width+offset)//step), (width-offset)//step
        if low>high:
            return
        lower = offsets & lane_masks[i]
        for c in range(low,high+1):
            z[i] = c
            residual = offset+c*step
            remaining = prior._divide(available-residual*residual, step)
            if i:
                next_offsets = lower+c*packed_rows[i]
                walk(i-1,remaining,next_offsets)
            else:
                # Every signed coordinate is odd, so equality is forced in the ball.
                assert remaining == 0
                point = [v+sum(zz*b for zz,b in zip(z,col,strict=True))
                         for v,col in zip(shift,zip(*rows,strict=True),strict=True)]
                if pivot is None:
                    assert point.pop()==0
                assert all(abs(v)==1 for v in point)
                mask = sum((v==1)<<i for i,v in enumerate(point))
                assert (sum(w for i,w in enumerate(weights) if mask>>i&1)-target)%modulus == 0
                masks.append(mask)
    walk(rank-1,t*det[-1],packed)
    assert len(masks)==len(set(masks))
    return sorted(masks), sum(nodes), swaps


def sphere_giant(name, base_k, base_s, multiple, t, primes, period_defects=False):
    from math import gcd, prod
    from random import Random
    import wave5_5e as earlier
    import wave5_5f as prior

    k, s = multiple*base_k, multiple*base_s
    modulus = prod(primes)
    assert len(primes)==len(set(primes)) and all(prior._is_prime_trial(p) for p in primes)
    l2, u2 = prior._g_log_bounds(2)
    l3, u3 = prior._g_log_bounds(3)
    lo, hi = s*l2-k*u3, s*u2-k*l3
    assert 0<lo<hi<1 and k<s<2*k
    # Every rotated odd position has displacement at least j S/K - 2.
    floor = (k*(1-hi))//(12*hi)
    assert floor >= 1<<71
    _, _, base = earlier.scan_christoffel(k,s-k,modulus)
    assert pow(2,s,modulus)==pow(3,k,modulus)
    # Independently move an odd bit into its following even slot. Distinct
    # marked odd indices have non-overlapping neighboring gaps.
    rng = Random(k+s)
    positions = []
    if period_defects:
        # At this 60-fold signature, force two disjoint families of changes
        # with block periods 12 and 20. The other switches are unconstrained.
        assert multiple == 60
        for j,period in ((1,12),(6,20)):
            assert (j+1)*s//k-j*s//k==2
            positions.extend(j+block*base_k for block in range(0,60,period))
        for p in primes:
            ratio = pow(2,base_s,p)*pow(3,-base_k,p)%p
            assert pow(ratio,60,p)==1 and all(pow(ratio,h,p)!=1 for h in (12,20))
    cursor = 1
    while len(positions)<t:
        j = cursor
        if ((j+1)*s//k-j*s//k == 2 and j<k-1
            and all(abs(j-h)>1 for h in positions)):
            positions.append(j)
        cursor = rng.randrange(1,k-1)
    positions.sort()
    weights = [pow(2,j*s//k,modulus)*pow(3,k-1-j,modulus)%modulus for j in positions]
    # A baseline with isolated even bits has S-K circuits. A move removes a
    # circuit precisely when its preceding odd gap was already two.
    drops = [int(j*s//k-(j-1)*s//k==2) for j in positions]
    assert s-k-sum(drops)>=92
    masks,nodes,swaps=sphere_decode(weights,-base,modulus)
    # At the chosen origin e_j <= j*S/K+1, so each numerator summand
    # is at most 2*2^S/3. Also 1/(1-exp(-L)) <= (1+lo)/lo.
    # This bounds THIS cut; no minimum-at-origin assumption enters.
    cap = (2*k*(1+lo))//(3*lo)
    prefix_size = cap.bit_length()+32
    dyadic = 1<<prefix_size
    assert gcd(base_k,base_s)==1
    prefix_checks = []
    for mask in masks:
        edits = {j for i,j in enumerate(positions) if mask>>i&1}
        prefix = {j*s//k+(j in edits) for j in range(prefix_size)}
        a,b,c = 1,1,0
        for i in range(prefix_size):
            a,b,c = earlier.scan_join((a,b,c),(2,3,1) if i in prefix else (2,1,0),dyadic)
        r = -c*pow(b,-1,dyadic)%dyadic
        assert dyadic > cap and r > cap  # each hit in this fixed schedule is excluded
        # Any period repeats the same reduced slope, hence is measured in
        # whole base blocks. Test translation of the *actual* displacement set.
        period = next(h for h in range(1,multiple+1) if multiple%h==0
                      and all((j+h*base_k)%k in edits for j in edits))
        circuits = s-k-sum(v for i,v in enumerate(drops) if mask>>i&1)
        prefix_checks.append((hex(mask),circuits,period,r))
    if period_defects:
        assert any(row[2]==multiple for row in prefix_checks)
    print("giant modular sphere",name,"multiple/K/S/dimension/M/bits",multiple,k,s,t,modulus,modulus.bit_length(),
          "m_range",(s-k-sum(drops),s-k),"floor",floor,"nodes/swaps",nodes,swaps,
          "cap",cap,"prefix_bits",prefix_size,"mask/m/block_period/least_dyadic",prefix_checks,flush=True)
    return masks


def sphere_run():
    """Calibrate in both charts before enumerating at high-floor signatures."""
    import wave5_5f as prior

    for weights, modulus in (([0],5), ([-6,0,6],12), ([2,3,4,6],12), ([-2,1,1,3],7)):
        for target in range(modulus):
            brute = [mask for mask in range(1<<len(weights))
                     if sum(w for i,w in enumerate(weights) if mask>>i&1)%modulus==target]
            decoded,_,_ = sphere_decode(weights,target,modulus)
            assert decoded == brute

    k, s, modulus = 190537, 301994, 15661*714517
    for chart in (169,0):
        pos,_,weights = prior._dispersed_cube(k,s,36,chart)
        weights = [weight % modulus for weight in weights]
        target = -prior._numerator_tree(pos) % modulus
        assert pow(2,s,modulus)==pow(3,k,modulus)
        assert not prior.solve_knapsack(weights,target,modulus)["solutions"]
        independent = sorted(prior._binary_join(weights,target,modulus))
        masks,nodes,swaps = sphere_decode(weights,target,modulus)
        assert len(masks)==6 and masks==independent
        print("decoder calibration only", "circuit" if chart else "parity", "norm2",37,
              "masks",[hex(m) for m in masks],"nodes/swaps",nodes,swaps,flush=True)

    cases = [
        ("index 23",137528045312,217976794617,12,38,(5,7,13,61,67,73,137,157,277,613)),
        ("11.57T",11571718688839,18340740190704,1,32,(23,563,1907,18661)),
        ("11.57T",11571718688839,18340740190704,4,39,(5,23,61,73,563,787,1907,2389,18661)),
        ("index 45",31150961018190238869556,49373105075258054570781,12,40,(5,7,13,61,73,331,349,1129,9343,21817)),
        ("index 53",2438425051595107335801557824,3864812267597295609689840565,12,40,(5,7,13,41,43,73,229,389,457,78553)),
        ("index 53 engineered",2438425051595107335801557824,3864812267597295609689840565,
         60,40,(31,991,1381,1741,24121,71881),True),
    ]
    for row in cases:
        sphere_giant(*row)


def main():
    from argparse import ArgumentParser
    from json import dumps

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("section", nargs="?", default="all", choices=("all", "tails", "repair", "sphere"))
    section = cli.parse_args().section
    if not __debug__:
        raise SystemExit("Run without -O so that the exact cross-checks are enabled.")
    if section in ("all", "tails"):
        print("outgoing prefixes", dumps(front_exclusion()), flush=True)
        for row in tail_run():
            print("tail gluing", dumps(row), flush=True)
    if section in ("all", "repair"):
        print("quotient repair", dumps(repair_run()), flush=True)
        print("primitive cube optimum", dumps(repair_cube_optimum()), flush=True)
    if section in ("all", "sphere"):
        sphere_run()


if __name__ == "__main__":
    main()
