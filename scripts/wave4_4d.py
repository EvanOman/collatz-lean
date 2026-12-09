"""Wave 4D rewrite traces, circuit windows, raw survivor counts and disproof searches."""


def marked_swap_mitm(k, s, factors, switches):
    """Check every marked mechanical word produced by independent disjoint 01-to-10 swaps."""
    from collections import Counter, defaultdict
    from math import gcd, prod

    det = 2**s - 3**k
    modulus = prod(factors)
    assert det > 0 and det % modulus == 0
    bits = bytearray(((i+1)*k//s - i*k//s) for i in range(s))
    sites, changes = [], []
    for j in range(switches):
        t = (2*j+1)*s//(2*switches)
        while bits[t:t+2] != bytes((0,1)):
            t += 1
        assert not sites or sites[-1]+1 < t
        sites.append(t)
        # The odd marker moves from t+1 to t. Exactly k-floor((t+2)k/s)
        # odd symbols follow it and all other individual contributions stay fixed.
        changes.append(-(3**(k-(t+2)*k//s) << t))

    def chunks(word):
        for i in range(0,len(word),256):
            block = word[i:i+256]
            b = 0
            for j,u in enumerate(block):
                if u:
                    b = 3*b + (1 << j)
            yield len(block), 3**sum(block), b

    base, length = 0, 0
    for width, slope, b in chunks(bits):
        base = base*slope + (b << length)
        length += width
    assert length == s

    def half_residues(deltas):
        residues = [0]
        for delta in deltas:
            z = delta % modulus
            residues += [(r+z)%modulus for r in residues]
        return residues

    split = switches//2
    left = half_residues(changes[:split])
    right = half_residues(changes[split:])
    left_at = defaultdict(list)
    for i,r in enumerate(left):
        left_at[r].append(i)
    base_r = base % modulus
    first = factors[0]
    counts = Counter(r%first for r in left)
    first_hits = sum(counts[(-base_r-r)%first] for r in right)
    hits = integer_hits = 0
    best_g, best_mask = 0, None
    for i,r in enumerate(right):
        for j in left_at.get((-base_r-r)%modulus, ()):
            mask = (i << split) | j
            num = base
            test_word = bits.copy()
            for h,t in enumerate(sites):
                if mask >> h & 1:
                    num += changes[h]
                    test_word[t],test_word[t+1] = 1,0
            g = gcd(det,num)
            assert g % modulus == 0
            d, start = det//g, num//g
            x = start
            # For an odd denominator the composed affine congruence modulo 2^width
            # specifies exactly one starting parity cylinder. Check every block.
            for width,slope,b in chunks(test_word):
                y = slope*x + b*d
                assert y % (1 << width) == 0
                x = y >> width
            assert x == start
            hits += 1
            integer_hits += d == 1
            if g > best_g:
                best_g, best_mask = g,mask
    print("mechanical swap MITM", (k,s), "marked words",2**switches,
          "mod",first,"hits",first_hits,"mod",modulus,"hits",hits,"d=1 hits",integer_hits)
    if best_g:
        print("largest finalist gcd, reduced d bits, toggle mask",best_g,(det//best_g).bit_length(),
              hex(best_mask))
    return first_hits,hits,integer_hits


def cycles():
    from math import gcd, isqrt, prod
    from wave2_2d import cycle_mitm
    from wave3_3d import cycle_minimum_cap, minimum_numerator_search

    # Scan the unrestricted integer-cycle problem at every nearest positive
    # determinant in the requested range, including pairs which admit repetitions.
    for k in range(30,51):
        s = (3**k).bit_length()
        cap = cycle_minimum_cap(k,s,1)
        for n in range(1,cap+1,2):
            x, odds = n,0
            for _ in range(s):
                bit = x%2
                odds += bit
                x = (3*x+1 if bit else x)//2
            if x == n and odds == k:
                raise AssertionError(("integer cycle",k,s,n))
    print("unrestricted d=1: no return at the 21 smallest S with 2^S>3^k, k=30..50")

    # Exact global minima of the reduced denominator, allowing every gap.
    for k,s,stop in ((31,50,851),(37,59,1175),(38,61,1033),(39,62,7369),
                     (43,69,21787),(48,77,82367),(49,78,613)):
        det = 2**s - 3**k
        for d in range(1,stop+1):
            if det % d:
                continue
            hits = minimum_numerator_search(k,s,d,block=12)
            assert bool(hits) == (d == stop)
            if hits:
                print("global minimum denominator", (k,s), d, "cycles at d", len(hits),
                      "least numerator", min(p for p,_ in hits))

    # A large minimum, independently attained by a restricted all-rotation MITM.
    # Certify the large prime using the full factorization of p-1 and Lucas's criterion.
    for k,s,small,large,pm1 in (
        (32,51,73,5462734586759,[2,211,12601,1027289]),
    ):
        assert small*large == (1 << s)-3**k and prod(pm1) == large-1
        for p in [small]+pm1:
            assert all(p%a for a in range(2,isqrt(p)+1))
        a = next(a for a in range(2,100) if pow(a,large-1,large) == 1 and
                 all(gcd(pow(a,(large-1)//p,large)-1,large) == 1 for p in pm1))
        for d in (1,small):
            assert not minimum_numerator_search(k,s,d,block=9)
        d = cycle_mitm(k,s,[small,large],binary_gaps=True)
        assert d == large
        print("global minimum denominator",(k,s),d,"Lucas base",a)

    # The shared root and the signed control exercise the ordinary word matcher at d=1.
    assert cycle_mitm(1,2,[]) == 1
    assert cycle_mitm(7,11,[139],3,-1) == 1
    first, both, integers = marked_swap_mitm(190537,301994,[15661,714517],36)
    assert 0 < both <= first and integers == 0


def peaks(height=524288, previous=131072):
    """Maximize the full-prefix moment and the single-seed tilt with integer comparisons."""
    from math import log2

    states = list(range(1, height + 1))
    weights = [1] * height
    # Each winner stores the unscaled tilted mass, H (or seed), m and 3^m.
    overall = (1, 1, 0, 1)
    extension = (previous + 1, previous + 1, 0, 1)
    individual = (1, 1, 0, 1)
    m, threes, entry = 0, 1, None
    while entry is None or m <= entry:
        m += 1
        threes *= 3
        total = row_mass = ext_mass = max_weight = 0
        row_h = ext_h = 1
        all_root = True
        for j, x in enumerate(states):
            if x & 1:
                x = (3*x + 1) // 2
                weights[j] <<= 1
            else:
                x //= 2
            states[j] = x
            if x > 2:
                all_root = False
            w = weights[j]
            h = j + 1
            total += w
            if total * row_h > row_mass * h:
                row_mass, row_h = total, h
            if h > previous and total * ext_h > ext_mass * h:
                ext_mass, ext_h = total, h
            if w > max_weight:
                max_weight, seed = w, h
        def larger(mass, h, incumbent):
            b, bh, bm, bp = incumbent
            return ((mass * bh * bp) << m) > ((b * h * threes) << bm)
        if larger(row_mass, row_h, overall):
            overall = row_mass, row_h, m, threes
        if ext_mass and larger(ext_mass, ext_h, extension):
            extension = ext_mass, ext_h, m, threes
        # The seed index is recorded separately from the unit normalization.
        w, first, wm, wp = individual
        if larger(max_weight, 1, (w, 1, wm, wp)):
            individual = max_weight, seed, m, threes
        if all_root and entry is None:
            entry = m
    for name, (mass, h, m, p) in (("all H", overall), ("new H", extension)):
        print(name, "m,H,mass,R", m, h, mass, (mass << m)/(h*p))
    w, n, m, p = individual
    print("all seeds individual tilt winner n,m,o,tilt", n,m,w.bit_length()-1,(w << m)/p,
          "all in root cycle by",entry,"depth checked",entry+1)
    if height >= 83:
        assert overall[:3] == (42060480512, 83, 45)

    def local_scan(label, seeds):
        winner = None
        latest = max_height = 0
        for n in seeds:
            x, odds, m, p = n, 0, 0, 1
            while True:
                num = 1 << (odds + m)
                if winner is None or num*winner[1] > winner[0]*p:
                    winner = num, p, n, m, odds, x
                max_height = max(max_height,x)
                if x == 1:
                    # Check the other root phase. Further pairs multiply the tilt by 8/9.
                    if (num*4)*winner[1] > winner[0]*(p*3):
                        winner = num*4, p*3, n, m+1, odds+1, 2
                    break
                odd = x & 1
                odds += odd
                x = (3*x + 1 if odd else x) // 2
                m += 1
                p *= 3
            latest = max(latest,m)
        num, den, n, m, odds, x = winner
        print(label, "winner n,m,o,state",n,m,odds,x,"log2(tilt)",log2(num)-log2(den),
              "latest first 1",latest,"max visited",max_height)
    local_scan("63728127 +/- 4096", range(63728127-4096,63728127+4097))
    for k in (24,32,48,64,96,128):
        center = (1 << k) - 1
        local_scan(f"2^{k}-1 +/- 32", range(center-32,center+33))


def raw_offset_step(n, d):
    return 3*n + d if n % 2 else n // 2


def offset_basins(d, cutoffs, marked, stride=16):
    """Classify every start by a replayed raw return and its first visit to 1."""
    from collections import Counter

    cache, cycles_seen = {}, {}
    first_entrant, component_sizes, hits = {}, Counter(), Counter()
    requested = set(cutoffs)
    for n in range(1, max(cutoffs) + 1):
        x, path, index = n, [], {}
        while x not in cache and x not in index:
            if len(path) >= 10000:
                raise RuntimeError(f"raw trajectory unresolved at offset {d}, start {n}")
            index[x] = len(path)
            path.append(x)
            x = raw_offset_step(x, d)
        if x in index:
            cycle = path[index[x]:]
            del path[index[x]:]
            label = min(cycle)
            period = len(cycle)
            cycles_seen[label] = period
            root = cycle.index(1) if 1 in cycle else None
            for i, v in enumerate(cycle):
                distance = (root-i) % period if root is not None else -1
                cache[v] = label, distance
            assert raw_offset_step(cycle[-1], d) == cycle[0]
        label, distance = cache[x]
        for y in reversed(path):
            if y == 1:
                distance = 0
            elif distance >= 0:
                distance += 1
            cache[y] = label, distance
        label, distance = cache[n]
        component_sizes[label] += 1
        hits[distance] += 1
        first_entrant.setdefault(label, n)
        if n in requested:
            horizons = tuple(range(stride, 257, stride))
            survivors = [n] + [sum(v for k, v in hits.items() if k < 0 or k > t)
                                 for t in horizons]
            assert sum(component_sizes.values()) == sum(hits.values()) == n
            if d > 1:
                assert n // d <= hits[-1]
            # A separate raw trace checks every classification through the first cutoff.
            if n == min(cutoffs):
                for a in range(1, n+1):
                    trail, y, hit = set(), a, -1
                    while y not in trail:
                        if y == 1:
                            hit = len(trail)
                        trail.add(y)
                        y = raw_offset_step(y, d)
                    cycle_min = y
                    z = raw_offset_step(y, d)
                    while z != y:
                        cycle_min = min(cycle_min, z)
                        z = raw_offset_step(z, d)
                    assert (cycle_min, hit) == cache[a]
            print("raw", d, "X", n, "S0..S16", survivors, "never", hits[-1],
                  "last hit", max(hits), "marker (min,period,first entrant,count)",
                  [(a, cycles_seen.get(a), first_entrant.get(a), component_sizes[a])
                   for a in marked])
            if n == max(cutoffs):
                print("raw", d, "conditional rates (successive stages)",
                      [round((s-t)/s, 5) if s else None
                       for s,t in zip(survivors, survivors[1:])])
                late = [(j, sum(v for k, v in hits.items() if k < 0 or k > j*stride))
                        for j in (20, 24, 28, 32, 36, 40, 48, 64)]
                print("late stage/count", late)
                if d == 991:
                    q = (survivors[16]/survivors[10])**(1/6)
                    fit_error = max(abs(survivors[10]*q**(j-10)/survivors[j]-1)
                                    for j in range(10,17))
                    print("stages 10..16 geometric retention, max relative error,",
                          "stage 64 extrapolation", q, fit_error, survivors[10]*q**54)
    return cache[1][0]


def basins():
    """Raw visits to the marked point 1, including time zero, on initial intervals."""
    controls = {1: (1,), 5: (19,), 7: (5,), 11: (13,), 13: (211,),
                29: (3811, 7055), 991: (3001, 2689)}
    for d, marked in controls.items():
        root_cycle = offset_basins(d, (1000, 2500, 10000, 100000), marked)
        assert root_cycle == (5 if d == 7 else 1)


def ghosts():
    """Exact start and endpoint caps plus the arriving ternary residue, for each valley."""
    from random import Random
    from wave2_2d import switch_family, switched_word
    from wave3_3b import Orbit

    def rise_sum_endpoint(x, rounds):
        total = 0
        for _ in range(rounds):
            rise = ((x + 1) & -(x + 1)).bit_length() - 1
            total += rise
            peak = 3**rise * ((x + 1) >> rise) - 1
            x = peak // (peak & -peak)
        return total, x

    def least_shape(shape):
        seed, modulus, first_cofactor = 1, 2, 1
        for rise, fall in reversed(shape):
            modulus <<= fall
            first_cofactor = ((seed << fall)+1)*pow(3**rise, -1, modulus) % modulus
            seed = (first_cofactor << rise)-1
            modulus <<= rise
        return seed, modulus, first_cofactor

    for shape in ([(16,1)]*3, [(16,1), (25,1), (39,1)]):
        seed, modulus, d = least_shape(shape)
        x = seed
        for rise, fall in shape:
            assert x+1 == ((x+1) >> rise) << rise and ((x+1) >> rise) % 2
            peak = 3**rise * ((x+1) >> rise) - 1
            x = peak >> fall
            assert x % 2 and peak == x << fall
        print("rise/fall list", shape, "least cofactor, spacing, seed, end",
              d, modulus >> shape[0][0], seed, x)

    base, switches, _ = switch_family(15601, 24727, 29, Random(21))
    gaps = switched_word(base, switches, 0x1db1e3)
    orbit = Orbit(gaps)
    max_b = 12
    ternary = 3**max_b
    inverse = pow(orbit.den, -1, ternary)
    rows = []
    p = orbit.checkpoints[0]
    for i, gap in enumerate(gaps):
        if gaps[i-1] > 1:
            rows.append((i, p // orbit.den, p % ternary * inverse % ternary))
        p = (3*p + orbit.den) >> gap
    assert p == orbit.checkpoints[0] and len(rows) == 6557
    n = len(rows)
    for rounds in (2, 3, 4, 5):
        counts = {b: [0, 0, 0, 0] for b in (1, 3, 5, 7, 9, 10, 11, 12)}
        first_miss = {}
        for j, (phase, cap, arrived) in enumerate(rows):
            end_phase, end_cap, _ = rows[(j+rounds) % n]
            total = (end_phase-phase) % len(gaps)
            # Pull the exact circuit word back from an odd endpoint. Its least
            # residue then admits CRT with the arriving 3-adic class.
            shape = []
            for h in range(rounds):
                i0 = rows[(j+h) % n][0]
                i1 = rows[(j+h+1) % n][0]
                shape.append(((i1-i0) % len(gaps), gaps[i1-1]-1))
            seed, modulus, _ = least_shape(shape)
            for b, counter in counts.items():
                q = 3**b
                residue = arrived % q
                witness = seed + modulus*((residue-seed)*pow(modulus, -1, q) % q)
                if witness <= cap:
                    # Same ordered shape means both affine endpoints are monotone.
                    score, endpoint = rise_sum_endpoint(witness, rounds)
                    assert score == total and endpoint <= end_cap
                    counter[0] += 1
                    continue
                smallest = residue if residue % 2 else residue + q
                size = max(0, 1 + (cap-smallest)//(2*q))
                # For a small complete residue interval, rejection is exhaustive.
                # A bounded unsuccessful scan of a larger interval stays unresolved.
                if size > 8000:
                    # A long first rise can meet a rise-sum cap without following
                    # the ghost shape. Enforce the ternary residue on its cofactor.
                    found = False
                    for first in range(total, 0, -1):
                        d0 = (residue+1)*pow(1 << first, -1, q) % q
                        if not d0 % 2:
                            d0 += q
                        for step in range(64):
                            given = ((d0+2*q*step) << first)-1
                            if given > cap:
                                break
                            score, endpoint = rise_sum_endpoint(given, rounds)
                            if score >= total and endpoint <= end_cap:
                                found = True
                                break
                        if found:
                            break
                    if found:
                        counter[1] += 1
                        continue
                budget = min(size, 8000)
                for h in range(budget):
                    given = smallest + 2*q*h
                    score, endpoint = rise_sum_endpoint(given, rounds)
                    if score >= total and endpoint <= end_cap:
                        counter[1] += 1
                        break
                else:
                    bucket = 2 if budget == size else 3
                    counter[bucket] += 1
                    if bucket == 2:
                        first_miss.setdefault(b, (phase, cap, end_cap, total, residue, size))
        for b, counter in counts.items():
            assert sum(counter) == n
            print("ghost", rounds, b, "shape,sum-only,excluded,unresolved", *counter,
                  "first exclusion", first_miss.get(b))
    # At phase two, separately test outward rounding to powers of two.
    for rounds, b in ((2, 7), (5, 5)):
        j = next(i for i, row in enumerate(rows) if row[0] == 2)
        phase, cap, residue = rows[j]
        end_phase, end_cap, _ = rows[j+rounds]
        for h, e in ((cap, end_cap),
                     ((1 << cap.bit_length())-1, (1 << end_cap.bit_length())-1)):
            q = 3**b
            a = residue % q
            start = a if a % 2 else a+q
            candidates = range(start, h+1, 2*q)
            best = max((score, x, end) for x in candidates
                       for score, end in [rise_sum_endpoint(x, rounds)] if end <= e)
            print("phase", phase, "rounds,b", rounds, b, "start/end caps", h, e,
                  "residue", a, "target", end_phase-phase, "candidates", len(candidates),
                  "max, start, end", best)



    # The largest coordinate in Bennett--Filaseta--Trifonov Theorem 2.1's
    # published finite exception list is 1,771,561. Sweep generously through
    # that entire peak range, so no transcription of individual exceptions
    # is needed for the numerical verification.
    threshold = 1_771_561
    points = 0
    for seed in range(1, threshold+1, 2):
        first = ((seed+1) & -(seed+1)).bit_length()-1
        peak_plus = 3**first*((seed+1) >> first)
        fall = ((peak_plus-1) & -(peak_plus-1)).bit_length()-1
        if peak_plus > threshold or fall > 6:
            continue
        _, end = rise_sum_endpoint(seed, 2)
        assert (end+1)**4 <= (seed+1)**9
        points += 1
    assert points == 435968
    print("nine-fourths finite check, peak+1 ceiling", threshold,
          "first falls 1..6, eligible integer starts", points)

    # A second ghost keeps every rise short and clears all the local caps.
    # Four identical chronological blocks consist of (1,2)^a then 2^(b-a).
    # Exchange only the first two gaps in the full word.
    from fractions import Fraction

    def log_interval(n):
        u = Fraction(n-1, n+1)
        term = u
        partial = Fraction(0)
        for j in range(100):
            partial += 2*term/(2*j+1)
            term *= u*u
        return partial, partial + 2*term/(201*(1-u*u))

    k0, s0 = 31150961018190238869556, 49373105075258054570781
    a, b = 2*k0-s0, s0-k0
    k, s = 4*k0, 4*s0
    assert 2 < a < b and a+b == k0 and a+2*b == s0
    # All repeated-block offsets have a common factor (a geometric sum).
    g, h = pow(3, k0, 5), pow(2, s0, 5)
    assert sum(g**(3-i)*h**i for i in range(4)) % 5 == 0
    assert (pow(2, s, 5)-pow(3, k, 5)) % 5 == 0
    assert 2*pow(3, k-2, 5) % 5 != 0
    l2, u2 = log_interval(2)
    l3, u3 = log_interval(3)
    lo, hi = s*l2-k*u3, s*u2-k*l3
    assert 0 < lo <= hi < 1
    # Each rotated odd numerator contains a 3^(k-1) summand. The
    # determinant/3^k = exp(tau)-1 < hi/(1-hi).
    floor = (1-hi)//(3*hi)
    assert floor > 2**77
    for rounds, depth in ((5, 29), (8, 18)):
        bound = 2**(rounds+1)*3**(3*rounds+depth)
        assert bound < 2**77
        print("bounded-rise ghost", (k,s), "odd phase floor", floor,
              "rounds, ternary depth", rounds, depth, "integer endpoint+1 upper", bound)
        # There is a single rise of length 3 in the entire cyclic word.
        # Every subwindow of at most 8 circuits has product of height
        # multipliers between (3/4)^8 and (3/2)(9/8)^8.
        period_cap = 2**(3*rounds+2) * 3**depth
        assert period_cap < 2**64 and 3*9**8 < 8 * 8**8
        lower_floor = 2**71
        assert 11*lower_floor*3**8 > (lower_floor+1)*4**8
        assert 4*(11*lower_floor + period_cap + 8) < 2**77
        print("CRT period upper", period_cap, "comparison valleys in [2^71,2^77)")


def rewrites():
    """Record each local rule on a canonical numeral replay of the three controls."""
    from collections import Counter
    from wave2_2c import binary_suffix, canonical_cycle, digit_rules, digit_value, local_rewrites

    for a, b, n, expected_f2 in ((3, -1, 17, 3), (5, 1, 13, 1), (5, 1, 17, 0)):
        rules = digit_rules(a, b)
        trace = canonical_cycle(a, b, n, rules)
        word = binary_suffix(n)
        counts = Counter()
        for value in trace["values"][1:]:
            rule, word = next((r, w) for r, w in local_rewrites(word, rules) if r.kind == "right")
            counts[rule.label] += 1
            while any(ch not in "ft" for ch in word):
                rule, word = next((r, w) for r, w in local_rewrites(word, rules)
                                  if r.kind != "right")
                counts[rule.label] += 1
                assert digit_value(a, word) == value
            assert word == binary_suffix(value)
        assert word == binary_suffix(n) and sum(counts.values()) == trace["local_steps"]
        assert counts["f2->1f"] == expected_f2
        print(a, b, n, "shortcut orbit", trace["values"], "rule counts", dict(sorted(counts.items())))


def main():
    import argparse

    modes = {"rewrites": rewrites, "ghosts": ghosts, "basins": basins, "cycles": cycles,
             "peaks": peaks}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("experiment", nargs="?", choices=["all", *modes], default="all")
    mode = parser.parse_args().experiment
    for name, experiment in modes.items():
        if mode in ("all", name):
            experiment()


if __name__ == "__main__":
    main()
