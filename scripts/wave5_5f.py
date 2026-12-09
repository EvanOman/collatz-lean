#!/usr/bin/env python3
"""Wave 5F cycle forcing. Run with python3 -B scripts/wave5_5f.py."""

from math import gcd, isqrt
from random import Random


def _sample(rng, population, count):
    """Sample without replacement using integer draws and an integer pool-size rule."""
    n = len(population)
    if not 0 <= count <= n:
        raise ValueError("invalid sample size")
    pool_limit = 21
    if count > 5:
        power = 1
        while power < 3*count:
            power *= 4
        pool_limit += power
    result = []
    if n <= pool_limit:
        pool = list(population)
        for remaining in range(n, n-count, -1):
            j = rng.randrange(remaining)
            result.append(pool[j])
            pool[j] = pool[remaining-1]
    else:
        used = set()
        while len(result) < count:
            j = rng.randrange(n)
            if j not in used:
                used.add(j)
                result.append(population[j])
    return result


# Fraction-free lattice reduction and calibration.


def _divide(a, b):
    q, r = divmod(a, b)
    if r:
        raise ArithmeticError("inexact division in a fraction-free identity")
    return q


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def _gram_data(rows):
    """Prefix Gram determinants D[j] and L[i,j] = D[j+1] * mu[i,j]."""
    rank = len(rows)
    D = [1]
    L = [[0] * rank for _ in rows]
    for i in range(rank):
        for j in range(i + 1):
            value = _dot(rows[i], rows[j])
            for h in range(j):
                value = _divide(D[h+1] * value - L[i][h] * L[j][h], D[h])
            if i == j:
                if value <= 0:
                    raise ValueError("basis must have independent rows")
                D.append(value)
            else:
                L[i][j] = value
    return D, L


def _lovasz(D, L, k):
    return 4 * (D[k-1] * D[k+1] + L[k][k-1]**2) >= 3 * D[k]**2


def exact_lll(basis):
    """Full size reduction, delta=3/4. All de Weger updates use integer minors."""
    if not basis or not basis[0] or any(type(x) is not int for row in basis for x in row):
        raise ValueError("expected an integer row basis")
    rows = [list(row) for row in basis]
    rank = len(rows)
    transform = [[int(i == j) for j in range(rank)] for i in range(rank)]
    D, L = _gram_data(rows)
    initial_volume_squared = D[-1]
    k, swaps = 1, 0
    while k < rank:
        for j in reversed(range(k)):
            if 2 * abs(L[k][j]) <= D[j+1]:
                continue
            q = (2 * L[k][j] + D[j+1]) // (2 * D[j+1])
            for matrix in (rows, transform):
                matrix[k] = [a - q*b for a, b in zip(matrix[k], matrix[j], strict=True)]
            L[k][j] -= q * D[j+1]
            for h in range(j):
                L[k][h] -= q * L[j][h]
        if _lovasz(D, L, k):
            k += 1
            continue
        for matrix in (rows, transform):
            matrix[k], matrix[k-1] = matrix[k-1], matrix[k]
        L[k][:k-1], L[k-1][:k-1] = L[k-1][:k-1], L[k][:k-1]
        a, b, c, cross = D[k-1], D[k], D[k+1], L[k][k-1]
        D[k] = _divide(a*c + cross**2, b)
        for i in range(k + 1, rank):
            left, right = L[i][k-1], L[i][k]
            L[i][k-1] = _divide(cross*left + a*right, b)
            L[i][k] = _divide(c*left - cross*right, b)
        swaps += 1
        k = max(1, k - 1)

    # Independently reconstruct the actual reduced rows and their entire Gram data.
    # R = U B with integral U and equal nonzero squared covolumes gives det(U)=±1.
    columns = list(zip(*basis, strict=True))
    assert rows == [[_dot(u, col) for col in columns] for u in transform]
    assert (D, L) == _gram_data(rows) and D[-1] == initial_volume_squared
    assert all(2 * abs(L[i][j]) <= D[j+1] for i in range(rank) for j in range(i))
    assert all(_lovasz(D, L, i) for i in range(1, rank))
    return rows, D, L, swaps


def _successive_minima2(rows, D, L):
    """Exact first two independent squared minima, using projected ball enumeration."""
    n = len(rows)
    first = D[1]
    # Any competitor independent of row zero must have a nonzero higher coefficient.
    # For each such suffix it suffices to visit a nearest choice at level zero.
    competitor = min(_dot(r, r) for r in rows[1:])
    z = [0] * n

    def ball(radius, nearest_only):
        def walk(i, budget):
            offset = sum(z[j] * L[j][i] for j in range(i + 1, n))
            width = isqrt(D[i] * budget)
            low = -((width + offset) // D[i+1])
            high = (width - offset) // D[i+1]
            if i == 0 and nearest_only:
                if not any(z[1:]):
                    return
                best = (D[1] - 2 * offset) // (2 * D[1])
                if not low <= best <= high:
                    return
                low = high = best
            for value in range(low, high + 1):
                z[i] = value
                residual = offset + value * D[i+1]
                # budget = (radius - squared norm of projected suffix) * D[i+1].
                remaining = _divide(D[i]*budget - residual**2, D[i+1])
                if i:
                    yield from walk(i - 1, remaining)
                elif any(z):
                    yield radius - remaining, tuple(z)
        yield from walk(n - 1, radius * D[n])

    if first <= competitor:
        minimum, witness = min(ball(competitor, True))
        if first <= minimum:
            return first, minimum
        # A shorter vector was found. Row zero now bounds the second minimum.
        radius = first
    else:
        # Two distinct basis rows already give a bound for both minima.
        # This avoids enumerating to a much longer first row in high dimension.
        radius = sorted(_dot(r, r) for r in rows)[1]
    first_norm, second_norm, best = radius + 1, radius + 1, None
    for norm, vec in ball(radius, False):
        independent = best is not None and any(
            best[pivot]*b != vec[pivot]*a for a, b in zip(best, vec))
        if norm < first_norm:
            if independent:
                second_norm = first_norm
            first_norm, best = norm, vec
            pivot = next(i for i, a in enumerate(best) if a)
        elif independent:
            second_norm = min(second_norm, norm)
    assert first_norm <= second_norm <= radius
    return first_norm, second_norm


def solve_knapsack(weights, target, modulus, *, certify_gap=False):
    """Decode signed centered binary vectors among reduced rows of an affine embedding."""
    if type(modulus) is not int or modulus <= 1 or not weights:
        raise ValueError("expected positive dimension and modulus > 1")
    t = len(weights)
    scale = isqrt(t + 1) + 1  # A nonzero residue costs more than the planted length.
    basis = [[2 * int(i == j) for j in range(t)] + [0, scale * (w % modulus)]
             for i, w in enumerate(weights)]
    basis += [[-1] * t + [1, -scale * (target % modulus)], [0] * (t+1) + [scale * modulus]]
    rows, D, L, swaps = exact_lll(basis)
    solutions = set()
    for row in rows:
        sign, residue = row[-2:]
        if abs(sign) != 1 or residue or any(abs(c) != 1 for c in row[:-2]):
            continue
        bits = tuple((1 + sign*c) // 2 for c in row[:-2])
        assert (_dot(weights, bits) - target) % modulus == 0
        solutions.add(bits)
    return {"solutions": sorted(solutions), "norms2": sorted(_dot(r, r) for r in rows),
            "successive_minima2": _successive_minima2(rows, D, L) if certify_gap else None,
            "swaps": swaps}


def word_numerator(positions):
    """Odd-step positions on the shortcut clock, in chronological order."""
    value = 0
    for position in positions:
        value = 3*value + (1 << position)
    return value


def verify_word(positions, S, d=1):
    """Return an odd integral start only after replay of every raw step, all >1."""
    positions = tuple(positions)
    if (not positions or positions[0] != 0 or positions[-1] >= S or d % 2 == 0 or
            any(a >= b for a, b in zip(positions, positions[1:]))):
        return None
    D = (1 << S) - 3**len(positions)
    N = d * word_numerator(positions)
    if D == 0 or (d == 1 and D <= 0) or N % D:
        return None
    start = N // D
    if start <= 1 or start % 2 != 1:
        return None
    x = start
    odd = set(positions)
    for i in range(S):
        if (x % 2 == 1) != (i in odd):
            return None
        if x & 1:
            x = 3*x + d
            if x <= 1 or x & 1:
                return None
        x //= 2
        if x <= 1:
            return None
    return start if x == start else None


def _masked_control(d, start, period):
    """Invert eight independently obscured letters of a repeated known shortcut orbit."""
    S = period * ((256 + period - 1) // period)
    x, positions = start, []
    for i in range(S):
        if x & 1:
            positions.append(i)
            x = (3*x + d) // 2
        else:
            x //= 2
    assert x == start
    K = len(positions)
    movable = [j for j, p in enumerate(positions[:-1]) if p and positions[j+1] >= p+2]
    Random(125).shuffle(movable)
    chosen = sorted(movable[:8])
    hidden = (1, 0, 1, 0, 0, 1, 1, 0)
    assert len(chosen) == len(hidden)
    base, weights = positions.copy(), []
    for j, mask in zip(chosen, hidden):
        base[j] += mask
        direction = 1 - 2*mask
        weights.append(direction * d * 3**(K-1-j) * (1 << positions[j]))
    D = (1 << S) - 3**K
    target = -d * word_numerator(base)
    assert target % D and verify_word(base, S, d) is None
    result = solve_knapsack(weights, target, abs(D), certify_gap=True)
    assert hidden in result["solutions"]
    for solution in result["solutions"]:
        rebuilt = base.copy()
        for bit, mask, j in zip(solution, hidden, chosen):
            rebuilt[j] += bit * (1 - 2*mask)
        recovered = verify_word(rebuilt, S, d)
        assert recovered is not None
        if solution == hidden:
            assert rebuilt == positions and recovered == start
    return {"d": d, "start": start, "K": K, "S": S, "D_bits": abs(D).bit_length(),
            "M": abs(D), "t": len(weights), "gap2": result["successive_minima2"],
            "solutions": result["solutions"], "swaps": result["swaps"]}


def calibration():
    """All controls use the same LLL, decoder and exact checks as the target."""
    if not __debug__:
        raise RuntimeError("Run without -O so that all certificate checks are active.")
    records = []
    q = (1 << 255) + 1
    for d, start, period in ((-1, 17, 11), (5, 19, 5), (13, 211, 8),
                             (29, 3811, 65), (13*q, 211*q, 8)):
        row = _masked_control(d, start, period)
        records.append(row)
        print("control d/start/K/S/|D| bits/minima²/exact decoded count",
              d, start, row["K"], row["S"], row["D_bits"], row["gap2"],
              len(row["solutions"]), flush=True)
    # Blind solve: the decoder sees weights, target and modulus only. These
    # synthetic instances are recovery controls; they say nothing about Collatz.
    for bits in (200, 500, 50_000):
        modulus = (1 << bits) - 27
        if bits == 50_000:
            base = 1 << 16_667
            weights, planted = [3, base+1, base*base-1], (1, 0, 1)
        else:
            rng = Random(5_500_000 + bits)
            weights = [rng.randrange(1, modulus) for _ in range(10)]
            planted = tuple(rng.randrange(2) for _ in weights)
        target = _dot(weights, planted) % modulus
        result = solve_knapsack(weights, target, modulus, certify_gap=True)
        assert planted in result["solutions"]
        row = {"M": modulus, "t": len(weights), "gap2": result["successive_minima2"],
               "planted": planted, "solutions": result["solutions"]}
        records.append(row)
        print("planted modulus bits/t/solution/minima²",
              bits, len(weights), planted, row["gap2"], flush=True)
    return records


def big_lattice_experiments():
    """LLL on the unique small-weight lift modulo D and its largest proper divisor."""
    rows = []
    t, prefix_runs = 4, 199
    # The fixed prefix is (1100)^199; positions 1,5,9,13 can each move right.
    # odd indices 1,3,5,7 give the common factor 2*3^(K-8).
    weights = [3**(6-2*j) * (1 << (4*j)) for j in range(t)]
    for K, S, least in ((15_601, 24_727, 5), (47_468, 75_235, 7),
                        (190_537, 301_994, 15_661)):
        D = (1 << S) - 3**K
        assert D > 0 and D % least == 0 and all(D % i for i in range(2, least))
        prefix_C = 5 * _divide(16**prefix_runs - 9**prefix_runs, 7)
        last_rise = K - 2*prefix_runs
        assert S-K-2*prefix_runs > 0 and last_rise > 0
        power3 = 3**last_rise
        base = power3*prefix_C + ((power3 - (1 << last_rise)) << (4*prefix_runs))
        unit = 2 * 3**(K-8)
        for divisor in (least, 1):
            M = D // divisor
            R = (-base * pow(unit, -1, M)) % M
            assert sum(weights) < M and (R*unit + base) % M == 0
            # For binary vectors the weighted sum is in [0,M), so a congruence
            # is equivalent to this one equality. No modular-quotient row is needed.
            scale = isqrt(t + 1) + 1
            basis = [[2*int(i == j) for j in range(t)] + [0, scale*w]
                     for i, w in enumerate(weights)]
            basis.append([-1]*t + [1, -scale*R])
            reduced, det, mu, swaps = exact_lll(basis)
            minima = _successive_minima2(reduced, det, mu)
            sols = []
            for v in reduced:
                if abs(v[-2]) == 1 and v[-1] == 0 and all(abs(a) == 1 for a in v[:-2]):
                    bits = tuple((1+a*v[-2])//2 for a in v[:-2])
                    assert _dot(bits, weights) == R
                    sols.append(bits)
            # Separate, complete certificate for this cube, stronger than LLL failure.
            brute = [i for i in range(1 << t)
                     if sum(w for j, w in enumerate(weights) if i & (1 << j)) == R]
            assert R > sum(weights) and not brute and not sols
            row = {"K": K, "S": S, "D_over_M": divisor, "M_bits": M.bit_length(),
                   "R_bits": R.bit_length(), "t": t, "weight_sum": sum(weights),
                   "minima2": minima, "swaps": swaps, "matches": len(brute)}
            rows.append(row)
            print("local equality lattice", row, flush=True)
    return rows


def binary_sparse_gap36(weights, target, modulus, masks):
    """Exact minima for the 36-letter embedding when two different masks exist."""
    if len(weights) != 36 or len(set(masks)) < 2:
        raise ValueError("expected 36 switches and two distinct binary solutions")
    for mask in masks:
        assert 0 <= mask < 1 << 36
        assert (sum(w for j,w in enumerate(weights) if (mask>>j)&1) - target) % modulus == 0
    # Distinct centered masks with marker +1 give independent vectors of norm² 37.
    # Below 37 the residual must vanish (scale 7) and the marker must be even
    # (otherwise all 37 coordinates are odd). With marker 2h the vector is
    # (2y,2h,0), where sum(y_i w_i) + h(sum(w_i)-2 target) = 0 modulo M.
    a = [w % modulus for w in [*weights, sum(weights) - 2*target]]
    n = len(a)

    def shapes(s):
        if not s:
            yield ()
        for mag in range(1, isqrt(s) + 1):
            for suffix in shapes(s - mag*mag):
                yield (mag,) + suffix

    def terms(start, stop, shape):
        """Ascending supports, both coefficient signs. Pack coefficients in radix 8."""
        if not shape:
            yield 0, 0
            return
        mag = shape[0]
        for j in range(start, stop-len(shape)+1):
            weight, digit = mag*a[j], mag << (3*j)
            for v, code in terms(j+1, stop, shape[1:]):
                yield v + weight, code + digit
                yield v - weight, code - digit

    def matches(shape):
        cut = len(shape)//2
        left, right = shape[:cut], shape[cut:]
        bank = {} if left else {0: 0}
        # p is the least coordinate in the right support. Grow the left bank as p advances.
        for p in range(cut, n-len(right)+1):
            if left:
                mag, j = left[-1], p-1
                for v, code in terms(0, j, left[:-1]):
                    for sign in (-1, 1):
                        key = (v + sign*mag*a[j]) % modulus
                        entry = code + ((sign*mag) << (3*j))
                        old = bank.get(key)
                        if old is None:
                            bank[key] = entry
                        elif isinstance(old, int):
                            bank[key] = (old, entry)
                        # Two distinct left codes with the same nonempty right
                        # code give independent vectors, sufficient for lambda_2.
            # Reversal of all signs lets us fix the first right coefficient positive.
            mag = right[0]
            for v, code in terms(p+1, n, right[1:]):
                left_code = bank.get((-v - mag*a[p]) % modulus)
                if left_code is not None:
                    extra = code + (mag << (3*p))
                    if isinstance(left_code, int):
                        yield left_code + extra
                    else:
                        for part in left_code:
                            yield part + extra

    first, direction = 37, None
    for s in range(1, 10):
        for shape in shapes(s):
            for code in matches(shape):
                vector = []
                for _ in a:
                    digit = (code+3) % 8 - 3
                    vector.append(digit)
                    code = (code-digit)//8
                assert code == 0 and _dot(a, vector) % modulus == 0 and _dot(vector,vector) == s
                common = gcd(*vector) * (1 if next(x for x in vector if x) > 0 else -1)
                ray = tuple(x//common for x in vector)
                if direction is None:
                    first, direction = 4*s, ray
                elif ray != direction:
                    return first, 4*s
    return first, 37


# End of fraction-free lattice reduction and calibration.


# Dispersed swap and fixed-circuit lattice trials.
def _numerator_tree(pos):
    """Compose affine chunks on their own local clock, then restore the origin."""
    def part(lo, hi):
        if hi - lo <= 48:
            return word_numerator(p - pos[lo] for p in pos[lo:hi])
        mid = (lo + hi) // 2
        return 3**(hi-mid) * part(lo, mid) + (part(mid, hi) << (pos[mid]-pos[lo]))
    return part(0, len(pos)) << pos[0]


def _dispersed_cube(k, s, t, circuits):
    """Return base positions and disjoint odd-index intervals each shifted right by one."""
    rng = Random(10007*k + (circuits or 0))
    if not circuits:
        pos = [j*s//k for j in range(k)]
        choices = [(j, j+1) for j in range(1,k) if pos[j]+1 < (pos[j+1] if j+1 < k else s)]
    else:
        pos, choices = [], []
        clock = 0
        for i in range(circuits):
            rise = (i+1)*k//circuits - i*k//circuits
            fall = (i+1)*(s-k)//circuits - i*(s-k)//circuits
            assert rise >= 1 and fall >= 1
            start = len(pos)
            pos.extend(range(clock, clock+rise))
            clock += rise + fall
            # Shift this rise. Its predecessor gains a fall, its own fall loses one.
            if i % 2 and fall >= 2:
                choices.append((start, start+rise))
        assert clock == s
    moves = _sample(rng, choices, t)
    weights = [(3**(end-start) - (1 << (end-start))) * 3**(k-end) << pos[start]
               for start, end in moves]
    return pos, moves, weights


def _shift_positions(pos, moves, mask):
    shifted = pos.copy()
    for bit, (lo, hi) in enumerate(moves):
        if mask >> bit & 1:
            for j in range(lo, hi):
                shifted[j] += 1
    return shifted


def _half_residues(weights, modulus):
    rows = [0]
    for w in weights:
        w %= modulus
        rows += [(a+w) % modulus for a in rows]
    return rows


def _binary_join(weights, target, modulus):
    """Retain every marked word, including multiple left masks in a residue bin."""
    cut = len(weights)//2
    target %= modulus
    bins = {}
    for i, key in enumerate(_half_residues(weights[:cut], modulus)):
        bins.setdefault(key, []).append(i)
    hits = []
    for j, value in enumerate(_half_residues(weights[cut:], modulus)):
        hits.extend(left | (j << cut) for left in bins.get((target-value) % modulus, ()))
    return hits


def density_millis(t, modulus):
    """Floor of 1000 t / log_2 M from exact power comparisons."""
    limit = 1 << (1000*t)
    lo, hi = 0, 1000*t//(modulus.bit_length()-1) + 1
    while hi - lo > 1:
        mid = (hi+lo)//2
        if pow(modulus, mid) <= limit:
            lo = mid
        else:
            hi = mid
    return lo


def _is_prime_trial(p):
    return p >= 2 and all(p % d for d in range(2,isqrt(p)+1))


def _check_factors_94():
    """Recursive Lucas certificates for the complete factorization at (94,149)."""
    from math import prod
    factors = (7, 7, 7, 30809, 1765553, 1009273943, 353617911534038093791)
    splits = {353617911534038093791: (2,3,5,883,7621,1751621773151),
              1751621773151: (2,5,5,32423,1080481)}
    def prime(n):
        if n not in splits:
            return _is_prime_trial(n)
        qs = splits[n]
        return (prod(qs) == n-1 and all(prime(q) for q in set(qs)) and
                any(pow(a,n-1,n) == 1 and all(gcd(pow(a,(n-1)//q,n)-1,n)==1
                                                for q in set(qs)) for a in range(2,512)))
    assert prod(factors) == (1<<149)-3**94 and all(prime(p) for p in set(factors))
    return factors[-1]


def dispersed_experiments():
    from math import comb, prod
    if not __debug__:
        raise RuntimeError("Certificate checks require normal Python execution.")
    largest = _check_factors_94()
    factors58 = (7, 541, 643, 39409, 44110909, 57082867)
    assert prod(factors58) == (1<<92)-3**58 and all(_is_prime_trial(p) for p in factors58)
    # (K,S,circuit count or zero for parity,t, moduli). A string denotes full
    # determinant D or its largest proper divisor D/p for a verified least prime p.
    schedule = [
        (58,92,0,8,('D','/7',max(factors58))),
        (94,149,0,8,('D','/7',largest,7**3)),
        (306,485,92,8,('D','/929',84958721,929)),
        (971,1539,200,6,('D','/167',167)),
        (306,485,0,8,(929,)), (306,485,0,12,(929,)), (306,485,0,20,(929,)),
        (15601,24727,100,26,(25,1051459,25*1051459)),
        (47468,75235,128,18,(7*27239,27239)),
        (190537,301994,169,36,(15661*714517,)),
        (190537,301994,0,36,(15661*714517,)),
    ]
    seen = set()
    for k,s,m,t,mods in schedule:
        D = (1<<s)-3**k
        assert D>0
        if (k,s) not in seen:
            count = comb(s,k)
            print("capacity K/S/D bits/word bits/lost D bits/floor lg(D/words)",
                  k,s,D.bit_length(),count.bit_length(),s-D.bit_length(),
                  (D//count).bit_length()-1,flush=True)
            seen.add((k,s))
        pos,moves,w = _dispersed_cube(k,s,t,m)
        base = _numerator_tree(pos)
        assert pos[0]==0 and _numerator_tree(_shift_positions(pos,moves,(1<<t)-1))==base+sum(w)
        for spec in mods:
            if spec == 'D':
                M = D
            elif isinstance(spec,str):
                p = int(spec[1:])
                assert all(D % n for n in range(2,p)) and D % p == 0
                M = D//p
            else:
                M = spec
            assert D % M == 0 and M>1
            reduced = solve_knapsack(w,-base,M,certify_gap=t != 36)
            hits = _binary_join(w,-base,M)
            gap = (binary_sparse_gap36(w,-base,M,hits) if t == 36
                   else reduced['successive_minima2'])
            masks = {sum(bit<<i for i,bit in enumerate(sol)) for sol in reduced['solutions']}
            assert masks.issubset(hits)
            largest_gcd = 0
            for mask in hits:
                N = base + sum(weight for i,weight in enumerate(w) if mask>>i&1)
                g = gcd(N,D)
                assert g % M == 0
                largest_gcd = max(g,largest_gcd)
                if mask in masks or N % D == 0:
                    shifted = _shift_positions(pos,moves,mask)
                    assert shifted[0]==0 and shifted[-1]<s and all(a<b for a,b in zip(shifted,shifted[1:]))
                    assert N == _numerator_tree(shifted)
                if N % D == 0:
                    x = verify_word(shifted,s)
                    if x is not None:
                        raise RuntimeError(f"Exact positive raw return at K={k}, S={s}, mask={mask}, x={x}")
            print("cube K/m/t/M/Mbits/rho_milli/LLLhits/allhits/gcd_checked/minima2",
                  k,m,t,spec,M.bit_length(),density_millis(t,M),len(reduced['solutions']),
                  len(hits),largest_gcd,gap,flush=True)


# Half-arc gluing. Each (k, ell) is a maximal run of k odd shortcut
# inputs followed by ell even inputs; S includes both kinds of input.
def _g_arc(circuits, modulus=None):
    """Return the affine numerator coefficients and dyadic denominator."""
    a, b, c = 1, 1, 0
    for k, ell in circuits:
        if k < 1 or ell < 1:
            raise ValueError("empty rise or fall")
        if modulus is None:
            v = 3**k
            c = v*c + ((v - (1 << k))*b)
            a *= v
            b <<= k+ell
        else:
            v = pow(3, k, modulus)
            c = (v*c + (v - pow(2, k, modulus))*b) % modulus
            a = a*v % modulus
            b = b*pow(2, k+ell, modulus) % modulus
    return a, b, c


def _g_half_choices(arc, count, modulus, seed, offset, protected):
    """An interior prefix may move one place right at each marked boundary."""
    eligible = [i for i in range(1, len(arc)) if arc[i][1] >= 2 and i+offset not in protected]
    places = _sample(Random(seed), eligible, count)
    places.sort()
    after = sum(k for k, _ in arc)
    prefix, terms = 0, {}
    for i, (k, ell) in enumerate(arc):
        after -= k
        if i in places:
            c = pow(3, k, modulus) - pow(2, k, modulus)
            terms[i] = c*pow(3, after, modulus)*pow(2, prefix, modulus) % modulus
        prefix += k+ell
    return places, [terms[i] for i in places]


def _g_subset(weights, modulus):
    residues = [0]
    for w in weights:
        residues.extend([(r+w) % modulus for r in residues])
    return residues


def _g_shifted(arc, marks):
    flags = [int(i in marks) for i in range(len(arc))]
    return [(k, ell+flags[(i+1) % len(arc)]-flags[i])
            for i, (k, ell) in enumerate(arc)]


def _g_least_period(word):
    return next(t for t in range(1, len(word)+1) if len(word) % t == 0 and
                all(word[i] == word[i % t] for i in range(t, len(word))))


def _g_crt(u, v, b, a):
    """x = u (mod b), x = v (mod a), for coprime a,b."""
    return u + b*(((v-u)*pow(b, -1, a)) % a)


def _g_valley_crt(circuits, height2, height3):
    """Join future dyadic and past ternary residues at each of the two endpoints."""
    mid = len(circuits)//2
    halves = (circuits[:mid], circuits[mid:])
    for first, second in (halves, halves[::-1]):
        h = min(sum(k+ell for k, ell in first), height2)
        j = min(sum(k for k, _ in second), height3)
        dyadic, ternary = 1 << h, 3**j
        mod = dyadic*ternary
        a1, b1, c1 = _g_arc(first, mod)
        a2, b2, c2 = _g_arc(second, mod)
        u = -c1*pow(a1, -1, dyadic) % dyadic
        v = c2*pow(b2, -1, ternary) % ternary
        x = _g_crt(u, v, dyadic, ternary)
        assert (x*(b1*b2-a1*a2) - a2*c1-b1*c2) % mod == 0
        yield h, j


def _g_replay(circuits):
    mid = len(circuits)//2
    a1, b1, c1 = _g_arc(circuits[:mid])
    a2, b2, c2 = _g_arc(circuits[mid:])
    d, n = b1*b2-a1*a2, a2*c1+b1*c2
    assert d > 0 and n > 0
    g = gcd(n, d)
    den, start = d//g, n//g
    x = minimum = start
    for k, ell in circuits:
        a = 3**k
        assert (x+den) % (1 << k) == 0
        x, remainder = divmod(a*x+(a-(1 << k))*den, 1 << (k+ell))
        assert not remainder and x % 2 == 1 and x > 0 and ((x << ell)+den) % a == 0
        minimum = min(x, minimum)
    assert x == start
    if den == 1 and minimum > 1:
        assert n % d == 0 and start == n//d and start > 1 and start % 2 == 1
        for _ in range(sum(2*k+ell for k, ell in circuits)):
            assert x > 1
            x = 3*x+1 if x % 2 else x//2
        assert x == start
        raise RuntimeError(("Fully replayed positive 3n+1 cycle", start))
    return g, den.bit_length(), minimum//den, d.bit_length()


def _g_join(arc, factors, count, compact, protected=()):
    """Enumerate the entire two-half binary family at the stated modulus."""
    from math import prod

    m = len(arc)
    mid = m//2
    left, right = arc[:mid], arc[mid:]
    modulus = prod(factors)
    a1, b1, c1 = _g_arc(left, modulus)
    a2, b2, c2 = _g_arc(right, modulus)
    assert (b1*b2-a1*a2) % modulus == 0
    positions1, weights1 = _g_half_choices(left, count, modulus, 1000+m, 0, protected)
    positions2, weights2 = _g_half_choices(right, count, modulus, 2000+m, mid, protected)
    base = (a2*c1+b1*c2) % modulus
    matches = {}
    for mask, residue in enumerate(_g_subset([a2*w for w in weights1], modulus)):
        matches.setdefault(residue, []).append(mask)
    hits, primitive, winner = 0, 0, None
    for mask2, residue in enumerate(_g_subset([b1*w for w in weights2], modulus)):
        for mask1 in matches.get((-base-residue) % modulus, ()):
            hits += 1
            marks = [p for j, p in enumerate(positions1) if mask1 >> j & 1]
            marks += [mid+p for j, p in enumerate(positions2) if mask2 >> j & 1]
            word = _g_shifted(arc, marks)
            if _g_least_period(word) != m:
                continue
            primitive += 1
            if compact and winner is not None:
                continue
            _, _, nmod = _g_arc(word, modulus)
            assert nmod == 0
            evidence = (modulus,) if compact else _g_replay(word)
            assert evidence[0] % modulus == 0
            if winner is None or evidence[0] > winner[0][0]:
                winner = evidence, mask1, mask2, word
    result = {"m": m, "K": sum(k for k, _ in arc), "S": sum(k+l for k, l in arc),
              "M": modulus, "factors": factors, "half_bits": count,
              "matches": hits, "least_period_m_matches": primitive}
    if winner is not None:
        evidence, mask1, mask2, word = winner
        # The materialized winners use every dyadic and ternary digit on both arcs.
        # Astronomical exponents use a stated finite CRT window.
        window = (80, 50) if compact else (result["S"], result["K"])
        result.update(masks=(mask1, mask2), crt_digits=list(_g_valley_crt(word, *window)))
        if not compact:
            result.update(full_gcd=evidence[0], reduced_den_bits=evidence[1],
                          floor_min=evidence[2], determinant_bits=evidence[3])
    return result


def _g_log_bounds(n):
    """Lower sum for 2 atanh(z) and a geometric upper bound on its tail."""
    from fractions import Fraction

    z = Fraction(n-1, n+1)
    term, lower = z, Fraction(0)
    for j in range(200):
        lower += 2*term/(2*j+1)
        term *= z*z
    return lower, lower + 2*term/(401*(1-z*z))


def _g_structured(k, s, compact=False):
    """Primitive 200-circuit union of disjoint period-8 and period-50 prefixes."""
    marks = [i for i in range(200) if i % 8 == 2 or i % 50 == 1]
    word = _g_shifted([(k, s-k)]*200, marks)
    assert _g_least_period(word) == 200
    if compact:
        a, b, c = _g_arc(word, 11)
        assert (b-a) % 11 == 0 and c == 3
        return {"k": k, "s": s, "m": 200, "gcd_at_least_power_of_2": 144*s-2,
                "D_bits_at_most": 200*s, "obstruction_modulus": 11, "N_mod_11": c}
    a, b = 3**k, 2**s
    d = b**200-a**200
    v, w = b**8-a**8, b**50-a**50
    n = (a-2**k)*(d//(b-a) + b*b*a**5*(d//v) + b*a**48*(d//w))
    assert n == _g_arc(word)[2] and gcd(v,w) == b*b-a*a
    structural = d//(v*w//gcd(v,w))
    g, den_bits, minimum, d_bits = _g_replay(word)
    assert g % structural == 0 and structural >= (1 << (144*s-2))
    return {"k": k, "s": s, "m": 200, "D_bits": d_bits, "gcd_bits": g.bit_length(),
            "gcd_over_structural": g//structural, "reduced_den_bits": den_bits,
            "floor_min": minimum}


def _g_ternary_exponent(target, digits):
    """Lift the exponent of 2 one ternary digit at a time in the unit group."""
    exponent = int(target % 3 == 2)
    modulus, order = 3, 2
    for _ in range(1, digits):
        modulus *= 3
        lifts = [exponent+i*order for i in range(3)
                 if pow(2, exponent+i*order, modulus) == target % modulus]
        assert len(lifts) == 1
        exponent = lifts[0]
        order *= 3
    return exponent, order


def _g_ramped(m, p, q, k0, s0, lower, upper, factors, count):
    """Give a single tall integer both the arriving and departing valley residues."""
    k, s = m*k0, m*s0
    weights = [p**i*q**(m-1-i) for i in range(m)]
    total = sum(weights)
    seen = old = 0
    rises = []
    for weight in weights:
        seen += weight
        new = (k-8*m)*seen//total
        rises.append(8+new-old)
        old = new
    assert sum(rises) == k
    falls = [2]*m
    front = 4
    first = list(zip(rises[:front], falls[:front]))
    a, b, c = _g_arc(first)
    # The next valley must be odd as well as integral.
    dyadic = 2*b
    required = (b-c)*pow(a, -1, dyadic) % dyadic
    trial = (1 << 85)+required
    while trial % 3 == 0:
        trial += dyadic
    assert (a*trial+c) % dyadic == b and (1 << 82) < trial < 1//lower
    endpoint = trial
    for rise, fall in first:
        v = endpoint
        for _ in range(rise):
            assert v % 2 == 1
            v = (3*v+1)//2
        for _ in range(fall):
            assert v % 2 == 0
            v //= 2
        assert v % 2 == 1
        endpoint = v
    arriving = 58
    ternary = 3**arriving
    target = -pow(trial, -1, ternary) % ternary
    e, period = _g_ternary_exponent(target, arriving)
    available = s-k-2*(m-1)
    excess = (available-e) % period
    falls[-1] = available-excess
    falls[-2] += excess
    assert sum(falls) == s-k and min(falls) >= 2
    # All generated masks have prefix displacement either zero or one.
    # 3^12 > 2^19 bounds each prefix slope below by 2^(7 K_i/12 - L_i).
    u = m*upper
    odd_lower = (1-u)//(3*u)
    assert odd_lower > (1 << 82) and 3**12 > 2**19
    prefix_k = prefix_fall = 0
    for i, (rise, fall) in enumerate(zip(rises, falls)):
        extra = int(i > 0)
        power12 = 7*prefix_k-12*(prefix_fall+extra)
        assert power12 >= 0 and 12*82+power12 >= 12*rise
        prefix_k += rise
        prefix_fall += fall
    # Thus x_0 is the minimum for all masks and every x_i exceeds 2^k_i.
    # The mixed modulus exceeds the upper bound on the minimum, leaving
    # exactly one candidate after both congruences have been imposed.
    cap = 1//lower+1
    assert _g_crt(required, -pow(pow(2, falls[-1], ternary), -1, ternary) % ternary,
                  dyadic, ternary) == trial < cap < dyadic*ternary
    unique_depth = next(h for h in range(1, arriving+1) if dyadic*3**h > cap)
    short = 3**unique_depth
    assert _g_crt(required, -pow(pow(2, falls[-1], short), -1, short) % short,
                  dyadic, short) == trial
    failed = next(h for h in range(arriving+1, arriving+21)
                  if (pow(2, falls[-1], 3**h)*trial + 1) % 3**h)
    assert failed <= rises[-1]
    # Redistribute the entire two-tail budget over every lift preserving the
    # first 58 digits. Only the final prefix slope changes. Count exclusions
    # of a whole family only when its original minimum certificate still holds.
    tail_sum = falls[-1]+falls[-2]
    lifts, certified = 0, []
    for last in range(e % period, tail_sum-1, period):
        if last < 2:
            continue
        lifts += 1
        slope12 = 7*(k-rises[-1])-12*(s-k-last+1)
        if slope12 < 0 or 12*82+slope12 < 12*rises[-1]:
            continue
        depth = arriving
        while depth < rises[-1] and (pow(2,last,3**(depth+1))*trial+1) % 3**(depth+1) == 0:
            depth += 1
        if depth == rises[-1]:
            raise RuntimeError("Lift passed the complete arriving condition; inspect the next arc.")
        certified.append((depth,last))
    assert (failed-1,falls[-1]) in certified
    word = list(zip(rises, falls))
    row = _g_join(word, factors, count, True, {*range(front+1), m-1})
    row.update(rise_weight_ratio=(p, q), all_odd_lower=odd_lower, valley_cap_ceil=cap,
               trial=trial, dyadic_digits=dyadic.bit_length()-1, arriving_digits=arriving,
               uniqueness_ternary_digits=unique_depth,
               tail_lifts=lifts, lifts_with_min_certificate=len(certified),
               deepest_lift_passed_and_last_fall=max(certified),
               first_failed_ternary_digit=failed, first_four=first, endpoint=endpoint,
               penultimate_fall=falls[-2], last_fall=falls[-1], last_rise=rises[-1])
    return row


def _near_miss_comparison(l2, u2, l3, u3):
    """Certify continued-fraction digits and the relative gap using rational endpoints."""
    def digits(r):
        n, d = r.numerator, r.denominator
        while d:
            a, rem = divmod(n, d)
            yield a
            n, d = d, rem

    h0, h, q0, q = 0, 1, 1, 0
    conv = []
    for i, (a, b) in enumerate(zip(digits(l3/u2), digits(u3/l2))):
        assert a == b
        h0, h, q0, q = h, a*h+h0, q, a*q+q0
        conv.append((a, q, h))
        if i == 54:
            break
    assert conv[13][1:] == (190537,301994) and conv[14][0] == conv[46][0] == 55
    assert conv[53][1:] == (2438425051595107335801557824,3864812267597295609689840565)
    rows = []
    for i in (13,45,53):
        _, k, s = conv[i]
        lo, hi = s*l2-k*u3, s*u2-k*l3
        # lo/(1+lo) < 1-exp(-L) < hi, so these two powers of two enclose D/2^S.
        gap_bits = (1//hi).bit_length()-1
        assert 0 < lo < hi and lo*(1 << (gap_bits+1)) > 1+lo
        row = {"index": i, "K": k, "S": s, "next_digit": conv[i+1][0],
               "floor_neg_log2_relative_gap": gap_bits}
        if i == 45:
            m = 169
            join = _g_join([(k,s-k)]*m, (4057,6553), 14, True)
            upper = m*hi
            floor = (1-upper)//(3*upper)
            assert floor > (1 << 71) and 1//lo+1 < (1 << 100) and k > 100
            row.update(multiple_join=join, all_odd_lower=floor)
        rows.append(row)
    return rows


def _entropy_certificate(l2, u2, l3, u3):
    """Directed decimal enclosure of H_2(log(2)/log(3)); H decreases on (1/2,1)."""
    from fractions import Fraction
    precision = 10**13
    low_p = Fraction((precision*l2)//u3, precision)
    high_p = Fraction((precision*u2)//l3 + 1, precision)
    assert Fraction(1,2) < low_p < high_p < 1
    def entropy_at(p):
        q = 1-p
        lp, up = _g_log_bounds(1/p)
        lq, uq = _g_log_bounds(1/q)
        return (p*lp + q*lq)/u2, (p*up + q*uq)/l2
    low, high = entropy_at(high_p)[0], entropy_at(low_p)[1]
    scale = 10**10
    floor = (scale*low)//1
    assert floor < scale*low < scale*high < floor+1
    return {"lower_numerator": floor, "upper_numerator": floor+1, "denominator": scale}


def gluing_experiments():
    """Materialized full-gcd joins and symbolic, directed high-floor joins."""
    materialized = []
    for m, k, s, factors, t in (
        (92, 306, 485, (929,), 7),
        (100, 485, 769, (241,), 6),
        (128, 15601, 24727, (25, 1051459), 14),
        (169, 47468, 75235, (7, 27239), 11),
        (200, 190537, 301994, (15661, 714517), 18),
    ):
        arc = [(((i+1)*k)//m-(i*k)//m, ((i+1)*(s-k))//m-(i*(s-k))//m)
               for i in range(m)]
        row = _g_join(arc, factors, t, False)
        # 1 - 3^K/2^S <= sum (1 - (1+(1-(2/3)^k_i)/x_i)^-1) < m/min.
        d = (1 << s)-3**k
        row.update(universal_min_strict_upper_ceil=((m << s)+d-1)//d,
                   lost_bits=s-d.bit_length())
        materialized.append(row)
    k, s = 2438425051595107335801557824, 3864812267597295609689840565
    l2, u2 = _g_log_bounds(2)
    l3, u3 = _g_log_bounds(3)
    lower, upper = s*l2-k*u3, s*u2-k*l3
    assert 0 < lower < upper and 1//lower < 1 << 100 and k > 101
    symbolic = []
    for m, factors, t in (
        (92, (47, 3221), 11), (100, (101, 151), 10), (128, (193, 257), 10),
        (169, (4057, 6553), 14), (200, (101, 151), 10),
    ):
        row = _g_join([(k, s-k)]*m, factors, t, True)
        # On any rotation the first odd term alone supplies 3^(K-1).
        # e^u < 1/(1-u), and min < m/log(2^S/3^K) by the product bound.
        u = m*upper
        floor = (1-u)//(3*u)
        assert u < 1 and floor > (1 << 82)
        row.update(all_odd_lower=floor, least_valley_upper_ceil=1//lower+1)
        symbolic.append(row)
    ramped = [_g_ramped(169, 3, 2, k, s, lower, upper, (4057, 6553), 14),
              _g_ramped(200, 7, 5, k, s, lower, upper, (101, 151), 10)]
    return {"materialized": materialized, "symbolic": symbolic, "ramped": ramped,
            "near_miss": _near_miss_comparison(l2,u2,l3,u3),
            "binary_entropy": [_entropy_certificate(l2,u2,l3,u3)],
            "structured": [_g_structured(3, 5), _g_structured(41, 65),
                           _g_structured(k, s, True)]}


if __name__ == "__main__":
    from argparse import ArgumentParser
    from json import dumps

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("section", nargs="?", default="all",
                     choices=("all", "controls", "lattice", "gluing"))
    section = cli.parse_args().section
    if not __debug__:
        raise SystemExit("Run without -O to enable the exact verification checks.")
    assert verify_word([0], 2) is None  # 1 -> 4 -> 2 -> 1 fails the strict floor.
    assert verify_word([0, 0], 3) is None
    assert verify_word([0, 2], 3) is None  # Negative determinant for +1.
    if section in ("all", "controls"):
        calibration()
    if section in ("all", "lattice"):
        dispersed_experiments()
        big_lattice_experiments()
    if section in ("all", "gluing"):
        for family, rows in gluing_experiments().items():
            for row in rows:
                print(family, dumps(row, sort_keys=True), flush=True)
