"""Wave 2B. Run python3 -B scripts/wave2_2b.py [lifts|moments|transport|all].

All inputs, itineraries, sums, probability counts and peak comparisons use integers.
Floats are used only for display and numerical evaluation of bounded Fourier sums.
"""

import argparse
import cmath
import math
import random

MAPS = ((3, 1), (3, -1), (5, 1))
SEED = 20261204


def step(x, q, d):
    return (q * x + d) // 2 if x & 1 else x // 2


def lift_profile(bits, q, d, greedy=False, heights=False):
    """At stage m, endpoint=T^m(r_m), slope=q^o. Adding 2^m adds slope to endpoint."""
    x = r = odd = jumps = flat = max_flat = 0
    slope = 1
    offset = cancellations = 0
    best = None
    selected = []
    for i, bit in enumerate(bits):
        if greedy:
            # Minimize this step's jump, subject to o_j >= 2j/3 for every prefix.
            bit = (x & 1) or 3 * odd < 2 * (i + 1)
        if (x & 1) != bit:
            r += 1 << i
            x += slope
            jumps += 1
            flat = 0
        else:
            flat += 1
            max_flat = max(max_flat, flat)
        assert (x & 1) == bit
        x = step(x, q, d)
        if bit:
            slope *= q
            odd += 1
            if heights:
                offset = q*offset + (1 << i)
        if heights:
            m = i+1
            multiple = 1 << m
            delta = slope - multiple
            if delta > 0:
                common = math.gcd(delta, offset)
                aa, cc = delta // common, offset // common
                size = aa + cc
                distance = aa*r + d*cc
                assert distance % multiple == 0
                cancellations += distance == 0
                if distance:
                    assert multiple <= abs(distance) <= aa*r + cc
                if best is None or (size << best[0]) < (best[1] << m):
                    best = m, size, jumps, distance == 0
                if m in (6726, 8192):
                    selected.append(round(math.log2(size) - m, 3))
    # Independent affine/forward check of the final representative on fixed words.
    if not greedy:
        check = r
        for bit in bits:
            assert (check & 1) == bit
            check = step(check, q, d)
        assert check == x
    # Minimum over expanding prefixes only. Report where cancellation bypasses the bound.
    if heights:
        m, size, jump_at_min, zero_at_min = best
        diagnostic = (m, round(math.log2(size)-m, 3), jump_at_min, zero_at_min,
                      cancellations, selected)
    else:
        diagnostic = None
    return odd, jumps, max_flat, r.bit_length(), r, diagnostic


def lifts():
    m = 8192
    sturm = [math.isqrt(2 * (j + 1)**2) // 2 - math.isqrt(2 * j*j) // 2 for j in range(m)]
    automatic = [int(c) for j in range(m // 4)
                 for c in ('1110' if j.bit_count() & 1 else '1101')]
    periodic = [int('110'[i % 3]) for i in range(m)]
    bernoulli = []
    for seed in range(16):
        rng = random.Random(SEED + seed)
        bernoulli.append([rng.randrange(10) < 7 for _ in range(m)])
    print(f'LIFTS m={m}; each tuple=(odd count, jumps, longest flat, r bit length).')
    for name, bits, greedy in [('110 periodic', periodic, False), ('Sturmian', sturm, False),
                               ('tilted TM', automatic, False), ('Bernoulli seed 0', bernoulli[0], False),
                               ('greedy 2/3', range(m), True)]:
        profiles = [lift_profile(bits, q, d, greedy, heights=True) for q, d in MAPS]
        if not greedy:
            assert (profiles[0][4] + profiles[1][4]) % (1 << m) == 0
        print(name, [row[:4] for row in profiles])
        print('  reduced height (argmin m, min log2((a+c)/2^m), jumps at min, zero at min,'
              ' total exact cancellations, log2 ratios at 6726/8192):',
              [row[-1] for row in profiles])
    print('Bernoulli(7/10), 16 seeds: (minimum, mean, maximum) jump counts per map.')
    for q, d in MAPS:
        samples = [lift_profile(bits, q, d)[1] for bits in bernoulli]
        print((q, d), (min(samples), sum(samples)/len(samples), max(samples)))
    # Aperiodic squares whose unit varies: Pell b^2 - 2a^2 = 1, and
    # Thue–Morse starts 011 so its equal letters yield adjacent equal substituted blocks.
    a, b = 2, 3
    pell = []
    while 2 * b <= m:
        assert b*b - 2*a*a == 1 and sturm[:b] == sturm[b:2*b] and sum(sturm[:b]) == a
        pell.append((b, a))
        a, b = 3*a + 2*b, 4*a + 3*b
    print('Pell prefix squares (period, odd count)', pell)
    b = 4
    automatic_squares = []
    while 3*b <= m:
        assert automatic[b:2*b] == automatic[2*b:3*b] and sum(automatic[b:2*b]) == 3*b//4
        automatic_squares.append(b)
        b *= 2
    print('Tilted TM squares at t=b, periods', automatic_squares)
    for q in (3, 5):
        # C(1101)=q²+2q+8, C(1110)=q²+2q+4. Concatenation AB and BA
        # preserves the normalized sum of intercepts, even though neither word is AA.
        ca, cb = q*q+2*q+8, q*q+2*q+4
        slope, scale, length = q**3, 16, 4
        sum0, diff0 = ca+cb, slope-scale
        while length < m:
            next_ca, next_cb = slope*ca + scale*cb, slope*cb + scale*ca
            next_diff = slope*slope - scale*scale
            assert (next_ca+next_cb)*diff0 == sum0*next_diff
            assert (next_ca-next_cb)*(slope+scale) == (ca-cb)*next_diff
            reduced_denominator = next_diff // math.gcd(next_ca, next_diff)
            assert (2*diff0*(slope+scale)) % reduced_denominator == 0
            ca, cb = next_ca, next_cb
            slope, scale, length = slope*slope, scale*scale, 2*length


def cylinder_table(width, q, d):
    out = []
    for r in range(1 << width):
        y, o = r, 0
        for _ in range(width):
            o += y & 1
            y = step(y, q, d)
        out.append((q**o, y, o))
    return out


def all_depth_plus_peak(height):
    """Certify sup_{m>=0,1<=H<=height} R_m(H) from full positive intervals."""
    states = list(range(1, height+1))
    weights = [1] * height
    numerator, denominator, best_m, best_h = 1, 1, 0, 1
    champs, max_odds, mass = [1], 0, 1
    m = 0
    power3 = 1
    cycle_seen = False
    while True:
        m += 1
        power3 *= 3
        total = row_best = 0
        row_h = 1
        in_cycle = True
        for j, x in enumerate(states):
            if x & 1:
                x = (3*x+1)//2
                weights[j] *= 2
            else:
                x //= 2
            states[j] = x
            if x > 2:
                in_cycle = False
            total += weights[j]
            h = j+1
            if total*row_h > row_best*h:
                row_best, row_h = total, h
        num, den = row_best << m, row_h*power3
        if num*denominator > numerator*den:
            numerator, denominator, best_m, best_h = num, den, m, row_h
            biggest = max(weights[:row_h])
            champs = [j+1 for j in range(row_h) if weights[j] == biggest]
            max_odds, mass = biggest.bit_length()-1, row_best
        if cycle_seen:
            # At m-1 every seed was in {1,2}; R_{j+2}=(8/9)R_j for all j>=m-1.
            break
        cycle_seen = in_cycle
    print('3+ all-time/all-height peak for 1<=H<=', height, ': cycle entry by', m-1,
          '(m,H,exact tilted mass,R)=', (best_m,best_h,mass,numerator/denominator),
          'max odd count / attaining seeds', max_odds, champs)


def moments():
    # Exact binary-cylinder acceleration. At a fixed m all H share the factor 2^m/3^m,
    # so maximizing R_m(H) is the same as maximizing its prefix average of integer weights.
    width = 8
    mask = (1 << width) - 1
    large_h, deep_h = 1 << 17, 1 << 13
    depths = (8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096)
    sample_h = (1, 16, 64, 1024, deep_h, large_h)
    print('MOMENTS rows: m, Hmax, maximizing H (first tie), log2 peak R,')
    print('maximizing H among H>=16, log2 restricted peak, log2 R at sample H', sample_h)
    for q, d in MAPS:
        print('map', (q, d))
        table = cylinder_table(width, q, d)
        states = list(range(1, large_h + 1))
        odds = [0] * large_h
        previous = 0
        for m in depths:
            if m > 512:
                del states[deep_h:], odds[deep_h:]
            for j, x in enumerate(states):
                odd = odds[j]
                for _ in range((m-previous)//width):
                    slope, base, extra = table[x & mask]
                    x = slope * (x >> width) + base
                    odd += extra
                states[j], odds[j] = x, odd
            total = best_num = best_deep = 0
            best_h = restricted_h = 1
            logs = []
            def log_r(numer, height):
                return math.log2(numer) - math.log2(height) + m * (1-math.log2(3))
            for h, odd in enumerate(odds, start=1):
                total += 1 << odd
                if total * best_h > best_num * h:
                    best_num, best_h = total, h
                if h >= 16 and total * restricted_h > best_deep * h:
                    best_deep, restricted_h = total, h
                if h in sample_h:
                    logs.append(round(log_r(total, h), 5))
                if h == (1 << m):
                    assert total == 3**m
                if h == (1 << m) - 1:
                    assert total == 3**m - 1
            if d == -1:
                assert best_h == 1 and odds[0] == m
            print(m, len(states), best_h, round(log_r(best_num, best_h), 5),
                  restricted_h, round(log_r(best_deep, restricted_h), 5), logs)
            if (q, d, m) == (3, 1, 32):
                maximum = max(odds[:best_h])
                champions = [n for n, count in enumerate(odds[:best_h], 1) if count == maximum]
                print('  inside peak prefix H:', best_h, 'maximal odd count:', maximum,
                      'attaining seeds:', champions)
            previous = m
        # Recheck acceleration at all short seeds by direct evaluation, including q=5.
        for n in range(1, 33):
            x = n
            odd = 0
            for _ in range(depths[-1]):
                odd += x & 1
                x = step(x, q, d)
            assert (x, odd) == (states[n-1], odds[n-1])
    all_depth_plus_peak(large_h)


def random_syracuse(q, d, k):
    """Reference law mod 3^k at any epoch J>=k. A_i are independent geom(1/2) on 1,2,....
    For q=3, k applications forget the initial residue. For q=5, each a is a
    permutation so a uniform initial residue stays uniform for every J.
    Integer weights below aggregate complete geometric tails by the order of 2.
    """
    modulus = 3**k
    if q == 5:
        return [1] * modulus, modulus
    order = 2 * 3**(k-1)
    law = [1] + [0] * (modulus-1)
    denom = (1 << order) - 1
    choices = [(pow(2, -a, modulus), 1 << (order-a)) for a in range(1, order+1)]
    for _ in range(k):
        updated = [0] * modulus
        for x, mass in enumerate(law):
            if mass:
                for inv, weight in choices:
                    updated[((q*x+d)*inv) % modulus] += mass * weight
        law = updated
    assert sum(law) == denom**k
    return law, denom**k


def fourier_gap(emp, ref, denom, roots):
    """Signed histogram difference is exact up to final float conversion."""
    n = sum(emp)
    delta = [v*denom - w*n for v, w in zip(emp, ref)]
    assert sum(delta) == 0
    div = n * denom
    tv = sum(map(abs, delta)) / (2*div)
    residual = [v/div for v in delta]
    modulus = len(ref)
    # Conjugacy suffices for frequencies up to M/2. gcd(f,3)=1 is primitive.
    gap = max(abs(sum(x * roots[(a*j) % modulus] for j, x in enumerate(residual)))
              for a in range(1, (modulus+1)//2) if a % 3)
    return tv, gap


def transport():
    k = 5
    modulus = 3**k
    roots = [cmath.exp(2j*math.pi*a/modulus) for a in range(modulus)]
    heights = (255, 4095, 65535)
    epochs = (5, 12, 24, 48, 96, 192)
    print(f'SYRACUSE at odd epochs, mod {modulus}; H={heights}.')
    print('Each tuple is (total variation from IID geometric law, max primitive Fourier discrepancy).')
    for q, d in MAPS:
        ref, denominator = random_syracuse(q, d, k)
        if q == 3 and d == 1:
            plus_law = ref
        elif q == 3:
            assert ref == [plus_law[-x % modulus] for x in range(modulus)]
        print('map', (q, d), 'reference mass at residue 1', round(ref[1]/denominator, 7))
        states = list(range(1, heights[-1]+1, 2))
        last = 0
        for epoch in epochs:
            row = []
            histogram = [0] * modulus
            for i, x in enumerate(states):
                for _ in range(epoch - last):
                    x = q*x + d
                    x //= x & -x
                states[i] = x
                histogram[x % modulus] += 1
                if 2*i+1 in heights:
                    row.append(tuple(round(v, 5) for v in fourier_gap(histogram, ref, denominator, roots)))
            print(epoch, row)
            last = epoch


def main():
    parts = {'lifts': lifts, 'moments': moments, 'transport': transport}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('part', default='all', nargs='?', choices=(*parts, 'all'))
    part = parser.parse_args().part
    for name, run in parts.items():
        if part in (name, 'all'):
            run()


if __name__ == '__main__':
    main()
