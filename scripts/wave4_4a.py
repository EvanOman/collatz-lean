#!/usr/bin/env python3
"""Replay Wave 4A with integer arithmetic: python3 -B scripts/wave4_4a.py.

The gap word uses the Syracuse clock. An arc ends at the odd valley after its
last fall. The ternary modulus counts arriving odd gaps, not shortcut bits.
"""
from dataclasses import dataclass
from random import Random

from wave1_1a import numerator
from wave2_2d import switch_family, switched_word
from wave3_3b import Orbit, minimum_height_bits


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def integer_arc(x, r, sign=1):
    """Return (rise sum, endpoint), or None at the fixed odd shortcut of 3n-1."""
    total = 0
    for _ in range(r):
        if x + sign == 0:
            return None
        k = v2(x + sign)
        d = (x + sign) >> k
        peak = 3**k * d - sign
        x = peak >> v2(peak)
        total += k
    return total, x


def shortcut_arc(x, r, sign):
    """Independent bit-by-bit replay for the signed integral controls."""
    k = 0
    for _ in range(r):
        if x + sign == 0:
            return None
        while x % 2:
            x = (3*x + sign) // 2
            k += 1
        while x % 2 == 0:
            x //= 2
    return k, x


def ghost():
    base, positions, _ = switch_family(15601, 24727, 29, Random(21))
    o = Orbit(switched_word(base, positions, 0x1db1e3))
    assert len(o.word) == 15601 and sum(o.word) == 24727
    assert o.minimum_phase == 0 and o.least // o.den == 185491
    assert o.den.bit_length() == 24687
    return o


@dataclass
class Valleys:
    phases: list
    values: list
    rises: list
    falls: list

    @classmethod
    def read(cls, orbit):
        phases, values, falls = [], [], []
        word = orbit.word
        x = orbit.at(0)
        for i, gap in enumerate(word):
            if word[i-1] > 1:
                phases.append(i)
                values.append(x)
                falls.append(word[i-1] - 1)
            x = (3*x + orbit.c*orbit.den) >> gap
        assert x == orbit.at(0) and phases
        rises = [j-i for i, j in zip(phases, phases[1:] + [phases[0] + len(word)])]
        return cls(phases, values, rises, falls[1:] + falls[:1])

    def arc(self, phase, r):
        i = self.phases.index(phase)
        m = len(self.rises)
        return sum(self.rises[(i+j) % m] for j in range(r)), self.phases[(i+r) % m]


def arriving_residue(o, phase, b):
    past = [o.word[(phase+j) % len(o.word)] for j in range(-b, 0)]
    m = 3**b
    residue = o.c * numerator(past, 3) * pow(1 << sum(past), -1, m) % m
    assert (o.at(phase) - residue*o.den) % m == 0
    return residue


def residue_arcs(B, b, residue, r, sign):
    step = 3**b
    first = residue if residue % 2 else residue + step
    for x in range(first, 1 << B, 2*step):
        result = integer_arc(x, r, sign)
        if result is not None:
            yield (x, *result)


def max_rises(rows):
    return max(rows, key=lambda t: t[1])


def diagnostic(o, valleys, phase, r, b, B, E, expected):
    """Exhaust the single joint cohort. Run both leave-one-condition-out tests."""
    den = o.den
    K, end_phase = valleys.arc(phase, r)
    res = arriving_residue(o, phase, b)
    assert o.at(phase) < (1 << B)*den and o.at(end_phase) < (1 << E)*den
    rows = list(residue_arcs(B, b, res, r, 1))
    joint = [t for t in rows if t[2] < 1 << E]
    assert all(shortcut_arc(x, r, 1) == (s, y) for x, s, y in rows)
    assert (K, res, len(rows), len(joint), max_rises(rows)[1], max_rises(joint)[1]) == expected
    assert max_rises(joint)[1] < K <= max_rises(rows)[1]
    for x in range(1, 1 << B, 2):
        s, y = integer_arc(x, r)
        if s >= K and y < 1 << E:
            endpoint_alone = x, s, y
            break
    else:
        raise AssertionError('endpoint-only ablation unexpectedly rejects')
    print(f'phase {phase}->{end_phase}, (r,b,B,E)=({r},{b},{B},{E}), K={K}, '
          f'residue={res}, candidates={len(rows)}, endpoint survivors={len(joint)}')
    print('  max with both / ternary only / endpoint-only passing witness:',
          max_rises(joint), max_rises(rows), endpoint_alone)
    if len(rows) <= 9:
        print('  all ternary-compatible (start, rise sum, endpoint):', rows)


def ghost_certificates(o, valleys):
    assert len(valleys.rises) == 6557
    # Small dyadic caps covering measured rational heights at odd phases 2 and 11.
    assert (o.at(2)//o.den).bit_length() == 18
    assert (o.at(11)//o.den).bit_length() == 21
    diagnostic(o, valleys, 2, 2, 7, 18, 21, (9, 1282, 60, 58, 18, 8))

    # Counts alone bound the marked minimum u; exact short gap words transport
    # this cap, independently of the measured rational heights. All multipliers
    # are positive and the maximum is obtained by inserting 2^29 - 1 for u.
    cap = minimum_height_bits(len(o.word), sum(o.word))
    assert cap == 29 and o.word[-1] == 3 and o.minimum_phase == 0
    u_max = (1 << cap) - 1
    assert ((8*u_max - 1)//3).bit_length() == 31
    for j, E in ((5, 30), (11, 33)):
        future = o.word[:j]
        upper = (3**j * u_max + numerator(future, 3)) >> sum(future)
        assert upper.bit_length() == E
    diagnostic(o, valleys, 15600, 3, 18, 31, 30,
               (6, 183569044, 3, 2, 7, 4))
    diagnostic(o, valleys, 15600, 4, 17, 31, 33,
               (12, 54428881, 9, 7, 20, 8))


def above_power(x, y, d, X, Y, a, b):
    """Decide (y/d)^b >= (x/d)^a. Integer enclosures avoid giant powers."""
    # X=floor(x/d), Y=floor(y/d); all arguments are positive.
    if b*(Y.bit_length()-1) >= a*X.bit_length():
        return True
    if b*Y.bit_length() <= a*(X.bit_length()-1):
        return False
    if Y**b >= (X+1)**a:
        return True
    if (Y+1)**b <= X**a:
        return False
    return y**b * d**(a-b) >= x**a


def growth_stats(label, o, valleys):
    """Threshold the valley log-height ratios exactly, including cyclic wrap."""
    d = o.den
    h = [v+d for v in valleys.values]
    floors = [v//d for v in h]
    size = len(h)
    print(label, 'valleys', size, 'denominator bits', d.bit_length())
    all_counts = {}
    for a,b in ((21,20), (6,5), (7,5), (3,2), (79,50), (159,100)):
        hits = [above_power(x, h[(i+1)%size], d, floors[i], floors[(i+1)%size], a, b)
                for i,x in enumerate(h)]
        counts = tuple(sum(all(hits[(i+j)%size] for j in range(r)) for i in range(size))
                       for r in (1,2,3))
        all_counts[a,b] = counts
        print(f'  threshold {a}/{b}, starts of high-growth runs of length 1,2,3: {counts}')
    return all_counts


def rational_control():
    # Three one-fall circuits followed by one long fall. Read its periodic
    # point from the exact affine equation and verify every Syracuse update.
    runs = [(900,1), (526,1), (834,1), (1,1320)]
    gaps = [g for k, ell in runs for g in [1]*(k-1) + [ell+1]]
    o = Orbit(gaps)
    v = Valleys.read(o)
    assert list(zip(v.rises, v.falls)) == runs and o.den.bit_length() == 3582
    assert o.least > o.den and sum(gaps) == 3584
    counts = growth_stats('closed positive rational four-circuit control', o, v)
    assert counts[79,50] == (3,2,1) and counts[159,100] == (1,0,0)
    # The two middle one-fall ratios lie within [1.58,1.59).
    for i in (1, 2):
        x, y, d = v.values[i]+o.den, v.values[i+1]+o.den, o.den
        assert y**50*d**29 >= x**79 and y**100*d**59 < x**159


def signed_control(seed, word):
    o = Orbit(word, c=-1)
    assert o.den == 1 and o.at(0) == seed
    v = Valleys.read(o)
    checks = 0
    for i,phase in enumerate(v.phases):
        x = v.values[i]
        for r in (2,3,4,5):
            K, j = v.arc(phase, r)
            y = o.at(j)
            assert shortcut_arc(x, r, -1) == integer_arc(x, r, -1) == (K, y)
            B, E = x.bit_length(), y.bit_length()
            for b in range(1,19):
                res = arriving_residue(o, phase, b)
                joint = [t for t in residue_arcs(B, b, res, r, -1) if t[2] < 1 << E]
                assert (x, K, y) in joint and max_rises(joint)[1] >= K
                checks += 1
    print('3n-1 cycle at', seed, 'all conditioned tests pass:', checks)
    return growth_stats(f'3n-1 at {seed}', o, v)


def simultaneous_growth_controls():
    # Rounded rise budgets for N=1024 in the fixed-r lower construction.
    # Exact powers bound every local ratio by consecutive hundredths.
    for rises, lower in (([453, 571], 125), ([290, 339, 395], 116)):
        gaps = [g for k in rises for g in [1]*(k-1) + [2]]
        K, S = sum(rises), sum(gaps)
        modulus = 1 << (S+1)
        residue = ((1 << S) - numerator(gaps, 3)) * pow(3**K, -1, modulus) % modulus
        x = modulus + residue
        bits = x.bit_length()
        for k in rises:
            actual, y = integer_arc(x, 1)
            assert actual == k and 3**k * ((x+1) >> k) - 1 == 2*y
            assert (x+1)**lower <= (y+1)**100 < (x+1)**(lower+1)
            x = y
        print(f'{bits}-bit CRT start, rises {rises}, all step ratios in '
              f'[{lower}/100,{lower+1}/100)')


def integer_growth_controls():
    # Screen at 8/5, then compare the survivors to 161/100 by integer powers.
    for r, expected in ((2, (28287, 19, 15677509)), (3, (159487, 24, 335604991))):
        above = []
        for x in range(1, 1 << 22, 2):
            K, y = integer_arc(x, r)
            if (y+1)**5 >= (x+1)**8:
                above.append((x, K, y))
        assert above == ([expected, (1835007, 25, 11584023961)] if r == 2 else [expected])
        winners = [(x, K, y) for x, K, y in above if (y+1)**100 >= (x+1)**161]
        assert winners == [expected]
        print(f'odd x<2^22, {r} circuits, unique ratio >=161/100:', winners[0])

    # These larger witnesses give all-height lower bounds outside the exhaustive range.
    for r, x, K, y, lower in ((2, 5095423, 28, 108561438877, 1645),
                              (3, 125687199, 36, 34315188682441, 1671)):
        assert integer_arc(x, r) == shortcut_arc(x, r, 1) == (K, y)
        assert (x+1)**lower <= (y+1)**1000 < (x+1)**(lower+1)
        print(f'{r} circuits from {x} to {y}, ratio in [{lower}/1000,{lower+1}/1000)')

    # A fixed small cofactor does not give a constant absolute cap on the
    # next rise. Lift 3^k*5 == -1 mod 2^(q+1) by testing the two period lifts.
    k = 1
    for q in range(2, 21):
        modulus = 1 << (q+1)
        if (5*pow(3, k, modulus)+1) % modulus:
            k += 1 << (q-2)
        assert (5*pow(3, k, modulus)+1) % modulus == 0
    print('cofactor 5, one fall, next rise at least 20 at initial rise', k)


def main():
    o = ghost()
    valleys = Valleys.read(o)
    ghost_certificates(o, valleys)
    growth_stats('Wave 2D ghost', o, valleys)
    rational_control()
    integer_growth_controls()
    simultaneous_growth_controls()
    signed_control(5, [1,2])
    signed_control(17, [1,1,1,2,1,1,4])


if __name__ == '__main__':
    main()
