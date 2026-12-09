#!/usr/bin/env python3
"""Exact circuit bounds, endpoint strips, packed descent and terminal certificates."""
import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import accumulate
from math import ceil, floor, gcd

from wave3_3b import Orbit, word_crt
from wave5_5a import K0, S0, above, affine, log_interval, trace


def compose(maps):
    """Compose x -> a*x+b in travel order."""
    slope, shift = 1, 0
    for a, b in maps:
        slope, shift = a*slope, a*shift+b
    return slope, shift


def fixed_point(maps):
    a, b = compose(maps)
    return b/(1-a)


@dataclass(frozen=True)
class Word:
    k: int
    s: int
    sizes: tuple
    swaps: tuple  # (quarter index, zero-based index of a (1,2) pair)

    @property
    def pairs(self):
        return 2*self.k - self.s

    @property
    def tail(self):
        return 2*self.s - 3*self.k

    def gap(self, index):
        index %= self.k*sum(self.sizes)
        for quarter, size in enumerate(self.sizes):
            if index < size*self.k:
                if index >= 2*size*self.pairs:
                    return 2
                return 1 + (index % 2 != ((quarter, index//2) in self.swaps))
            index -= size*self.k
        raise AssertionError("invalid cyclic index")

    def edits(self, quarter):
        return [j for i, j in self.swaps if i == quarter]

    def check(self):
        assert self.k == 2*self.pairs + self.tail and self.tail > 0 and self.pairs > 0
        assert self.s == 3*self.pairs + 2*self.tail and all(q > 0 for q in self.sizes)
        assert len(set(self.swaps)) == len(self.swaps)
        for i, j in self.swaps:
            assert 0 <= i < len(self.sizes) and 0 <= j < self.pairs*self.sizes[i]


def small_regression():
    """Compare compression, rotation and the fixed point with full small words."""
    for sizes in ((1, 1, 1, 1), (1, 2, 3, 4)):
        for second in ((), ((0, 3),), ((2, 0),), ((3, 5),)):
            word = Word(17, 27, sizes, ((0, 0),) + second)
            word.check()
            r = Q(3**word.k, 2**word.s)
            maps = []
            start = 0
            for i, q in enumerate(sizes):
                shift = 1 + 5*r**q - 6*Q(3, 4)**(q*word.tail)
                shift += Q(2, 9)*r**q*sum(Q(8, 9)**j for j in word.edits(i))
                quarter = [word.gap(j) for j in range(start, start+q*word.k)]
                assert affine(quarter, 1) == (r**q, shift)
                maps.append((r**q, shift))
                start += q*word.k
            full = Orbit([word.gap(j) for j in range(start)])
            x0 = fixed_point(maps)
            v = maps[0][0]*x0 + maps[0][1]
            u = (3*x0+1)/4
            assert (u, v) == (Q(full.at(1), full.den), Q(full.at(sizes[0]*word.k), full.den))
            assert 3*v+1-4*u == 3*(v-x0)


def displacement_bounds(word, target, r_lower):
    """Enclose 3*(X_target-X_0) without subtracting huge almost equal heights."""
    assert word.tail >= 256
    sizes = word.sizes
    n, prefix = sum(sizes), sum(sizes[:target])
    # r = exp(K0 log 3 - S0 log 2). Each tail power is <= (3/4)^256.
    lo, hi = [], []
    for i, q in enumerate(sizes):
        # A swap at j changes the quarter's intercept by (2/9)r^q(8/9)^j.
        terms_lo = sum(Q(8, 9)**j for j in word.edits(i) if j <= 256)
        terms_hi = sum(Q(8, 9)**min(j, 256) for j in word.edits(i))
        lo.append(1 - 6*Q(3, 4)**256 + r_lower**q*(5 + Q(2, 9)*terms_lo))
        hi.append(6 + Q(2, 9)*terms_hi)
    # X0 = B_full/(1-r^n); X_target = r^prefix*X0 + B_prefix.
    # Divide (1-r^prefix)/(1-r^n) as a ratio of finite geometric sums.
    def intercept(length):
        ends = list(accumulate(sizes[:length]))
        return (sum(lo[i]*r_lower**(ends[-1]-e) for i, e in enumerate(ends)),
                sum(hi[:length]))
    def geom_lower(q):
        return sum(r_lower**j for j in range(q))
    blo, bhi = intercept(len(sizes))
    plo, phi = intercept(target)
    return (3*(plo - Q(prefix, geom_lower(n))*bhi),
            3*(phi - Q(geom_lower(prefix), n)*blo))


def window(gap, phase, span=8, depth=18):
    assert gap(phase-1) > 1
    past = [gap(i) for i in range(phase-depth, phase)]
    future = []
    while span:
        a = gap(phase+len(future))
        future.append(a)
        if a > 1:
            span -= 1
    return future, past


def replay(x, future, past, sign):
    """Check the starting CRT class and every actual directed odd gap."""
    residue, period = word_crt(future, past, 3, sign)
    assert x % period == residue
    modulus = 3**len(past)
    values = [x]
    arrival = x % modulus
    for a in future:
        value = 3*x+sign
        assert value > 0 and (value & -value) == 2**a
        x = value >> a
        arrival = (3*arrival+sign)*pow(2, -a, modulus) % modulus
        assert x % modulus == arrival
        if a > 1:
            values.append(x)
    return values


def local_ablations(word, target, lo, hi, ghost_floor):
    """Find two integer endpoint pairs, one on either side of the entire strip."""
    win_u = window(word.gap, 1)
    win_v = window(word.gap, word.k*sum(word.sizes[:target]))
    ru, mu = word_crt(*win_u, 3, 1)
    rv, mv = word_crt(*win_v, 3, 1)
    stride = gcd(4*mu, 3*mv)
    lattice = (3*rv+1-4*ru) % stride
    # Independent pairs of endpoint classes realize D in exactly lattice+stride*Z.
    # The displayed lifts additionally satisfy positivity, both exact circuit
    # windows, the lower marked comparison and every individual ghost upper cap.
    u = above(ru, mu, 2**65)
    bounds = []
    for positive in (False, True):
        threshold = ((hi if positive else lo) + 4*u - 1)/3
        v = (above(rv, mv, floor(threshold)+1) if positive
             else (ceil(threshold)-1) - ((ceil(threshold)-1) - rv) % mv)
        d = 3*v+1-4*u
        assert d % stride == lattice and (hi < d if positive else d < lo)
        vals = replay(u, *win_u, 1) + replay(v, *win_v, 1)
        assert u <= min(vals) and max(vals) < ghost_floor
        bounds.append(d)
    return u, bounds, lattice, stride


def signed_controls():
    """Reconstruct each signed strip from affine closure, including unequal cuts."""
    count = 0
    displacements = set()
    for seed, gaps in ((5, (1, 2)), (17, (1, 1, 1, 2, 1, 1, 4))):
        orbit = Orbit(list(gaps), c=-1)
        assert orbit.den == 1 and orbit.least == seed
        gap = lambda i: gaps[i % len(gaps)]
        # X0 is followed by a gap of two, so 4u=3X0-1. Choose every
        # valley target over one period, and two unequal multi-period partitions.
        for i in range(len(gaps)):
            if gap(i) != 2:
                continue
            for cut in range(1, len(gaps)+1):
                if gap(i+cut-1) == 1:
                    continue
                for lengths in ((cut, len(gaps), 2*len(gaps), 2*len(gaps)-cut),
                                (cut, 3*len(gaps), 2*len(gaps), 3*len(gaps)-cut)):
                    start = i
                    maps = []
                    for length in lengths:
                        maps.append(affine([gap(j) for j in range(start, start+length)], -1))
                        start += length
                    x0 = fixed_point(maps)
                    v = maps[0][0]*x0+maps[0][1]
                    u = (3*x0-1)/4
                    assert (u, v) == (orbit.at((i+1) % len(gaps)), orbit.at((i+cut) % len(gaps)))
                    d = 3*(v-x0)
                    for depth in range(1, 19):
                        for span in (8, 19, 128):
                            wu, wv = window(gap, i+1, span, depth), window(gap, i+cut, span, depth)
                            ru, mu = word_crt(*wu, 3, -1)
                            rv, mv = word_crt(*wv, 3, -1)
                            actual = 3*int(v)-1-4*int(u)
                            assert d == actual and actual % gcd(3*mv, 4*mu) == (3*rv-1-4*ru) % gcd(3*mv, 4*mu)
                            assert min(replay(int(u), *wu, -1) + replay(int(v), *wv, -1)) >= seed
                            displacements.add(actual)
                            count += 1
    print("3n-1 controls:", count, "paired reconstructions; exact displacements", sorted(displacements))


def rotation_ceilings():
    """Locate the first certified bin at the least integral 65/41 chain weight."""
    for m in (100, 150, 200, 300, 400):
        numerator = 65**m - 41**m
        denominator = 24 * 41**(m-1)
        weight = (numerator + denominator - 1) // denominator
        assert (weight-1)*denominator < numerator <= weight*denominator

        def crosses(b):
            return m*(weight*(b+1))**48 < 2**b

        # From b=68 onwards the polynomial grows by less than a factor of two.
        low, high = 68, 128
        assert not crosses(low) and 70**48 <= 2*69**48
        while not crosses(high):
            high *= 2
        while high-low > 1:
            mid = (low+high)//2
            if crosses(mid):
                high = mid
            else:
                low = mid
        b = high
        finite_bin = (m*10**110).bit_length()
        assert not crosses(b-1) and crosses(b) and weight*b < 10**100
        assert 2**(finite_bin-1) <= m*10**110 < 2**finite_bin
        print("circuits", m, "weight", weight, "T6 bin/ceiling", b, weight*b,
              "finite bin/ceiling", finite_bin, weight*finite_bin)


def excursion_checks():
    """Replay the 36-bit exceptions and the two directed denominator cutoffs."""
    max_odd = max_endpoint = 0
    for q in range(1, 4097):
        x = (q << 24) - 1
        valleys, rises, _ = trace(x, 3)
        max_odd = max(max_odd, sum(rises))
        max_endpoint = max(max_endpoint, valleys[-1])
    assert (max_odd, max_endpoint) == (43, 33044191892921747)
    assert 2 * 3**23 * 2**36 <= 3 * 2**23 * 2**49
    l2, _ = log_interval(2)
    _, u3 = log_interval(3)
    assert 49*40 + 31*6000 < 190537
    assert Q(17, 2**28) + Q(32, 2**40) < 301994*l2 - 190537*u3
    assert 301994*10590737 - 16785921*190537 == 1
    assert 190537 + 10590737 == 10781274
    assert 46*36 + 42*250000 < 10781274
    assert Q(3, 2**28) + Q(43, 2**36) < 17087915*l2 - 10781274*u3
    assert 17087915*53715833 - 85137581*10781274 == 1
    assert 10781274 + 53715833 == 64497107
    print("36-bit exceptional triples", 4096, "max odd steps", max_odd,
          "max final valley", max_endpoint)


def terminal_cap():
    """For 0 < x < 2^29, 3^128 cannot divide 2^ell*x+1 when ell <= 10781274."""
    modulus = 3**128
    stride = 128
    inverse = pow(1 << stride, -1, modulus)
    residue = modulus - 1
    count = 1 + 10781274 // stride
    smallest = modulus
    for _ in range(count):
        # With ell=stride*i+u, the residue below must equal 2^u*x modulo 3^128.
        assert residue >= 1 << (stride+29)
        smallest = min(smallest, residue)
        residue = residue*inverse % modulus
    print("terminal rise <128:", count, "residue blocks, minimum residue bits", smallest.bit_length())


def penultimate_cap(height, block, last, fall_limit):
    """Exclude a penultimate rise >=height for x<2^29, last rise <=last, sum of two falls <fall_limit.

    Write the falls as i*block+u and j*block+v, with i for the penultimate fall.
    Modulo M=3^height, the terminal equations require
        2^((i+j)*block)*X + 2^(i*block)*Y + Z = 0
    where X=2^(u+v+h)*x, Y=2^u*(2^h-3^h), Z=3^h and 1<=h<=last.
    All cells below include both remainders in their entirety.
    """
    modulus = 3**height
    z_cap = 3**last
    # Multiplication by 3^(last-h) makes the last term independent of h.
    amplification = 3**(last-1)
    x_cap = amplification << (2*block+29+last)
    y_cap = (amplification*z_cap) << block
    inverse = pow(1 << block, -1, modulus)
    quotient_limit = (fall_limit-1)//block
    target_bits = 14500 if height == 15800 else (
        modulus.bit_length()+x_cap.bit_length()-y_cap.bit_length())//2
    parity_cells = distances = 0
    margin = modulus.bit_length()

    for j in range(quotient_limit+1):
        coefficient = pow(2, j*block, modulus)
        # Continued fractions only select multipliers. Compute the centered
        # residue again and independently verify both modular coefficients.
        q = 1
        if coefficient*x_cap+y_cap+z_cap >= modulus//256:
            old_r, r, old_q = modulus, coefficient, 0
            while q.bit_length() < target_bits or q % 2 == 0:
                assert r > 0
                multiplier, next_r = divmod(old_r, r)
                old_r, r = r, next_r
                old_q, q = q, old_q+multiplier*q
        residue = q*coefficient % modulus
        r = residue if 2*residue <= modulus else residue-modulus
        assert q%2 == 1 and (q*coefficient-r)%modulus == 0
        error = abs(r)*x_cap+q*y_cap
        beta = q % modulus

        for i in range(quotient_limit-j+1):
            assert (beta*pow(2, i*block, modulus)-q) % modulus == 0
            if i == 0:
                # The magnitudes force r*X'+q*Y'+q*3^last=0, but the
                # scaled X',Y' are even (u>0 here) and q*3^last is odd.
                assert error+q*z_cap < modulus
                parity_cells += 1
            else:
                terminal_residue = beta*z_cap % modulus
                distance = min(terminal_residue, modulus-terminal_residue)
                assert distance > error, (height, i, j)
                margin = min(margin, distance.bit_length()-error.bit_length())
                distances += 1
            beta = beta*inverse % modulus
    cells = parity_cells+distances
    assert cells == (quotient_limit+1)*(quotient_limit+2)//2
    print("penultimate rise <", height, "for terminal rise <=", last, "and fall sum <", fall_limit,
          "cells", cells, "parity/distance", (parity_cells, distances),
          "minimum distance margin bits", margin)


def descent():
    """Replay the 17 dyadic decisions and the surviving packets in the 28-bit band."""
    lower, upper = 2**22, 2**28
    depth, lane_bits = 17, 54
    slots, remainder = divmod(upper - lower, 2**depth)
    assert remainder == 0 and slots == 2016
    base = 1 << lane_bits
    lane_mask = base - 1
    end = base**slots
    units = (end - 1) // lane_mask
    # Base-B digits of indices are 0, 1, ..., slots-1 from least to most significant.
    indices = (slots*end - base*units) // lane_mask
    below_band = (lower - 1)*units
    overflow_bits = (3 << (lane_bits - 2))*units
    packets = updates = longest = pruned_starts = 0

    def visit(remaining, start, stride, image, slope):
        nonlocal packets, updates, longest, pruned_starts
        # All lifts start + stride*q already visit image + slope*q.
        if image < start and slope <= stride:
            pruned_starts += slots << remaining
            return
        if remaining:
            for bit in (0, 1):
                value = image + bit*slope
                odd = value % 2
                next_value = (3*value + 1)//2 if odd else value//2
                visit(remaining - 1, start + bit*stride, 2*stride,
                      next_value, 3*slope if odd else slope)
            return

        assert image + slope*slots < base
        word = image*units + slope*indices
        assert word & lane_mask == image
        assert word >> (lane_bits*(slots - 1)) == image + slope*(slots - 1)
        packets += 1
        for steps in range(421):
            if word & below_band == word:
                updates += steps
                longest = max(longest, steps)
                return
            # The numerator in every lane fits in 54 bits and is even.
            assert word & overflow_bits == 0
            parity = word & units
            odd_values = word & (lane_mask*parity)
            word = (word + 2*odd_values + parity) >> 1
        raise AssertionError(f"packet exceeded 420 steps at residue {start}")

    visit(depth, lower, 1, lower, 1)
    assert pruned_starts + packets*slots == upper - lower
    assert (packets, updates, longest) == (4228, 937211, 407)
    print("descent band", (lower, upper), "live packets", packets, "lanes", slots,
          "packed updates", updates, "longest packet", longest)


def backward():
    terminal_cap()
    penultimate_cap(height=15800, block=5000, last=1023, fall_limit=180000)
    penultimate_cap(height=15961, block=5000, last=1023, fall_limit=180000)
    penultimate_cap(height=4096, block=1350, last=127, fall_limit=200000)


def main():
    rotation_ceilings()
    excursion_checks()
    small_regression()
    l2, h2 = log_interval(2)
    l3, h3 = log_interval(3)
    tlo, thi = S0*l2 - K0*h3, S0*h2 - K0*l3
    assert 0 < tlo <= thi < Q(4, 10**25)
    r_lower = 1-Q(4, 10**25)
    # Every rotated numerator contains 3^(K-1). For tau=sum(q)*t<1,
    # the resulting rational height is >= 1/[3(exp(tau)-1)] >= (1-tau)/(3*tau).
    rows = 0
    first_distant = None
    for sizes in ((1, 1, 1, 1), (1, 2, 3, 4), (2, 1, 1, 1), (1, 2, 1, 2)):
        tau = sum(sizes)*thi
        ghost_floor = floor((1-tau)/(3*tau))
        assert ghost_floor > 2**75
        far = sizes[3]*(2*K0-S0)//2
        for second in ((), ((0, 13),), ((1, 13),), ((2, 0),), ((2, 13),), ((3, far),)):
            word = Word(K0, S0, sizes, ((0, 0),)+second)
            word.check()
            assert word.gap(0) == 2
            lo, hi = displacement_bounds(word, 1, r_lower)
            # Display a larger, outward-rounded closed interval. Every assertion
            # is tested on rationals, including integer exclusion where reported.
            scale = 10**6
            lower, upper = floor(scale*lo), ceil(scale*hi)
            assert ceil(Q(lower, scale)) > floor(Q(upper, scale))
            u, ds, residue, modulus = local_ablations(word, 1, lo, hi, ghost_floor)
            if sizes == (1, 1, 1, 1) and not second:
                assert 0 < lo <= hi < Q(2, 3)
            if sizes == (1, 2, 3, 4) and second == ((2, 13),):
                first_distant = u, ds, residue, modulus
            print("sizes", sizes, "second", second, "10^6 D in", (lower, upper), "integer strip empty")
            rows += 1
    print("excluded nearest-quarter strips", rows, "; half-strip witnesses", 2*rows)
    print("unequal q=(1,2,3,4), second=(2,13): u, lower/upper D witnesses, D mod M, M", first_distant)

    # A different endpoint can lose all distinguishing power. Two identical
    # half-words force X2=X0, so comparing v=X2 with the first marked u gives
    # D=0. A simultaneous integer representative realizes both local windows.
    blind = Word(K0, S0, (1, 2, 1, 2), ((0, 0), (2, 0)))
    blind.check()
    assert blind.sizes[:2] == blind.sizes[2:] and blind.edits(0) == blind.edits(2)
    assert blind.edits(1) == blind.edits(3) and blind.gap(0) == 2
    lo, hi = displacement_bounds(blind, 2, r_lower)
    assert ceil(lo) == floor(hi) == 0
    half = 3*K0
    wu, wv = window(blind.gap, 1), window(blind.gap, half)
    # Extend the v-cylinder by one circuit so its post-gap point has all eight
    # circuits prescribed at u. Both points have eighteen arriving twos.
    r, m = word_crt(*window(blind.gap, half, span=9), 3, 1)
    v = above(r, m, 2**65)
    u, rem = divmod(3*v+1, 4)
    assert rem == 0 and min(replay(u, *wu, 1) + replay(v, *wv, 1)) == u
    assert max(replay(u, *wu, 1) + replay(v, *wv, 1)) < 2**75
    print("opposite-quarter repeated-half control D=0, u, v", u, v)
    signed_controls()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("main", "backward", "descent"), default="main", nargs="?")
    modes = {"main": main, "backward": backward, "descent": descent}
    modes[parser.parse_args().mode]()
