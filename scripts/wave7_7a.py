"""Independent exact arithmetic for the Wave 7A circuit and boundary certificates."""

import argparse
from fractions import Fraction as Q
from math import gcd

from wave3_3b import Orbit, word_crt
from wave5_5a import above, affine, log_interval
from wave5_5d import _circuit_log_bounds
from wave6_6a import Word, compose, displacement_bounds, replay, window


def ghost_exponents():
    lo2, hi2 = _circuit_log_bounds(2, 950)
    lo3, hi3 = _circuit_log_bounds(3, 950)
    x = lo3 / hi2
    p, q, s, k = 0, 1, 1, 0
    for _ in range(1000):
        a = int(x)
        p, q, s, k = q, p + a*q, k, s + a*k
        if 0 < q*lo2-k*hi3 <= q*hi2-k*lo3 < Q(1, 2**800):
            return k, q
        x = 1 / (x-a)
    raise ArithmeticError("no certified convergent")


def check_small_quarters(sizes, edits):
    """Expand the same four cuts at a small convergent, including both endpoints."""
    word = Word(17, 27, sizes, tuple((j, 0) for j in edits))
    word.check()
    r, h = Q(3**17, 2**27), Q(3, 4)**word.tail
    offset = 0
    maps = []
    for j, size in enumerate(sizes):
        length = size*word.k
        gaps = [word.gap(i) for i in range(offset, offset+length)]
        a, b = affine(gaps, 1)
        assert a == r**size and b == 1+(5+Q(2,9)*(j in edits))*a-6*h**size
        maps.append((a,b))
        offset += length
    orbit = Orbit([word.gap(i) for i in range(offset)])
    slope, shift = compose(maps)
    x = shift/(1-slope)
    assert x == Q(orbit.at(0), orbit.den)
    offset = 0
    for (a,b), size in zip(maps, sizes):
        offset += size*word.k
        x = a*x+b
        assert x == Q(orbit.at(offset % len(orbit.word)), orbit.den)


def ghost_boundaries():
    k, s = ghost_exponents()
    eps = Q(1, 2**800)
    fixtures = [
        ((1, 2, 1, 2), (0, 2), 2, 19, (11, 10, 7, 14), (6, 9)),
        ((14, 1, 1, 39), (0, 1), 1, 23, (13, 19, 16, 3), (15, 18)),
    ]
    for sizes, edits, i, p, expected, strip in fixtures:
        check_small_quarters(sizes, edits)
        word = Word(k, s, sizes, tuple((j, 0) for j in edits))
        word.check()
        # At index i mark v, then w one quarter later. Both coarse
        # displacements use the identical integer representative for u.
        r = pow(3, k, p) * pow(2, -s, p) % p
        h = pow(3 * pow(4, -1, p), word.tail, p)
        maps = []
        for j, size in enumerate(sizes):
            a = pow(r, size, p)
            b = 1 + (5 + 2*(j in edits)*pow(9, -1, p))*a - 6*pow(h, size, p)
            maps.append((a, b % p))
        a, b = maps[i]
        e, f = (v % p for v in compose(maps[i+1:] + maps[:i]))
        assert (a, b, e, f) == expected
        D, N = (1-a*e) % p, ((1-e)*b+(a-1)*f) % p
        assert (D, N) == (0, 4)
        assert 3*N % p != 0

        exact_lower = 1-eps  # exp(-t) >= 1-t; 0 < t < eps
        original = displacement_bounds(word, i, exact_lower)
        additional = displacement_bounds(word, i+1, exact_lower)
        assert -1 < original[0] <= 0 <= original[1] < 1
        assert strip[0] < additional[0] <= additional[1] < strip[1]
        if sizes == (1, 2, 1, 2):
            assert maps[:2] == maps[2:]
        # Each coarse strip individually contains integers. Their joint integer
        # lattice requires D_w-D_v = 3*(W-V), which neither strip allows.
        assert all(dw % 3 for dw in range(strip[0]+1, strip[1]))
        wv = window(word.gap, k*sum(sizes[:i]), span=9)
        v = above(*word_crt(*wv, 3, 1), 2**128)
        u = (3*v+1)//4
        assert 3*v+1 == 4*u
        for n, phase in ((u, 1), (v, k*sum(sizes[:i]))):
            assert max(replay(n, *window(word.gap, phase), 1)) < 2**792
        print(f"{sizes}  p={p}  normalized arcs={expected}  D,N={D},{N}"
              f"  third strip={strip}  old integer displacement=0")


def signed_controls():
    checks = 0
    for seed, gaps in ((5, (1, 2)), (17, (1, 1, 1, 2, 1, 1, 4))):
        n = len(gaps)
        orbit = Orbit(list(gaps), c=-1)
        assert orbit.den == 1 and orbit.least == seed
        gap = lambda i: gaps[i % n]
        for start in range(n):
            if gap(start) != 2:
                continue
            x, u = orbit.at(start), orbit.at((start+1) % n)
            assert 4*u == 3*x-1
            for i in range(start+1, start+n+1):
                for j in range(i+1, i+n+1):
                    v, w = orbit.at(i % n), orbit.at(j % n)
                    forward = [gap(a) for a in range(i, j)]
                    back = [gap(a) for a in range(j, i+n)]
                    a, b = affine(forward, -1)
                    e, f = affine(back, -1)
                    assert a*v+b == w and e*w+f == v
                    assert (1-a*e)*(w-v) == (1-e)*b+(a-1)*f
                    assert (3*w-1-4*u)-(3*v-1-4*u) == 3*(w-v)
                    checks += 1
    print(checks, "signed triples retained over all secondary cuts of the 5 and 17 cycles")


def excursion_cuts():
    lo2, hi2 = log_interval(2)
    lo3, hi3 = log_interval(3)
    first = (16785921, 10590737, 301994, 190537)
    second = (85137581, 53715833, 17087915, 10781274)
    third = (85137581, 53715833, 102225496, 64497107)
    fourth = (85137581, 53715833, 187363077, 118212940)
    fifth = (357638239, 225644606, 272500658, 171928773)
    cases = [
        # m, floor bits, threshold bits, forced high count, previous K, B, E, parents
        (50, 28, 36, 33, 190537, 36, 5800, first),
        (50, 28, 36, 49, 10781274, 36, 219000, second),
        (66, 29, 40, 32, 190537, 40, 6000, first),
        (55, 29, 36, 49, 10781274, 36, 219000, second),
        (55, 29, 36, 51, 64497107, 36, 820000, third),
        (55, 29, 36, 53, 118212940, 36, 2000000, fourth),
    ]

    def cut(window, parents):
        p, q, P, D = parents
        assert P*q-p*D == 1 and p*hi2-q*lo3 < 0 < window < P*lo2-D*hi3
        return q+D

    for m, floor, threshold, h, old, B, E, parents in cases:
        assert m*B+(h-1)*E < old
        gap = Q(m-h, 2**floor)+Q(h, 2**threshold)
        bound = cut(gap, parents)
        print(f"m≤{m}, floor={floor}, {h} high terms at {threshold} bits"
              f" (or all high), K≥{bound}")
    assert cut(Q(69, 2**30)+Q(32, 2**40), first) == 10781274
    assert cut(Q(55, 2**36), fifth) == 397573379
    def five36(n):
        return 43+61+6382284+cost(n, 3738000)

    def six49(n):
        return 61+10492284+cost(n, 6143000)

    def six36(n):
        return 43+six49(n)

    assert (six36(0), five36(4), five36(6)) == (10492388, 40163675, 100459988)
    assert six49(2) == 26371773 < 64497107
    assert six36(6) == 165098310 < 171928773
    assert six49(7) == 261053337 < 397573379
    assert 6382284+cost(11, 3738000) < 10**12

    floor = 5 * 2**27
    for m, high, threshold, parents, expected in (
        (75, 32, 40, first, 10781274), (56, 49, 36, second, 64497107),
        (56, 51, 36, third, 118212940), (56, 53, 36, fourth, 171928773),
    ):
        assert cut(Q(m-high, floor)+Q(high, 2**threshold), parents) == expected
    assert 56*36+54*3100000 < 171928773
    assert 56*49+53*3120000 < 171928773
    assert cut(Q(1, floor)+Q(1, 2**36)+Q(54, 2**49), fifth) == 397573379
    assert six36(7) == 261053380 < 397573379
    assert 56*49+54*5000000 < 397573379
    sixth = (9809721694, 6189245291, 630138897, 397573379)
    assert cut(Q(1, 2**36)+Q(55, 2**49), sixth) == 6586818670
    assert six49(8) == 412794008 < 6586818670
    assert 6382284+cost(12, 3738000) < 10**12
    assert 276000000000*373 < 2*10**14
    print("m≤56, simultaneous 36- and 49-bit counts give K≥6,586,818,670")


def odd_floor_thresholds():
    lo2, hi2 = log_interval(2)
    lo3, hi3 = log_interval(3)
    for s, k, minimum, restricted_m in (
        (75235, 47468, 1247401429, 11735), (125743, 79335, 6217784782, 3934)
    ):
        low, high = s*lo2-k*hi3, s*hi2-k*lo3
        assert 9*(minimum-1)*high < s+k < 9*minimum*low
        assert restricted_m < 2**30*low <= 2**30*high < restricted_m+1
        print(f"9FΛ cutoff for S/K={s}/{k}: F={minimum}; "
              f"reciprocal bound at 2^30 covers m≤{restricted_m}")


def phase_window():
    """Check the finite 36-phase coefficient for the proposed Wave 8 gap bound."""
    phase = {0: Q(1)}
    for d in range(1, 36):
        value = 3**d
        phase[d] = Q(value, 1 << (value.bit_length()-1))
        phase[-d] = 2/phase[d]
    averages = [sum(1/phase[j-i] for j in range(36))/36 for i in range(36)]
    assert averages.index(max(averages)) == 11
    assert max(averages) == Q(1963999721309783479, 2665339502805909504) < Q(737, 1000)
    lo2, _ = log_interval(2)
    _, hi3 = log_interval(3)
    assert Q(737001, 10**6) * 47468 / (3*2**30) < 75235*lo2-47468*hi3
    print("Wave 8 phase-window coefficient", max(averages), "at anchor 11")


def cost(m, h, triple=True):
    heights = []
    for _ in range(m):
        heights.append(h)
        h = 1584963*h//10**6+1
        if len(heights) >= 2:
            h = min(h, 5*heights[-2]//2+11)
        if triple and len(heights) >= 3:
            h = min(h, 3952211*heights[-3]//10**6+320)
    return sum(heights)


def growth():
    lo2, hi2 = _circuit_log_bounds(2, 500)
    lo3, hi3 = _circuit_log_bounds(3, 500)
    for m, b, g in zip((100, 150, 200, 300, 400, 500),
                       (3806, 5427, 7041, 10259, 13469, 16675),
                       (90, 123, 157, 223, 291, 358)):
        weight_q = Q(65**m-41**m, 24*41**(m-1))
        weight = -(-weight_q.numerator//weight_q.denominator)
        assert m*(weight*(b+1))**48 < 2**b
        T = cost(m, b)+1
        x = lo3/hi2
        p, q, P, Qn = 0, 1, 1, 0
        while True:
            a = int(x)
            p, q, P, Qn = q, p+a*q, Qn, P+a*Qn
            lo, hi = q*lo2-Qn*hi3, q*hi2-Qn*lo3
            if T <= Qn and max(abs(lo), abs(hi))*10*T <= 1:
                break
            x = 1/(x-a)
        assert gcd(q, Qn) == 1 and 2*m*Qn <= 2**g
        print(f"m={m}  T6={T}  determinant={cost(m,g)+1}"
              f"  T6/pair-only={float(Q(T, cost(m,b,False)+1)):.5f}")


# (shortcut steps, image stride, image residue, smaller seed)
INVERSE_ROWS = ((6, 243, 182, 47), (8, 2187, 1640, 191),
                (5, 81, 20, 7), (10, 19683, 14762, 767), (7, 729, 182, 31),
                (5, 81, 71, 27), (12, 177147, 132860, 3071), (9, 6561, 1640, 127),
                (13, 531441, 132860, 2047), (2, 9, 8, 3))


def surviving_classes(depth, lower, use_predecessor=False, discarded=None):
    """Yield packet progressions and count the whole dyadic classes discharged early."""
    modulus = 3 if use_predecessor else 1
    if use_predecessor:
        for steps, image_stride, residue, seed in INVERSE_ROWS:
            value, gain = seed, 1
            for _ in range(steps):
                odd = value % 2
                gain *= 3 if odd else 1
                value = (3*value + 1 if odd else value)//2
            assert (value, gain) == (residue, image_stride)
            assert 0 < seed and residue < image_stride and image_stride*seed < (residue << steps)

    def walk(left, start, stride, image, slope):
        if image < start and slope <= stride:
            if discarded is not None:
                discarded["descent"] += 1 << left
            return
        if (use_predecessor and image % 3 == 2 and slope % 3 == 0
                and 2*image <= 3*start and 2*slope <= 3*stride):
            if discarded is not None:
                discarded["merge"] += 1 << left
            return
        if use_predecessor and any(
                image % g == r and slope % g == 0 and
                (image << steps) <= g*start and (slope << steps) <= g*stride
                for steps, g, r, _ in INVERSE_ROWS):
            if discarded is not None:
                discarded["inverse"] += 1 << left
            return
        if not left:
            yield image, slope
            return
        for bit in (0, 1):
            value = image + bit*slope
            odd = value % 2
            yield from walk(left-1, start+bit*stride, 2*stride,
                            (3*value+1 if odd else value)//2,
                            3*slope if odd else slope)

    for r in range(modulus):
        yield from walk(depth, lower+r, modulus, lower+r, modulus)


def coalescence_probe():
    """Count residual 17-bit progressions with a verified smaller affine preimage."""
    depth, floor = 17, 2**28
    preimages = {}
    # For a residue x mod 2^d, the shortcut image of x+2^d*j is y+3^k*j.
    for d in range(1, depth+1):
        width = 1 << d
        for x in range(width):
            y, k = x, 0
            for _ in range(d):
                k += y % 2
                y = (3*y+1 if y % 2 else y)//2
            div, rem = divmod(y, 3**k)
            candidate = (d, x-width*div, x, y)
            key = k, rem
            if key not in preimages or candidate < preimages[key]:
                preimages[key] = candidate
    live = merged = 0

    def visit(left, a, m, b, s):
        nonlocal live, merged
        if b < a and s <= m:
            return
        if left:
            for bit in (0, 1):
                y = b+bit*s
                visit(left-1, a+bit*m, 2*m, (3*y+1 if y % 2 else y)//2,
                      3*s if y % 2 else s)
            return
        live += 1
        t, g = 0, 1
        while s % g == 0:
            entry = preimages.get((t, b % g))
            if entry:
                d, b0, x0, y0 = entry
                width = 1 << d
                a1, m1 = b0+width*(b//g), width*(s//g)
                if 0 < a1 < a and m1 <= m:
                    assert (a1-x0) % width == 0 and y0+g*((a1-x0)//width) == b
                    assert m1 % width == 0 and g*(m1//width) == s
                    merged += 1
                    return
            t, g = t+1, 3*g

    visit(depth, floor, 1, floor, 1)
    assert (live, merged) == (4228, 1729)
    print(f"smaller-preimage witnesses on {merged}/{live} residual 17-bit packets")


def sieve_depths():
    for depth in (17, 19, 20, 21):
        n = sum(1 for _ in surviving_classes(depth, 2**28))
        print(f"depth={depth} surviving classes={n}/{2**depth}"
              f" ({100*n/2**depth:.3f}%), remaining starts to 2^30={n*(3 << (28-depth))}")


def packed_replay(bits, depth, wide_steps, use_predecessor=True):
    """Replay every cylinder, packed update, and scalar fallback in the stated band."""
    base, lower = 2**54, 2**28
    modulus = 3 if use_predecessor else 1
    classes = modulus * 2**depth
    requested = 2**(30 if bits is None else bits)
    slots = (requested - lower + classes - 1)//classes
    upper = lower + slots*classes
    units = (base**slots-1)//(base-1)
    indices = (slots*base**slots-base*units)//(base-1)
    low, safe, half = (lower-1)*units, (2**52-1)*units, (2**53-1)*units
    jumps = []
    for residue in range(256):
        z, odds = residue, 0
        for _ in range(8):
            odds += z % 2
            z = (3*z+1 if z % 2 else z)//2
        jumps.append((3**odds, z))

    def tail(word):
        active = total = longest = 0
        for _ in range(slots):
            y = word & (base-1)
            word >>= 54
            n = 0
            if y >= lower:
                active += 1
            while y >= lower and n < 128:
                slope, intercept = jumps[y % 256]
                y = slope*(y >> 8) + intercept
                n += 1
            assert y < lower
            total += n
            longest = max(longest, n)
        return active, total, longest

    discarded = {"descent": 0, "merge": 0, "inverse": 0}
    count = total = longest = guards = scalar_lanes = scalar_jumps = max_jumps = 0
    for image, slope in surviving_classes(depth, lower, use_predecessor, discarded):
        assert image + slots*slope < base
        word = image*units + slope*indices
        for steps in range(wide_steps+1):
            if steps < wide_steps and word & low == word:
                break
            if steps == wide_steps or word & safe != word:
                guards += int(steps < wide_steps)
                lanes, extra, maximum = tail(word)
                scalar_lanes += lanes
                scalar_jumps += extra
                max_jumps = max(max_jumps, maximum)
                break
            odd = word & units
            word = ((word + 2*(word & ((base-1)*odd)) + odd) >> 1) & half
        count += 1
        total += steps
        longest = max(longest, steps)
    descended = discarded["descent"]*slots
    merged = discarded["merge"]*slots
    inverse = discarded["inverse"]*slots
    assert descended + merged + inverse + slots*count == upper-lower
    if (bits, depth, wide_steps, use_predecessor) == (None, 15, 420, True):
        assert (upper, slots, descended, merged, inverse, count, total, longest, guards,
                scalar_lanes, scalar_jumps, max_jumps) == (
                1073741824, 8192, 495861760, 284688384, 11616256, 1604, 372739, 374, 21, 17158, 54258, 30)
    print(f"verified [{lower},{upper}) depth={depth} lanes={slots} packets={count}"
          f" pointwise starts={descended} one-odd merges={merged} table merges={inverse}"
          f" updates={total} maximum={longest}"
          f" guard fallbacks={guards} scalar lanes={scalar_lanes} eight-step jumps={scalar_jumps}"
          f" maximum jumps={max_jumps}")


if __name__ == "__main__":
    modes = {"ghosts": ghost_boundaries, "signed": signed_controls,
             "growth": growth, "floors": odd_floor_thresholds, "depths": sieve_depths, "excursions": excursion_cuts,
             "merge": coalescence_probe, "phase": phase_window}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", nargs="?", choices=["all", "descent", *modes], default="all")
    parser.add_argument("--bits", type=int, choices=(29, 30, 31, 32))
    parser.add_argument("--depth", type=int, choices=range(14, 22))
    parser.add_argument("--wide-steps", type=int, choices=(64, 88, 420, 620))
    parser.add_argument("--forward-only", action="store_true",
                        help="use one forward-only root (defaults: 30 bits, depth 21, 620 steps)")
    args = parser.parse_args()
    mode = args.mode
    if mode == "descent":
        packed_replay(30 if args.bits is None and args.forward_only else args.bits,
                      args.depth or (21 if args.forward_only else 15),
                      args.wide_steps or (620 if args.forward_only else 420),
                      not args.forward_only)
    for name, action in modes.items():
        if mode in ("all", name):
            action()
