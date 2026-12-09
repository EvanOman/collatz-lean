#!/usr/bin/env python3
"""Wave 3C. Run python3 -B scripts/wave3_3c.py [tiles|joint|moments|powers|all].

All searches, histogram counts, discrepancies and moment comparisons use integers
or fractions. Decimal logarithms and rounded table entries are for display.
"""
from argparse import ArgumentParser
from bisect import bisect_left
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import chain
from math import comb, gcd, log2
from statistics import median

from wave2_2b import MAPS, random_syracuse, step
from wave2_2d import _greedy_alphabet, _greedy_itinerary, parity_numerator


WIDTH = 27
BASE = 1 << WIDTH
MULTIPLIER = 3**18


def tile_offset(word):
    return parity_numerator(int(word[::-1], 2))


def decoration(length):
    bits = ""
    width = 1
    while len(bits) < length:
        bits += "".join(format(i, f"0{width}b") for i in range(1 << width))
        width += 1
    return bits[:length]


def advance(word, seed):
    for bit in word:
        assert seed % 2 == int(bit)
        seed = step(seed, 3, 1)
    return seed


def tile_digit(group, endpoint, inv, require_jump=False):
    """Minimize the next digit. Positive-only selection still decodes the same free bit."""
    choices = ((((r-endpoint)*inv) % BASE, w) for r,w in group)
    return min((digit,w) for digit,w in choices if digit or not require_jump)


def tile_greedy(classes, count):
    """Track the minimizer over the exact same ordered, decorated alphabets as 2D."""
    decor = decoration(count)
    root = endpoint = offset = jumps = zero_digits = 0
    slope = 1
    digits, deficits, words = [], [], []
    prefixes = (74, 256, count)
    for j in range(count):
        group = classes[j.bit_count() % 2][int(decor[j])::2]
        inv = pow(slope, -1, BASE)
        digit, word = tile_digit(group, endpoint, inv)
        # Check the strengthened construction on this complete prefix independently:
        # its own previous state agrees inductively with the original until divergence.
        assert tile_digit(group, endpoint, inv, require_jump=True) == (digit, word)
        root += digit << (WIDTH * j)
        endpoint = advance(word, endpoint + slope * digit)
        slope *= MULTIPLIER
        offset = MULTIPLIER * offset + (tile_offset(word) << (WIDTH * j))
        depth = WIDTH * (j + 1)
        assert (endpoint << depth) == slope * root + offset
        jumps += digit.bit_count()
        zero_digits += digit == 0
        digits.append(digit)
        if depth >= 200:
            deficits.append(depth - root.bit_length())
        words.append(word)
        if j+1 in prefixes:
            common = gcd(slope - (1 << depth), offset)
            reduced = (slope - (1 << depth) + offset) // common
            print("greedy", j+1, "tiles; jumps", jumps, "zero digits", zero_digits,
                  "boundary deficits min/median/max", (min(deficits), median(deficits), max(deficits)),
                  "median digit", median(digits), "maximum digit", max(digits),
                  "log2((d+c)/2^depth)", round(log2(reduced)-depth, 3))
    short = "".join(words)[:2000]
    assert short == _greedy_itinerary(2000, classes, decor)
    short_root = root % (1 << 2000)
    assert short_root.bit_count() == 688 and short_root.bit_length() == 1986
    print("depth 2000; jumps", short_root.bit_count(), "lift bits", short_root.bit_length())


def least_four_tiles(classes):
    """Exact minimum across every ordered four-tile combination in the *union*.

    Represent a half-word u by its lift r_u and endpoint x_u. Extending by v
    costs k*B^2, k=(r_v-x_u)*M^(-2) mod B^2. A cyclic successor search over
    all transformed right halves minimizes k for each left half.
    """
    tiles = list(chain.from_iterable(classes))
    tiles = [(r, tile_offset(w), (MULTIPLIER*r+tile_offset(w)) // BASE) for r, w in tiles]
    residue_map = {r: c for r, c, _ in tiles}
    inv = pow(MULTIPLIER, -1, BASE)
    mask = BASE - 1
    half_base = BASE**2
    half_mask = half_base - 1
    inv_half = pow(MULTIPLIER**2, -1, half_base)
    # Each pair enumerated in affine coordinates; no 2^54-long array.
    halves = sorted((((((r2-x)*inv & mask)*BASE + r)*inv_half) & half_mask)
                    for r, _, x in tiles for r2, _, _ in tiles)
    assert len(halves) == len(tiles)**2
    best = half_base**2
    cutoff = 1 << 86
    survivors = Counter()
    best_five = None
    for r, _, x in tiles:
        for r2, c2, _ in tiles:
            digit = (r2-x)*inv & mask
            left = r + digit*BASE
            end = (MULTIPLIER*(x + digit*MULTIPLIER) + c2) // BASE
            target = (end*inv_half) & half_mask
            i = bisect_left(halves, target) % len(halves)
            extra = (halves[i] - target) & half_mask
            best = min(best, left + extra*half_base)
            # The allowed upper 54 bits span less than one full circle.
            # Test each four-tile seed below cutoff for two further unrestricted tiles.
            seed = left + extra*half_base
            while seed < cutoff:
                survivors[4] += 1
                x4 = end + extra*(MULTIPLIER**2)
                for _ in range(2):
                    x4 = (MULTIPLIER*x4 + residue_map[x4 & mask]) // BASE
                c5 = residue_map.get(x4 & mask)
                if c5 is not None:
                    survivors[5] += 1
                    best_five = seed if best_five is None else min(best_five, seed)
                    x5 = (MULTIPLIER*x4 + c5) // BASE
                    survivors[6] += (x5 & mask) in residue_map
                i = (i+1) % len(halves)
                next_extra = (halves[i] - target) & half_mask
                if next_extra <= extra:
                    break
                extra = next_extra
                seed = left + extra*half_base
    x = best
    witness = []
    for _ in range(4):
        r = x % BASE
        c = residue_map[r]
        numerator = MULTIPLIER*x + c
        assert numerator % BASE == 0
        witness.append(r)
        x = numerator // BASE
    # Check the full word at the minimum by forward shortcut iteration.
    words = dict(chain.from_iterable(classes))
    assert advance("".join(words[r] for r in witness), best) == x
    print("unrestricted four-tile words", len(tiles)**4, "least seed", best,
          "tile residues", witness, "endpoint", x)
    print("positive starts below", cutoff, "with 4/5/6 unrestricted tiles",
          tuple(survivors[k] for k in (4,5,6)), "least five-tile seed", best_five)
    if best_five is not None:
        x = best_five
        for _ in range(5):
            x = advance(words[x & mask], x)
    return best


def tiles():
    classes = _greedy_alphabet()
    print("tile counts", [len(group) for group in classes])
    all_tiles = list(chain.from_iterable(classes))
    offsets = [tile_offset(w) for _,w in all_tiles]
    residues = sorted(r for r,_ in all_tiles)
    gaps = [(residues[(j+1) % len(residues)] - r) % BASE for j,r in enumerate(residues)]
    low = Fraction(min(offsets), MULTIPLIER-BASE)
    high = Fraction(max(offsets), MULTIPLIER-BASE)
    tail_width = high - low
    slope = Fraction(MULTIPLIER, BASE)
    assert tail_width < min(gaps)
    print("real shadow offset extrema", min(offsets),max(offsets), "min circular gap", min(gaps),
          "tail width", tail_width, "covered fraction", float(tail_width*len(residues)/BASE))
    # Real-window candidates at consecutive times can have a transition defect
    # of magnitude <= slope*tail_width. Congruence modulo 3^5 repairs it exactly.
    assert 3**4 < slope*tail_width < 122 < 3**5
    r0,w0 = min(all_tiles, key=lambda tile: tile_offset(tile[1]))
    c0 = tile_offset(w0)
    x = (MULTIPLIER*r0+c0) // BASE
    digit = (residues[0]-81-x)*pow(MULTIPLIER,-1,BASE) % BASE
    y0 = r0 + BASE*digit
    true_next = advance(w0,y0)
    y1 = true_next + 81
    alpha = (y1+low)/slope
    assert r0 == y0 % BASE and y1 % BASE == residues[0]
    assert low <= alpha-y0 <= high and slope*alpha-y1 == low
    assert (BASE*y1-c0) % 81 == 0 and (BASE*y1-c0) % 243 != 0
    print("two real-window candidates passing mod 81:", y0, y1,
          "true next", true_next, "defect", y1-true_next)
    assert all(len(group[bit::2]) > 1 for group in classes for bit in range(2))
    tile_greedy(classes, 1024)
    least_four_tiles(classes)


def odd_step(x, q, d):
    z = q*x+d
    a = (z & -z).bit_length()-1
    return z >> a, a


def observations(q, d, height, epoch):
    """Exact (S, odd endpoint) including every odd initial seed <= height."""
    data = []
    for n in range(1, height+1, 2):
        x, total = n, 0
        for _ in range(epoch):
            x, a = odd_step(x, q, d)
            total += a
        data.append((total, x))
    return data


def composition_counts(q, d, modulus, epoch, maximum):
    """Count every positive composition of each total, with its endpoint mod M.

    The last part equals 1 or is obtained by incrementing the last part by 1.
    The latter just halves the residue. Start at zero; valid when M divides q^J.
    """
    assert pow(q, epoch, modulus) == 0
    inv_two = (modulus + 1)//2
    half = [(r * inv_two) % modulus for r in range(modulus)]
    last_one = [((q*r+d) * inv_two) % modulus for r in range(modulus)]
    prev = [[0]*modulus for _ in range(maximum+1)]
    prev[0][0] = 1
    for j in range(1, epoch+1):
        new = [[0]*modulus for _ in range(maximum+1)]
        for s in range(j, maximum+1):
            row = new[s]
            for r, (count1, count2) in enumerate(zip(prev[s-1], new[s-1])):
                row[last_one[r]] += count1
                row[half[r]] += count2
            assert sum(row) == comb(s-1, j-1)
        prev = new
    return prev


def check_complete_fibers():
    """One odd seed class modulo 2^(S+1) for each exact valuation tuple."""
    for q,d in MAPS:
        for total in range(3, 10):
            epoch, modulus = 3, q**2
            observed = Counter(x % modulus for s,x in observations(q,d,(1 << (total+1))-1, epoch)
                               if s == total)
            expected = composition_counts(q,d,modulus,epoch,total)[total]
            assert [observed[r] for r in range(modulus)] == expected


def joint_metrics(observed, counts, q, epoch, modulus, uniform, reference=None):
    """TV joint, S alone, E_emp(S) TV(r|S), all exactly, uncensored geometric tail."""
    sample = sum(map(sum, observed.values()))
    joint_overlap = Fraction(0)
    total_overlap = Fraction(0)
    conditional_tv = Fraction(0)
    residue_observed = [0]*modulus
    for s, row in observed.items():
        tuples = comb(s-1, epoch-1)
        size = sum(row)
        # For q=5 mod 3^b, an independent uniform initial residue stays uniform
        # even given the tuple. The extra modulus cancels via this common denominator.
        scale = modulus if uniform else 1
        reference_row = [tuples]*modulus if uniform else counts[s]
        joint_den = (1 << s) * scale
        cond_den = tuples * scale
        joint_overlap += Fraction(sum(min(e*joint_den, sample*c)
                                      for e,c in zip(row, reference_row)), sample*joint_den)
        total_overlap += min(Fraction(size,sample), Fraction(tuples,1 << s))
        conditional_tv += Fraction(sum(abs(e*cond_den - size*c) for e,c in zip(row,reference_row)),
                                   2*sample*cond_den)
        for r, e in enumerate(row):
            residue_observed[r] += e
    joint_tv = 1-joint_overlap
    total_tv = 1-total_overlap
    assert total_tv <= joint_tv <= total_tv + conditional_tv
    residue_tv = None
    if reference:
        ref, den = reference
        residue_tv = Fraction(sum(abs(x*den-sample*y) for x,y in zip(residue_observed,ref)), 2*den*sample)
        assert residue_tv <= joint_tv
    return residue_tv, total_tv, conditional_tv, joint_tv


def joint(cells, heights, epochs, precision):
    check_complete_fibers()
    print("map J H modulus | TV(endpoint), TV(S), mean conditional TV(endpoint|S), TV(joint)")
    for q,d in MAPS:
        for epoch in epochs:
            data = observations(q,d,max(heights),epoch)
            maximum = max(s for s,_ in data)
            ternary = (precision,) if precision else range(1,min(epoch,5)+1)
            families = [(3,b) for b in ternary]
            if q == 5:
                quinary = (precision,) if precision else range(1,min(epoch,3)+1)
                families += [(5,b) for b in quinary]
            for base,b in families:
                modulus = base**b
                uniform = base != q
                counts = None if uniform else composition_counts(q,d,modulus,epoch,maximum)
                if base == 3:
                    reference = random_syracuse(q,d,b)
                else:
                    # q^b precision forgets the start after b epochs. Aggregate the
                    # full geometric tail for each exponent residue modulo ord_M(2).
                    reference = stationary_residues(q,d,b)
                for height in heights:
                    histogram = defaultdict(lambda: [0]*modulus)
                    for s,x in data[:(height+1)//2]:
                        histogram[s][x % modulus] += 1
                    metrics = joint_metrics(histogram,counts,q,epoch,modulus,uniform,reference)
                    print((q,d),epoch,height,modulus,*(f"{float(v):.6f}" for v in metrics))
                    if cells:
                        for s,row in sorted(histogram.items()):
                            ref = [comb(s-1,epoch-1)]*modulus if uniform else counts[s]
                            den = sum(ref)
                            for r,(e,c) in enumerate(zip(row,ref)):
                                print("cell",q,d,epoch,height,modulus,s,r,e,c,den)


def stationary_residues(q,d,b):
    modulus = q**b
    order = 1
    while pow(2,order,modulus) != 1:
        order += 1
    den = (1 << order)-1
    law = [1]+[0]*(modulus-1)
    for _ in range(b):
        nxt = [0]*modulus
        for a in range(1,order+1):
            inv = pow(2,-a,modulus)
            for r,mass in enumerate(law):
                nxt[(inv*(q*r+d)) % modulus] += mass << (order-a)
        law = nxt
    assert sum(law) == den**b
    return law, den**b


def moment(q,d,m,height):
    """Resolve the full initial interval via the first odd start and its odd epochs.

    If n=2^e y, then o_m(n)>=j precisely when e+S_(j-1)(y)<m. Partition the
    indicator again by the odd endpoint. This preserves the exact tilted mass.
    """
    cells = Counter()
    direct = 0
    modulus = 3**3
    for n in range(1,height+1):
        e = (n & -n).bit_length()-1
        y, s, j = n >> e, 0, 1
        while e+s < m:
            cells[j,e,s,y % modulus] += 1
            y,a = odd_step(y,q,d)
            s += a
            j += 1
        x,o = n,0
        for _ in range(m):
            o += x % 2
            x = step(x,q,d)
        assert j-1 == o
        direct += 1 << o
    tails = Counter()
    for (j,e,s,r),size in cells.items():
        assert e+s < m and 0 <= r < modulus
        tails[j] += size
    weighted = height + sum((1 << (j-1))*size for j,size in tails.items())
    assert weighted == direct
    ratio = Fraction(weighted << m, height*3**m)
    # Compare individual tail contributions to a complete parity period.
    period_tail = 0
    excesses = []
    for j in range(m,0,-1):
        period_tail += comb(m,j)
        excesses.append((((tails[j] << m) - height*period_tail) << (j-1), j))
    assert sum(ex for ex,_ in excesses) == (weighted << m) - height*3**m
    ex,j = max(excesses)
    return ratio, (j,tails[j],Fraction(ex,height*3**m)), weighted


def moments():
    print("map m H R; j with largest signed excess over uniform parity, tail count, contribution to R-1")
    for q,d in MAPS:
        for m,height in ((45,1),(45,83),(45,4095),(64,4095),(96,83),(12,4096)):
            ratio,(j,tail,ex),mass = moment(q,d,m,height)
            if (q,d,m,height) == (3,1,45,83):
                assert mass == 42060480512
            if height == 2**m:
                assert ratio == 1
            if (q,d,height) == (3,-1,1):
                assert ratio == Fraction(4,3)**m
            print((q,d),m,height,f"{float(ratio):.9g}",j,tail,f"{float(ex):.9g}")


def power_tradeoff():
    """Check every transition of two disjoint-occurrence density certificates."""
    cases = [
        (("111", "110"*3), 8, 5, 11, [0, 3, 6, 1, 4, 7, 2, 5, 8], "11011010"),
        (("111", "110"*3, "101"*3), 5, 3, 8,
         [0, 2, 1, 4, 3, 1, 5, 3, 2, 5, 4, 2, 6, 4, 3, 6], "11010"),
    ]
    for patterns, den, num, penalty, potential, avoider in cases:
        states = sorted({p[:i] for p in patterns for i in range(len(p))},
                        key=lambda s: (len(s), s))
        phi = dict(zip(states, potential, strict=True))
        transitions = {}
        for state in states:
            for bit in "01":
                suffix = state + bit
                hit = suffix.endswith(patterns)
                dest = "" if hit else max((q for q in states if suffix.endswith(q)), key=len)
                assert den*int(bit) - num <= penalty*hit + phi[dest] - phi[state]
                transitions[state, bit] = (dest, hit)

        def scan(word, state=""):
            hits = 0
            for bit in word:
                state, hit = transitions[state, bit]
                hits += hit
            return state, hits

        # All positions modulo one period, including occurrences that cross its end.
        probe = avoider * (1 + (max(map(len, patterns)) + len(avoider)-1)//len(avoider))
        assert all(p not in probe for p in patterns)
        assert den*avoider.count("1") == num*len(avoider)
        attained = "110110111"
        assert scan(attained) == ("", 1)
        assert den*attained.count("1") - num*len(attained) == penalty
        print("cubes", patterns, "states", len(states), "score coefficients", (den,num),
              "per hit", penalty, "boundary", max(potential)-phi[""], "avoiding period", avoider)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("part",choices=("tiles","joint","moments","powers","all"),nargs="?",default="all")
    parser.add_argument("--cells",action="store_true",help="print all residue counts for each observed total")
    parser.add_argument("--height",type=int,help="upper seed for the joint-law experiment")
    parser.add_argument("--epoch",type=int,help="number of odd steps for the joint-law experiment")
    parser.add_argument("--precision",type=int,help="single residue exponent for the joint laws (at most the epoch)")
    args = parser.parse_args()
    heights = (83,4095,65535) if args.height is None else (args.height,)
    epochs = (5,12,24) if args.epoch is None else (args.epoch,)
    if min(heights) < 1 or min(epochs) < 1:
        parser.error("height and epoch must be positive")
    if args.precision is not None and not 1 <= args.precision <= min(epochs):
        parser.error("precision must be positive and at most every selected epoch")
    if args.part in ("tiles","all"):
        tiles()
    if args.part in ("joint","all"):
        joint(args.cells,heights,epochs,args.precision)
    if args.part in ("moments","all"):
        moments()
    if args.part in ("powers","all"):
        power_tradeoff()


if __name__ == "__main__":
    main()
