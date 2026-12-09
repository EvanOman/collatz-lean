#!/usr/bin/env python3
"""Exact red-team experiments for Wave 2D. Uses only the Python standard library."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from math import comb, gcd, isqrt, prod
from random import Random


def parity_numerator(mask, multiplier=3):
    """C for chronological parity bits, bit zero first."""
    value = 0
    while mask:
        bit = mask & -mask
        value = multiplier * value + bit
        mask -= bit
    return value


def half_words(length, weight, multiplier):
    """Enumerate exactly the (C, mask) pairs of one weight without a 2^length loop."""
    def visit(first, left, value, mask):
        if left == 0:
            yield value, mask
            return
        for position in range(first, length - left + 1):
            bit = 1 << position
            yield from visit(position + 1, left - 1, multiplier * value + bit, mask | bit)
    return list(visit(0, weight, 0, 0))


def divisors(factors):
    result = {1}
    for prime in factors:
        result |= {d * prime for d in result}
    return sorted(result)


def binary_gap_halves(length, twos):
    """Encode each permitted gap half as an ordinary parity mask of fixed span."""
    def visit(left, extra, position, value, mask):
        if left == 0:
            yield value, mask
            return
        bit = 1 << position
        value = 3 * value + bit
        if extra < left:
            yield from visit(left-1, extra, position+1, value, mask | bit)
        if extra:
            yield from visit(left-1, extra-1, position+2, value, mask | bit)
    return list(visit(length, twos, 0, 0, 0))


def cycle_mitm(k, s, factors, multiplier=3, offset=1, binary_gaps=False):
    """Optimize d over all cyclic (k,s)-words or all such words with gaps in {1,2}."""
    det = abs(2**s - multiplier**k)
    assert prod(factors) == det
    # Trial verification of the supplied factorizations covers every divisor.
    assert all(p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))
               for p in factors)
    if binary_gaps:
        assert multiplier == 3 and k <= s <= 2*k
        left_k = k // 2
        left_twos = (s-k) * left_k // k
        h = left_k + left_twos
        right_k = k-left_k
        left = binary_gap_halves(left_k, left_twos)
        right = binary_gap_halves(right_k, s-k-left_twos)
        assert len(left) == comb(left_k, left_twos) and len(right) == comb(right_k, s-k-left_twos)
        population = comb(k, s-k)
    else:
        h = s // 2
        left_k = k * h // s
        right_k = k - left_k
        left = half_words(h, left_k, multiplier)
        right = half_words(s - h, right_k, multiplier)
        assert len(left) == comb(h, left_k) and len(right) == comb(s - h, right_k)
        population = comb(s, k)
    for denominator in divisors(factors):
        target = det // denominator
        scale = multiplier**right_k
        table = {(scale * value) % target: mask for value, mask in left}
        for value, mask in right:
            needed = (-(value << h)) % target
            if needed not in table:
                continue
            witness = table[needed] | (mask << h)
            num = parity_numerator(witness, multiplier)
            assert det // gcd(num, det) == denominator and witness.bit_count() == k
            # Replay the reduced cycle, including the prescribed branch at every bit.
            state = offset * num // gcd(num, det) * (1 if 2**s > multiplier**k else -1)
            initial = state
            for i in range(s):
                assert state % 2 == witness >> i & 1
                state = (multiplier * state + offset * denominator if state % 2 else state) // 2
            assert initial == state and initial > 0
            word = ''.join(str(witness >> i & 1) for i in range(s))
            print("binary-gap MITM" if binary_gaps else "full MITM",
                  (multiplier, offset, k, s), "words", population,
                  "halves", (len(left), len(right)), "min d", denominator, "word", word)
            return denominator
    raise AssertionError("the modulus 1 should match")


def gap_numerator(word):
    value = offset = 0
    for gap in word:
        value = 3 * value + (1 << offset)
        offset += gap
    return value


def phase_data(word):
    """All odd starts plus all compressed phases, numerator over a common D."""
    det = (1 << sum(word)) - 3**len(word)
    assert det > 0 and gcd(sum(word), len(word)) == 1
    initial = value = gap_numerator(word)
    odd, phases = [], []
    for gap in word:
        assert value % 2 == 1
        odd.append(value)
        phases.append(value)
        value = 3 * value + det
        for _ in range(gap - 1):
            assert value % 4 == 0
            value //= 2
            phases.append(value)
        value //= 2
    assert value == initial and len(set(phases)) == sum(word)
    return det, odd, phases


def dyadic_spacing(phases, det):
    """Smallest |x-y|/2^v2(x-y) over all compressed phase pairs.

    At depth b compare adjacent sorted values in each residue class mod 2^b.
    Further splitting reaches the full valuation of every difference.  A group
    pair not adjacent cannot improve the smallest real separation at that depth.
    """
    groups = [sorted(phases)]
    smallest = None
    depth = 0
    while groups:
        next_groups = []
        for group in groups:
            delta = min(b - a for a, b in zip(group, group[1:]))
            scaled = delta >> depth
            assert scaled << depth == delta
            if smallest is None or scaled < smallest:
                smallest = scaled
            zero, one = [], []
            for value in group:
                (one if (value >> depth) & 1 else zero).append(value)
            next_groups.extend(part for part in (zero, one) if len(part) > 1)
        groups = next_groups
        depth += 1
    return Fraction(smallest, det), depth - 1


def mixed_spacing(phases, det):
    """Minimum positive difference after removing its entire 2- and 3-parts.

    At each pair of exponents, sort by real size within the residue class.
    Adjacent pairs give its true minimum gap. Every pair reaches a class and
    depth with exactly its two valuations; extra classes only enlarge its ratio.
    """
    binary = [sorted(phases)]
    least = None
    two = 1
    while binary:
        ternary = binary
        three = 1
        while ternary:
            next_ternary = []
            scale = two * three
            for group in ternary:
                delta = min(b-a for a, b in zip(group, group[1:]))
                value = delta // scale
                assert value * scale == delta
                if least is None or value < least:
                    least = value
                children = defaultdict(list)
                for v in group:
                    children[v % (3*three)].append(v)
                next_ternary.extend(g for g in children.values() if len(g) > 1)
            ternary = next_ternary
            three *= 3
        next_binary = []
        for group in binary:
            zero, one = [], []
            for v in group:
                (one if v & two else zero).append(v)
            next_binary.extend(g for g in (zero, one) if len(g) > 1)
        binary = next_binary
        two *= 2
    return Fraction(least, det)


def gap_spacing(word, odd, det):
    """Test each distinct equal gap-window class at every nonvacuous length."""
    k = len(word)
    extended = word * 2
    width = max(odd) - min(odd)
    counts = []
    minimum = None
    smallest_capacity = None
    for t in range(k + 1):
        groups = defaultdict(list)
        for i in range(k):
            groups[tuple(extended[i:i+t])].append(odd[i])
        counts.append(len(groups))
        capacity = 0
        for block, group in groups.items():
            period = 1 << (1 + sum(block))
            capacity += 1 + width // (det * period)
            if len(group) > 1:
                group.sort()
                delta = min(b-a for a, b in zip(group, group[1:]))
                assert delta % period == 0
                ratio = Fraction(delta // period, det)
                if minimum is None or ratio < minimum:
                    minimum = ratio
        if smallest_capacity is None or capacity < smallest_capacity:
            smallest_capacity = capacity
        if len(groups) == k:
            break  # All longer factors are also unique. Their capacity is >=k.
    return counts, minimum, smallest_capacity


def switch_family(k, s, switches, rng):
    """Random gap composition with a net up- and downswing. Switch disjoint pairs."""
    base = [1] * k
    center = k // 2
    extra = s - k
    for j in range(extra):
        idx = rng.randrange(center) if j < extra // 4 else rng.randrange(center, k)
        base[idx] += 1
    eligible = [i for i in range(0, k - 1, 2) if base[i] > 1 or base[i+1] > 1]
    if len(eligible) < switches:
        return switch_family(k, s, switches, rng)
    chosen = sorted(rng.sample(eligible, switches))
    for i in chosen:
        if base[i+1] == 1:
            base[i], base[i+1] = base[i+1], base[i]
    # Moving a single halving right-to-left alters only the next internal prefix.
    powers, prefix = [], 0
    for j, gap in enumerate(base):
        prefix += gap
        if j in chosen:
            powers.append(3**(k-j-2) << prefix)
    return base, chosen, powers


def subset_sums(weights, modulus):
    total = [0]
    for weight in weights:
        total += [(value + weight) % modulus for value in total]
    return total


def switch_matches(base, powers, modulus):
    """Every switch mask attaining modulus|N (even when multiple left sums coincide)."""
    split = len(powers) // 2
    left = defaultdict(list)
    for mask, value in enumerate(subset_sums(powers[:split], modulus)):
        left[value].append(mask)
    target = -gap_numerator(base)
    for mask, value in enumerate(subset_sums(powers[split:], modulus)):
        for other in left.get((target - value) % modulus, ()):
            yield other | mask << split


def switched_word(base, chosen, mask):
    word = base.copy()
    for j, i in enumerate(chosen):
        if mask >> j & 1:
            word[i] += 1
            word[i+1] -= 1
    return word


def challenge_cube(k, s, switches, modulus, seed):
    """Search the entire cube for full D; compare every match of the proper target."""
    base, chosen, powers = switch_family(k, s, switches, Random(seed))
    det = (1 << s) - 3**k
    assert gcd(k, s) == 1 and det % modulus == 0
    # If D divides N the target must divide N. Hence checking every target match
    # tests all 2^switches virtual words for a genuine integral cycle.
    matches = full = passing = 0
    best = None
    smallest_d = None
    for mask in switch_matches(base, powers, modulus):
        word = switched_word(base, chosen, mask)
        num = gap_numerator(word)
        assert num % modulus == 0
        common = gcd(num, det)
        matches += 1
        full += common == det
        reduced = det // common
        smallest_d = reduced if smallest_d is None else min(smallest_d, reduced)
        _, odd, phases = phase_data(word)
        dyadic, depth = dyadic_spacing(phases, det)
        passing += dyadic >= 1
        # Among all-phase survivors, first maximize gcd, then maximize the minimum.
        score = (dyadic >= 1, common, min(odd), dyadic)
        if best is None or score > best[0]:
            best = score, mask, depth
    print("cube", (k, s, switches, modulus, seed), "proper target matches", matches,
          "D hits", full, "all compressed phase passes", passing,
          "min d among target matches = D/g for g", det // smallest_d if smallest_d else None)
    if best is None:
        return
    (passes, common, least, dyadic), mask, depth = best
    word = switched_word(base, chosen, mask)
    _, odd, phases = phase_data(word)
    # Undo the shortcut at every odd input to include its intermediate 3x+1.
    raw = phases + [3 * value + det for value in odd]
    assert len(set(raw)) == s+k
    mixed_odd, mixed_raw = mixed_spacing(odd, det), mixed_spacing(raw, det)
    if k == 41:
        # Independent direct all-pairs check of the mixed residue-class search.
        def stripped(a):
            a //= a & -a
            while a % 3 == 0:
                a //= 3
            return a
        brute = min(stripped(abs(x-y)) for i, x in enumerate(raw) for y in raw[:i])
        assert mixed_raw == Fraction(brute, det)
    counts, minimum, capacity = gap_spacing(word, odd, det)
    # First H where the reduced 2-adic residue exceeds the real upper bound on this phase.
    # An integer at the real position can only have a low-bit representative <= floor(x).
    p, d = least // common, det // common
    h = 1
    while (p * pow(d, -1, 1 << h)) % (1 << h) <= p // d:
        h += 1
    print("selected mask", hex(mask), "gcd", common, "floor min,max,span",
          (least // det, max(odd) // det, (max(odd) - least) // det),
          "gap factor counts from t=0", counts, "capacity through uniqueness", capacity,
          "min gap-spacing x1000 floor", 1000 * minimum.numerator // minimum.denominator,
          "all-phase spacing x1000 floor", 1000 * dyadic.numerator // dyadic.denominator,
          "mixed odd,raw x1000 floor", (int(1000 * mixed_odd), int(1000 * mixed_raw)),
          "last repeated dyadic depth", depth, "first distinguishing bits", h,
          "marked denominator bits", d.bit_length())


def large_height_challenge():
    """Replay one candidate above the 32,768 small-start base at an upper convergent."""
    k, s = 15601, 24727
    target = 25 * 1051459
    base, chosen, powers = switch_family(k, s, 29, Random(21))
    mask = next(switch_matches(base, powers, target))
    assert mask == 0x1db1e3
    word = switched_word(base, chosen, mask)
    det, odd, phases = phase_data(word)
    least = min(odd)
    i = odd.index(least)
    assert least == gap_numerator(word[i:] + word[:i])
    common = gcd(least, det)
    assert common == target and least > 32768 * det
    raw = sorted(phases + [3*x + det for x in odd])
    # Unique residues bound every removed product by 2^63 * 3^39. An adjacent
    # real gap is an upper bound for the minimum after stripping. A phase whose
    # nearest neighbour exceeds their product cannot participate in a minimum.
    assert len(raw) == len({v % (1 << 64) for v in raw}) == len({v % 3**40 for v in raw}) == k+s
    bound = min(b-a for a, b in zip(raw, raw[1:])) * (1 << 63) * 3**39
    retained = [v for j, v in enumerate(raw)
                if (j > 0 and v - raw[j-1] <= bound)
                or (j+1 < len(raw) and raw[j+1] - v <= bound)]
    mixed = mixed_spacing(retained, det)
    assert mixed > 1
    doubled = word * 2
    counts = []
    for t in range(1, k+1):
        counts.append(len({tuple(doubled[j:j+t]) for j in range(k)}))
        if counts[-1] == k:
            break
    d = det // common
    p = least // common
    h = 1
    while (p * pow(d, -1, 1 << h)) % (1 << h) <= p // d:
        h += 1
    print("single high-minimum word", (k, s, 29, target, 21, hex(mask)),
          "min at gap index", i, "floor min", least // det, "gcd", common,
          "denominator bits", d.bit_length(), "span bits", ((max(odd)-least)//det).bit_length(),
          "H", h, "F4,F8,F16", (counts[3], counts[7], counts[15]), "first unique", len(counts),
          "retained, all raw", (len(retained), len(raw)), "mixed x1000 floor", int(1000*mixed))


def cycles():
    for k, s, factors in [(1, 2, []), (5, 8, [13]), (17, 27, [5,71,14303]),
                          (22, 35, [7,425525537]), (23, 37, [5,31727,272927]),
                          (27, 43, [43,53,513600499]), (29, 46, [39409,44110909])]:
        cycle_mitm(k, s, factors)
    assert cycle_mitm(7, 11, [139], 3, -1) == 1
    assert cycle_mitm(3, 7, [3], 5, 1) == 1
    cycle_mitm(41, 65, [19,29,17021,44835377399], binary_gaps=True)
    assert (1 << 1054) < 3**665
    for row in [(41,65,16,551,21), (94,149,27,7**3*30809,21), (200,317,31,2593*6791,21),
                (306,485,17,929,21), (388,615,35,73*431*8999,21),
                (1277,2024,31,13*431*3889,21), (3937,6240,35,23*47*1093*2063,4)]:
        challenge_cube(*row)
    large_height_challenge()


def _short_step(n):
    return (3 * n + 1) // 2 if n % 2 else n // 2


def _tile_residue(word):
    odd = word.count("1")
    mask = int(word[::-1], 2)
    modulus = 1 << len(word)
    return -parity_numerator(mask) * pow(3**odd, -1, modulus) % modulus


def _greedy_alphabet():
    """Unique 000 marker. Exclude short-period fifth powers between markers."""
    from itertools import product

    classes = [[], []]
    for lengths in product(range(1, 5), repeat=7):
        if sum(lengths) != 18:
            continue
        word = "000" + "0".join("1" * k for k in lengths)
        padded = word + "00"
        if any(padded[i:i + p] * 5 == padded[i:i + 5*p]
               for p in range(1, 6) for i in range(len(padded) - 5*p + 1)):
            continue
        residue = _tile_residue(word)
        classes[lengths[0] % 2].append((residue, word))
    assert all(classes) and len({r for group in classes for r, _ in group}) == sum(map(len, classes))
    return classes


def _greedy_itinerary(length, classes, decoration=None):
    """At each block, minimize the terminal residue over its entire permitted alphabet."""
    words = []
    modulus = 1 << 27
    x, slope, start = 0, 1, 0
    for j in range((length + 26) // 27):
        inv = pow(slope, -1, modulus)
        choices = classes[j.bit_count() % 2]
        if decoration is not None:
            # Tile indices alternate between the two decodable free bits.
            choices = choices[int(decoration[j])::2]
        q, word = min((((r - x) * inv) % modulus, w) for r, w in choices)
        start += q << (27*j)
        x += q * slope
        for bit in word:
            assert int(bit) == x % 2
            x = _short_step(x)
        words.append(word)
        slope *= 3**18
    word = "".join(words)
    assert start == _tile_residue(word)
    return word[:length]


def _lift_experiment(label, word, aligned):
    """Online lifts by endpoint parity, checked against the modular affine formula."""
    hs = {200, 500, 1000, 2000}
    x = r = jumps = plateau = longest = 0
    slope = 1
    gaps = []
    end_gaps = []
    for m, ch in enumerate(word):
        bit = int(ch)
        if x % 2 != bit:
            x += slope
            r += 1 << m
            jumps += 1
            plateau = 0
        else:
            plateau += 1
            longest = max(longest, plateau)
        assert x % 2 == bit
        x = _short_step(x)
        if bit:
            slope *= 3
        if m + 1 >= 200:
            gaps.append(m + 1 - r.bit_length())
            if (m + 1) % aligned == 0:
                end_gaps.append(m + 1 - r.bit_length())
        if m + 1 in hs:
            assert r == _tile_residue(word[:m + 1])
            y = r
            for ch2 in word[:m + 1]:
                assert y % 2 == int(ch2)
                y = _short_step(y)
            assert x == y
            print(label, "m", m + 1, "odds", word[:m + 1].count("1"),
                  "lift bits", r.bit_length(), "jumps", jumps, "r_hex", hex(r))
    print(label, "max consecutive stays", longest, "bit deficits m>=200 min/max",
          min(gaps), max(gaps), "aligned deficits min/median/max",
          min(end_gaps), sorted(end_gaps)[len(end_gaps)//2], max(end_gaps))


def _symbolic_experiments():
    from itertools import product
    from math import isqrt

    tiles = ["001101110111", "001110111011"]
    for v, w in product(tiles, repeat=2):
        pair = v + w
        for p in (1, 2, 3):
            assert all(pair[i:i+p] * 4 != pair[i:i+4*p] for i in range(12))
    size = 2000
    tm = "".join(tiles[i.bit_count() % 2] for i in range((size+11)//12))[:size]
    for exponent in range(6):
        b = 12 << exponent
        assert tm[b:2*b] == tm[2*b:3*b]
    _lift_experiment("fixed-TM", tm, 12)
    classes = _greedy_alphabet()
    print("27-bit admissible tiles by Thue–Morse label:", list(map(len, classes)))
    greedy = _greedy_itinerary(size, classes)
    _lift_experiment("greedy-TM", greedy, 27)
    # Every binary h-word is a factor of this stream for every h. Its bit is
    # recoverable from the chosen tile, so the infinite encoded word has
    # at least 2^h factors of length 27h at tile boundaries alone.
    decoration = ""
    width = 1
    while len(decoration) * 27 < size:
        decoration += "".join(format(j, f"0{width}b") for j in range(1 << width))
        width += 1
    rich = _greedy_itinerary(size, classes, decoration=decoration)
    _lift_experiment("disjunctive-greedy-TM", rich, 27)
    slope_floor = [isqrt(41 * i * i) // 10 for i in range(size + 1)]
    rotation = "".join(str(b-a) for a, b in zip(slope_floor, slope_floor[1:]))
    _lift_experiment("sqrt41/10", rotation, 1)


def _all_moment_peaks(height):
    """Every prefix height and every time. After entry into {1,2}, period 2 suffices."""
    states = list(range(height + 1))
    counts = [0] * (height + 1)
    # Ratio S * 2^m / (H * 3^m), first in chronological then height order on ties.
    peak = (Fraction(0), 0, 0, 0)
    individual = {2: (Fraction(0), 0, 0, 0), 3: (Fraction(0), 0, 0, 0)}
    selected = {h: (Fraction(0), 0, 0) for h in (27, 97, 1024, 6171, 32768, height) if h <= height}
    first_all = None
    for m in range(1000):
        total, best_s, best_h, max_o, max_seed = 0, 0, 1, -1, 0
        for h in range(1, height + 1):
            o = counts[h]
            if o > max_o:
                max_o, max_seed = o, h
            total += 1 << o
            if total * best_h > best_s * h:
                best_s, best_h = total, h
            if h in selected:
                r = Fraction(total << m, h * 3**m)
                if r > selected[h][0]:
                    selected[h] = (r, m, total)
        if 1 << m <= height:
            assert sum(1 << o for o in counts[1:1 + (1 << m)]) == 3**m
        r = Fraction(best_s << m, best_h * 3**m)
        if r > peak[0]:
            peak = (r, m, best_h, best_s)
        for base, value in [(2, Fraction(1 << (m + max_o), 3**m)),
                            (3, Fraction(3**max_o, 1 << m))]:
            if value > individual[base][0]:
                individual[base] = (value, m, max_seed, max_o)
        if first_all is None and max(states) <= 2:
            first_all = m
        if first_all is not None and m == first_all + 1:
            break
        for i in range(1, height + 1):
            x = states[i]
            counts[i] += x % 2
            states[i] = _short_step(x)
    else:
        raise AssertionError("finite-height periodic tail was not reached")
    print("exhaustive moment H<=", height, "all states in {1,2} at", first_all)
    print("R peak (exact R, m, H, S):", peak, "rounded", float(peak[0]))
    for h, (r, m, s) in sorted(selected.items()):
        print("fixed height", h, "peak m", m, "sum", s, "rounded R", float(r))
    for base, (r, m, seed, o) in individual.items():
        print("individual base", base, "seed", seed, "m", m, "odd", o, "rounded", float(r))


def _seed_excess(seed):
    """Maximize both normalized individual odd-count weights over all times."""
    x = seed
    odd = 0
    # Each maximum stores (m, o_m). Factors for two subsequent tail steps are <1.
    weight_peak = slope_peak = (0, 0)
    hit = first_below = None
    for m in range(10000):
        t, k = weight_peak
        if (1 << (m - t + odd - k)) > 3**(m - t):
            weight_peak = (m, odd)
        t, k = slope_peak
        if 3**(odd-k) > 1 << (m-t):
            slope_peak = (m, odd)
        if x < seed and first_below is None:
            first_below = m
        if x == 1 and hit is None:
            hit = m
        if hit is not None and m == hit + 1:
            return first_below, hit, weight_peak, slope_peak
        odd += x % 2
        x = _short_step(x)
    raise AssertionError("adversarial seed did not hit 1 within cap")


def escape():
    _symbolic_experiments()
    _all_moment_peaks(65536)
    for n in (27, 703, 6171, 77031, 837799):
        print("orbit", n, "(first below, hit 1, weight-peak (m,o), slope-peak (m,o))",
              _seed_excess(n))
    for k in (16, 32, 64, 128, 256, 512):
        for delta in (-3, -1, 1, 3):
            print("orbit 2^", k, "+", delta, _seed_excess((1 << k) + delta))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("experiment", choices=("cycles", "escape", "all"), nargs="?", default="all")
    requested = parser.parse_args().experiment
    if requested in ("cycles", "all"):
        cycles()
    if requested in ("escape", "all"):
        escape()
