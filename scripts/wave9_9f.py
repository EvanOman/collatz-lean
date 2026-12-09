#!/usr/bin/env python3
"""Run pairs, gluing and sphere by default. Use gluing-wide for the larger return census."""
import argparse
import sys

sys.dont_write_bytecode = True


def attack_pairs():
    """Uniform obstruction for independent contrasts, then the three-rise control."""
    from fractions import Fraction
    from itertools import product
    from math import gcd
    from wave5_5f import _g_arc, _g_least_period, _g_log_bounds
    from wave6_6f import repair_divmod
    from wave7_7f import repair_polynomials

    k = 2438425051595107335801557824
    s = 3864812267597295609689840565
    # An order-four phase with exactly three independent symbols has no
    # balanced alternating projection. Also test actual offsets over all
    # small rise separations; the general obstruction is proved in the report.
    patterns = [p for p in product(range(3), repeat=4) if len(set(p)) == 3]
    assert len(patterns) == 36
    assert all(any(p[0::2].count(t) != p[1::2].count(t) for t in range(3))
               for p in patterns)
    differences = set()
    for i in range(1, 25):
        for j in range(i+1, 26):
            offsets = [Fraction(1), Fraction(2,3)**i, Fraction(2,3)**j]
            for p in patterns:
                c0,c1,c2,c3 = [offsets[t] for t in p]
                assert c0+c2 != c1+c3
                differences.add((i,j))

    # The formal two-coordinate solution lattice has basis (B,-A),(A,B).
    # Check representatives on materialized coprime section moduli.
    for a,b in ((9,16),(27,32)):
        T = a*a+b*b
        for v in range(T):
            u = -b*pow(a,-1,T)*v % T
            assert (a*u+b*v) % T == 0
            assert not (0 < min(u,T-u) < a and min(v,T-v) < a)

    def flag(j):
        return int(j % 4 in (0,3))

    def group(j):
        return min((j % 25)//5, 2)

    def word(kc,sc,phase=flag):
        result = []
        for j in range(100):
            rise = kc + group(j) + phase(j)
            fall = 1 + phase(j)
            result += [(rise,fall), (2*kc-rise,2*(sc-kc)+phase(j)-phase(j+1)-fall)]
        assert len(result) == 200
        assert sum(r for r,_ in result) == 200*kc
        assert sum(r+f for r,f in result) == 200*sc
        assert all(r > 0 and f > 0 for r,f in result)
        return result

    F,D,*_ = repair_polynomials()
    # CRT phases of every coefficient of each possible shifted factor.
    # By linearity this covers every degree <= 99 polynomial multiple of F.
    assert len(F) == 78
    for shift in range(23):
        vector = [0]*100
        vector[shift:shift+len(F)] = F
        def cell(p,q):
            return vector[(25*p+76*q)%100]
        assert all(cell(p,q)+cell(0,0) == cell(p,0)+cell(0,q)
                   for p in range(4) for q in range(25))
        assert all(cell(0,q)+cell(2,q) == cell(1,q)+cell(3,q) for q in range(25))
    # Full symbolic annihilation leaves only period-25 sequences.
    FT = [a+b for a,b in zip(F+[0,0],[0,0]+F)]
    for shift in range(21):
        vector = [0]*100
        vector[shift:shift+len(FT)] = FT
        assert vector[:25]*4 == vector
    adjacent_masks = []
    for bits in product((0,1), repeat=4):
        if len(set(bits)) == 1 or bits[0]+bits[2] != bits[1]+bits[3]:
            continue
        q4,rem = repair_divmod(list(bits),[1,1])
        assert not rem
        adjacent_masks.append(tuple(q4))
    assert set(adjacent_masks) == {(1,0,0), (0,1,0), (0,0,1), (1,-1,1)}
    masks = [[2*int(group(j)==t) for j in range(100)] for t in range(3)]
    masks.append([-flag(j) for j in range(100)])
    quotients = []
    for mask in masks:
        q,r = repair_divmod(mask, F)
        assert not r and all(c.denominator == 1 for c in q)
        quotients.append(list(map(int,q)) + [0]*(23-len(q)))

    def evaluate(kc,sc,modulus=None):
        def power(base,n):
            return pow(base,n,modulus) if modulus else base**n
        A,B = power(3,2*kc), power(2,2*sc)
        T = B**2 + A**2
        offsets = [A+power(2,kc+i)*power(3,kc-i)-power(2,2*kc+1) for i in range(3)]
        def hom(poly):
            return sum(c*power(A,len(poly)-1-j)*power(B,j) for j,c in enumerate(poly))
        phi = sum(power(A,20-j)*power(B,j) for j in range(0,21,5))
        L = sum(offsets[min(j//5,2)]*power(A,20-j)*power(B,j) for j in range(0,21,5))
        N = 2*T*L - A*(A*A-A*B+B*B)*phi
        d = (B-A)*T*phi
        alpha,beta,off = _g_arc(word(kc,sc),modulus)
        identities = [N-sum(x*hom(q) for x,q in zip(offsets+[A],quotients)),
                      d-hom(D), off-N*hom(F), beta-alpha-d*hom(F)]
        # Full-T control at a constant gauge. Its actual physical period is 50.
        control = word(kc,sc,lambda j: 1)
        assert _g_least_period(control) == 50 and _g_least_period(word(kc,sc)) == 200
        ca,cb,co = _g_arc(control,modulus)
        n50,d50 = 2*L-A*phi,(B-A)*phi
        identities.extend([co-hom(F)*T*n50, cb-ca-hom(F)*T*d50])
        if modulus:
            assert all(z % modulus == 0 for z in identities)
            return N % modulus, d % modulus, n50 % modulus, d50 % modulus
        assert all(z == 0 for z in identities)
        assert (N-A**22*B)%T == 0 and gcd(N,T)==1
        return N,d

    for kc,sc in ((6,12),(11,22)):
        evaluate(kc,sc)
    rows, control_rows = [], []
    for prime in (17,151,11551,12251,329009):
        n,d,n50,d50 = evaluate(k,s,prime**2)
        assert d and d%prime == 0
        rows.append((prime,n,d))
        control_rows.append((prime,n50,d50))
    l2,u2 = _g_log_bounds(2)
    l3,u3 = _g_log_bounds(3)
    gap = 200*(s*u2-k*l3)
    assert 0 < 200*(s*l2-k*u3) < gap < 1
    height = (1-gap)/(3*gap)
    assert height > 2**82
    result = dict(phase_patterns=len(patterns), small_gap_pairs=len(differences),
                  order_eight_gcd=1, primitive_circuits=len(word(k,s)),
                  valley_floor=int(height), prime_square_rows=rows,
                  full_T_control_period=50, full_T_control_prime_square_rows=control_rows)
    print("Three physical rise types", result, flush=True)
    return result


def _cuts_pin(arc, prefix):
    """Keep both giant budgets and the terminal window by balancing in the next circuit."""
    n = len(prefix)
    original = arc[0][:n+1]
    compensation = tuple(sum(c[i] for c in original) - sum(c[i] for c in prefix)
                         for i in (0, 1))
    assert min(compensation) > 0
    return (prefix + [compensation] + arc[0][n+1:], *arc[1:])


def _cuts_repair(arc, h, src, dst, modulus):
    from wave5_5f import _g_arc
    from wave7_7f import locked_arc

    word = locked_arc(arc, h)
    a, b, c = _g_arc(word, modulus)
    defect = (b*dst-a*src-c) % modulus
    # Even donor indices >=12 leave all ten outgoing circuits intact. Moving
    # one fall to the predecessor doubles exactly the donor's numerator term.
    masks = {0: ()}
    rises = falls = 0
    for i, (r, f) in enumerate(word):
        if 12 <= i < len(word)-2 and i % 2 == 0:
            assert f >= 2 and 7*rises >= 12*(falls+1)
            w = (pow(2, rises+falls, modulus) * (pow(3, r, modulus)-pow(2, r, modulus))
                 * pow(3, arc[1]-rises-r, modulus)) % modulus
            for old, indices in list(masks.items()):
                masks.setdefault((old+w) % modulus, indices+(i,))
            if len(masks) == modulus:
                break
        rises += r
        falls += f
    assert len(masks) == modulus
    indices = masks[defect]
    for j in indices:
        r, f = word[j-1]
        rr, ff = word[j]
        word[j-1:j+1] = [(r, f+1), (rr, ff-1)]
    assert word[:10] == arc[0][:10] and word[-1][1] == h
    rises = falls = 0
    slope_exceptions = []
    for j, (r, f) in enumerate(word):
        assert min(r, f) > 0
        if 7*rises < 12*falls:
            slope_exceptions.append(j)
        rises += r
        falls += f
    assert (rises, rises+falls) == arc[1:3]
    for lock in (385, 5005, 6545, modulus):
        a, b, c = _g_arc(word, lock)
        assert (b*dst-a*src-c) % lock == 0
    return i, indices, tuple(slope_exceptions)


def _cuts_census(arc, prefix, depth, low, high, expected_counts=None, phases=range(6)):
    """All y anchors in this half-open box, with every allowed terminal phase."""
    from wave6_6f import tail_depth, tail_start_residue_from_arcs
    from wave7_7f import locked_digit_table
    from wave8_8f import _cut_hits

    dyadic = tail_start_residue_from_arcs(prefix)
    r, stride = dyadic
    start = low+(r-low) % stride
    n = max(0, (high-start+stride-1)//stride)
    nonunits = len(range((-start*pow(stride, -1, 3)) % 3, n, 3))
    if expected_counts is not None:
        assert (n, n-nonunits) == expected_counts
    table = locked_digit_table(depth)
    rows = []
    for phase in phases:
        for y, h in _cut_hits(arc, 0, dyadic, phase, low, high, table, 6, 1):
            crossing = _s9_first_crossing(y)
            d = tail_depth(y, h, 100)
            assert depth <= d < 100 and (pow(2, h, 3**d)*y+1) % 3**d == 0
            rows.append((y, h, d, crossing))
    assert len(rows) == len({y for y, *_ in rows})
    return sorted(rows)


def _cuts_witness(a, b, cap, x, hb, y, ha, xfront, yfront):
    from wave6_6f import tail_actual_prefix, tail_depth, tail_start_residue_from_arcs
    from wave7_7f import locked_digit_table
    from wave8_8f import _cut_hits

    # Floor pruning applies to both integer cycle hypotheses. The remaining
    # tests describe the local modular data of these discarded starts.
    crossings = _s9_first_crossing(x), _s9_first_crossing(y)
    assert (1 << 71) <= y < cap and 2*y <= x < 3*y
    depths = tail_depth(x, hb, 100), tail_depth(y, ha, 100)
    for src, h, arc, front, d in ((x, hb, b, xfront, depths[0]), (y, ha, a, yfront, depths[1])):
        assert tail_actual_prefix(src, 10) == front and d < 100
        assert arc[4] <= h <= arc[5]
        table = locked_digit_table(d)
        for n in (8, 9, 10):
            dy = tail_start_residue_from_arcs(front[:n])
            assert list(_cut_hits(arc, 0, dy, h % 6, src, src+1, table, 6, 1)) == [(src, h)]
    # Each lock is satisfiable separately at either anchor; use one common
    # certificate at the composite modulus to impose them all simultaneously.
    repaired = [_cuts_repair(_cuts_pin(arc, front), h, src, dst, 385*13*17)
                for arc, front, h, src, dst in ((a, xfront, ha, x, y), (b, yfront, hb, y, x))]
    print("cut lifts", dict(x=x, y=y, ha=ha, hb=hb, depths=depths, crossings=crossings,
                           outgoing_bits=[tuple(tail_start_residue_from_arcs(f[:n])[1].bit_length()-1
                                                for f in (xfront, yfront)) for n in (8, 9, 10)],
                           cover_end_switches_and_slope_exceptions=repaired))
    return repaired


def _cuts_affine_starts(arc, lower, upper, depth, lanes):
    """Exact bounded H and x join. Along a 3^ceil(d/2) lane the logarithm
    is affine modulo 3^d; two floor sums count the exponents in the budget."""
    from wave7_7f import locked_digit_table
    from wave8_8f import _cut_log, _s8_floor_sum

    table = locked_digit_table(depth)
    modulus = table[0]
    period = modulus//9
    digit = 3**((depth+1)//2)
    assert digit**2 % modulus == 0 and 0 < lanes <= digit
    stride = 2*digit
    first = lower+(1-lower) % 2
    phases = {}
    for phase in range(6):
        h = arc[4]+(phase-arc[4]) % 6
        phases[-pow(2, -h, 9) % 9] = (h, pow(2, h, modulus), (arc[5]-h)//6)
    for lane in range(lanes):
        start = first+2*lane
        n = (upper-1-start)//stride+1
        if n <= 0:
            break
        if start % 3 == 0:
            continue
        h0, power, bound = phases[start % 9]
        z0 = 10*_cut_log(start, power, table) % period
        c = (10*_cut_log(start+stride, power, table)-z0) % period
        # (1+stride/start)^i = 1+i*stride/start here, as stride^2 = 0.
        # Thus H_i = h0+6*(z0+c*i mod period). Each floor-sum difference
        # counts precisely 0 <= residue <= bound in the first t indices.
        def count(t):
            return (_s8_floor_sum(t, period, c, z0)
                    - _s8_floor_sum(t, period, c, z0-bound-1))
        for ordinal in range(1, count(n)+1):
            lo, hi = 0, n
            while hi-lo > 1:
                mid = (hi+lo)//2
                if count(mid) >= ordinal:
                    hi = mid
                else:
                    lo = mid
            x = start+lo*stride
            h = h0+6*((z0+c*lo) % period)
            assert lower <= x < upper and arc[4] <= h <= arc[5]
            assert (pow(2, h, modulus)*x+1) % modulus == 0
            yield lane, x, h, _s9_first_crossing(x)


def attack_gluing():
    from wave7_7f import locked_chart

    a, b, _, _, _, cap = locked_chart(169)
    x8 = a[0][:6]+[(2, 2), (1, 2)]
    y8 = b[0][:6]+[(1, 3), (1, 1)]
    xfront = x8+[(1, 1), (2, 4)]
    yfront = y8+[(1, 1), (1, 1)]
    y0, ha0 = 2313042829259390849035590911, 114508399515090426250130418054
    x0, hb0 = 4626085667899277789457136127, 89506909883436945550723255494
    low = 1 << 71
    rows = _cuts_census(a, y8, 76, low, cap, (2243227, 1495485))
    assert rows == [(y0, ha0, 76, (364, 1920355146962209256032))]
    print("inherited eight; complete depth >=76 arrival census", rows)
    # Direct ninth/tenth continuation of the Wave 8F compensation circuit
    # fails at both anchors. Read and then freeze the actual two circuits.
    from wave8_8f import _cut_refined
    aa, bb = _cut_refined(a, x8[6:]), _cut_refined(b, y8[6:])
    from wave6_6f import tail_start_residue_from_arcs
    for arc, src in ((aa, x0), (bb, y0)):
        for n in (9, 10):
            r, stride = tail_start_residue_from_arcs(arc[0][:n])
            assert (src-r) % stride != 0
    _cuts_witness(a, b, cap, x0, hb0, y0, ha0, xfront, yfront)
    # Fix the new return digits before the full-box rerun. The first six
    # return circuits and the eight start circuits are inherited.
    y77 = 1800677982464705959719918847
    ha77 = 76513428876405984628091788637
    yfront77 = b[0][:6]+[(2, 1), (1, 1), (3, 2), (1, 2)]
    arrivals = _cuts_census(a, yfront77[:8], 77, low, cap, (4486455, 2990970))
    print("second eight; complete depth >=77 arrival census", arrivals)
    assert arrivals == [(y77, ha77, 77, (563, 1539256783038658047788))]
    _cuts_witness(a, b, cap, 3601824345842331026467699199, 118752744795296701144982177370,
                  y77, ha77, xfront, yfront77)
    # A shorter, independently frozen eight-circuit return word opens deeper
    # arrivals on the same signature. Fix nine and ten before testing x.
    y80, ha80 = 629192085674622880333487359, 109429300692989313286366760593
    yfront80 = b[0][:5]+[(1, 1)]*3+[(1, 2), (1, 2)]
    arrivals = _cuts_census(a, yfront80, 77, low, cap, (35891639, 23927759))
    print("third chart; complete ten-circuit depth >=77 arrival census", arrivals)
    assert arrivals == [(y80, ha80, 80, (285, 1428279742153640268127)),
                        (2765997839060045292232826111, 76857124081944402127413761504,
                         77, (333, 2265502661881280540645))]

    # Find a compatible x by an affine ternary lane search; then pin its
    # ten digits and rerun each fixed outgoing test and both full transfers.
    from wave6_6f import tail_actual_prefix, tail_depth
    lane_hits = _cuts_affine_starts(b, 2*y80, 3*y80, 80, 4096)
    for number, (lane, x, h, hit) in enumerate(lane_hits, 1):
        print("affine cut anchor", lane, x, h, tail_depth(x, h, 100), hit)
        front = tail_actual_prefix(x, 10)
        if front is None:
            continue
        remaining = [sum(c[i] for c in a[0][:11])-sum(c[i] for c in front) for i in (0, 1)]
        if min(remaining) <= 0:
            continue
        prefix = _cuts_pin(a, front)[0][:11]
        if any(7*sum(r for r, _ in prefix[:j]) < 12*sum(f for _, f in prefix[:j])
               for j in range(1, len(prefix)+1)):
            continue
        assert (lane, number, x, h) == (3470, 29, 1446521466903074413793550847,
                                       109614473142116784653424906249)
        repaired = _cuts_witness(a, b, cap, x, h, y80, ha80, front, yfront80)
        assert all(not exceptions for _, _, exceptions in repaired)
        break
    else:
        raise ArithmeticError("No positive slope-preserving 80/80 chart in the tested lanes")

def attack_gluing_wide():
    """Exhaust the full auxiliary eight-circuit return chart, before the ninth and tenth locks."""
    from collections import Counter
    from wave6_6f import tail_start_residue_from_arcs
    from wave7_7f import locked_chart

    a, b, _, _, _, cap = locked_chart(169)
    front = b[0][:5]+[(1, 1)]*3
    all_rows = []
    for phase, expected in enumerate((4, 5, 6, 1, 3, 4)):
        rows = _cuts_census(a, front, 77, 1 << 71, cap,
                            (2297064905, 1531376603), (phase,))
        assert len(rows) == expected
        print("wide cut phase", phase, rows, flush=True)
        all_rows.extend(rows)
    assert len(all_rows) == len({y for y, *_ in all_rows}) == 23
    histograms = ({77: 13, 78: 7, 79: 2, 80: 1}, {77: 3, 80: 1}, {77: 1, 80: 1})
    for n, expected in enumerate(histograms, 8):
        prefix = front+[(1, 2)]*(n-8)
        residue, stride = tail_start_residue_from_arcs(prefix)
        depths = Counter(d for y, _, d, _ in all_rows if y % stride == residue)
        assert depths == expected
        print("wide cut fixed outgoing circuits", n, "exact incoming depths", dict(sorted(depths.items())))


# The signed chart consists of matchings of unlike adjacent mechanical bits.
# A cut between two equal bits separates independent matchings.
def _s9_edges(k, s, n):
    pos = [j*s//k for j in range(n+1)]
    rank = {p: j for j,p in enumerate(pos) if p < n}
    edges = {}
    for i in range(n-1):
        if (i in rank) != (i+1 in rank):
            edges[i] = (rank[i], 1) if i in rank else (rank[i+1], -1)
    return pos, edges


def _s9_segment(a,b,edges,weights,modulus):
    """Yield packed (signed dyadic change, move count) for every matching."""
    components = []
    i = a
    while i < b-1:
        if i not in edges:
            i += 1
            continue
        choices = [0]
        previous = choices
        while i < b-1 and i in edges:
            delta = (weights[i] % modulus << 7) + 1
            previous, choices = choices, choices + [v+delta for v in previous]
            i += 1
        components.append(choices)
    values = [0]
    mask = (modulus << 7)-1
    for choices in components:
        values = [(v+q)&mask for q in choices for v in values]
    return values


def _s9_shortcuts(width):
    table = []
    for r in range(1 << width):
        y, odd = r, 0
        for _ in range(width):
            if y & 1:
                y = 3*y+1
                odd += 1
            y //= 2
        table.append((3**odd,y))
    return table


def _s9_depth(x,d,used,pos,edges,limit,table):
    """Extend a closed word boundary. Never jump across a possible floor hit."""
    y = x
    floor = 1 << 71
    for _ in range(d//10):
        if y >= floor << 10:
            a,c = table[y & 1023]
            y = a*(y>>10)+c
        else:
            for _ in range(10):
                y = (3*y+1)//2 if y & 1 else y//2
                if y < floor:
                    return _s9_prune(x)
    for _ in range(d%10):
        y = (3*y+1)//2 if y & 1 else y//2
        if y < floor:
            return _s9_prune(x)
    from bisect import bisect_left
    rank = bisect_left(pos,d)
    for i in range(d,limit):
        if y & 1:
            e = i-pos[rank]
            if e:
                if edges.get(min(i,pos[rank])) != (rank,e) or used == 44:
                    return i
                used += 1
            rank += 1
            y = 3*y+1
        elif i >= pos[rank]+int(edges.get(pos[rank]) == (rank,1) and used < 44):
            return i
        y //= 2
        if y < floor:
            return _s9_prune(x)
    return limit


def _s9_census(k,s,low,high,start,mid,d,starts,limit=220):
    """Exact lifts in [low,high] for each prescribed residue modulo 2^start.
    start=0 supplies the unrestricted interval. The reported depths permit
    crossing edges at 164 and 215, and both directions throughout the scan.
    """
    from bisect import bisect_left
    pos, edges = _s9_edges(k,s,limit+3)
    assert all(c-1 not in edges for c in (start,mid,d))
    modal = 1 << d
    assert high-low < modal
    odd = [p for p in pos if p < d]
    base = -sum((1<<p)*pow(3,-j-1,modal) for j,p in enumerate(odd))%modal
    weights = {i: -((1<<(pos[j]+e))-(1<<pos[j]))*pow(3,-j-1,modal)%modal
               for i,(j,e) in edges.items() if i < d}
    # The odd multiplier alone bounds all matched shortcut endpoints.
    # At step t every unedited position < t-1 must still be inside the
    # prefix. Every intermediate odd ordinary image is larger than its input.
    assert all(low*3**sum(p+1<t for p in pos) >= (1<<71)*(1<<t)
               for t in range(limit+1))
    left = _s9_segment(start,mid,edges,weights,modal)
    right = _s9_segment(mid,d,edges,weights,modal)
    assert all((v>>7) % (1<<mid) == 0 for v in right)
    right = sorted(((v>>7>>mid)<<7)+(v&127) for v in right)
    table = _s9_shortcuts(10)
    tallies = {b:0 for b in [d,150,164,180,200,215,limit]}
    survivors = []
    modulus_high = 1 << (d-mid)
    # Bucket the sorted table to keep millions of interval probes local.
    bbits = min(16,d-mid)
    shift = d-mid-bbits
    buckets = [bisect_left(right,b << (shift+7)) for b in range(1 << bbits)]
    buckets.append(len(right))
    class_count = 0
    for early in starts:
        class_count += 1
        used0 = len(early)
        root = (base+sum(weights[pos[j]+min(0,e)] for j,e in early))%modal
        as_residue = -sum((1<<(p+dict(early).get(j,0)))*pow(3,-j-1,1<<start)
                          for j,p in enumerate(pos) if p<start) % (1<<start)
        assert root % (1<<start) == as_residue
        for v in left:
            value = root + (v>>7)
            count = used0 + (v&127)
            # x = value + 2^mid * a (mod 2^d). Integer ceilings include
            # both endpoints. The high-residue range can wrap once.
            first = -((value-low)>>mid)
            stop = ((high-value)>>mid)+1
            if stop<=first:
                continue
            a = first % modulus_high
            b = a + stop-first
            intervals = [(a,min(b,modulus_high))]
            if b>modulus_high:
                intervals.append((0,b-modulus_high))
            for a,b in intervals:
                bucket = a>>shift
                h = bisect_left(right,a<<7,buckets[bucket],buckets[bucket+1])
                while h<len(right) and right[h]<b<<7:
                    w = right[h]
                    h += 1
                    used = count+(w&127)
                    if used>44:
                        continue
                    x = low + (value + ((w>>7)<<mid) - low) % modal
                    depth = _s9_depth(x,d,used,pos,edges,limit,table)
                    for b0 in tallies:
                        if depth>=b0:
                            tallies[b0]+=1
                    if depth>=164:
                        survivors.append((x,depth))
    assert len(dict(survivors)) == len(survivors)
    print("signed height census", (low,high,start,mid,d,class_count),tallies,
          "maximum among 164+ survivors",max((v for _,v in survivors),default=None),flush=True)
    return tallies,survivors


def _s9_first_crossing(x):
    y,tick = x,0
    while y >= 1<<71:
        y = 3*y+1 if y&1 else y//2
        tick += 1
        if y == x:
            # Independently replay the full ordinary word and compress its
            # even runs at odd inputs. A return above the floor is exceptional.
            z = x
            for _ in range(tick):
                z = (3*z+1) if z%2 else z//2
                assert z >= 1<<71
            assert z == x and x%2 == 1
            z, compressed = x,0
            while compressed < tick:
                z = 3*z+1
                twos = (z & -z).bit_length()-1
                z >>= twos
                compressed += 1+twos
                assert z >= 1<<71
            assert z == x and compressed == tick
            raise RuntimeError(("triple-checked cycle",x,tick))
    return tick,y


def _s9_prune(x):
    tick,state = _s9_first_crossing(x)
    print("sphere first strict floor crossing",x,tick,state,flush=True)
    return -1


def _s9_four_sum(choices, target, modulus):
    """Four labelled exponent choices summing to the required power residue."""
    powers = [[(i,pow(2,i,modulus)) for i in group] for group in choices]
    pairs = {(a+b)%modulus:(i,j) for i,a in powers[0] for j,b in powers[1]}
    for h,c in powers[2]:
        for l,d in powers[3]:
            match = pairs.get((target-c-d)%modulus)
            if match is not None:
                return [*match,h,l]
    return None


def _s9_crt(a,m,b,n):
    from math import gcd
    g = gcd(m,n)
    assert (b-a)%g == 0
    t = ((b-a)//g * pow(m//g,-1,n//g)) % (n//g)
    return a+m*t,m*(n//g)


def _s9_right_rank(k,s,period,phase,q,after):
    """Locate a free right edge with j=0 mod period and p_j=phase mod q."""
    from wave8_8f import _s8_floor_sum
    bottom,top = phase*k+2*k-s, (phase+1)*k
    def count(n):
        return (_s8_floor_sum(n,k*q,s*period,-bottom)-
                _s8_floor_sum(n,k*q,s*period,-top))
    lo = (after+period-1)//period
    hi = (60*k-1)//period+1
    skipped = count(lo)
    assert count(hi)>skipped
    while hi-lo>1:
        mid = (lo+hi)//2
        if count(mid)>skipped:
            hi=mid
        else:
            lo=mid
    j = lo*period
    pos = j*s//k
    assert after <= j < 60*k and pos%q == phase and (j+1)*s//k==pos+2
    return j


def _s9_sphere(x,depth,k,s,extra=()):
    """Repair a seven- or nine-prime defect with four positive remote switches."""
    from itertools import combinations
    from math import prod, lcm, gcd
    from wave5_5e import scan_christoffel
    from wave5_5f import _is_prime_trial
    from wave6_6f import sphere_decode
    from wave7_7f import sphere_modular_join
    from wave8_8f import _s8_forced
    early = _s8_forced(x,depth,k,s)
    if len(early)+4>44:
        return None
    assert extra in ((),(5,7))
    primes = [*extra,31,991,1381,1741,24121,71881,155251]
    mod = prod(primes)
    period = lcm(*(p-1 for p in primes))
    def ord2(p):
        y=1
        for i in range(1,p):
            y=2*y%p
            if y==1:
                return i
        raise AssertionError
    assert all(_is_prime_trial(p) for p in primes)
    orders = [ord2(p) for p in primes]
    common = lcm(*(gcd(a,b) for a,b in combinations(orders,2)))
    def weight(j,e):
        pos = j*s//k
        return (pow(2,pos+e,mod)-pow(2,pos,mod))*pow(3,60*k-1-j,mod)%mod
    assert pow(2,60*s,mod) == pow(3,60*k,mod)
    assert scan_christoffel(60*k,60*(s-k),mod)[2]==0
    defect = -sum(weight(j,e) for j,e in early)%mod
    power_target = defect*pow(3,1-60*k,mod)%mod
    # Shared order factors affect every prime, so first choose four exponents
    # meeting the two completely frozen components (orders 5 and 1380).
    # Vary the common classes deterministically if a later four-sum is empty.
    from random import Random
    rng = Random(970106)
    for attempt in range(64):
        choices = [rng.sample(range(common),200) for _ in range(4)]
        seed = _s9_four_sum(choices,power_target,prod(extra)*31*1381)
        if seed is None:
            continue
        congruences = [(a,common) for a in seed]
        for p,o in zip(primes,orders,strict=True):
            if common%o==0:
                assert sum(pow(2,a,p) for a in seed)%p==power_target%p
                continue
            opts = [[a+common*t for t in range(o//gcd(o,common))] for a in seed]
            exps = _s9_four_sum(opts,power_target%p,p)
            if exps is None:
                break
            congruences = [_s9_crt(a,m,b,o) for (a,m),b in zip(congruences,exps,strict=True)]
        else:
            break
    else:
        raise ArithmeticError("four-switch chart exhausted its common-class samples")
    remote = []
    for phase,q in congruences:
        after = k if not remote else remote[-1][0]+2
        remote.append((_s9_right_rank(k,s,period,phase,q,after),1))
    assert sum(weight(*w) for w in remote)%mod == defect
    # Two equal-dimensional sections. The blind switches are fixed independently
    # of the modular defect; the conditioned section replaces the first four.
    free = 52-len(early)
    blind = []
    for j in range(300,400):
        if (j+1)*s//k - j*s//k == 2:
            blind.append((j,1))
        if len(blind)==free:
            break
    assert len(blind)==free and len(early)+free==52
    # A determinant prime missing from the full numerator survives reduction.
    # Compute the offset of the actual unedited repeated word at each test
    # prime, then add every chronological displacement modulo the same prime.
    wall = None
    for p in (5,7,11,13,17,19,23,29,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        assert _is_prime_trial(p)
        if pow(2,60*s,p)!=pow(3,60*k,p):
            continue
        base = scan_christoffel(60*k,60*(s-k),p)[2]
        numerator = (base + sum((pow(2,j*s//k+e,p)-pow(2,j*s//k,p))*pow(3,60*k-1-j,p)
                                for j,e in early+remote)) % p
        if numerator:
            wall = (p,base,numerator)
            break
    assert wall is not None
    print("sphere surviving denominator prime (p,base,numerator)",mod,x,wall,flush=True)
    result = []
    for kind,coords in [("blind",blind),("conditioned",remote+blind[4:])]:
        allsites = [t for j,e in early+coords for t in (j*s//k,j*s//k+e)]
        assert len(allsites)==len(set(allsites))
        ws = [weight(*m) for m in coords]
        leaves,nodes,swaps = sphere_decode(ws,defect,mod)
        assert leaves == sphere_modular_join(ws,defect,mod)
        eligible = [m for m in leaves if len(early)+m.bit_count()<=44]
        if kind=="conditioned":
            assert 15 in eligible
        for mask in eligible:
            active = early+[m for i,m in enumerate(coords) if mask>>i&1]
            endpoints = [site for j,e in active for site in [j*s//k,j*s//k+e]]
            assert len(endpoints)==len(set(endpoints))
            assert sum(weight(*m) for m in active)%mod==0
            assert all(any(((j+h*k)%(60*k),e) not in active for j,e in active)
                       for h in range(1,60) if 60%h==0)
        result.append((kind,len(early)+free+1,leaves,eligible,nodes,swaps))
    print("sphere",mod,x,depth,"early",early,"remote",remote,"charts",result,flush=True)
    return result


def _s9_shard_tools(edges, n):
    # Matchings in omission-first lexicographic order. sizes[i] counts
    # completions at edge i, so whole subtrees are skipped in constant time.
    sizes = [1]*(n+1)
    for i in reversed(range(n-1)):
        sizes[i] = sizes[i+1] + (sizes[i+2] if i in edges else 0)
    def unrank(rank):
        assert 0<=rank<sizes[0]
        moves,i=[],0
        while i<n-1:
            if rank<sizes[i+1]:
                i+=1
            else:
                assert i in edges
                rank -= sizes[i+1]
                moves.append(edges[i])
                i+=2
        return moves
    return sizes[0],unrank


def sphere_shard(first,stop):
    """Original full height window, half-open ranks among all 45-bit matchings."""
    from wave8_8f import _s8_bounds
    k,s,lo,hi = _s8_bounds()
    _,edges = _s9_edges(k,s,225)
    total,unrank = _s9_shard_tools(edges,45)
    assert total==26873856
    if not 0<=first<stop<=total:
        raise ValueError(f"expected 0 <= FIRST < STOP <= {total}")
    print("unrestricted prefix shard",first,stop,"out of",total,flush=True)
    _,survivors = _s9_census(k,s,lo,hi,45,80,115,(unrank(i) for i in range(first,stop)))
    for x,depth in survivors:
        print("shard floor crossing",x,depth,*_s9_first_crossing(x),flush=True)


def _s9_verify_word(x,depth,k,s,moves):
    # Compare every bit including the first prescribed disagreement.
    displacements = dict(moves)
    bits = {j*s//k+displacements.get(j,0) for j in range(depth+2)}
    y=x
    for i in range(depth+1):
        assert y >= 1<<71
        if bool(y%2)!=(i in bits):
            assert i==depth
            return
        y = (3*y+1)//2 if y%2 else y//2
    raise AssertionError("declared first mismatch was absent")


def attack_sphere():
    from wave8_8f import _s8_bounds, _s8_preheight_count, _s8_forced
    k,s,lo,hi = _s8_bounds()
    pos,edges = _s9_edges(k,s,224)
    for d in (123,164,215,220):
        inside = _s8_preheight_count(pos,d,44)
        crossing = _s8_preheight_count(pos,d-1,43) if d-1 in edges else 0
        print("unrestricted matching words",d,"internal",inside,
              "including boundary",inside+crossing,flush=True)
    # Small exhaustive check of unranking, signed projection and matching
    # compatibility. A direct inverse for each displaced word supplies an
    # independent value for every packed sum, including adjacent odd ranks.
    n=15
    total,unrank = _s9_shard_tools(edges,n)
    assert n-1 not in edges and total==_s8_preheight_count(pos,n,44)
    mod = 1<<n
    odd = [p for p in pos if p<n]
    invword = lambda d: -sum((1<<(p+d.get(j,0)))*pow(3,-1-j,mod)
                              for j,p in enumerate(odd))%mod
    baseline = invword({})
    small_weights = {i:(invword({j:e})-baseline)%mod for i,(j,e) in edges.items() if i<n-1}
    packed = _s9_segment(0,n,edges,small_weights,mod)
    brute = [(((invword(dict(m))-baseline)%mod)<<7)+len(m) for m in
             (unrank(i) for i in range(total))]
    assert sorted(brute)==sorted(packed) and len(set(brute))==total
    # Seven height residue classes across the entire original window.
    # First 45 bits: baseline or one left at ranks 2,7,12,18,23,28.
    seed_edges = [i for i in edges if i<44 and edges[i][1]==-1]
    starts = [[],*[[edges[i]] for i in seed_edges[::3]]]
    tally,survivors = _s9_census(k,s,lo,hi,45,80,115,starts)
    assert tally=={115:12225676,150:405,164:4,180:0,200:0,215:0,220:0}
    longest,depth = max(survivors,key=lambda z:z[1])
    # A contiguous neighbourhood of the winning integer admits all internal
    # switches, including every possible early left edge from rank two on.
    # This neighbourhood is chosen after the preceding census.
    radius=1<<54
    assert lo<=longest-radius<=longest+radius<=hi
    local,found = _s9_census(k,s,longest-radius,longest+radius,0,39,77,[[]])
    assert local=={77:2124586,150:1,164:1,180:0,200:0,215:0,220:0}
    assert found==[(longest,depth)]
    for x,depth in sorted(survivors,key=lambda c:(-c[1],c[0])):
        moves = _s8_forced(x,depth,k,s)
        _s9_verify_word(x,depth,k,s,moves)
        for extra in ((),(5,7)):
            result = _s9_sphere(x,depth,k,s,extra)
            assert result is not None and not result[0][2] and result[1][2]==[15]
        tick,state = _s9_first_crossing(x)
        print("signed survivor first crossing",x,depth,tick,state,flush=True)


def _small_prefix_join(edges, base, depth, lo, hi, half):
    """Enumerate height lifts of all disjoint matchings of size at most 2*half.

    The first min(size, half) edges form the left part. Its final slot and the
    first slot of the right part suffice to check disjointness across the join.
    """
    from bisect import bisect_left

    mod = 1 << depth
    assert 0 <= hi - lo < mod and half > 0
    tag_bits = (depth+2).bit_length()
    tag_mask = (1 << tag_bits)-1
    assert all(a[0] < b[0] for a, b in zip(edges, edges[1:]))

    def parts(start, last, size, total, first):
        yield size, total, first, last
        if size < half:
            for i in range(start, len(edges)):
                slot, weight = edges[i]
                if slot > last+1:
                    yield from parts(i+1, slot, size+1, (total+weight) % mod,
                                     slot if size == 0 else first)

    table = sorted((v << tag_bits) | f for _, v, f, _ in parts(0, -2, 0, 0, depth+1))
    for size, value, _, last in parts(0, -2, 0, 0, depth+1):
        offset = base+value-lo
        if size < half:
            x = lo+offset % mod
            if x <= hi:
                yield x
            continue
        start = -offset % mod
        stop = start+hi-lo+1
        intervals = [(start, min(stop, mod))]
        if stop > mod:
            intervals.append((0, stop-mod))
        for a, b in intervals:
            j = bisect_left(table, a << tag_bits)
            while j < len(table) and table[j] < b << tag_bits:
                packed = table[j]
                if (packed & tag_mask) > last+1:
                    yield lo+((packed >> tag_bits)+offset) % mod
                j += 1


def _sparse_prefix_census():
    """Whole height interval, at most eight swaps before bit 123, any signs."""
    from collections import Counter
    from itertools import combinations
    from wave8_8f import _s8_bounds, _s8_forced

    tiny = [(0, 9), (1, -4), (3, 6), (4, 8), (6, -9), (9, 2)]
    for lo, hi in ((0, 1023), (1021, 1031), (12, 12)):
        expected = []
        for h in range(5):
            for subset in combinations(tiny, h):
                if all(b[0] > a[0]+1 for a, b in zip(subset, subset[1:])):
                    x = lo+(7+sum(v for _, v in subset)-lo) % 1024
                    if x <= hi:
                        expected.append(x)
        assert sorted(_small_prefix_join(tiny, 7, 10, lo, hi, 2)) == sorted(expected)

    k, s, lo, hi = _s8_bounds()
    cut, limit = 123, 256
    pos, edges = _s9_edges(k, s, limit+3)
    assert cut-1 not in edges
    mod = 1 << cut
    base = -sum((1 << p)*pow(3, -j-1, mod) for j, p in enumerate(pos) if p < cut)
    weights = sorted((i, ((1 << pos[j])-(1 << (pos[j]+e)))*pow(3, -j-1, mod) % mod)
                     for i, (j, e) in edges.items() if i < cut)
    assert len(weights) == 90
    seen, tally = set(), Counter()
    table = _s9_shortcuts(10)
    for x in _small_prefix_join(weights, base, cut, lo, hi, 4):
        assert x not in seen
        seen.add(x)
        used = len(_s8_forced(x, cut, k, s))
        assert used <= 8
        depth = _s9_depth(x, cut, used, pos, edges, limit, table)
        tick, state = _s9_first_crossing(x)
        tally[depth] += 1
        print("sparse replay", x, depth, tick, state)
    result = {d: sum(n for depth, n in tally.items() if depth >= d)
              for d in (cut, 135, 150, 164, 215, limit)}
    assert list(result.values()) == [376, 21, 0, 0, 0, 0] and max(tally) == 147
    print("eight-early-swap census", result, "longest", max(tally), flush=True)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("attacks", nargs="*", metavar="ATTACK")
    parser.add_argument("--sphere-shard", type=int, nargs=2, metavar=("FIRST", "STOP"),
                        help="enumerate this half-open range of unrestricted 45-bit prefix classes")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    attacks = {"pairs": attack_pairs, "gluing": attack_gluing, "sphere": attack_sphere}
    selected = args.attacks or (["sphere"] if args.sphere_shard else list(attacks))
    attacks["gluing-wide"] = attack_gluing_wide
    if args.sphere_shard and "sphere" not in selected:
        parser.error("--sphere-shard requires the sphere attack")
    for name in selected:
        if name not in attacks:
            parser.error(f"unknown attack {name!r}; choose {', '.join(attacks)}")
        if name == "sphere" and args.sphere_shard:
            sphere_shard(*args.sphere_shard)
            continue
        attacks[name]()
        if name == "sphere":
            _sparse_prefix_census()
