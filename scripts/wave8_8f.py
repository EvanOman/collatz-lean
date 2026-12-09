"""Exact Wave 8F cycle-forcing experiments. Run with python3 -B."""

import sys

sys.dont_write_bytecode = True

# Coupled pair offsets

def block_circuits(k, s, high, low):
    """Two physical circuit types, with a coupled rise/fall change at marked pairs."""
    from wave5_5f import _g_least_period

    def mark(j):
        return int(j % 25 in (0, 1, 2, 3, 19))

    result = []
    for j in range(100):
        t = high if j % 4 in (1, 2) else low
        r = t + mark(j)
        f = 1 + mark(j)
        pair_fall = 2*(s-k) + mark(j) - mark(j+1)
        result.extend(((r, f), (2*k-r, pair_fall-f)))
    assert all(r > 0 and f > 0 for r, f in result)
    assert sum(r for r, _ in result) == 200*k
    assert sum(r+f for r, f in result) == 200*s
    assert _g_least_period(result) == 200
    return result


def block_run():
    from math import gcd
    from wave5_5f import _g_arc, _g_log_bounds
    from wave6_6f import repair_divmod
    from wave7_7f import repair_polynomials

    k = 2438425051595107335801557824
    s = 3864812267597295609689840565
    p = 329009
    gap = 16
    # At B=A mod p the 100 normalized weights sum to 100(U+V)-20A.
    # Move both types together while keeping the displacement gap fixed.
    rho = 2*pow(3, -1, p) % p
    common = pow(3, 2*k, p)
    base = common - pow(2, 2*k+1, p)
    variable = common * (1+pow(rho, gap, p))*pow(rho, k, p) % p
    q = gap
    while (100*(2*base+variable)-20*common) % p:
        q += 1
        assert q <= p
        variable = variable*rho % p
    d = 2*q-gap
    assert (q, d) == (164717, 329418)
    high, low = k+q, k-q+d
    word = block_circuits(k, s, high, low)
    F, den, *_ = repair_polynomials()
    # Independently divide the three chronological flag polynomials by F.
    weights = [[2*int(j%4 in (1,2)) for j in range(100)],
               [2*int(j%4 not in (1,2)) for j in range(100)],
               [-int(j%25 in (0,1,2,3,19)) for j in range(100)]]
    quotients = []
    for poly in weights:
        quotient, remainder = repair_divmod(poly, F)
        assert not remainder and all(x.denominator == 1 for x in quotient)
        quotients.append([int(x) for x in quotient])
    # The reduced offset is homogeneous of degree 22 in A,B, times the
    # three local coefficients. Padding preserves leading zero coefficients.
    assert all(len(poly) == 23 for poly in quotients)

    def evaluate(kc, sc, hi, lo, modulus=None):
        def power(a, exponent):
            return pow(a, exponent, modulus) if modulus is not None else a**exponent

        A, B = power(3, 2*kc), power(2, 2*sc)
        def P(t):
            return A + power(2, t)*power(3, 2*kc-t) - power(2, 2*kc+1)
        U, V = P(hi), P(lo)
        def hom(poly):
            return sum(c*power(A, len(poly)-1-j)*power(B, j) for j,c in enumerate(poly))
        N = sum(C*hom(poly) for C,poly in zip((U,V,A),quotients))
        D = hom(den)
        alpha, beta, offset = _g_arc(block_circuits(kc,sc,hi,lo), modulus)
        checks = [offset-hom(F)*N, beta-alpha-hom(F)*D]
        if modulus is None:
            T = B**2 + A**2
            assert (N-2*A**21*B*(U-V)) % T == 0
            assert gcd(T,N) == gcd(T,3**(hi-lo)-2**(hi-lo))
            assert all(x == 0 for x in checks)
            return N,D
        assert all(x % modulus == 0 for x in checks)
        return N % modulus,D % modulus

    for kc,sc,hi,lo in ((5,11,7,3),(12,23,14,7)):
        evaluate(kc,sc,hi,lo)
    rows = []
    for prime in (17,151,11551,12251,329009):
        num, determinant = evaluate(k,s,high,low,prime*prime)
        assert determinant % prime == 0 and determinant != 0
        rows.append((prime, num, determinant))
    assert [p for p,n,_ in rows if n % p == 0] == [17,151,329009]
    assert all(n != 0 for _,n,_ in rows)

    power_gap = 3**gap-2**gap
    residue = (pow(2,4*s,power_gap)+pow(3,4*k,power_gap)) % power_gap
    assert (power_gap,residue,gcd(power_gap,residue)) == (42981185,35072717,17)
    l2,u2 = _g_log_bounds(2)
    l3,u3 = _g_log_bounds(3)
    upper = 200*(s*u2-k*l3)
    assert 0 < 200*(s*l2-k*u3) and 0 < upper < 1
    lower = (1-upper)/(3*upper)
    assert lower > 2**82
    result = dict(q=q, d=d, type_gap=high-low, order_eight_gcd=17,
                  residue_mod_power_gap=residue, exact_floor_lower=int(lower),
                  prime_square_rows=rows, circuits=len(word))
    print("coupled pair", result, flush=True)
    return result


# Outgoing-locked two-cut transfers

def _cut_log(x, first_power, table):
    """Coordinate of -1/(2^first*x) in base 2^60 in the group 1+9Z."""
    modulus, rows = table
    power = first_power*x % modulus
    z = 0
    for span, size, step, lookup, powers in rows:
        digit = lookup[((power+1)//span) % size]
        z += (step//60)*digit
        power = power*powers[digit] % modulus
    assert power == modulus-1
    return z


def _cut_hits(arc, residue, dyadic, phase, lower, upper, table, phase_period=60, lock=385):
    """Enumerate all budgeted exponents inside one joint transfer class."""
    from wave7_7f import locked_crt

    low, high = arc[4:]
    start_h = low+(phase-low) % phase_period
    r, stride = locked_crt(*dyadic, residue, lock)
    r, stride = locked_crt(r, stride, -pow(2, -phase, 9) % 9, 9)
    first = lower+(r-lower) % stride
    n = max(0, (upper-first+stride-1)//stride)
    modulus = table[0]
    period = modulus//9
    bound = (high-start_h)//phase_period
    assert 0 <= bound < period
    power = pow(2, start_h, modulus)
    assert phase_period in (6,60)

    def coordinate(x):
        return (60//phase_period)*_cut_log(x,power,table) % period

    if n < 4096:
        for j in range(n):
            x = first+stride*j
            z = coordinate(x)
            if z <= bound:
                yield x, start_h+phase_period*z
        return

    # Each lane's stride has 3-adic valuation six. In log(1+3^6*u*t),
    # degree e has valuation >= 6e-v3(e) >= 5e. Degrees e>=ceil(d/5)
    # disappear modulo 3^d. Division by log(2^60), of valuation two,
    # gives a polynomial modulo 3^(d-2). Forward differences advance it.
    digits = 0
    while 3**digits < modulus:
        digits += 1
    count = (digits+4)//5
    lanes = 81
    width = period.bit_length()+2
    flag = 1 << (width-1)
    ones = ((1 << (lanes*width))-1)//((1 << width)-1)
    flags = flag*ones
    bias = (flag-period)*ones
    threshold = (flag-bound-1)*ones
    ds = [0]*count
    for lane in range(lanes):
        def at(t):
            return coordinate(first+stride*(lane+lanes*t))
        values = [at(t) for t in range(count+1)]
        for k in range(count):
            ds[k] |= values[0] << (lane*width)
            values = [(b-a) % period for a,b in zip(values,values[1:])]
        assert values == [0]
    for offset in range(0,n,lanes):
        good = flags ^ ((ds[0]+threshold) & flags)
        while good:
            bit = good & -good
            lane = (bit.bit_length()-1)//width
            j = offset+lane
            if j < n:
                z = (ds[0] >> (lane*width)) & (flag-1)
                x, h = first+stride*j, start_h+phase_period*z
                assert z <= bound and (pow(2,h,modulus)*x+1) % modulus == 0
                yield x,h
            good ^= bit
        for k in range(count-1):
            v = ds[k]+ds[k+1]
            carry = ((v+bias) & flags) >> (width-1)
            ds[k] = v-carry*period


def _cut_extended(m, a0, b0, first, old_cap):
    """Raise the common signature, keep eight original circuits and the old height box."""
    from wave5_5f import _g_arc, _g_log_bounds
    from wave6_6f import tail_depth, tail_raw_floor, tail_start_residue_from_arcs, tail_twin_ramp
    from wave7_7f import locked_arc, locked_arc_classes, locked_crt, locked_digit_table

    k,s = 960323097266207036440783078900790949,1522076097743333607781100045449522888
    l2,u2 = _g_log_bounds(2)
    l3,u3 = _g_log_bounds(3)
    lo,hi = s*l2-k*u3,s*u2-k*l3
    cap = 1//lo+1
    assert 0 < lo <= hi and old_cap < cap
    assert 3*(1-(m//2)*hi) > 2 and 2*(1-(m-m//2)*hi) > 1
    assert (1-m*hi)//(3*m*hi) > 2**71
    a = tail_twin_ramp(m//2,k,s,1,a0[0][:8])
    b = tail_twin_ramp(m-m//2,k,s,-1,b0[0][:8])
    if m == 200:
        # Move one fall digit from circuit eleven to circuit ten on the return arc.
        (r,f),(rr,ff) = b[0][9:11]
        b[0][9:11] = [(r,f+1),(rr,ff-1)]
    px,py = (tail_start_residue_from_arcs(c[0][:8]) for c in (a,b))
    table = locked_digit_table(76)

    def anchors(arc, rr, dy, phase, lower, upper):
        r,stride = locked_crt(*dy,rr,385)
        r,stride = locked_crt(r,stride,-pow(2,-phase,9)%9,9)
        h0 = arc[4]+(phase-arc[4])%60
        p = pow(2,h0,table[0])
        for v in range(lower+(r-lower)%stride,upper,stride):
            h = h0+60*_cut_log(v,p,table)
            if h <= arc[5]:
                yield v,h

    for _,ha,hb,rx,ry in locked_arc_classes(a,b):
        for y,la in anchors(a,ry,py,ha,first,old_cap):
            for x,lb in anchors(b,rx,px,hb,2*y,3*y):
                for arc,h,src,dst in ((a,la,x,y),(b,lb,y,x)):
                    w = locked_arc(arc,h)
                    aa,bb,cc = _g_arc(w,385)
                    assert (bb*dst-aa*src-cc)%385 == 0
                    rise = fall = 0
                    for r,f in w:
                        assert 0 < min(r,f) and 7*rise >= 12*fall
                        rise += r
                        fall += f
                    assert (rise,rise+fall) == arc[1:3]
                dx,dy = tail_depth(x,lb),tail_depth(y,la)
                assert 76 <= min(dx,dy) <= max(dx,dy) < 86
                fx,fy = tail_raw_floor(x),tail_raw_floor(y)
                assert fx is not None and fy is not None
                return dict(m=m,circuits=8,k=k,s=s,cap=cap,ha=la,hb=lb,
                            x=x,y=y,depths=(dx,dy),crossings=(fx,fy))
    raise ArithmeticError("No depth-76 eight-circuit branch in the old height box")


def _cut_cover(arc):
    """Subset witnesses for every additive defect, independent of the terminal phase."""
    from wave7_7f import locked_arc
    w = locked_arc(arc,arc[4])
    used_rise = used_fall = 0
    subsets = {0: ()}
    for i,(r,f) in enumerate(w):
        if 10 <= i < len(w)-2 and i%2 == 0:
            # Move a fall from i to i-1. Only the numerator term at i doubles.
            assert f >= 2 and 7*used_rise >= 12*(used_fall+1)
            step = used_rise+used_fall
            remaining = arc[1]-used_rise-r
            weight = pow(2,step,385)*(pow(3,r,385)-pow(2,r,385))*pow(3,remaining,385)%385
            for z,ids in list(subsets.items()):
                subsets.setdefault((z+weight)%385,ids+(i,))
            if len(subsets) == 385:
                return subsets,i
        used_rise += r
        used_fall += f
    raise ArithmeticError("The internal fall switches do not cover all residues")


def _cut_flexible(a,b,cap,covers,n=6):
    """All mod-385 classes are already open. Lift and materialize the two repair masks."""
    from wave5_5f import _g_arc
    from wave6_6f import tail_depth, tail_raw_floor, tail_start_residue_from_arcs
    from wave7_7f import locked_arc, locked_digit_table
    table = locked_digit_table(76)
    px,py = (tail_start_residue_from_arcs(c[0][:n]) for c in (a,b))
    # A phase mod six fixes the ternary class mod nine. The interior covers
    # guarantee all ten lifts of this phase mod 60 for all anchor residues.
    y,ha = next(_cut_hits(a,0,py,0,2**71,cap,table,6,1))
    x,hb = next(_cut_hits(b,0,px,0,2*y,3*y,table,6,1))
    masks = []
    for arc,h,src,dst,cover in ((a,ha,x,y,covers[0]),(b,hb,y,x,covers[1])):
        word = locked_arc(arc,h)
        aa,bb,cc = _g_arc(word,385)
        ids = cover[(bb*dst-aa*src-cc)%385]
        for i in ids:
            p,q = word[i-1]
            r,f = word[i]
            word[i-1:i+1] = [(p,q+1),(r,f-1)]
        assert word[:8] == arc[0][:8] and word[-1][1] == h
        rise = fall = 0
        for r,f in word:
            assert min(r,f) > 0 and 7*rise >= 12*fall
            rise += r
            fall += f
        assert (rise,rise+fall) == arc[1:3]
        aa,bb,cc = _g_arc(word,385)
        assert (bb*dst-aa*src-cc)%385 == 0
        masks.append(ids)
    depths = tail_depth(x,hb),tail_depth(y,ha)
    assert min(depths) >= 76 and max(depths) < 86
    fx,fy = tail_raw_floor(x),tail_raw_floor(y)
    assert fx is not None and fy is not None
    return dict(m=169,circuits=n,internal_fall_shifts=masks,x=x,y=y,ha=ha,hb=hb,
                depths=depths,crossings=(fx,fy))


def _cut_refined(arc,pair):
    # Fix the two learned circuits and localize the compensation in circuit nine.
    word = arc[0].copy()
    assert word[6:9] == [(8,2)]*3 and sum(f for _,f in pair) == 4
    word[6:9] = [*pair,(24-sum(r for r,_ in pair),2)]
    return (word,*arc[1:])


def cuts_run():
    """Exhaust surviving phase/anchor branches at depth 72 on the original charts."""
    from collections import Counter, defaultdict
    from wave5_5f import _g_arc
    from wave6_6f import tail_depth, tail_raw_floor, tail_start_residue_from_arcs
    from wave7_7f import locked_arc, locked_arc_classes, locked_chart, locked_crt, locked_digit_table

    # Independent finite example covers all packed lanes, multiple wraps and a partial block.
    check_table = locked_digit_table(9)
    dyadic,phase,residue = (11,16),7,13
    start,step = locked_crt(*dyadic,residue,385)
    start,step = locked_crt(start,step,-pow(2,-phase,9)%9,9)
    check_arc = (None,None,None,None,115,811)
    direct = [(v,h) for v in range(start,start+step*8197,step)
              for h in range(127,812,60) if (pow(2,h,3**9)*v+1)%3**9 == 0]
    assert direct and direct == list(_cut_hits(check_arc,residue,dyadic,phase,start,
                                               start+step*8197,check_table))
    table = locked_digit_table(72)
    summary = []
    for m in (169,200):
        a,b,_,_,first,cap = locked_chart(m)
        rows = defaultdict(list)
        for _,ha,hb,rx,ry in locked_arc_classes(a,b):
            rows[ha,ry].append((hb,rx))
        for n in (6,7,8):
            px = tail_start_residue_from_arcs(a[0][:n])
            py = tail_start_residue_from_arcs(b[0][:n])
            arrivals, branches = [], {}
            for (ha,ry), choices in rows.items():
                for y,la in _cut_hits(a,ry,py,ha,2**71,cap,table):
                    arrivals.append((y,la))
                    for hb,rx in choices:
                        key = ha,hb,rx,ry
                        if key in branches:
                            continue
                        hit = next(_cut_hits(b,rx,px,hb,2*y,3*y,table),None)
                        if hit is None:
                            continue
                        x,lb = hit
                        for arc,last,src,dst in ((a,la,x,y),(b,lb,y,x)):
                            aa,bb,cc = _g_arc(locked_arc(arc,last),385)
                            assert (bb*dst-aa*src-cc) % 385 == 0
                        dx,dy = tail_depth(x,lb),tail_depth(y,la)
                        assert 72 <= min(dx,dy) <= max(dx,dy) < 86
                        fx,fy = tail_raw_floor(x),tail_raw_floor(y)
                        assert fx is not None and fy is not None
                        branches[key] = (dx,dy,x,y,lb,la,fx,fy)
            best = max(branches.values(),key=lambda v: (min(v[:2]),v[:2]),default=None)
            if m == 169 and n == 6:
                # Optimize the minimum depth at the unique deepest y. The full
                # y census supplies the matching upper bound.
                y,la = max(arrivals,key=lambda v: tail_depth(*v))
                dy = tail_depth(y,la)
                hb,rx = rows[la%60,y%385][0]
                x,lb = next(_cut_hits(b,rx,px,hb,2*y,3*y,locked_digit_table(dy)))
                dx = tail_depth(x,lb)
                assert dx >= dy and dx < 86
                for arc,h,src,dst in ((a,la,x,y),(b,lb,y,x)):
                    aa,bb,cc = _g_arc(locked_arc(arc,h),385)
                    assert (bb*dst-aa*src-cc)%385 == 0
                fx,fy = tail_raw_floor(x),tail_raw_floor(y)
                assert fx is not None and fy is not None
                best = (dx,dy,x,y,lb,la,fx,fy)
            crossing_ranges = [
                (min(v[i][0] for v in branches.values()),max(v[i][0] for v in branches.values()))
                for i in (6,7)] if branches else []
            summary.append(dict(m=m,circuits=n,dyadic_bits=(px[1].bit_length()-1,
                                py[1].bit_length()-1),y_lifts=len(arrivals),
                                y_depths=dict(sorted(Counter(tail_depth(y,h)
                                               for y,h in arrivals).items())),
                                y_branches=len({(la%60,y%385) for y,la in arrivals}),
                                joint_branches=len(branches),first_crossing_ranges=crossing_ranges,
                                best=best))
        covers = [_cut_cover(arc) for arc in (a,b)]
        summary.append(dict(m=m,complete_offset_covers=[(len(c),i) for c,i in covers]))
        if m == 169:
            summary.append(_cut_flexible(a,b,cap,[c for c,_ in covers]))
            aa,bb = _cut_refined(a,[(2,2),(1,2)]),_cut_refined(b,[(1,3),(1,1)])
            refined = [_cut_cover(arc)[0] for arc in (aa,bb)]
            summary.append(_cut_flexible(aa,bb,cap,refined,8))
        summary.append(_cut_extended(m,a,b,first,cap))
    for row in summary:
        print("cuts",row)
    return summary

# Signed prefix projection and affine sphere decoding

def _s8_bounds():
    from math import gcd
    from wave5_5f import _g_log_bounds

    k, s = 2438425051595107335801557824, 3864812267597295609689840565
    assert gcd(k, s) == 1
    l2, u2 = _g_log_bounds(2)
    l3, u3 = _g_log_bounds(3)
    low, high = 60*(s*l2-k*u3), 60*(s*u2-k*l3)
    assert 0 < low < high < 1
    lower = (60*k/(2*u2)-22)*(1-high) // (3*high)
    upper = (60*k/(2*l2)+30+44) // (3*low*(1-high))
    assert (upper-lower).bit_length() == 96 and lower > 2**71
    # In a rotated window floor differences cost less than one position,
    # and opposing unit displacements cost at most two more.
    assert 60*k*(1-high)//(24*high) >= 2**71
    assert 60*(s-k)-44 >= 92
    return k, s, lower, upper


def _s8_joins(weights, origin, lower, upper, depth):
    """Stream all signed masks meeting the interval, using low-bit packed sort keys."""
    from bisect import bisect_left
    modulus = 1 << depth
    assert 0 <= upper-lower < modulus
    mid = len(weights)//2
    right = weights[mid:]
    size = len(right)
    tag = (1 << size)-1
    table = [0]
    for i, w in enumerate(right):
        table += [(((v >> size) + w) % modulus << size) | (v & tag) | (1 << i)
                  for v in table]
    table.sort()
    bucket_shift = max(depth-16, 0)
    offsets = [bisect_left(table, b << (bucket_shift+size))
               for b in range(1 << (depth-bucket_shift))]
    offsets.append(len(table))
    left = weights[:mid]
    value, mask = origin-lower, 0
    for j in range(1 << mid):
        if j:
            bit = j & -j
            mask ^= bit
            w = left[bit.bit_length()-1]
            value += w if mask & bit else -w
        start = -value % modulus
        stop = start + upper-lower+1
        ranges = [(start, min(stop, modulus))]
        if stop > modulus:
            ranges.append((0, stop-modulus))
        for a, b in ranges:
            bucket = a >> bucket_shift
            h = bisect_left(table, a << size, offsets[bucket], offsets[bucket+1])
            limit = b << size
            while h < len(table) and table[h] < limit:
                packed = table[h]
                yield mask | ((packed & tag) << mid), lower + ((packed >> size)+value) % modulus
                h += 1


def _s8_preheight_count(positions, length, budget):
    """Count matchings of the internal, unlike-bit edges by number of signed swaps."""
    occupied = {p for p in positions if p < length}
    assert {0,1} <= occupied  # Rank zero cannot slide.
    previous = current = [1] + [0]*budget
    for i in range(length-1):
        if (i in occupied) == (i+1 in occupied):
            previous = current
        else:
            # Using this edge excludes its predecessor; omitting it changes no count.
            nxt = [1]+[current[h]+previous[h-1] for h in range(1,budget+1)]
            previous, current = current, nxt
    return sum(current)


def _s8_paths():
    from wave7_7f import sphere_prefix_residue

    k, s, lower, upper = _s8_bounds()
    cut, length = 123, 215
    floor = 1 << 71
    p = [j*s//k for j in range(length+2)]
    word_count = _s8_preheight_count(p,length,44)
    assert word_count == 175109583702744151233175799629647023
    print("all signed words before height filtering", word_count, flush=True)
    right = [j for j in range(1, length) if p[j]+1 < length and p[j+1]-p[j] == 2]
    greedy = []
    for j in right:
        if not greedy or j > greedy[-1]+1:
            greedy.append(j)
    omitted = set(right)-set(greedy)
    assert (len(right), len(greedy), len(omitted)) == (79, 57, 22)
    prefix = [j for j in right if p[j] < cut]
    fixed = next(j for j in range(length) if p[j] >= cut)
    assert p[fixed-1:fixed+1] == [cut-1, cut]
    mod = 1 << cut
    base, _ = sphere_prefix_residue(p[:fixed], set(), cut)
    weights = [-(1 << p[j])*pow(3, -j-1, mod) % mod for j in prefix]
    tally = {d:[0,0] for d in (cut, 135, 150, 151, 215)}
    seeds = []
    max_depth = [0, 0]
    # For a partially read word the next not-yet-seen odd can come at
    # p[j]+1 at the latest. A zero there rejects the prefix immediately.
    can_left = [j > 0 and p[j] < length and p[j]-p[j-1] == 2 for j in range(len(p))]
    can_right = [p[j+1]-v == 2 and v+1 < length for j,v in enumerate(p[:-1])]
    for mask, x in _s8_joins(weights, base, lower, upper, cut):
        if mask.bit_count() > 44:
            continue
        tally[cut][0] += 1
        tally[cut][1] += 1
        # Evaluate the affine prefix endpoint exactly with the same k, for
        # each visited integer, by ordinary replay with the first-crossing gate.
        state = x
        for _ in range(cut):
            if state & 1:
                state = 3*state+1
                assert state != x
            state //= 2
            if state < floor:
                break
            assert state != x
        else:
            j = fixed
            later = []
            left_used = False
            signed_depth = unsigned_depth = cut
            for i in range(cut, length):
                odd = state & 1
                if odd:
                    e = i-p[j]
                    if e and not ((e == 1 and can_right[j]) or
                                  (e == -1 and can_left[j])):
                        break
                    if e:
                        if mask.bit_count()+len(later) >= 44:
                            break
                        later.append((j,e))
                        left_used |= e == -1
                    j += 1
                elif i >= p[j]+int(can_right[j]):
                    break
                elif i == p[j] and mask.bit_count()+len(later) == 44:
                    break
                signed_depth = i+1
                # A zero at p[j] can force a pending right move. A left move
                # is visible immediately at p[j]-1.
                if not left_used:
                    unsigned_depth = i+1
                if signed_depth in tally:
                    tally[signed_depth][1] += 1
                    tally[signed_depth][0] += int(not left_used)
                if odd:
                    state = 3*state+1
                    assert state != x
                state //= 2
                if state < floor:
                    break
                assert state != x
            max_depth = [max(max_depth[0],unsigned_depth), max(max_depth[1],signed_depth)]
            if signed_depth >= 150:
                moves = [(a,1) for h,a in enumerate(prefix) if mask >> h & 1] + later
                seeds.append((signed_depth,unsigned_depth,x,moves))
    print("prefix lifts", dict(cut=cut, switches=len(prefix), counts=tally,
          max_depth=max_depth, omitted_right=sorted(omitted)), flush=True)
    assert tally == {123:[241772,241772],135:[1920,8518],150:[4,101],
                     151:[4,83],215:[0,0]}
    assert max_depth == [152,163]
    return sorted(seeds, key=lambda h:(-h[0],h[2])), p, (lower,upper)


def _s8_floor_sum(n, m, a, b):
    """Sum floor((a*i+b)/m) for 0 <= i < n by Euclidean reciprocity."""
    total = 0
    while True:
        qa, a = divmod(a, m)
        qb, b = divmod(b, m)
        total += qa*n*(n-1)//2 + qb*n
        n, b = divmod(a*n+b, m)
        if n == 0:
            return total
        m, a = a, m


def _s8_partner(k, s, period, j, e):
    """Opposite-direction remote switch with cancelling weight at every prime.

    Impose j' = j (mod period), p[j'] = p[j]+e (mod period).
    Exact Beatty counts isolate a qualifying first index in blocks 1,...,59.
    """
    pos = j*s//k
    phase = (pos+e) % period
    low, high = (0, s-k) if e == 1 else (2*k-s, k)
    low += phase*k
    high += phase*k
    def count(n):
        return (_s8_floor_sum(n, k*period, s*period, j*s-low)
                - _s8_floor_sum(n, k*period, s*period, j*s-high))
    left = (k-j+period-1)//period
    right = (60*k-j-1)//period+1
    skipped = count(left)
    if count(right) == skipped:
        return None
    while right-left > 1:
        mid = (left+right)//2
        if count(mid) == skipped:
            left = mid
        else:
            right = mid
    source = j+period*left
    p = source*s//k
    assert k <= source < 60*k and p % period == phase
    assert (p-(source-1)*s//k == 2 if e == 1 else (source+1)*s//k-p == 2)
    return source, -e


def _s8_forced(x, depth, k, s):
    """Recover the unique visible displacements, including a pending right slide."""
    y, rank = x, 0
    moves = []
    for i in range(depth):
        if y & 1:
            pos = rank*s//k
            e = i-pos
            if e:
                assert rank > 0 and e in (-1,1)
                assert (pos-(rank-1)*s//k == 2 if e < 0 else (rank+1)*s//k-pos == 2)
                moves.append((rank,e))
            rank += 1
            y = 3*y+1
            assert y != x
        y //= 2
        assert y >= 1 << 71 and y != x
    if rank*s//k < depth:
        assert rank*s//k == depth-1 and (rank+1)*s//k == depth+1
        moves.append((rank,1))
    return moves


def _s8_decode_chart(x, early, dimension, targeted):
    from math import lcm, prod
    from wave5_5e import scan_christoffel
    from wave5_5f import _is_prime_trial
    from wave6_6f import sphere_decode
    from wave7_7f import sphere_modular_join

    k, s = 2438425051595107335801557824, 3864812267597295609689840565
    primes = [31,991,1381,1741,24121,71881]
    extra_prime = 155251
    modulus = prod(primes) * (extra_prime if dimension == 44 else 1)
    assert all(_is_prime_trial(p) for p in primes+[extra_prime])
    pos = lambda j: j*s//k
    def weight(j, e):
        return ((pow(2,pos(j)+e,modulus)-pow(2,pos(j),modulus))
                * pow(3,60*k-1-j,modulus)) % modulus
    def endpoints(moves):
        return {slot for j,e in moves for slot in (pos(j),pos(j)+e)}

    fixed = early.copy()
    if targeted:
        assert len(early) == 20
        period = lcm(*(p-1 for p in primes+[extra_prime]))
        remote = [_s8_partner(k,s,period,j,e) for j,e in early]
        assert all(partner is not None and (weight(*move)+weight(*partner)) % modulus == 0
                   for move,partner in zip(early,remote,strict=True))
    else:
        # Clamp the number of forced signs from below so the blind suffix
        # has at most eight free coordinates. Unused early edges have sign -1.
        remote = []
        seen = endpoints(fixed)
        for j in range(1,90):
            if len(fixed) >= 36:
                break
            pair = (pos(j),pos(j)+1)
            if pos(j+1)-pos(j)==2 and seen.isdisjoint(pair):
                fixed.append((j,1))
                seen.update(pair)
    used = endpoints(fixed+remote)
    assert len(used) == 2*(len(fixed)+len(remote))
    for j in range(216,400):
        if len(fixed)+len(remote) >= dimension:
            break
        pair = (pos(j),pos(j)+1)
        if pos(j+1)-pos(j)==2 and used.isdisjoint(pair):
            remote.append((j,1))
            used.update(pair)
    assert len(fixed)+len(remote) == dimension
    assert pow(2,60*s,modulus) == pow(3,60*k,modulus)
    base = scan_christoffel(60*k,60*(s-k),modulus)[2]
    assert base == 0
    target = -(base + sum(weight(j,e) for j,e in early))
    weights = [weight(j,e) for j,e in remote]
    if not remote:
        # A zero-dimensional section contains exactly its origin.
        return ([0] if target % modulus == 0 else []), 1, 0, remote
    leaves,nodes,swaps = sphere_decode(weights, target, modulus)
    assert leaves == sphere_modular_join(weights,target,modulus)
    for suffix in leaves:
        active = early + [v for i,v in enumerate(remote) if suffix >> i & 1]
        assert (base + sum(weight(j,e) for j,e in active)) % modulus == 0
        full = (1 << len(early))-1 | suffix << len(fixed)
        assert 1+sum((2*((full>>i)&1)-1)**2 for i in range(dimension)) == dimension+1
        assert len(active) <= 44 and x >= 1 << 71
        if targeted:
            changes = set(active)
            # The reduced density makes any rotational period h*s with h|60.
            assert all(any(((j+h*k) % (60*k),e) not in changes for j,e in active)
                       for h in range(1,60) if 60 % h == 0)
    return leaves,nodes,swaps,remote


def sphere_run():
    from wave7_7f import sphere_continue
    # Cross-check duplicate and signed weights, endpoints and a wrapped interval.
    for low,high in [(27,35), (31,31), (0,31), (2,9)]:
        ws,base = [2,0,-17,25,32,9],7
        assert sorted(_s8_joins(ws,base,low,high,5)) == [
            (m,r) for m in range(1 << len(ws)) if
            (r := low + (base-low+sum(w for i,w in enumerate(ws) if m>>i&1)) % 32) <= high]
    seeds, p, interval = _s8_paths()
    k,s,_,_ = _s8_bounds()
    target_x = 3105531192521262986938876377753816871997690142942290299
    blind = {t:[0,0,0,0] for t in (40,44)}
    floors = []
    targeted = []
    longest = []
    for depth,_,x,_ in seeds:
        if depth >= 151:
            early = _s8_forced(x,151,k,s)
            for t in (40,44):
                if len(early) > t:
                    continue
                masks,nodes,swaps,_ = _s8_decode_chart(x,early,t,False)
                row = blind[t]
                for i,v in enumerate((1,len(masks),nodes,swaps)):
                    row[i] += v
                assert not masks
        if x == target_x:
            early = _s8_forced(x,154,k,s)
            assert len(early) == 20 and early[-1] == (96,-1)
            chosen = {j:v for j,v in early}
            shell = {v+chosen.get(j,0) for j,v in enumerate(p)}
            state = x
            for i in range(155):
                if (state & 1) != int(i in shell):
                    break
                if state & 1:
                    state = 3*state+1
                    assert state != x
                state //= 2
                assert state >= 1 << 71 and state != x
            assert i == 154
            for t in (40,44):
                masks,nodes,swaps,remote = _s8_decode_chart(x,early,t,True)
                assert masks == [(1 << 20)-1]
                targeted.append((t+1,nodes,swaps))
                print("conditioned sphere", dict(norm=t+1,x=x,early=early,
                      remote=remote,mask=hex((1<<40)-1),nodes=nodes,swaps=swaps,
                      first_mismatch=i),flush=True)
        if depth == 163:
            ranked = _s8_forced(x,depth,k,s)
            displaced = dict(ranked)
            rank = sum(v+displaced.get(j,0) < depth for j,v in enumerate(p))
            state = x
            for _ in range(depth):
                if state & 1:
                    state = 3*state+1
                    assert state != x
                state //= 2
                assert state >= 1 << 71 and state != x
            # The next original odd is due now, and the following slot is
            # occupied. Its left alternative would already have been observed.
            assert (rank,p[rank],p[rank+1],state & 1) == (103,163,164,0)
        # No further searches on x after this replay. Stop at its first crossing.
        state = 3*x+1 if x & 1 else x//2
        tick,value = sphere_continue(x,1,state,1 << 71)
        floors.append((tick,value,x))
        if depth == 163:
            longest.append((x,depth,tick,value))
        if x == target_x:
            assert (tick,value) == (964,1227814342645468349300)
    assert len(seeds) == len({x for _,_,x,_ in seeds}) == 101
    assert len(targeted) == 2 and all(a[0] == 83 for a in blind.values())
    assert longest == [(3105531192521262986938876406566349854642267375293013099,
                        163,907,1344358033266568703224)]
    print("two-sided sphere", dict(interval=interval,blind_charts_hits_nodes_swaps=blind,
          targeted=targeted,orbits=len(floors),first_tick=min(floors),
          last_tick=max(floors),longest_prefix=longest),flush=True)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    actions = {"block": block_run, "cuts": cuts_run, "sphere": sphere_run}
    for component in sys.argv[1:] or actions:
        actions[component]()
