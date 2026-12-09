#!/usr/bin/env python3
"""Wave 6D exact experiments. Run with -B. The moment scan uses NumPy and Numba."""
import argparse
from fractions import Fraction


def shortcut(x):
    return (3*x+1 if x & 1 else x)//2


def _binary_head(z, length):
    """Leading bits of a positive rational, ignoring its binary exponent."""
    exponent = z.numerator.bit_length() - z.denominator.bit_length()
    if z < Fraction(2)**exponent:
        exponent -= 1
    return format(int(z*Fraction(2)**(length-1-exponent)), 'b')


def insertion_controls():
    from wave2_2c import binary_suffix, digit_rules
    from wave5_5c import positive_trace

    # Sweep all starting mantissas, using closed cells and interior targets.
    worst = 0
    for a in range(1024, 2048):
        lo, hi = a, a+1
        seen = set()
        for j in range(53):
            scale = 1 << (lo.bit_length()-1)
            prefix = 16*lo//scale
            if (4*prefix+1)*scale <= 64*lo and 64*hi <= (4*prefix+3)*scale:
                seen.add(prefix)
            if len(seen) == 16:
                break
            lo, hi = 3*lo, 3*hi
        assert seen == set(range(16, 32))
        worst = max(worst, j)
    print("four-bit mantissa hitting time, all cells:", worst)

    # C is the displacement from the negative base point to -1 in s steps.
    # The starting multiplier of the final odd run is gain (one or three).
    for mode, exponent in (("f",0),("t",1),("ft",2)):
        for s in range(2,19,2):
            base = 2**s
            gain = 3 if mode == "ft" else 1
            c = (base-1)//gain
            width = (1 << exponent)*c
            r = 0
            while gain*3**(r+1) < 2**(s+r+1)*(width+1):
                r += 1
            det = gain*3**r - 2**(r+s)
            assert 2**(s+r)*(2+width) < 2*gain*3**r
            if s == 18:
                assert r >= 53
            # For small even s, propagate all possible carries entering the
            # 24 known high bits. These enclosures hold for every admissible L>=512.
            sources = [(3**j*2**(r-j)*gain,1) for j in range(r)]
            if mode == "ft":
                sources.append((2**(s+r-1),(c+1)//2))
            tags = {0,1}
            for mult, sub in sources:
                leading = Fraction(mult*width,det)
                error = Fraction(mult*c,det)+sub
                head = _binary_head(leading,24)
                assert head == _binary_head(leading-error/2**512,24)
                carries = {0,1,2}
                for digit in reversed(head[1:]):
                    bit = int(digit)
                    if len(carries) == 1:
                        tags.add(2+3*bit+next(iter(carries)))
                    carries = {(3*bit+carry)//2 for carry in carries}
                if len(carries) == 1:
                    tags.add(8+next(iter(carries)))
            assert tags == set(range(11))
            if s == 2:
                length = {"f":70,"t":83,"ft":176}[mode]
                q,rem = divmod(c*(2**(length+exponent)-1),det)
                assert rem == 0
                x,y = (q << (s+r))-(c+1),gain*3**r*q-1
                trace = positive_trace(x,s+r)
                insert = mode*(s//len(mode))
                assert trace[-1][2] == insert+binary_suffix(x) == binary_suffix(y)
                counts = [sum(edge[0]==rule for edge in trace) for rule in digit_rules(3,1)]
                assert all(counts)
                print("binary insertion:",insert,x,y,len(trace),counts)


def bounce_controls():
    for r in (8, 16, 32, 64, 128):
        s = 2*r
        t = ((7*2**s+1)*pow(3**r, -1, 1 << (s+3))) % (1 << (s+3))
        x = 2**r*t-1
        marks = []
        for i in range(r+s+3):
            assert bool(x & 1) == (i < r or i >= r+s)
            y = shortcut(x)
            if x & 1 and x.bit_length() == y.bit_length():
                marks.append((i+1, y))
            x = y
        a = marks[0]
        b = max(pair for pair in marks if pair[0] <= r)
        c = marks[-1]
        assert c[0] > r+s and c[1] < a[1] < b[1]
        print("bounce", r, a, b, c, "peak/entry floor", b[1]//a[1])


def backward_controls():
    # On a = -d mod 3, compare the principal child and all three lifts.
    for k in range(2, 12):
        p = 3**k
        def children(a, d):
            m = d*a % 9
            scale = {2: 4, 5: 0, 8: 2}[m]
            branch = ()
            if scale:
                dest = (scale*a-(scale//2)*d)//3
                branch = tuple(sorted((dest+j*(p//3)) % p for j in range(3)))
            return (4*a % p, scale, branch)
        for a in range(2, p, 3):
            child, scale, lifts = children(a, 1)
            assert children((-a) % p, -1) == (
                -child % p, scale, tuple(sorted(-b % p for b in lifts)))

    weights = dict(zip(range(2, 27, 3), (2462,1023,1450,2078,1182,2565,2130,1000,1872)))
    rate = Fraction(2051, 2000)
    unit = Fraction(6557, 6250)
    assert 4 <= unit**29 and Fraction(4,3) <= unit**6
    for d in (1, -1):
        for a in range((-d) % 3, 81, 3):
            def weight(z):
                return weights[d*z % 27]
            rhs = weight(4*a)/rate**29
            m = d*a % 9
            if m != 5:
                b = (2*a-d)//3 * (2 if m == 2 else 1)
                rhs += weight(b)/rate**(6 if m == 2 else 1)
            assert weight(a) <= rhs
    print("KL levels 2..11 reflected, modulo-81 retarded rows checked")
    for d, root in ((1,1),(-1,1),(-1,5),(-1,17)):
        frontier = seen = {root}
        counts = []
        for j in range(1, 31):
            children_at_depth = {2*n for n in frontier}
            children_at_depth.update((2*n-d)//3 for n in frontier if (2*n-d) % 3 == 0)
            frontier = children_at_depth-seen
            seen = seen | frontier
            if j % 10 == 0:
                counts.append(len(seen))
        print("distinct shortcut predecessors through depths 10,20,30:", d, root, counts)


def kl_exponents():
    """Rational sub- and super-solutions of the homogeneous KL LP, levels 2..11."""
    import numpy as np

    scale = 10**9
    endpoints = (4365,6112,6891,7335,7608,7825,8031,8168,8295,8417)
    def coefficients(g, upper):
        # A float proposes the starting integer only. Power comparisons certify
        # both sides before any coefficient is used in the matrix inequalities.
        cs = []
        for base in (Fraction(1,4), Fraction(3,4), Fraction(3,2)):
            v = int(scale * float(base)**float(g))
            q, p = g.denominator, g.numerator
            denom = base.denominator**p
            value = scale**q * base.numerator**p
            while v**q * denom > value:
                v -= 1
            while (v+1)**q * denom <= value:
                v += 1
            assert v**q*denom <= value < (v+1)**q*denom
            cs.append(v + int(upper))
        return cs
    for k, lower in enumerate(endpoints,2):
        n = 3**(k-1)
        i = np.arange(n,dtype=np.int64)
        main = (4*i+2) % n
        side2 = (4*i[::3]//3) % (n//3)
        side8 = ((2*i[2::3]-1)//3) % (n//3)
        for upper in (False,True):
            g = Fraction(lower+int(upper),10000)
            a,b,c = coefficients(g,upper)
            assert a <= scale and max(b,c) <= 2*scale
            v = np.full(n,scale,dtype=np.int64)
            for _ in range(2000):
                aux = v.reshape(3,-1).min(axis=0)
                w = a*v[main]
                w[::3] += b*aux[side2]
                w[2::3] += c*aux[side8]
                certified = (w < scale*v).all() if upper else (w >= scale*v).all()
                if certified:
                    break
                # v <= 10^9; products including the normalization fit int64.
                avg = w//scale + v
                v = (scale*avg)//avg.max()
                assert v.min() > 0 and v.max() == scale
            else:
                raise AssertionError(("uncertified KL bracket", k, g))
        print("KL critical exponent bracket", k, lower, lower+1, "/10000")


def scalar_crossover():
    from wave5_5a import log_interval
    Q = Fraction
    l2,h2 = log_interval(2)
    l3,h3 = log_interval(3)
    dl,du = Q(1584962500,10**9), Q(1584962501,10**9)
    assert dl < l3/h2 and h3/l2 < du

    def farey(p,q,P,Qq,bits,m=84):
        assert P*q-p*Qq == 1 and p*h2-q*l3 < 0
        assert P*l2-Qq*h3 > Q(m, 2**bits)
        return p+P, q+Qq

    S,K = farey(6724555128221608268,4242721909926539673,
                630118245525664765,397560349370386783,71)
    _,K2 = farey(5504938256213345873657899,3473229337418774934657366,
                 250499377210244866278719795,158047510333063354646344931,92)
    assert (S*l2-K*h3)*K**48 >= 1 and S*h2-K*l3 < Q(83,2**71+3)
    def budget(m,bits,d,a,pair_add=68,three=None,triple_add=164):
        vals = [Q(bits)]
        for j in range(1,m):
            h = d*vals[-1]
            if a is not None and j >= 2:
                h = min(h,a*vals[-2]+pair_add)
            if three is not None and j >= 3:
                h = min(h,three*vals[-3]+triple_add)
            vals.append(h)
        return sum(vals)
    cap = (1+84*K2**48).bit_length()
    for name,al,ah in [('BFT',dl**2-(dl-1)/11,du**2-(du-1)/11),
                       ('literal',Q(24589,10000),Q(24589,10000))]:
        sums = (budget(84,92,du,ah), budget(84,cap,du,ah), budget(85,71,dl,al))
        assert sums[0] < K and sums[1] < K2 and sums[2] > K
        print(name, "84/85 budgets", cap, tuple(x.numerator//x.denominator for x in sums))
    a = dl**2-(dl-1)/11
    overlap = dl**2*(dl-(dl-1)/11)
    assert budget(85,71,dl,a,three=overlap) > K
    sunit = dl**2-(dl-1)/(10**21+1)
    assert budget(83,71,dl,sunit,3*dl-2) > K

    # Like-for-like comparison using the elementary and T7 rows.
    for name,m,bits,parents,slope in (
        ("elementary",82,107,(459667665405124146032685965339,290018006858822128380673693491,
                               139694794708741478486001936819,88137602400801597322430002552),None),
        ("T7",83,80,(12261796429850908150604,7736332199829210068325,
                      325919355854421968365,205632218873398596256),Q(5,2))):
        _, next_k = farey(*parents,bits,m)
        assert budget(m,bits,du,slope,10) < K
        next_cap = (1+m*next_k**48).bit_length()
        assert budget(m,next_cap,du,slope,10) < next_k
        triple = dl**2*(dl-(dl-1)/50) if slope else None
        assert budget(m+1,71,dl,slope,10,triple,319) > K
        print(name, "last continuous exclusion", m, "raised floor bits", bits)


def ghost_control():
    from wave6_6a import Word, window, replay, above, small_regression
    from wave3_3b import word_crt
    from wave5_5d import _circuit_log_bounds
    Q = Fraction
    small_regression()
    l2,h2 = _circuit_log_bounds(2,950)
    l3,h3 = _circuit_log_bounds(3,950)
    x = l3/h2
    a,b,c,d = 0,1,1,0
    eps = Q(1,2**800)
    for i in range(1000):
        n = x.numerator//x.denominator
        a,b,c,d = b,n*b+a,d,n*d+c
        if 0 < b*l2-d*h3 <= b*h2-d*l3 < eps:
            break
        x = 1/(x-n)
    else:
        raise AssertionError("no certified positive gap")
    k,s = d,b
    print("compressed base, convergent index, k, s:", i,k,s)
    for sizes, flags, target, modshift in (
            ((1,2,1,2),(0,2),2,3), ((14,1,1,39),(0,1),1,4)):
        word = Word(k,s,sizes,tuple((j,0) for j in flags))
        word.check()
        assert word.tail > 2048 and word.pairs > 2048
        total = sum(sizes)
        assert (1-total*eps)/(3*total*eps) > 2**792
        assert pow(3,k,5)*pow(2,-s,5)%5 == 1
        assert pow(3*pow(4,-1,5),word.tail,5) == 2
        intercept = 0
        for j,q in enumerate(sizes):
            intercept = (intercept+5+2*pow(9,-1,5)*(j in flags)+1-6*pow(2,q,5))%5
        assert intercept == modshift
        # At r=1, beta=0 the real displacement cancels exactly.
        ideal = [Q(6)+Q(2,9)*(j in flags) for j in range(len(sizes))]
        assert sum(ideal[:target]) == Q(sum(sizes[:target]),total)*sum(ideal)
        # r^q differs from 1 by at most q*eps, beta < eps.
        assert Q(3,4)**2048 < eps
        # |c_i-c_i*| <= (47/9)*39 eps + 6 eps < 300 eps.
        # |B_full-B_full*| <= (4*300+4*(56/9)*55) eps < 2740 eps.
        # For the primitive prefix 14, |G14/G55-14/55| < 110 eps,
        # with G_n=sum_{j<n}r^j. Its intercept is a single c_i.
        err = 3*(300 + 2740 + 110*sum(ideal))*eps
        assert err < Q(1,2**785)
        phase = k*sum(sizes[:target])
        residue, period = word_crt(*window(word.gap,phase,span=9),3,1)
        v = above(residue,period,2**128)
        u = (3*v+1)//4
        assert 4*u == 3*v+1
        ys = replay(u,*window(word.gap,1),1)+replay(v,*window(word.gap,phase),1)
        assert min(ys) == u and max(ys) < 2**792
        print("ghost sizes, swaps, mod-5 translation, integer u/v, max replay:",
              sizes, flags, modshift, u, v, max(ys))


def redteam_barriers():
    backward_controls()
    insertion_controls()
    bounce_controls()
    scalar_crossover()


def _scan_kernel():
    import numpy as np
    from numba import njit

    @njit
    def advance(states, odds, width, columns):
        chunks = (len(states)+width-1)//width
        limbs = np.zeros((chunks, columns), dtype=np.int64)
        peaks = np.zeros(chunks, dtype=np.int64)
        most_odd = -1
        first_seed = 0
        for j in range(chunks):
            peak = 0
            for i in range(j*width, min((j+1)*width,len(states))):
                x = states[i]
                bit = x & 1
                # 3*x+1 and all accumulator additions fit signed int64.
                if x > (2**63-2)//3:
                    raise OverflowError("shortcut intermediate")
                x = (x + bit*(2*x+1)) >> 1
                states[i] = x
                peak = max(peak,x)
                o = odds[i] + bit
                odds[i] = o
                limbs[j,o//32] += 1 << (o%32)
                if o > most_odd:
                    most_odd, first_seed = o, i+1
            peaks[j] = peak
        return limbs, peaks, most_odd, first_seed

    return advance


def _weight(row):
    acc = 0
    for limb in reversed(row):
        acc = (acc << 32) + limb
    return acc


def moment_scan(height, cuts=(), width=2048, pilot=45):
    """All-time maximum on each band of H. A block's final mass bounds all its prefixes."""
    import numpy as np

    if not (1 <= height <= 2**23 and 1 <= width <= 2**15):
        raise ValueError("height or block width outside audited arithmetic bounds")
    ends = sorted({c for c in cuts if 0 < c < height} | {height})
    bands = list(zip([1]+[e+1 for e in ends], ends))
    if any(h % width for h in ends[:-1]):
        raise ValueError("interior cut must be a block boundary")
    advance = _scan_kernel()
    best = [(1,1,lo,lo,0) for lo,_ in bands]  # numerator, denominator, mass, H, time
    individual = (1,1,1,0,0)
    entry = [None] * len(bands)
    inspected = [0] * len(bands)
    for scouting in (True, False):
        states = np.arange(1,height+1,dtype=np.int64)
        odds = np.zeros(height,dtype=np.int16)
        m = 0
        threes = 1
        while True:
            if scouting and m == pilot:
                break
            if not scouting and all(e is not None for e in entry) and m >= max(entry)+1:
                break
            m += 1
            if m > 4096:
                raise RuntimeError("complete root entry not yet certified")
            threes *= 3
            limbs, peaks, o, seed = advance(states,odds,width,m//32+1)
            band = 0
            mass = 0
            if not scouting:
                num = 1 << (m+o)
                if num*individual[1] > individual[0]*threes:
                    individual = (num,threes,seed,m,o)
                for b, (lo,hi) in enumerate(bands):
                    if entry[b] is None and peaks[(lo-1)//width:(hi+width-1)//width].max() <= 2:
                        entry[b] = m
            for j, row in enumerate(limbs.tolist()):
                lo = j*width+1
                hi = min((j+1)*width,height)
                if lo > bands[band][1]:
                    band += 1
                before = mass
                mass += _weight(row)
                bn, bd, *_ = best[band]
                # Pilot only supplies attained lower bounds at block endpoints.
                # Exact pass discards a block only if no H in it can improve.
                if scouting:
                    if (mass*bd << m) > bn*threes*hi:
                        best[band] = (mass << m, threes*hi, mass, hi, m)
                elif (mass*bd << m) > bn*threes*lo:
                    inspected[band] += 1
                    local = before
                    for h, count in enumerate(odds[lo-1:hi].tolist(), lo):
                        local += 1 << count
                        if (local*bd << m) > bn*threes*h:
                            bn, bd = local << m, threes*h
                            best[band] = (bn,bd,local,h,m)
                    assert local == mass
    return best, entry, individual, inspected


def moments(bits=23):
    for n in (17,83,257):
        best, entry, *_ = moment_scan(n,width=13,pilot=5)
        xs = list(range(1,n+1))
        weights = [1]*n
        reference = Fraction(1)
        t = 0
        first = None
        while first is None or t <= first:
            t += 1
            mass = 0
            for j,x in enumerate(xs):
                weights[j] <<= x & 1
                xs[j] = shortcut(x)
                mass += weights[j]
                reference = max(reference,Fraction(mass << t, (j+1)*3**t))
            if first is None and max(xs) <= 2:
                first = t
        assert Fraction(*best[0][:2]) == reference and entry == [first]
    height = 1 << bits
    cuts = (1<<21,1<<22)
    best, entry, individual, inspected = moment_scan(height,cuts)
    for row, root, inspected_blocks in zip(best,entry,inspected):
        num,den,mass,h,m = row
        print("band winner m,H,W,R; root entry, refined blocks",m,h,mass,
              Fraction(num,den),root,inspected_blocks,flush=True)
    num,den,seed,m,o = individual
    print("individual seed,m,o; exact tilt",seed,m,o,Fraction(num,den),
          "final depth",max(entry)+1,flush=True)


def _crt_seed(bits, variant):
    """An odd starting point with a prescribed Syracuse past and a shortcut future."""
    from wave5_5d import affine_numerator

    # The spacing of short pauses varies by variant. Leave room above the
    # dyadic cylinder for an independently prescribed, invertible ternary past.
    length = 3*bits//4
    word = bytes(int((j+1) % (31+2*variant) != 0) for j in range(length))
    two = 1 << length
    start_class = -affine_numerator(word)*pow(3**sum(word),-1,two) % two
    past = tuple(1 + int((j+variant) % 7 == 0) for j in range(bits//12))
    three = 3**len(past)
    arrived = 0
    for a in past:
        arrived = (3*arrived+1)*pow(2,-a,three) % three
    x = start_class + two*((arrived-start_class)*pow(two,-1,three) % three)
    period = two*three
    low = 1 << (bits-1)
    x += ((low-x+period-1)//period)*period
    assert low <= x < 2*low
    y = x
    for a in reversed(past):
        y, rem = divmod((y << a)-1,3)
        assert rem == 0 and y > 0 and y % 2 == 1
    for a in past:
        y, rem = divmod(3*y+1,1 << a)
        assert rem == 0 and y & 1
    assert y == x
    for bit in word:
        assert bit == y % 2
        y = shortcut(y)
    return x


def _extend_tiles(bits, first_rank, alphabet):
    """Greedy least base-B lift, with one branching choice at the first tile."""
    from wave5_5c import B, M

    n = end = 0
    scale = period = 1
    depth = 0
    while True:
        inverse = pow(scale,-1,B)
        options = [((r-end)*inverse % B, c) for r, (_, c) in alphabet.items()]
        digit,c = (min(options) if depth else sorted(options)[first_rank])
        candidate = n+period*digit
        if candidate >= 1 << bits:
            assert depth and all(n+period*d >= 1 << bits for d,_ in options)
            return n,depth
        end,rem = divmod(M*(end+scale*digit)+c,B)
        assert rem == 0
        n,period,scale,depth = candidate,period*B,scale*M,depth+1


def _linked_length(n, alphabet):
    from wave5_5c import B, M

    lower = Fraction(min(c for _,c in alphabet.values()),M-B)
    upper = Fraction(max(c for _,c in alphabet.values()),M-B)
    ratio = Fraction(M,B)
    interval = n+lower,n+upper
    depth = 0
    while n%B in alphabet:
        word,c = alphabet[n%B]
        source = n
        for bit in word:
            assert int(bit) == n%2
            n = shortcut(n)
        assert B*n == M*source+c and (B*n-c)%243 == 0
        depth += 1
        window = (n+lower)/ratio**depth,(n+upper)/ratio**depth
        assert interval[0] <= window[0] <= window[1] <= interval[1]
        interval = window
        if depth > 256:
            raise RuntimeError("tile horizon exceeded")
    return depth


def _trajectory(n, limit=100000):
    """Two root phases settle the all-time tilt. Direct raw replay checks first passages."""
    floor = 1 << 71
    assert n >= floor
    x = peak = n
    m = odds = run = max_run = 0
    threes = 1
    best_threes = 1
    best_exp = best_m = best_o = max_excess = 0
    glide = first_floor = one = None
    while True:
        if (best_threes << (m+odds)) > (threes << best_exp):
            best_threes,best_exp,best_m,best_o = threes,m+odds,m,odds
        if first_floor is None and x < floor:
            first_floor = m,m+odds,x
        if glide is None and x < n:
            glide = m,m+odds
        if one is not None:
            break
        if x == 1:
            one = m,m+odds
        if m >= limit:
            raise RuntimeError(("unfinished shortcut orbit",n,m,x))
        bit = x & 1
        run = run+1 if bit else 0
        max_run = max(max_run,run)
        odds += bit
        m += 1
        max_excess = max(max_excess,2*odds-m)
        threes *= 3
        raw_next = 3*x+1 if bit else x//2
        peak = max(peak,raw_next)
        x = raw_next//2 if bit else raw_next
    assert one and first_floor and glide
    # Replay the frozen map directly, checking strict first passage and the
    # value at the crossing, independently of the accelerated clock conversion.
    x = n
    for t in range(one[1]+1):
        if t < first_floor[1]:
            assert x >= floor
        elif t == first_floor[1]:
            assert x == first_floor[2] < floor
        if t < glide[1]:
            assert x >= n
        elif t == glide[1]:
            assert x < n
        if t < one[1]:
            assert x != 1
        else:
            assert x == 1
        x = 3*x+1 if x & 1 else x//2
    assert x == 4  # the raw step immediately after the recorded first 1
    return first_floor,glide,one,best_m,best_o,max_run,max_excess,peak


def escape():
    from wave5_5c import tile_words

    alphabet = {r:(w,c) for r,w,c in tile_words()}
    records = []
    print("family bits variant seed tiles floor_short floor_raw floor_value "
          "glide_short glide_raw one_short one_raw tilt_m tilt_o max_odd_run max_2o-m "
          "raw_peak_bits floor_log2(raw_peak/seed)",flush=True)
    for bits in (128,256,512,1024):
        candidates = [("mersenne",0,(1 << bits)-1,0)]
        candidates += [("crt",v,_crt_seed(bits,v),0) for v in range(8)]
        for rank in (0,1,2,3,7,15,31,63):
            n,depth = _extend_tiles(bits,rank,alphabet)
            candidates.append(("tiles",rank,n,depth))
        assert len({n for _,_,n,_ in candidates}) == len(candidates)
        for name,v,n,depth in candidates:
            linked = _linked_length(n,alphabet)
            assert linked == depth
            floor,glide,one,m,o,run,excess,peak = _trajectory(n)
            exponent = (peak//n).bit_length()-1
            assert (n << exponent) <= peak < (n << (exponent+1))
            records.append((name,bits,v,n,linked,floor,glide,one,m,o,run,excess,peak))
            print(name,bits,v,n,linked,*floor,*glide,*one,m,o,run,excess,
                  peak.bit_length(),exponent,flush=True)
    assert len(records) == len({r[3] for r in records})
    for name in ("mersenne","crt","tiles"):
        rows = [r for r in records if r[0] == name]
        for metric,column in (("floor_raw",lambda r:r[5][1]),
                              ("glide_raw",lambda r:r[6][1]),
                              ("raw_peak/seed",lambda r:Fraction(r[12],r[3])),
                              ("tilt",lambda r:Fraction(1 << (r[8]+r[9]),3**r[8])),
                              ("tiles",lambda r:r[4])):
            champion = max(rows,key=column)
            print("winner",name,metric,"bits,variant",champion[1:3],flush=True)


def _floor_jump_table(width):
    table = []
    for r in range(1 << width):
        y,odds = r,0
        for _ in range(width):
            odds += y & 1
            y = shortcut(y)
        table.append((3**odds,y,odds))
    return table


def _first_floor(n, table, width):
    floor = 1 << 71
    mask = (1 << width)-1
    short = raw = 0
    while n >= floor:
        if short >= 100000:
            raise RuntimeError("orbit has not crossed floor in 100000 shortcut steps")
        if n >= floor << width:
            # T^i(n) >= n/2^i. The extra raw odd step increases its input,
            # so no hidden raw or shortcut phase can cross the floor.
            a,b,o = table[n & mask]
            n = a*(n >> width)+b
            short += width
            raw += width+o
        else:
            raw += 1+(n & 1)
            short += 1
            n = shortcut(n)
    return short,raw,n


def tile_tail(all_floor_rows=False):
    """All four-tile suffixes of sampled 35-tile prefixes below 2^1024."""
    import numpy as np
    from hashlib import sha256
    from wave5_5c import B, M, tile_words

    alphabet = {r:(w,c) for r,w,c in tile_words()}
    letters = list(alphabet)
    residues = np.array(letters,dtype=np.uint64)
    ends = np.array([(M*r+alphabet[r][1])//B for r in letters],dtype=np.uint64)
    modulus = B*B
    mask = np.uint64(B-1)
    mask2 = np.uint64(modulus-1)
    inv37 = np.uint64(pow(M,-37,modulus))
    keys = np.empty(len(letters)**2,dtype=np.uint64)
    # A pair has one source r1 + B*d modulo B^2. Unsigned products below
    # retain their low 54 bits exactly, even when the full product exceeds 64.
    for i,r in enumerate(letters):
        digit = (residues-ends[i])*np.uint64(pow(M,-1,B)) & mask
        keys[i*len(letters):(i+1)*len(letters)] = (r+B*digit)*inv37 & mask2
    keys.sort()
    assert (keys[1:] != keys[:-1]).all()
    keys = np.concatenate((keys,keys+np.uint64(modulus)))
    a = M**36
    lo_a = np.uint64(a%B)
    hi_a = np.uint64(a//B % modulus)
    inv_a = np.uint64(pow(a,-1,B))
    bound = np.uint64(2**25)  # 2^1024 = 2^25 B^37
    for rank in (0,1,2,3,7,15,31,63):
        start = _extend_tiles(1024,rank,alphabet)[0] % B**35
        y35 = start
        for _ in range(35):
            y35 = (M*y35+alphabet[y35%B][1])//B
        count = 0
        least = None
        deeper = []
        crossings = []
        for r in letters:
            audit = [] if r == letters[0] else None
            d1 = (r-y35)*pow(M,-35,B) % B
            s36 = start+d1*B**35
            y36 = (M*(y35+d1*M**35)+alphabet[r][1])//B
            u = np.uint64(y36%B)
            ds = (residues-u)*inv_a & mask
            # y36+a*d has residue r' and quotient q modulo B^2; the
            # low term here is at most (B-1)^2+B-1, below 2^54.
            q = np.uint64(y36//B % modulus) + hi_a*ds + ((u+lo_a*ds) >> np.uint64(27))
            wanted = ((M*q + ends)*inv37) & mask2
            left = np.searchsorted(keys,wanted)
            right = np.searchsorted(keys,wanted+bound)
            for j in np.flatnonzero(right>left):
                d2 = int(ds[j])
                s37 = s36+d2*B**36
                y37 = (M*(y36+d2*a)+alphabet[letters[j]][1])//B
                assert int(wanted[j]) == y37*int(inv37) % modulus
                for match in range(left[j],right[j]):
                    t = int(keys[match])-int(wanted[j])
                    n = s37+t*B**37
                    assert 0 <= t < 2**25 and 0 < n < 2**1024
                    x = y37+t*M**37
                    for _ in range(2):
                        x,rem = divmod(M*x+alphabet[x%B][1],B)
                        assert rem == 0
                    count += 1
                    crossings.append(n)
                    if audit is not None:
                        audit.append(n)
                    if least is None or n < least:
                        least = n
                    if x%B in alphabet:
                        deeper.append(n)
            if audit is not None:
                # Independent exact digit lifting on all last-three choices
                # after one fixed 36-prefix. B^38 already exceeds the cap.
                control = []
                inv37short = pow(M,-37,B)
                power37 = M**37
                for r2 in letters:
                    d2 = (r2-y36)*int(inv_a) % B
                    s37 = s36+d2*B**36
                    y37 = (M*(y36+d2*a)+alphabet[r2][1])//B
                    for r3 in letters:
                        t = (r3-y37%B)*inv37short % B
                        if t < 2**25:
                            y38 = (M*(y37+t*power37)+alphabet[r3][1])//B
                            if y38%B in alphabet:
                                control.append(s37+t*B**37)
                assert sorted(control) == sorted(audit)
        print("35-tile prefix rank, distinct 39, at least 40",rank,count,len(deeper),flush=True)
        table = _floor_jump_table(12)
        h = sha256()
        latest = None
        earliest = None
        assert count == len(set(crossings))
        for n in sorted(crossings):
            short,raw,value = _first_floor(n,table,12)
            row = f"{n} {short} {raw} {value}\n"
            h.update(row.encode("ascii"))
            if all_floor_rows:
                print(row,end="")
            case = (raw,short,n,value)
            latest = max(case,latest) if latest else case
            earliest = min(case,earliest) if earliest else case
        for raw,short,n,value in (earliest,latest):
            assert _trajectory(n)[0] == (short,raw,value)
        print("all 39 floor SHA256, earliest/latest (raw,short,seed,first value)",
              h.hexdigest(),earliest,latest,flush=True)
        for n in sorted({least,*deeper} - {None}):
            depth = _linked_length(n,alphabet)
            floor,glide,one,m,o,run,excess,peak = _trajectory(n)
            print("tail seed, linked, floor(short,raw,value), glide, one, tilt(m,o), "
                  "odd run, excess, raw peak bits",n,depth,floor,glide,one,(m,o),
                  run,excess,peak.bit_length(),flush=True)
        if deeper:
            return


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("moments","escape","tile_tail","barriers","kl","ghost"))
    parser.add_argument("--bits",type=int,choices=(21,22,23),default=23,
                        help="inclusive moment height is 2^bits")
    parser.add_argument("--all-floor-rows",action="store_true",
                        help="print every seed and exact first-floor row of the tile tail join")
    args = parser.parse_args()
    if args.mode == "moments":
        moments(args.bits)
    elif args.mode == "escape":
        escape()
    elif args.mode == "tile_tail":
        tile_tail(args.all_floor_rows)
    elif args.mode == "kl":
        kl_exponents()
    elif args.mode == "barriers":
        redteam_barriers()
    else:
        ghost_control()
