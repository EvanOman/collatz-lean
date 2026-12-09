#!/usr/bin/env python3
"""Exact Wave 7F two-cut gluing, quotient repair and prefix-capped sphere experiments."""

import sys

sys.dont_write_bytecode = True


def locked_crt(first, period, second, modulus):
    """Return the least simultaneous exponent and period, or None on incompatibility."""
    from math import gcd

    common = gcd(period, modulus)
    delta = second - first
    if delta % common:
        return None
    reduced = modulus // common
    multiplier = (delta // common) * pow(period // common, -1, reduced) % reduced
    joint = period * reduced
    return (first + period * multiplier) % joint, joint


def locked_arc(arc, last):
    word, _, _, budget, low, high = arc
    assert low <= last <= high
    return word[:-2] + [(word[-2][0], budget-last), (word[-1][0], last)]


def locked_chart(m):
    from wave6_6f import (tail_actual_prefix, tail_rises, tail_start_residue,
                          tail_start_residue_from_arcs, tail_twin_ramp)
    from wave5_5f import _g_log_bounds

    k = 2438425051595107335801557824
    s = 3864812267597295609689840565
    seed = {169: 38685626227676764676873471, 200: 38685626228498017459846655}[m]
    r, stride = tail_start_residue(tail_rises(m, m*k), 5)
    first_y = r + ((seed-r+stride-1)//stride+8192)*stride
    px = tail_actual_prefix(2*first_y+1, 5)
    py = tail_actual_prefix(first_y, 5)
    assert px and py
    a = tail_twin_ramp(m//2, k, s, 1, px)
    b = tail_twin_ramp(m-m//2, k, s, -1, py)
    l2, u2 = _g_log_bounds(2)
    l3, u3 = _g_log_bounds(3)
    lower, upper = s*l2-k*u3, s*u2-k*l3
    cap = 1//lower + 1
    assert 0 < lower < upper and cap == 5296673413428764729312537490
    assert 3*(1-(m//2)*upper) > 2 and 2*(1-(m-m//2)*upper) > 1
    assert (1-m*upper)//(3*m*upper) > 1 << 71
    return a, b, tail_start_residue_from_arcs(px), tail_start_residue_from_arcs(py), first_y, cap


def locked_arc_classes(a, b, modulus=385):
    """Solve BOTH transfer equations before lifting. Rows are (ha,hb,x,y) residues."""
    from wave5_5f import _g_arc

    order = 1
    while pow(2, order, modulus) != 1:
        order += 1

    def rows(arc):
        word = arc[0]
        pa, pb, pc = _g_arc(word[:-2], modulus)
        low = arc[4]
        result = []
        for h in range(order):
            last = low + (h-low) % order
            ta, tb, tc = _g_arc(locked_arc(arc, last)[-2:], modulus)
            result.append((ta*pa % modulus, tb*pb % modulus, (ta*pc+pb*tc) % modulus))
        return result

    rows_a, rows_b = rows(a), rows(b)
    for ha, (aa, ba, ca) in enumerate(rows_a):
        inv = pow(ba, -1, modulus)
        for hb, (ab, bb, cb) in enumerate(rows_b):
            for x in range(modulus):
                y = (aa*x+ca)*inv % modulus
                if (bb*x-ab*y-cb) % modulus == 0:
                    yield order, ha, hb, x, y


def locked_digit_table(digits):
    """Seven ternary digits per lookup for H = h+60z. All arithmetic is integral."""
    modulus = 3**digits
    j, span = 2, 9
    rows = []
    while j < digits:
        step = 60*3**(j-2)
        size = 3**min(7, digits-j)
        limit = span*size
        generator = pow(2, step, modulus)
        inverse = pow(generator, -1, limit)
        digits_by_residue = [None]*size
        powers = []
        inv_power = power = 1
        for d in range(size):
            key = ((1-inv_power) % limit)//span
            assert digits_by_residue[key] is None
            digits_by_residue[key] = d
            powers.append(power)
            inv_power = inv_power*inverse % limit
            power = power*generator % modulus
        rows.append((span, size, step, digits_by_residue, powers))
        span = limit
        j += 7
    return modulus, rows


def locked_find(arc, target_residue, dyadic, h, lower, upper, slot_cap, table):
    """Lift solely within the joint mod-385 arc branch and the allowable fall interval."""
    low, high = arc[4:]
    start_h = low + (h-low) % 60
    # Since gcd(60, ord_9(2))=6, the target modulo 9 fixes compatibility.
    residue9 = -pow(2, -h, 9) % 9
    residue, stride = locked_crt(*dyadic, target_residue, 385)
    residue, stride = locked_crt(residue, stride, residue9, 9)
    first = lower + (residue-lower) % stride
    modulus, rows = table
    first_power = pow(2, start_h, modulus)
    scanned = 0
    # At each level, all admissible completions are the current exponent
    # plus a NONNEGATIVE multiple of the new period (start_h is least).
    for x in range(first, min(upper, first+slot_cap*stride), stride):
        scanned += 1
        power = first_power*x % modulus
        last = start_h
        for span, size, step, lookup, powers in rows:
            digit = lookup[((power+1)//span) % size]
            last += step*digit
            if last > high:
                break
            power = power*powers[digit] % modulus
            if step*size > high-low:
                if power == modulus-1:
                    assert pow(2, last, modulus)*x % modulus == modulus-1
                    return scanned, (x, last)
                break
    return scanned, None


def tails_run():
    """Find joint high-floor two-cut witnesses on both Wave 6F twin ramps."""
    from math import gcd
    from wave5_5f import _g_arc
    from wave6_6f import tail_depth, tail_raw_floor

    digits = 70
    table = locked_digit_table(digits)
    period = 2*3**(digits-1)
    assert gcd(period, 4) == 2 and gcd(period, 60) == 6
    assert locked_crt(1, period, 0, 4) is None
    results = []
    for m in (169, 200):
        a, b, x_dyadic, y_dyadic, first_y, cap = locked_chart(m)
        # On the old correlated slice, both targets are 2 mod 3 whenever
        # both are units. Hence the two incoming exponents must both be even.
        old_slice = {}
        for mod in (5, 35, 385):
            count = compatible = 0
            for _, ha, hb, x, y in locked_arc_classes(a, b, mod):
                if (x-2*y-1) % mod == 0:
                    count += 1
                    compatible += ha % 2 == hb % 2 == 0
            old_slice[mod] = count, compatible
        assert tuple(old_slice.values()) == (
            ((4, 0), (12, 0), (24, 0)) if m == 169 else ((0, 0),)*3)
        y_slots = x_slots = 0
        for branch, (order, ha, hb, rx, ry) in enumerate(locked_arc_classes(a, b, 385), 1):
            assert order == 60
            cy, hit_y = locked_find(a, ry, y_dyadic, ha, first_y, cap, 1200000, table)
            y_slots += cy
            if hit_y is None:
                continue
            y, la = hit_y
            cx, hit_x = locked_find(b, rx, x_dyadic, hb, 2*y, 3*y, 2400000, table)
            x_slots += cx
            if hit_x is None:
                continue
            x, lb = hit_x
            # Immediately replay both unique bounded integers to the first crossing.
            floor_x, floor_y = tail_raw_floor(x), tail_raw_floor(y)
            assert floor_x is not None and floor_y is not None
            assert 1 << 71 <= y < x < 3*y < 3*cap
            dx, dy = tail_depth(x, lb), tail_depth(y, la)
            assert min(dx, dy) >= digits and max(dx, dy) < 86
            assert min(x_dyadic[1], y_dyadic[1])*3**digits > 3*cap
            for arc, last, h, src, dst in ((a, la, ha, x, y), (b, lb, hb, y, x)):
                assert locked_crt(last % period, period, h, order)[0] == last
                word = locked_arc(arc, last)
                assert sum(r for r, f in word) == arc[1] and sum(r+f for r, f in word) == arc[2]
                rise = fall = 0
                for rr, ff in word:
                    assert 7*rise >= 12*fall and min(rr, ff) > 0
                    rise += rr
                    fall += ff
                for mod in (5, 35, 385):
                    aa, bb, cc = _g_arc(word, mod)
                    assert (bb*dst-aa*src-cc) % mod == 0
            results.append(dict(m=m, modulus=385, old_slice=old_slice, exponent_classes=(ha,hb),
                                anchor_classes=(rx,ry), branches=branch, y_slots=y_slots,
                                x_slots=x_slots, x=x, y=y, depths=(dx,dy),
                                tails=((a[3]-la,la),(b[3]-lb,lb)),
                                first_below=(floor_x,floor_y)))
            break
        else:
            raise ArithmeticError("No common lock found in the specified windows.")
    return results


def sphere_window_masks(base, weights, modulus, lower, upper):
    """All binary masks in a closed modular interval, with cyclic carries."""
    from bisect import bisect_left, bisect_right

    assert 0 <= lower <= upper < modulus
    mid = len(weights) // 2

    def half_sums(ws):
        sums = [0]
        for w in ws:
            sums.extend([(v + w) % modulus for v in sums])
        return sums

    right = sorted((v, m) for m, v in enumerate(half_sums(weights[mid:])))
    keys = [v for v, _ in right]
    hits = []
    for m, value in enumerate(half_sums(weights[:mid])):
        offset = (base + value) % modulus
        for carry in (0, modulus):
            low = bisect_left(keys, carry + lower - offset)
            high = bisect_right(keys, carry + upper - offset)
            for residue, mask in right[low:high]:
                r = offset + residue - carry
                assert lower <= r <= upper
                hits.append((m | (mask << mid), r))
    return sorted(hits)


def sphere_modular_join(weights, target, modulus):
    """Independently enumerate the conditional knapsack by two binary half sums."""
    def half(ws):
        sums = [0]
        for w in ws:
            sums += [(v+w) % modulus for v in sums]
        return sums

    split = len(weights)//2
    right = {}
    for mask, residue in enumerate(half(weights[split:])):
        right.setdefault(residue, []).append(mask)
    return sorted(low | (high << split)
                  for low, residue in enumerate(half(weights[:split]))
                  for high in right.get((target-residue) % modulus, ()))


def sphere_prefix_residue(odd_positions, edits, length):
    """Independent affine scan of the actual prefix, including its two endpoints."""
    from wave5_5e import scan_join
    mod = 1 << length
    prefix = {p + int(j in edits) for j, p in enumerate(odd_positions)}
    assert all(p < length for p in prefix) and len(prefix) == len(odd_positions)
    a, b, c = 1, 1, 0
    for i in range(length):
        a, b, c = scan_join((a, b, c), (2, 3, 1) if i in prefix else (2, 1, 0), mod)
    assert a == 0
    return -c * pow(b, -1, mod) % mod, prefix


def sphere_prefix_replay(x, bits, length, floor):
    """Check every ordinary tick in the fixed prefix before launching the search."""
    start, ticks = x, 0
    for i in range(length):
        assert (i in bits) == bool(x & 1)
        if x & 1:
            x = 3*x + 1
            ticks += 1
            if x < floor:
                return None
            if x == start:
                raise RuntimeError(("exact floor-checked integer return", start, ticks))
        x //= 2
        ticks += 1
        if x < floor:
            return None
        if x == start:
            raise RuntimeError(("exact floor-checked integer return", start, ticks))
    return ticks, x


def sphere_continue(x, ticks, state, floor):
    """Continue independently of the proposed suffix. Stop at the first crossing."""
    while state >= floor:
        if state == x:
            raise RuntimeError(("exact integer return after floor-checked raw replay", x, ticks))
        state = 3*state + 1 if state & 1 else state // 2
        ticks += 1
    return ticks, state


def sphere_sparse_prefix(choices, weights, start, q, low, high, left_size):
    """Join a sparse left subset to six moves among the remaining 29 choices."""
    from bisect import bisect_left, bisect_right
    from itertools import combinations
    assert len(choices) == len(weights) == 57
    right = sorted((sum(weights[i] for i in ids) % q, ids)
                   for ids in combinations(range(28,57),6))
    keys = [v for v,_ in right]
    found = []
    for left in combinations(range(28),left_size):
        offset = (start + sum(weights[i] for i in left)) % q
        for carry in (0,q):
            a = bisect_left(keys, carry+low-offset)
            b = bisect_right(keys, carry+high-offset)
            for v,ids in right[a:b]:
                found.append(([choices[i] for i in left+ids], offset+v-carry))
    return sorted(found)


def sphere_cut_bounds(k0, blocks, bins, max_moves, lo, hi):
    """Enclose the rational value at this origin for the whole sparse family."""
    from math import isqrt
    assert bins > 1 and bins & (bins-1) == 0
    scale = 1 << 16
    roots = []
    for j in range(bins+1):
        root = 1 << (16*bins-j)
        for _ in range(bins.bit_length()-1):
            root = isqrt(root)
        assert root**bins << j <= scale**bins < (root+1)**bins << j
        roots.append(root)
    cuts = [(i*k0+bins-1)//bins for i in range(bins+1)]
    counts = [blocks*(b-a) for a,b in zip(cuts,cuts[1:])]
    lower = sum(c*v for c,v in zip(counts,roots[1:],strict=True))
    upper = sum(c*(v+1) for c,v in zip(counts,roots[:-1],strict=True)) + max_moves*scale
    return lower*(1-hi)//(scale*3*hi), upper//(scale*3*lo*(1-hi))


def sphere_run():
    from math import gcd, prod
    from random import Random
    from wave5_5e import scan_christoffel
    from wave5_5f import _g_log_bounds, _is_prime_trial
    from wave6_6f import sphere_decode

    k0, s0 = 2438425051595107335801557824, 3864812267597295609689840565
    blocks = 60
    k, s = blocks*k0, blocks*s0
    l2, u2 = _g_log_bounds(2)
    l3, u3 = _g_log_bounds(3)
    lo, hi = s*l2 - k*u3, s*u2 - k*l3
    assert 0 < lo < hi < 1 and gcd(k0, s0) == 1
    cap = (2*k*(1+lo)) // (3*lo)
    floor = 1 << 71
    all_odd_floor = k*(1-hi) // (12*hi)
    assert all_odd_floor >= floor
    n = cap.bit_length() + 32
    q = 1 << n
    p = lambda j: j*s//k
    positions = [p(j) for j in range(n) if p(j) < n]

    # Each edit stays in the prefix and preserves its odd count.
    inside = []
    for j in range(1, len(positions)):
        if p(j)+1 < n and p(j+1)-p(j) == 2 and (not inside or j > inside[-1]+1):
            inside.append(j)
    assert len(inside) == 57
    r0, _ = sphere_prefix_residue(positions, set(), n)
    dyadic_w = {j: -pow(3, -j-1, q)*(1 << p(j)) % q for j in inside}
    first36 = inside[:36]
    chart_hits = sphere_window_masks(r0, [dyadic_w[j] for j in first36], q, floor, cap)
    # Exercise circular interval endpoints, repeated half sums and signed weights.
    for low, high in ((0, 0), (1, 15), (3, 7), (0, 15)):
        ws = [-1, 16, 2, 7, 6]
        assert sphere_window_masks(12, ws, 16, low, high) == [
            (m, r) for m in range(32)
            if low <= (r := (12 + sum(w for i,w in enumerate(ws) if m>>i&1)) % 16) <= high]
    assert len(chart_hits) == 15
    coarse = sphere_cut_bounds(k0, blocks, 16, 44, lo, hi)
    fine = sphere_cut_bounds(k0, blocks, 256, 44, lo, hi)
    # The complete grid of fractional parts gives a geometric sum between
    # K/(2 ln 2) and K/(2 ln 2)+blocks/2. Each displacement adds at most one
    # before the common exp(hi) upper factor is applied.
    sharp_lo = k*(1-hi) // (6*u2*hi)
    sharp_hi = (k/(2*l2) + blocks//2 + 44) // (3*lo*(1-hi))
    assert blocks % 2 == 0 and fine[0] <= sharp_lo <= sharp_hi <= fine[1]
    # Subtract the lower endpoint before reducing, handling cyclic intervals.
    # Later shifts have zero dyadic weight. These counts cover all choices
    # among 57 prefix switches, with at most 44 moves in the complete word.
    short_counts = []
    for depth in (130, 135):
        mod = 1 << depth
        local = [j for j in inside if p(j) < depth]
        bounded = sphere_window_masks(r0-sharp_lo, [dyadic_w[j] for j in local], mod,
                                      0, sharp_hi-sharp_lo)
        short_counts.append((depth,len(local),len(bounded)))
    assert short_counts == [(130,35,2), (135,36,0)]
    sparse_hits = sphere_sparse_prefix(inside, list(dyadic_w.values()), r0, q, cap//4, cap//2, 5)
    fine_search = sphere_sparse_prefix(inside, list(dyadic_w.values()), r0, q, *coarse, 6)
    assert len(sparse_hits) == len(fine_search) == 2
    sparse_hits += fine_search
    for seed, sparse_start in sparse_hits:
        assert 2*all_odd_floor < sparse_start
        assert sphere_prefix_residue(positions, set(seed), n)[0] == sparse_start
    print("sphere 215-bit prefix", dict(bits=n, cap=cap, all_odd_floor=all_odd_floor,
          switches=first36, interval_masks=len(chart_hits), sparse_hits=sparse_hits,
          cut_bounds16=coarse, cut_bounds256=fine, geometric_bounds=(sharp_lo,sharp_hi),
          projected_counts=short_counts), flush=True)

    # Blind controls use period-12/20 moves at two indices beyond the prefix.
    j12 = next(j for j in range(n, 2*n) if p(j+1)-p(j) == 2)
    j20 = next(j for j in range(j12+3, 2*n) if p(j+1)-p(j) == 2)
    structured = [j12+h*k0 for h in range(0, blocks, 12)]
    structured += [j20+h*k0 for h in range(0, blocks, 20)]

    rows = []
    for seed in [None, *(moves for moves,_ in sparse_hits)]:
        targeted = seed is not None
        for t in (40, 44):
            primes = [31, 991, 1381, 1741, 24121, 71881] + ([155251] if t == 44 else [])
            M = prod(primes)
            assert all(_is_prime_trial(v) for v in primes)
            assert pow(2,s,M) == pow(3,k,M)
            for v in primes:
                ratio = pow(2,s0,v)*pow(3,-k0,v) % v
                assert pow(ratio,60,v) == 1 and all(pow(ratio,h,v) != 1 for h in (12,20))
            def weight(j):
                return pow(2,p(j),M)*pow(3,k-1-j,M) % M

            # The targeted chart also starts at the UNEDITED mechanical word.
            # All moves are independent. Periodic copies supply a known subset
            # solution, but the sphere still enumerates the entire affine slice.
            if targeted:
                # Twelve chosen moves need 38 places including their remote
                # copies. Reserve at least one other remote switch at norm 41.
                extra = 3 if len(seed) == 11 else 1
                pre = sorted(seed + [j for j in inside if j not in seed][:extra])
                remote = [j+h*k0 for i,j in enumerate(seed)
                          for h in range(12 if i == 0 else 20, blocks, 12 if i == 0 else 20)]
                hits = sphere_window_masks(r0, [dyadic_w[j] for j in pre], q, floor, cap)
            else:
                pre = first36
                remote = structured[:t-len(pre)]
                hits = chart_hits
            candidates = []
            for mask,x in hits:
                edits = {j for i,j in enumerate(pre) if mask>>i&1}
                checked, bits = sphere_prefix_residue(positions, edits, n)
                assert checked == x
                path = sphere_prefix_replay(x, bits, n, floor)
                if path is not None:
                    candidates.append((mask,x,path))
            rng = Random(k+s+t)
            while len(pre)+len(remote) < t:
                j = rng.randrange(k0, k-1)
                if p(j+1)-p(j) == 2 and all(abs(j-i)>1 for i in (pre + remote)):
                    remote.append(j)
            switch = pre + remote
            available = sorted(switch)
            assert len(switch) == len(set(switch)) == t
            assert all(p(j+1)-p(j) == 2 for j in available)
            assert all(b-a > 1 for a,b in zip(available, available[1:]))
            assert s-k-len(available) >= 92
            base = scan_christoffel(k, s-k, M)[2]
            w = list(map(weight,switch))
            leaves = []
            all_nodes = all_swaps = 0
            for mask,x,_ in candidates:
                adjusted = base + sum(w[i] for i in range(len(pre)) if mask>>i&1)
                found, nodes, swaps = sphere_decode(w[len(pre):], -adjusted, M)
                assert found == sphere_modular_join(w[len(pre):], -adjusted, M)
                all_nodes += nodes
                all_swaps += swaps
                for suffix in found:
                    full_mask = mask | (suffix << len(pre))
                    edits = {j for i,j in enumerate(switch) if full_mask>>i&1}
                    assert (base + sum(map(weight,edits))) % M == 0
                    assert 1 + sum((2*((full_mask>>i)&1)-1)**2 for i in range(t)) == t+1
                    # A period must span whole base blocks since the reduced
                    # density is k0/s0. Test the actual, fully restored word.
                    period = next(h for h in range(1,blocks+1) if blocks%h == 0 and
                                  all((j+h*k0)%k in edits for j in edits))
                    assert sphere_prefix_residue(positions,edits,n)[0] == x
                    # Find the first prescribed shortcut parity that the integer
                    # does not follow. Check every raw intermediate state too.
                    shell = {p(j) + int(j in edits) for j in range(2*n)}
                    value = x
                    for correct in range(2*n):
                        if bool(value & 1) != (correct in shell):
                            break
                        if value & 1:
                            value = 3*value+1
                            assert value >= floor
                        value //= 2
                        assert value >= floor
                    else:
                        raise AssertionError("extend the checked suffix")
                    leaves.append((hex(full_mask), period, x, correct))
            if targeted:
                assert len(leaves) == 1 and leaves[0][1] == 60
                assert all(x < fine[0] or fine[1] < x for _,_,x,_ in leaves)
            else:
                assert not leaves
            # Only the fixed-prefix ticks have been visited above. Now finish
            # all bounded integer replays, including those with no modular hit.
            crossings = [(hex(m),x,*sphere_continue(x,*path,floor)) for m,x,path in candidates]
            assert all(x < fine[0] or x > fine[1] for _,x,_ in candidates)
            row = dict(seed=seed,norm=t+1,modulus=M,modulus_bits=M.bit_length(),
                       prefix_switches=len(pre),interval_masks=len(hits),floor_pass=len(candidates),
                       nodes=all_nodes,lll_swaps=all_swaps,masks=leaves,first_below=crossings)
            rows.append(row)
            print("prefix-capped affine sphere", row, flush=True)
    return rows


def repair_polynomials():
    """Factor the actual two independent chronological weights symbolically."""
    from wave6_6f import repair_divmod, repair_mul

    def exact_quotient(f, g):
        q, r = repair_divmod(f, g)
        assert not r and all(x.denominator == 1 for x in q)
        return list(map(int, q))

    den = [-1] + [0]*99 + [1]
    phi = [int(i % 5 == 0) for i in range(21)]
    reduced = repair_mul(repair_mul([-1, 1], [1, 0, 1]), phi)
    factor = exact_quotient(den, reduced)
    even = [1 + int(i % 4 in (1, 2)) for i in range(100)]
    odd = [1 + int(i % 25 in (0, 1, 2, 3, 19)) for i in range(100)]
    eq, oq = exact_quotient(even, factor), exact_quotient(odd, factor)
    short = exact_quotient(odd[:25], [1]*5)
    assert eq == repair_mul(phi, [1, 1, 1])
    assert oq == repair_mul([1, 0, 1], short)
    assert len(factor)-1 == 77 and len(reduced)-1 == 23
    return factor, reduced, eq, oq


def old_scalar_valuation(p, k, s):
    """v_p of the Wave 6 scalar gcd, for a supplied prime p and 0 < k < s."""
    if p < 2 or not 0 < k < s:
        raise ValueError("expected a prime and exponents 0 < k < s")
    if p == 2:
        return 0
    # On common divisors, a = 3^k may be replaced by 2^k.  The
    # factor 2^(46k) is a unit at every odd prime power.
    modulus, exponent = p, 0
    while pow(3, k, modulus) == pow(2, k, modulus):
        x = pow(2, s-k, modulus)
        reduced = ((x*x-1)*(pow(x,4,modulus)+1) *
                   sum(pow(x,10*j,modulus) for j in range(5))) % modulus
        if reduced:
            break
        modulus *= p
        exponent += 1
    return exponent


def scalar_order_classes(k, s, moduli, limit):
    """Exclude primes <= limit on the remaining necessary p = 1 mod m classes."""
    from math import isqrt

    small = [p for p in range(3,3000,2)
             if all(p % j for j in range(3,isqrt(p)+1,2))]
    counts = []
    for m in moduli:
        last = (limit-1)//m
        keep = bytearray([1])*(last+1)
        keep[0] = 0
        for prime in small:
            if m % prime:
                first = -pow(m,-1,prime) % prime
                if first <= last:
                    keep[first::prime] = bytes(1+(last-first)//prime)
        tested = 0
        for i,possible in enumerate(keep):
            if possible:
                p = 1+i*m
                tested += 1
                # Surviving composite moduli are harmless. Every prime in the
                # progression survives the small sieve since p > 3000.
                if pow(3,k,p) == pow(2,k,p):
                    x = pow(2,s-k,p)
                    den = ((x*x-1)*(pow(x,4,p)+1)*sum(pow(x,10*j,p) for j in range(5))) % p
                    assert den != 0
        counts.append((last,tested))
    return counts


def repair_scalar(k, s):
    """Certified order reductions for the old giant scalar gcd."""
    from math import gcd, isqrt, prod

    sp = 230844346334712457337479
    kp = (101793016187, 8704483351301)
    assert k == 2752 * prod(kp) and s-k == 6179 * sp
    assert 2752 == 64*43 and 6179 == 37*167
    # Lucas certificates with complete p-1 factorizations.
    cert = [(kp[0], 2, [2, 97, 524706269]),
            (kp[1], 2, [2, 2, 5, 5, 11, 19, 103, 4043519]),
            (sp, 6, [2, 3, 199, 571, 188323, 897319, 2003681])]
    for p, g, factors in cert:
        assert p-1 == prod(factors) and pow(g, p-1, p) == 1
        for f in set(factors):
            assert f >= 2 and all(f % d for d in range(2, isqrt(f)+1))
            assert gcd(pow(g, (p-1)//f, p)-1, p) == 1

    # Modulo c, the homogeneous A(a,b) is the unit 2^(46*k)
    # times A(1,2^(s-k)). Restrict (3/2)-order first.
    lower = 3**2752-2**2752
    r = pow(2, s-k, lower)
    reduced = ((r*r-1)*(pow(r,4,lower)+1) *
               sum(pow(r,10*i,lower) for i in range(5))) % lower
    assert gcd(lower, reduced) == 17
    assert (pow(3,k,289)-pow(2,k,289)) % 289 != 0

    # If sp does not divide ord_p(2), this order divides 8*6179 or
    # 50*6179. The factors of A divide (x^8-1)(x^50-1).
    small_order_gcds = []
    for degree in (8, 50):
        n = degree*6179
        modulus = (1 << n)-1
        # This repunit is a cyclic binary ring. For squaring, fold at n
        # bits to avoid long general divisions. Multiplication by 3 is linear.
        rem = 1
        for bit in bin(k)[2:]:
            sq = rem*rem
            rem = (sq & modulus) + (sq >> n)
            if rem >= modulus:
                rem -= modulus
            if bit == '1':
                rem = 3*rem
                rem = (rem & modulus)+(rem >> n)
                if rem >= modulus:
                    rem -= modulus
        small_order_gcds.append(gcd(rem-(1 << (k % n)), modulus))
    assert small_order_gcds == [85, 1]
    assert old_scalar_valuation(17,k,s) == 1
    for kc, sc in [(3,5), (41,65), (64,100)]:
        x = 1 << (sc-kc)
        old = gcd(3**kc-2**kc,(x*x-1)*(x**4+1)*sum(x**(10*j) for j in range(5)))
        for p in (2,3,5,7,11,17,41,151):
            v = old_scalar_valuation(p,kc,sc)
            assert old % p**v == 0 and old % p**(v+1) != 0
    limit = 10**41
    counts = scalar_order_classes(k,s,[2*sp*p for p in kp],limit)
    return dict(known_scalar_prime_powers={17: 1}, restricted_gcds=[17, 85, 1],
                algebraic_prime_lower_bound=2*sp*min(kp)+1,
                residual_prime_exclusion_limit=limit, progression_counts=counts)


def repair_displacement(k, s):
    """Select the least height shift 0..7 meeting all five residual primes."""
    from math import gcd, lcm

    p = 329009
    step = lcm(3850, 12250, 16)
    q0 = k % step
    # ratio (3/2) has these exact orders: certify every prime quotient.
    for prime, order, divisors in [(11551, 3850, (2,5,7,11)),
                                   (12251, 12250, (2,5,7)), (17,16,(2,))]:
        v = 3*pow(2,-1,prime) % prime
        assert pow(v,order,prime) == 1
        assert all(pow(v,order//d,prime) != 1 for d in divisors)
    assert q0 == 825824 and k % 16 == 0
    a, b, d = pow(3,k,p), pow(2,s,p), pow(2,k,p)
    inv = 2*pow(3,-1,p) % p
    ratio, ratio_step = pow(inv,q0,p), pow(inv,step,p)
    x, xstep = pow(3,k-q0,p), pow(3,-step,p)
    y, ystep = pow(2,k-q0,p), pow(2,-step,p)
    hits = []
    for j in range((p-1)//gcd(step,p-1)):
        u = (a*a-a*d*ratio) % p
        v = b*(x-y) % p
        for h in range(8):
            if (150*u+120*(1<<h)*v) % p == 0:
                hits.append((h,q0+j*step))
        ratio, x, y = ratio*ratio_step % p, x*xstep % p, y*ystep % p
    h, q = min(hits)
    return q, h


def repair_run():
    from math import isqrt, prod
    from wave5_5f import _g_arc, _g_least_period, _g_log_bounds
    from wave6_6f import repair_hom, repair_quotients

    k = 2438425051595107335801557824
    s = 3864812267597295609689840565
    q, h = repair_displacement(k, s)
    assert (q, h) == (9709293824, 7)
    factor, reduced, eq, oq = repair_polynomials()

    def displacement(i):
        return h*(i % 2) + int(i % 8 in (2, 4) or i % 50 in (1, 3, 5, 7, 39))

    def circuits(k0, s0, q0):
        word = []
        for i in range(200):
            rise = k0 + q0*(1 if i%2 == 0 else -1)
            steps = s0+displacement(i+1)-displacement(i)
            assert 0 < rise < steps
            word.append((rise, steps-rise))
        assert sum(r for r, _ in word) == 200*k0
        assert sum(r+f for r, f in word) == 200*s0
        assert _g_least_period(word) == 200
        return word

    word = circuits(k, s, q)
    # N >= 3^(200*k-1) at every odd rotation. Apply the geometric
    # exponential bound exp(z) < 1/(1-z) to the total positive log gap.
    l2, u2 = _g_log_bounds(2)
    l3, u3 = _g_log_bounds(3)
    u = 200*(s*u2-k*l3)
    assert 0 < s*l2-k*u3 and 0 < u < 1
    floor = (1-u)/(3*u)
    assert floor > 2**82

    # Independently materialize both chronological integers in small
    # unequal-rise examples and compare with the factored formulas.
    for kc, sc, qc in [(7, 20, 1), (19, 42, 3)]:
        small = circuits(kc, sc, qc)
        ac, bc = 3**kc, 2**sc
        X, Y = ac**2, bc**2
        U = 3**(kc-qc)*(3**(kc+qc)-2**(kc+qc))
        V = (1<<h)*bc*(3**(kc-qc)-2**(kc-qc))
        def hom(poly):
            return sum(c*X**(len(poly)-1-j)*Y**j for j,c in enumerate(poly))
        alpha, beta, offset = _g_arc(small)
        assert beta-alpha == hom(factor)*hom(reduced)
        assert offset == hom(factor)*(U*hom(eq)+V*hom(oq))

    cap = 50_000_000
    sieve = bytearray([1])*(cap+1)
    for j in range(2,isqrt(cap)+1):
        if sieve[j]:
            sieve[j*j::j] = bytes((cap-j*j)//j+1)
    rows = []
    for p in range(5,cap+1,2):
        if not sieve[p]:
            continue
        ratio = pow(2,s % (p-1),p)*pow(3,(-k) % (p-1),p) % p
        if pow(ratio,8,p) != 1 and pow(ratio,50,p) != 1:
            continue
        # Check Q from 6F and both factored and chronological forms, modulo p².
        m = p*p
        a, b = pow(3,k,m), pow(2,s,m)
        X, Y = a*a % m, b*b % m
        U = pow(3,k-q,m)*(pow(3,k+q,m)-pow(2,k+q,m)) % m
        V = (1<<h)*b*(pow(3,k-q,m)-pow(2,k-q,m)) % m
        def hom(poly):
            return repair_hom(poly, X, Y, m)
        den, num = hom(reduced), (U*hom(eq)+V*hom(oq)) % m
        old, _ = repair_quotients(k,s,m,(2,4),(1,3,5,7,39))
        assert old % p == 0 and old != 0
        alpha, beta, offset = _g_arc(word,m)
        assert (beta-alpha-hom(factor)*den) % m == 0
        assert (offset-hom(factor)*num) % m == 0
        assert den % p or (num % p == 0 and den != 0 and num != 0)
        rows.append((p,den,num))
    assert [p for p,_,_ in rows] == [
        5,11,17,41,151,389,881,11551,12251,329009,1662041,8054951]
    primes = [p for p,d,_ in rows if d % p == 0]
    assert primes == [17,151,11551,12251,329009]
    assert prod(primes) == 119515648016030003
    result = dict(shift_rise=q,shift_length=h,strict_odd_floor=int(floor),
                  cap=cap,quotient_rows_mod_prime_squared=rows,
                  quotient_prime_product=prod(primes),scalar=repair_scalar(k,s))
    print("unequal-rise quotient",result,flush=True)
    return result


def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("attack", nargs="?", choices=("all", "tails", "repair", "sphere"),
                        default="all")
    attack = parser.parse_args().attack
    if attack in ("all", "tails"):
        for row in tails_run():
            print("locked twin ramps", row, flush=True)
    if attack in ("all", "repair"):
        repair_run()
    if attack in ("all", "sphere"):
        sphere_run()


if __name__ == "__main__":
    main()
