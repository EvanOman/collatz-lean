#!/usr/bin/env python3
"""Exact Wave 4C linked-window and rewrite experiments."""

from fractions import Fraction


def tile_dictionary():
    from wave2_2d import _greedy_alphabet
    from wave3_3c import tile_offset

    tiles = {r: tile_offset(w) for group in _greedy_alphabet() for r, w in group}
    assert len(tiles) == 2089
    return tiles


def linked_tiles(depth=16):
    """Exact cylinder propagation on a deep positive lift, and counts per full period."""
    tiles = tile_dictionary()
    B, M = 2**27, 3**18
    slope = Fraction(M, B)
    a, b = Fraction(min(tiles.values()), M-B), Fraction(max(tiles.values()), M-B)
    assert 16 < a < b < 59
    assert all((M*r+c) % B == 0 for r, c in tiles.items())
    residues = sorted(tiles)
    gaps = [(s-r) % B for r, s in zip(residues, residues[1:]+residues[:1])]
    assert min(gaps) == 64 and b-a < min(gaps)
    # Lift a deterministic mixed word one radix-B digit at a time.
    seed = endpoint = 0
    for j in range(depth):
        r = residues[(101*j+13) % len(residues)]
        digit = ((r-endpoint)*pow(M**j, -1, B)) % B
        seed += B**j*digit
        endpoint += M**j*digit
        assert endpoint % B == r
        endpoint = (M*endpoint+tiles[r])//B
    x = seed
    lo, hi = x+a, x+b
    print("tile depth,periodic source residues,contracted width (exact)")
    for j in range(1, depth+1):
        c = tiles[x % B]
        # The whole current window maps across every legal successor window.
        # Enumerate integer centers whose next window intersects its image.
        low_y, high_y = slope*(x+a)-b, slope*(x+b)-a
        candidates = [y for y in range(-(-low_y.numerator//low_y.denominator),
                                        high_y.numerator//high_y.denominator+1)
                      if (B*y-c) % 243 == 0]
        assert candidates == [(M*x+c)//B]
        x = candidates[0]
        next_lo, next_hi = (x+a)/slope**j, (x+b)/slope**j
        assert lo <= next_lo <= next_hi <= hi
        lo, hi = next_lo, next_hi
        assert hi-lo == (b-a)/slope**j
        print(j, len(tiles)**j, hi-lo)
    assert x == endpoint
    print("deep lift", seed, "terminal integer", endpoint)


def _indexed_tile_join(u, s, left, left_phase, right_phase, width, r, ep, bucket_bits):
    """Count tile five and return tile-six hits via a full 54-bit endpoint phase."""
    import numpy as np
    from numba import njit

    B, M = 2**27, 3**18
    modulus, mask = B**2, B-1
    low_mask = (1 << bucket_bits)-1
    keys = np.concatenate((u, u+modulus))
    phases = np.concatenate((right_phase, (right_phase+pow(M, 4, modulus)) & (modulus-1)))
    buckets = phases & low_mask
    # The input is sorted by key, so the stable sort sorts each bucket by key.
    order = np.argsort(buckets, kind="stable")
    keys, phases = keys[order], phases[order]
    offsets = np.concatenate(([0], np.bincount(buckets, minlength=low_mask+1).cumsum()))
    del order, buckets
    suffixes = np.unique(r & low_mask)
    present_low = np.zeros(65536, dtype=np.bool_)
    present_low[r & 65535] = True
    # Each legal source is 8 mod 16. Store its endpoint modulo B.
    base = np.full(B >> 4, -1, dtype=np.int32)
    base[r >> 4] = ep & mask

    @njit
    def scan(s, left, lphase, keys, phases, offsets, suffixes, present_low, base):
        first, stop = offsets[:-1].copy(), offsets[:-1].copy()
        five = 0
        best_k, best_r = modulus, modulus
        six = []
        for i in range(len(s)):
            start = s[i]
            for suffix in suffixes:
                bucket = (suffix-lphase[i]) & low_mask
                limit = offsets[bucket+1]
                a, b = first[bucket], stop[bucket]
                while a < limit and keys[a] < start:
                    a += 1
                b = max(b, a)
                while b < limit and keys[b] < start+width:
                    b += 1
                first[bucket], stop[bucket] = a, b
                for j in range(a, b):
                    state = (lphase[i]+phases[j]) & (modulus-1)
                    r5 = state & mask
                    if not present_low[r5 & 65535]:
                        continue
                    x5 = base[r5 >> 4]
                    if x5 < 0:
                        continue
                    five += 1
                    k = keys[j]-start
                    if k < best_k or (k == best_k and left[i] < best_r):
                        best_k, best_r = k, left[i]
                    r6 = (x5+M*(state >> 27)) & mask
                    if (r6 & 15) == 8 and base[r6 >> 4] >= 0:
                        six.append((k, left[i]))
        return five, best_k, best_r, six

    five, k, best, six = scan(s, left, left_phase, keys, phases, offsets, suffixes, present_low, base)
    return five, int(k)*modulus+int(best), (int(t)*modulus+int(n) for t, n in six)


def tile_height_sieve(bits=100, depth=16, bucket_bits=None, *, tiles=None):
    """Exact two-plus-two join with a fifth-tile residue filter. Requires NumPy and Numba.

    Right pairs with baseline residue r have key u = M^(-2)*r mod B^2.
    Left pairs with endpoint e have key s = M^(-2)*e mod B^2. Lift the left
    start by k*B^2 where k = (u-s) mod B^2. Then the right-pair output is
    end(r) + M^2*(e + M^2*k-r)/B^2. Its low 27 bits separate additively
    into a left phase and a right phase, including the circular carry. Supplying
    bucket_bits selects the indexed 54-bit implementation. The optional tiles
    dictionary can restrict the Wave 2D alphabet for independent exhaustion.
    """
    import numpy as np
    from numba import njit

    if not (81 <= bits <= 108 and depth >= 5):
        raise ValueError("requires 81 <= bits <= 108 and depth >= 5")
    if bucket_bits is not None and not (4 <= bucket_bits <= 20):
        raise ValueError("requires 4 <= bucket_bits <= 20")
    B, M = 2**27, 3**18
    H, modulus = 2**bits, B**2
    mask, mask2 = B-1, modulus-1
    full_alphabet = tiles is None
    if full_alphabet:
        tiles = tile_dictionary()
    r = np.array(sorted(tiles), dtype=np.int64)
    ep = np.array([(M*int(x)+tiles[int(x)])//B for x in r], dtype=np.int64)
    size = len(r)**2
    left = np.empty(size, dtype=np.int64)
    end = np.empty_like(left)
    for i, (ri, ei) in enumerate(zip(r, ep)):
        row = slice(i*len(r), (i+1)*len(r))
        k = ((r-ei)*pow(M, -1, B)) & mask
        left[row] = ri+B*k
        end[row] = ep+M*((ei+M*k-r)//B)

    # One or two upper limbs of a 54 by 58 bit product, with exact 27-bit carries.
    m0, m1, m2 = M**2 & mask, (M**2 >> 27) & mask, M**2 >> 54

    phase_mask = mask if bucket_bits is None else mask2

    def high_digit(values):
        u0, u1 = values & mask, values >> 27
        carry = (u0*m1+u1*m0+((u0*m0) >> 27)) >> 27
        hi = u0*m2+u1*m1+carry
        if bucket_bits is None:
            return hi & mask
        third = u1*m2+(hi >> 27)
        return (hi & mask) + B*(third & mask)

    inv = pow(M**2, -1, modulus)
    # Low masked fixed-width products are exact modulo powers of two.
    u = (left*inv) & mask2
    s = (end*inv) & mask2
    coeff = M**2 & phase_mask
    right_phase = (end+coeff*high_digit(u)) & phase_mask
    left_phase = (coeff*((end >> 54)-high_digit(s))) & phase_mask
    for i in range(0, size, 463):
        right_exact = int(end[i])+M**2*((M**2*int(u[i]))//modulus)
        left_exact = M**2*((int(end[i])-M**2*int(s[i]))//modulus)
        assert int(right_phase[i]) == right_exact % (phase_mask+1)
        assert int(left_phase[i]) == left_exact % (phase_mask+1)
    order = np.argsort(u)
    u, right_phase = u[order], right_phase[order]
    order = np.argsort(s)
    s, left, left_phase = s[order], left[order], left_phase[order]
    del end, order
    width = H//modulus
    starts = np.searchsorted(u, s)
    stops = np.searchsorted(u, (s+width) % modulus)+(s+width >= modulus)*size
    counts = [0]+[len(r)**j*(H//B**j) for j in range(1, 4)]+[int((stops-starts).sum())]
    counts += [0]*(depth-4)
    del starts, stops
    # All tile source residues are 8 modulo 16. Bucket both phases first
    # to avoid testing all four-tile survivors against the full alphabet.
    assert np.all((r & 15) == 8)
    allowed_low = np.zeros(65536, dtype=np.bool_)
    allowed_low[r & 65535] = True
    allowed = np.zeros(B, dtype=np.bool_)
    allowed[r] = True

    @njit
    def accepted_pairs(left_shifts, right_shifts, first, stop, allowed_low, allowed):
        hits = []
        for i in range(len(left_shifts)):
            for j in range(first[i], stop[i]):
                residue = (left_shifts[i]+right_shifts[j]) & mask
                if allowed_low[residue & 65535] and allowed[residue]:
                    hits.append((i, j))
        return hits

    def five_tile_seeds():
        for bucket in range(16):
            group = ((8-left_phase) & 15) == bucket
            sg, lg, phase = s[group], left[group], left_phase[group]
            primary = (right_phase & 15) == bucket
            circ_phase = (right_phase+pow(M, 4, B)) & mask
            wrapped = (circ_phase & 15) == bucket
            keys = np.concatenate((u[primary], u[wrapped]+modulus))
            shifts = np.concatenate((right_phase[primary], circ_phase[wrapped]))
            first, stop = np.searchsorted(keys, sg), np.searchsorted(keys, sg+width)
            for i, j in accepted_pairs(phase, shifts, first, stop, allowed_low, allowed):
                yield int(lg[i])+modulus*int(keys[j]-sg[i])

    least = {}
    if bucket_bits is None:
        hits, level = five_tile_seeds(), 5
    else:
        counts[5], least_five, hits = _indexed_tile_join(u, s, left, left_phase, right_phase,
                                                         width, r, ep, bucket_bits)
        if counts[5]:
            least[5] = least_five
        level = 6
    for seed in hits:
        assert 0 < seed < H
        x = seed
        for d in range(1, depth+1):
            c = tiles.get(x & mask)
            if c is None:
                assert d > level
                break
            y, remainder = divmod(M*x+c, B)
            assert remainder == 0 and (B*y-c) % 243 == 0
            x = y
            if d >= level:
                counts[d] += 1
                least[d] = min(least.get(d, seed), seed)
    print("linked integer seeds, 0 < x0 < 2^"+str(bits), counts[1:], "minima at 5+", least)
    if full_alphabet and bits == 86:
        assert counts[4:7] == [4542716, 67, 0][:depth-3]
    if full_alphabet and bits == 100:
        assert counts[4:8] == [74389994453, 1157588, 17, 0][:depth-3]
        if depth >= 6:
            assert least[6] == 33792662557024021425765030872
    if full_alphabet and bits == 104:
        assert counts[4:8] == [1190237956391, 18521653, 282, 0][:depth-3]
        if depth >= 6:
            assert least[6] == 33792662557024021425765030872
    # Independently replay the longest minimum witness on the shortcut map,
    # reading each of the individual parity bits from the original alphabet.
    if least:
        from wave2_2d import _greedy_alphabet
        from wave3_3c import advance

        words = dict(item for group in _greedy_alphabet() for item in group)
        length = max(least)
        x = least[length]
        path = []
        for _ in range(length):
            ri = x % B
            path.append(ri)
            y = advance(words[ri], x)
            assert B*y == M*x+tiles[ri]
            x = y
        print("minimum longest witness", least[length], "source residues", path, "endpoint", x)
    return counts, least


def tile_join_audit():
    """Cross-check both joins against direct word lifts on the six witness tiles."""
    all_tiles = tile_dictionary()
    path = [67967960, 96183000, 59812408, 43377528, 127718616, 97882840]
    tiles = {r: all_tiles[r] for r in path}
    B, M = 2**27, 3**18
    heights = (100, 108)
    depth = 7
    counts = {h: [0]*(depth+1) for h in heights}
    minima = {h: {} for h in heights}
    # Construct all 6^j parity words and their least source representatives.
    # Each representative stands for itself plus successive multiples of B^j.
    layer = [(0, 0)]
    for j in range(1, depth+1):
        unit, mod, gain = B**(j-1), B**j, M**(j-1)
        inv = pow(gain, -1, B)
        children = []
        for seed, x in layer:
            for r, c in tiles.items():
                k = ((r-x)*inv) % B
                child = seed+k*unit
                y, rest = divmod(M*(x+k*gain)+c, B)
                assert rest == 0 and 0 < child < mod
                children.append((child, y))
                for h in heights:
                    if child < 2**h:
                        counts[h][j] += 1+((2**h-1-child)//mod)
                        if j >= 5:
                            minima[h][j] = min(minima[h].get(j, child), child)
        layer = children
    for h in heights:
        for k in (None, 8):
            got, small = tile_height_sieve(h, depth, k, tiles=tiles)
            assert got == counts[h] and small == minima[h]
    print("both joins agree with all six-letter tile words through depth seven", counts, minima)


# End of tile experiments.

# Finite-window rewrite potentials, in ordinary (most-significant-first) spelling.

def rotation_farkas(width):
    """A zero sum of legitimate context rows for every additive factor width."""
    from collections import Counter
    from wave2_2c import digit_rules

    assert width >= 1
    swaps = {r.lhs: r.rhs for r in digit_rules(3, 1) if r.kind == "swap"}
    copies = width + 1
    changes = Counter()
    rows = Counter()
    for pair in ("f2", "f1", "t0", "t1"):
        word = list(pair * copies)
        # Embed each local replacement inside its actual circular neighborhood.
        for pos in range(0, len(word), 2):
            def at(i):
                return word[i % len(word)]
            left = "".join(at(i) for i in range(pos - width + 1, pos))
            right = "".join(at(i) for i in range(pos + 2, pos + width + 1))
            old = left + pair + right
            new = left + swaps[pair] + right
            assert "".join(word[pos:pos + 2]) == pair
            rows[left, pair, right] += 1
            for i in range(len(old) - width + 1):
                changes[old[i:i + width]] += 1
                changes[new[i:i + width]] -= 1
            word[pos:pos + 2] = swaps[pair]
    assert all(c == 0 for c in changes.values())
    # Deleting any of the three weak rows admits a letter-additive relative
    # rank on the remaining circuit. These witnesses prove support minimality.
    for omit, costs in {"f1": (0,1,0,0,1), "t0": (0,1,0,1,2),
                        "t1": (0,0,0,0,1)}.items():
        wt = dict(zip("ft012", costs))
        for pair in ("f2", "f1", "t0", "t1"):
            if pair != omit:
                gap = sum(wt[s] for s in pair) - sum(wt[s] for s in swaps[pair])
                assert gap >= (pair == "f2")
    # Exact tradeoff between boundary activity and the three-swap frequency.
    tradeoff = dict(zip("ft012", (1,3,1,4,5)))
    for r in digit_rules(3,1):
        gap = sum(tradeoff[c] for c in r.lhs) - sum(tradeoff[c] for c in r.rhs)
        marks = int(r.lhs in {"f0", "t0", "t2"})
        bonuses = 3*(r.lhs in {"f0", "t2"}) + (r.kind == "left" and r.lhs == "1")
        boundary = (r.kind,r.lhs) in {("right","t"), ("left","0")}
        assert gap == 1 + bonuses - 4*marks - 3*boundary
    return {"width": width, "rows_with_multiplicity": sum(rows.values()),
            "distinct_contexts": len(rows), "strict_f2_terms": copies}


def factor_rewrite_rows(width):
    """All distinct positive-system changes in marker-padded k-gram counts."""
    from collections import Counter
    from itertools import product
    from wave2_2c import digit_rules

    assert width >= 2
    radius = width - 1
    alphabet = "ft012"
    left = set(map("".join, product(alphabet, repeat=radius)))
    right = left.copy()
    for length in range(radius):
        for letters in product(alphabet, repeat=length):
            s = "".join(letters)
            left.add("L" * (radius-length) + s)
            right.add(s + "R" * (radius-length))

    def factors(s):
        return Counter(s[i:i+width] for i in range(len(s)-width+1))

    for rule in digit_rules(3, 1):
        for before in sorted({"L" * radius} if rule.kind == "left" else left):
            for after in sorted({"R" * radius} if rule.kind == "right" else right):
                delta = factors(before + rule.lhs + after)
                delta.subtract(factors(before + rule.rhs + after))
                yield rule, before, after, {s: a for s, a in delta.items() if a}


def _rational_context_dual(rows, weights, masses, marked, bound):
    """Recover a rational basic solution from its nonzero support.

    Complementary slackness identifies the equality columns. Elimination uses
    rationals throughout; all signs and every inequality are checked by the
    caller before an optimum is reported.
    """
    from fractions import Fraction
    from collections import defaultdict

    near = {i:x for i,x in masses.items() if x > 1e-12}
    columns = defaultdict(dict)
    for i in near:
        for name,a in rows[i][3].items():
            columns[name][i] = a
    constraints = [({i:1 for i in near}, Fraction(1)),
                   ({i:1 for i in near if rows[i][0].lhs in marked}, bound)]
    for s,col in columns.items():
        if weights[s] > 0 or abs(sum(a*near[i] for i,a in col.items())) < 1e-9:
            constraints.append((col,Fraction(0)))
    echelon = {}
    for coeff,rhs in sorted(constraints, key=lambda row:len(row[0])):
        row = {i:Fraction(a) for i,a in coeff.items()}
        while row:
            pivot = min(row)
            v = row.pop(pivot)
            if pivot not in echelon:
                echelon[pivot] = ({i:a/v for i,a in row.items()},rhs/v)
                break
            old,known = echelon[pivot]
            rhs -= v*known
            for i,a in old.items():
                row[i] = row.get(i,0) - v*a
                if not row[i]:
                    del row[i]
        else:
            if rhs:
                return {}
    values = {i:Fraction(x).limit_denominator(10**9) for i,x in near.items() if i not in echelon}
    for i in sorted(echelon,reverse=True):
        row,rhs = echelon[i]
        values[i] = rhs-sum(a*values[j] for j,a in row.items())
    return values


def adjacency_density(width=2):
    """Search the marked-rule frequency and check certificates over Q.

    libglpk chooses a basis. Exact primal and dual inequalities below establish
    the lower bound for nonnegative additive weights on marker-padded k-grams.
    An optimum is returned only with a separately verified matching dual.
    """
    import ctypes as ct
    from ctypes.util import find_library
    from fractions import Fraction

    rows = list(factor_rewrite_rows(width))
    words = sorted({s for _, _, _, row in rows for s in row})
    cols = {s: i+1 for i,s in enumerate(words)}
    marked = {"f0", "t0", "t2"}
    ci, cd, vp = ct.c_int, ct.c_double, ct.c_void_p
    try:
        lib = ct.CDLL(find_library("glpk") or "libglpk.so.40")
    except OSError:
        # Non-system Python builds may have an isolated dynamic loader. System GLPK
        # and its dependencies are available through the distribution Python.
        import json
        from pathlib import Path
        import subprocess
        import sys
        system = Path("/usr/bin/python3")
        if not system.exists() or system.samefile(sys.executable):
            raise
        driver = ("import json,sys; from wave4_4c import adjacency_density; "
                  "print(json.dumps(adjacency_density(int(sys.argv[1]))))")
        out = subprocess.check_output([str(system), "-B", "-c", driver, str(width)],
                                      cwd=Path(__file__).resolve().parent, text=True)
        return json.loads(out)

    def bind(stem, result, *args):
        f = getattr(lib, "glp_" + stem)
        f.argtypes, f.restype = args, result
        return f

    p = bind("create_prob", vp)()
    delete = bind("delete_prob", None, vp)
    try:
        bind("term_out", ci, ci)(0)
        bind("set_obj_dir", None, vp, ci)(p, 2)  # GLP_MAX
        bind("add_cols", ci, vp,ci)(p,len(words)+1)
        bind("add_rows", ci, vp,ci)(p,len(rows))
        col_bnd = bind("set_col_bnds",None,vp,ci,ci,cd,cd)
        for j in range(1,len(words)+2):
            col_bnd(p,j,2,0,0)  # GLP_LO
        margin = len(words)+1
        bind("set_obj_coef",None,vp,ci,cd)(p,margin,1)
        row_bnd = bind("set_row_bnds",None,vp,ci,ci,cd,cd)
        row_mat = bind("set_mat_row",None,vp,ci,ci,ct.POINTER(ci),ct.POINTER(cd))
        for i,(rule,_,_,delta) in enumerate(rows,1):
            row_bnd(p,i,2,-int(rule.lhs in marked),0)
            size = len(delta)+1
            js = (ci*(size+1))(0,*(cols[s] for s in delta),margin)
            xs = (cd*(size+1))(0,*delta.values(),-1)
            row_mat(p,i,size,js,xs)
        assert bind("simplex",ci,vp,vp)(p,None) == 0
        assert bind("get_status",ci,vp)(p) == 5  # GLP_OPT
        val = bind("get_col_prim",cd,vp,ci)
        dual = bind("get_row_dual",cd,vp,ci)
        def rat(v):
            return Fraction(v).limit_denominator(1000000)
        bound = rat(val(p,margin))
        weights = {s: rat(val(p,j)) for s,j in cols.items()}
        upper_columns = {s: Fraction(0) for s in cols}
        support = []
        dual_mass = dual_marks = Fraction(0)
        assert min(weights.values()) >= 0
        raw_mass = {i: -dual(p,i+1) for i in range(len(rows)) if -dual(p,i+1)>1e-12}
        masses = (_rational_context_dual(rows,weights,raw_mass,marked,bound) if width >= 4
                  else {i:rat(x) for i,x in raw_mass.items()})
        if width >= 4 and any(x < 0 for x in masses.values()):
            masses = {}
        for i,(rule,_,_,delta) in enumerate(rows,1):
            hit = int(rule.lhs in marked)
            assert sum(weights[s]*a for s,a in delta.items()) + hit >= bound
            mass = masses.get(i-1, Fraction(0))
            assert mass >= 0
            dual_mass += mass
            dual_marks += hit * mass
            if mass:
                _, before, after, _ = rows[i-1]
                support.append((before, rule.label, after, str(mass)))
                for s,a in delta.items():
                    upper_columns[s] += mass*a
        optimum = dual_mass == 1 and dual_marks == bound and max(upper_columns.values()) <= 0
        if width <= 3:
            assert optimum
        return {"width":width,"rows":len(rows),"certified_frequency":str(bound),
                "optimal_frequency":str(bound) if optimum else None,
                "positive_weights":{s:str(w) for s,w in weights.items() if w},
                "dual_support":support if optimum else [],
                "dual_exact_circulation":optimum and not any(upper_columns.values())}
    finally:
        delete(p)

# Signed controls. Conventional printed words run from left to right.
def signed_control(seed):
    from collections import Counter
    from wave2_2c import binary_suffix, digit_rules, digit_value, local_rewrites

    rules = digit_rules(3, -1)
    start = word = binary_suffix(seed)
    words, commands, values = [word], [], [seed]
    while True:
        edges = list(local_rewrites(word, rules))
        rule, successor = next(((r, s) for r, s in edges if r.kind != "right"), edges[0])
        if rule.kind == "right":
            prefix = word[:-1]
            cmd = ("even" if rule.lhs == "f" else "odd", prefix)
            n = values[-1]
            assert digit_value(3, word) == n
            values.append((3*n-1)//2 if n%2 else n//2)
        elif rule.kind == "left":
            cmd = ("lead", int(rule.lhs), word[1:])
        else:
            pos = next(k for k in range(len(word)-1) if
                       word[k:k+2] == rule.lhs and
                       word[:k] + rule.rhs + word[k+2:] == successor)
            cmd = ("swap", int(rule.lhs[0] == "t"), int(rule.lhs[1]),
                   word[pos+2:], word[:pos])
        commands.append((rules.index(rule), cmd))
        words.append(successor)
        if successor == start:
            break
        assert successor not in words[:-1]
        word = successor
    counts = Counter(k for k, _ in commands)
    return dict(seed=seed, length=len(commands), values=values,
                rules={r.label: counts[k] for k,r in enumerate(rules)},
                commands=[c for _,c in commands], words=words)


# Matrix and max-plus searches.

def natural_matrix_search():
    """Exact LPs, using the checked rational reconstruction from Wave 3."""
    from collections import Counter
    from itertools import combinations, product
    from wave2_2c import digit_rules
    from wave3_3d import colored_rows, matrix_lp, matrix_rows

    rules = digit_rules(3, 1)
    omissions = [(i,) for i in range(2, 11) if i != 4]
    omissions.extend(combinations((2, 5, 7), 2))
    counts, hits, best = Counter(), Counter(), {}
    full_checks = Counter()
    relation_targets = ((4,), (2, 5, 7), (0, 1))
    for k in product(range(1, 5), repeat=5):
        rows = [matrix_rows(k, r) for r in rules]
        # Costs of the first digit are at least internal costs; an all-zero
        # entering prefix can then switch the first-position flag to internal.
        first_ge_later = [(tuple(int(j == i) - int(j == i+5) for j in range(10)), 0)
                          for i in range(5)]
        if all(group is not None for group in rows):
            for target in relation_targets:
                test = [(a, int(i in target)) for i, group in enumerate(rows) for a, _ in group]
                assert matrix_lp(first_ge_later + test) is None
                full_checks[target] += 1
        for deleted in omissions:
            kept = [group for i, group in enumerate(rows) if i not in deleted]
            if any(group is None for group in kept):
                continue
            counts[deleted] += 1
            v = matrix_lp(first_ge_later + [row for group in kept for row in group])
            if v is not None:
                hits[deleted] += 1
                witness = max(v), k, v
                best[deleted] = min(best.get(deleted, witness), witness)

    # All-color reader. Distinct colors simulate every coarser partition by
    # repeating cost rows. All retained swaps and both dynamics test slopes.
    focus = [(2,), (5,), (7,), (2, 5), (2, 7), (5, 7)]
    distinct_checks = Counter()
    for k in product(range(1, 5), repeat=5):
        slope_filter = [matrix_rows(k, r) is not None for r in rules]
        jobs = [d for d in focus if all(ok or i in d for i, ok in enumerate(slope_filter))]
        if not jobs:
            continue
        groups = [colored_rows(k, tuple(range(5)), r) for r in rules]
        for deleted in jobs:
            rows = [p for i, group in enumerate(groups) if i not in deleted for p in group]
            assert matrix_lp(rows) is None
            distinct_checks[deleted] += 1

    # Search every partition of ft012 at multiplier 2. Keep all six swaps and
    # both dynamic rules, allowing just the leading-0 conversion to be absent.
    partitions, witnesses = Counter(), {}
    for colors in product(range(5), repeat=5):
        if colors[0] or any(colors[i] > 1+max(colors[:i]) for i in range(1, 5)):
            continue
        dimension = 3+max(colors)
        partitions[dimension] += 1
        groups = [colored_rows((2,)*5, colors, r) for i, r in enumerate(rules) if i != 8]
        v = matrix_lp([p for group in groups for p in group])
        if v is not None:
            candidate = max(v), colors, v
            witnesses[dimension] = min(witnesses.get(dimension, candidate), candidate)
    assert best[(3,)] == (9, (1,2,2,1,2), [1,8,9,3,7,1,4,9,1,3])
    assert witnesses[4] == (31, (0,0,1,0,0), [7,27,6,13,26,1,14,0,0,13,1,31,0,10,30])
    return dict(first_checked=dict(counts), first_hits=dict(hits), first_witness=best,
                relative_infeasible=dict(full_checks), distinct_infeasible=dict(distinct_checks),
                l0_partitions=dict(partitions), l0_witnesses=witnesses)


def arctic_cnf(dimension, strict_tags, ignored=(), bound=1):
    """CNF for full EWZ-style max-plus matrix products, with finite (0,0).

    Entries are bottom or 0..bound. Threshold k records a finite weight >= k.
    Return a DIMACS instance for strict orientation of all tagged rules and
    entrywise weak orientation of every rule retained. Strictness permits
    bottom on both sides. All product thresholds are computed without clipping.
    """
    from wave2_2c import digit_rules
    from itertools import product

    clauses = [[1]]
    next_var = 1

    def fresh():
        nonlocal next_var
        next_var += 1
        return next_var

    def conjunction(a, b):
        v = fresh()
        clauses.extend(([-v, a], [-v, b], [-a, -b, v]))
        return v

    cache = {}

    def word(w):
        if w in cache:
            return cache[w]
        if len(w) == 1:
            result = {(i, j, k): fresh()
                      for i, j, k in product(range(dimension), range(dimension), range(bound+1))}
            clauses.append([result[0, 0, 0]])
            for i, j, k in product(range(dimension), range(dimension), range(bound)):
                clauses.append([-result[i, j, k+1], result[i, j, k]])
        else:
            left, right = word(w[:-1]), word(w[-1])
            result = {}
            for i, j, k in product(range(dimension), range(dimension),
                                   range(len(w)*bound+1)):
                terms = []
                for h, weight in product(range(dimension), range(min(k, bound)+1)):
                    if k-weight <= (len(w)-1)*bound:
                        terms.append(conjunction(left[i, h, k-weight], right[h, j, weight]))
                v = fresh()
                clauses.append([-v, *terms])
                clauses.extend([-t, v] for t in terms)
                result[i, j, k] = v
        cache[w] = result
        return result

    for tag, r in enumerate(digit_rules(3, 1)):
        if tag in ignored:
            continue
        left = "L" if r.kind == "left" else ""
        right = "R" if r.kind == "right" else ""
        a, b = word(left+r.lhs+right), word(left+r.rhs+right)
        shift = int(tag in strict_tags)
        for (i, j, k), v in b.items():
            clauses.append([-v, a.get((i, j, k+shift), -1)])
    return (f"p cnf {next_var} {len(clauses)}\n"
            + "".join(" ".join(map(str, row))+" 0\n" for row in clauses))


def arctic_search(dimensions=(2, 3, 4, 5, 6, 7, 8), conflicts=1000):
    """Bounded CaDiCaL runs. UNKNOWN is kept separate from UNSAT."""
    import os
    import shutil
    import subprocess

    cadical = shutil.which("cadical")
    if not cadical:
        lean = subprocess.check_output(["elan", "which", "lean"], text=True).strip()
        cadical = os.path.join(os.path.dirname(lean), "cadical")
    # A positive calibration: omit both dynamics; choose one of the left rules
    # strict. In 1D assign all ternary symbols 1 and all other symbols 0.
    def solve(d, target, ignored=()):
        cnf = arctic_cnf(d, target, ignored)
        p = subprocess.run([cadical, "-q", "-c", str(conflicts)], input=cnf,
                           text=True, capture_output=True, check=False)
        result = {0: "UNKNOWN", 10: "SAT", 20: "UNSAT"}
        if p.returncode not in result:
            raise ValueError((p.returncode, p.stderr[:400]))
        return result[p.returncode]

    assert solve(1, (8,), (0, 1)) == "SAT"
    assert solve(1, (4,)) == "UNSAT"
    return {(d, target): solve(d, target) for d in dimensions
            for target in ((4,), (2, 5, 7), (0, 1))}


def quadratic_search():
    """Nonnegative weights on scattered pairs and anchored adjacent pairs."""
    from collections import Counter
    from itertools import product
    from wave2_2c import digit_rules


    digits = "ft012"
    keys = [("p", a, b) for a, b in product(digits, repeat=2)]
    keys.extend(("a", a, b) for a in "<"+digits for b in digits+">")

    def features(w):
        counts = Counter(("p", c, d) for i, c in enumerate(w) for d in w[i+1:])
        counts.update(("a", c, d) for c, d in zip("<"+w, w+">"))
        return counts

    def row(counts):
        return tuple(counts.get(k, 0) for k in keys)

    def rows(r):
        ds = Counter(r.lhs)
        ds.subtract(r.rhs)
        pre = [""] if r.kind == "left" else ["", *digits]
        suf = [""] if r.kind == "right" else ["", *digits]
        local, extra = set(), set()
        for x, y in product(pre, suf):
            l = features(x+r.lhs+y)
            l.subtract(features(x+r.rhs+y))
            local.add(row(l))
        # A longer context contributes this per extra letter on either side.
        # Repeating one such letter shows necessity when its margin is negative.
        for x in digits:
            if r.kind != "left":
                extra.add(row({("p", x, a): s for a, s in ds.items()}))
            if r.kind != "right":
                extra.add(row({("p", a, x): s for a, s in ds.items()}))
        return local, extra

    groups = [rows(r) for r in digit_rules(3, 1)]
    targets = ([("relative", t) for t in [(4,), (2, 5, 7), (0, 1)]]
               + [("delete", t) for t in [(2,), (5,), (7,), (2, 5), (2, 7), (5, 7),
                                            (3,), (6,), (8,), (9,), (10,)]])
    out = {}
    for mode, tags in targets:
        conditions = []
        for i, (local, extra) in enumerate(groups):
            if mode == "delete" and i in tags:
                continue
            rhs = int(mode == "delete" or i in tags)
            conditions.extend((r, rhs) for r in local)
            conditions.extend((r, 0) for r in extra)
        v, _ = rational_feasibility(conditions)
        out[(mode, tags)] = None if v is None else [(k, n) for k, n in zip(keys, v) if n]
    # Find a deletion-minimal set of rules, then shrink its exact dual support
    # to an irreducible subset of individual rows. Both minimalities are by
    # inclusion; no cardinality claim is made.
    def conditions_for(keep):
        return [(r, int(i == 4)) for i in keep for r in groups[i][0]] + [
            (r, 0) for i in keep for r in groups[i][1]]

    keep = list(range(11))
    for i in range(11):
        if i != 4:
            reduced = [k for k in keep if k != i]
            if rational_feasibility(conditions_for(reduced))[0] is None:
                keep = reduced
    _, dual = rational_feasibility(conditions_for(keep))
    core = [(tuple(a), b) for _, a, b in dual]
    for condition in core.copy():
        smaller = [j for j in core if j != condition]
        if smaller and rational_feasibility(smaller)[0] is None:
            core = smaller
    _, ray = rational_feasibility(core)
    assert len(ray) == len(core)
    assert all(rational_feasibility([a for j,a in enumerate(core) if j != i])[0] is not None
               for i in range(len(core)))
    origins = {r:[i for i in keep if r in conditions_for([i])] for r in core}
    out["f2_minimal_core"] = dict(rules=keep, number_of_rows=len(core),
        ray=[(w, origins[(tuple(a),b)], b, [(k,c) for k,c in zip(keys,a) if c])
             for w,a,b in ray])
    return out


def rational_feasibility(conditions):
    """Recover either a primal integer witness or an integer Farkas ray.

    GLPK's exact simplex chooses a rational basis. Its floating-point solution
    accessor only proposes coefficients: replay both alternatives over integers.
    All input variables are nonnegative and the desired inequalities are A x >= b.
    """
    import ctypes as c
    from ctypes.util import find_library
    from fractions import Fraction
    from math import lcm

    try:
        lp = c.CDLL(find_library("glpk") or "libglpk.so.40")
    except OSError:
        # Homebrew's isolated ELF loader cannot see the distribution's GLPK.
        # Run this same helper with the distribution interpreter in that case.
        import json
        import os
        import subprocess
        import sys
        if os.path.realpath(sys.executable) == os.path.realpath("/usr/bin/python3"):
            raise
        child = subprocess.run(
            ["/usr/bin/python3", "-B", "-c",
             "import json,sys; from wave4_4c import rational_feasibility as f; "
             "print(json.dumps(f([(tuple(a),b) for a,b in json.load(sys.stdin)])))"],
            cwd=os.path.dirname(os.path.abspath(__file__)), input=json.dumps(conditions),
            text=True, capture_output=True, check=True)
        return json.loads(child.stdout)
    ptr, integer, real = c.c_void_p, c.c_int, c.c_double
    for name, args, result in [
        ("glp_term_out", [integer], integer), ("glp_create_prob", [], ptr),
        ("glp_add_rows", [ptr, integer], integer), ("glp_add_cols", [ptr, integer], integer),
        ("glp_set_row_bnds", [ptr, integer, integer, real, real], None),
        ("glp_set_col_bnds", [ptr, integer, integer, real, real], None),
        ("glp_set_mat_row", [ptr, integer, integer, c.POINTER(integer), c.POINTER(real)], None),
        ("glp_simplex", [ptr, ptr], integer), ("glp_exact", [ptr, ptr], integer),
        ("glp_get_status", [ptr], integer), ("glp_get_col_prim", [ptr, integer], real),
        ("glp_delete_prob", [ptr], None)]:
        fn = getattr(lp, name)
        fn.argtypes, fn.restype = args, result
    lp.glp_term_out(0)
    rows = sorted(set(conditions))

    def solve(constraints):
        n = len(constraints[0][0])
        prob = lp.glp_create_prob()
        try:
            lp.glp_add_rows(prob, len(constraints))
            lp.glp_add_cols(prob, n)
            for j in range(1, n+1):
                lp.glp_set_col_bnds(prob, j, 2, 0., 0.)  # GLP_LO
            for i, (coeff, rhs) in enumerate(constraints, 1):
                lp.glp_set_row_bnds(prob, i, 2, rhs, 0.)
                nz = [(j, a) for j, a in enumerate(coeff, 1) if a]
                l = len(nz)
                inds = (integer*(l+1))(0, *(j for j, _ in nz))
                vals = (real*(l+1))(0, *(a for _, a in nz))
                lp.glp_set_mat_row(prob, i, l, inds, vals)
            assert lp.glp_simplex(prob, None) == 0
            assert lp.glp_exact(prob, None) == 0
            status = lp.glp_get_status(prob)
            if status == 4:  # GLP_NOFEAS
                return None
            assert status == 5  # GLP_OPT
            values = [Fraction(lp.glp_get_col_prim(prob, j)).limit_denominator(10**7)
                      for j in range(1, n+1)]
            den = lcm(*(v.denominator for v in values))
            result = [int(den*v) for v in values]
            assert min(result) >= 0
            assert all(sum(a*b for a,b in zip(coeff,result)) >= den*rhs
                       for coeff,rhs in constraints)
            return result
        finally:
            lp.glp_delete_prob(prob)

    primal = solve(rows)
    if primal is not None:
        return primal, []
    # Separate by y >= 0, -A^T y >= 0, b^T y >= 1.
    dual = [(tuple(-coeff[j] for coeff, _ in rows), 0)
            for j in range(len(rows[0][0]))]
    dual.append((tuple(rhs for _,rhs in rows), 1))
    y = solve(dual)
    assert y is not None
    return None, [(w, a, b) for w, (a, b) in zip(y, rows) if w]

def refined_f2_search(width=2):
    """Split strict f2 by both neighboring letters or markers, keeping all rules weak.

    scipy chooses a basis; the returned primal vector or dual obstruction is
    reconstructed and verified over the rationals for each of the 36 LPs.
    """
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix, hstack
    import numpy as np
    from collections import Counter

    rules = list(factor_rewrite_rows(width))
    keys = sorted({s for _, _, _, row in rules for s in row})
    col = {s: i for i, s in enumerate(keys)}
    entries = [(i, col[s], -v) for i, (_, _, _, d) in enumerate(rules) for s,v in d.items()]
    ridx, cidx, vs = zip(*entries)
    mat = coo_matrix((vs, (ridx, cidx)), shape=(len(rules),len(keys))).tocsr()
    results = {}
    for l in 'Lft012':
        for r in 'ft012R':
            hit = [int(rule.lhs == 'f2' and a[-1] == l and b[0] == r)
                   for rule,a,b,_ in rules]
            A = hstack((mat, np.asarray(hit).reshape(-1, 1)),format='csr')
            lp = linprog([0]*len(keys)+[-1], A_ub=A, b_ub=[0]*len(rules),
                         bounds=[(0,None)]*len(keys)+[(0,1)], method='highs')
            assert lp.success
            def rational(x):
                return Fraction(float(x)).limit_denominator(10**6)
            if lp.x[-1] > 0.5:
                w = [rational(x) for x in lp.x[:-1]]
                assert min(w) >= 0 and all(sum(w[col[s]]*v for s,v in d.items()) >= flag
                        for (_,_,_,d),flag in zip(rules,hit))
                results[l+r] = 'feasible'
            else:
                totals, charge = Counter(), 0
                dual_lp = linprog(np.ones(len(rules)), A_ub=-mat.T, b_ub=np.zeros(len(keys)),
                                  A_eq=np.asarray(hit).reshape(1,-1), b_eq=[1], method="highs")
                assert dual_lp.success
                for (_,_,_,d), flag, dual in zip(rules, hit, -dual_lp.x):
                    weight = -rational(dual)
                    assert weight >= 0
                    if weight:
                        charge += weight*flag
                        for s,v in d.items():
                            totals[s] += v*weight
                assert charge > 0 and max(totals.values(),default=0) <= 0
                results[l+r] = 'infeasible'
    return results


def nine_rule_certificate():
    """Exact search and sharp two-commutator cost in the additive color template."""
    from fractions import Fraction
    from itertools import product
    from wave2_2c import digit_rules
    from wave3_3d import colored_rows, matrix_lp

    rules = digit_rules(3, 1)
    best = {}
    for c in product(range(5), repeat=5):
        if c[0] or any(c[i] > max(c[:i])+1 for i in range(1, 5)):
            continue
        test = [(a, int(i == 1)) for i,r in enumerate(rules) if i not in (2, 7)
                for a,_ in colored_rows((1,)*5, c, r)]
        v = matrix_lp(test)
        if v:
            d = 3+max(c)
            candidate = max(v), c, v
            best[d] = min(best.get(d, candidate), candidate)
    assert best[5] == (9, (0,1,1,2,0), [3,7,8,9,6,0,1,8,5,0,0,4,8,6,3,0,8,8,6,7])
    # Distinct colors contain all coarser choices. A dual ray at penalty 5.99
    # is a rational lower bound for every penalty, using its two nonzero RHSs.
    c = tuple(range(5))
    rows = [(a, 100 if i==1 else -599 if i in (2,7) else 0)
            for i,r in enumerate(rules) for a,_ in colored_rows((1,)*5, c, r)]
    primal, dual = rational_feasibility(rows)
    assert primal is None
    odd = sum(w for w,_,b in dual if b == 100)
    commuting = sum(w for w,_,b in dual if b == -599)
    assert Fraction(odd, commuting) == 6
    return dict(smallest=best[min(best)], dual_rows=len(dual), odd_weight=odd,
                commuting_weight=commuting, sharp_uniform_penalty=6)


def arctic_ten_witness():
    """Recheck oriented max-plus products of stage 1 of the published T-08 log.

    Digits are in writing order. Leading comparisons read the first row, and
    dynamic comparisons evaluate at the finite terminal column (2,0).
    """
    from wave2_2c import digit_rules

    matrix = {"f": ((0, 0), (None, 1)), "t": ((0, 0), (0, 1)),
              "0": ((1, 1), (1, 2)), "1": ((0, 1), (1, 2)), "2": ((0, 1), (0, 2))}

    def product(a, b):
        def entry(i, j):
            return max((x+y for x, y in zip(a[i], [r[j] for r in b])
                        if x is not None and y is not None), default=None)
        return tuple(tuple(entry(i, j) for j in range(len(b[0]))) for i in range(len(a)))

    def interpret(w):
        out = ((0, None), (None, 0))
        for d in w:
            out = product(out, matrix[d])
        return out

    margins = []
    for r in digit_rules(3, 1):
        a, b = interpret(r.lhs), interpret(r.rhs)
        if r.kind == "right":
            a, b = product(a, ((2,), (0,))), product(b, ((2,), (0,)))
        elif r.kind == "left":
            a, b = a[:1], b[:1]
        margin = min(x-y for arow, brow in zip(a, b) for x,y in zip(arow, brow)
                     if y is not None)
        margins.append(margin)
    assert margins == [0,0,0,0,0,0,0,-1,1,0,0]
    return margins

def dependency_pairs():
    """Unary term encodings, exact prefix invariants and realizable leading edges."""
    from collections import deque
    from itertools import product
    from wave2_2c import digit_rules, local_rewrites

    rules = digit_rules(3, 1)
    alphabet = "ft012"
    def sides(rule):
        a = "L" if rule.kind == "left" else ""
        b = "R" if rule.kind == "right" else ""
        return a+rule.lhs+b, a+rule.rhs+b
    def pairs(reverse):
        oriented = [sides(rule) for rule in rules]
        if reverse:
            oriented = [(u[::-1],v[::-1]) for u,v in oriented]
        defined = {u[0] for u,v in oriented}
        return [(u, v[i:]) for u,v in oriented for i in range(len(v)) if v[i] in defined]
    forward, backward = pairs(False), pairs(True)
    for data, root, tokens in ((forward,"L","ft"),(backward,"R","012")):
        roots = {(u[0],v[0]) for u,v in data}
        assert (root,root) in roots
        assert all((s,root) not in roots for s in tokens)
        # Projecting a swap call to its argument drops exactly one letter.
        assert all(len(u) == 2 and len(v) == 1 for u,v in data if u[0] in tokens)
    def region(label, word):
        if label == "0":
            return word[:1] in {"t","1","2"}
        if label == "1":
            return word in {"","f"} or word.startswith(("0","ff","f0","f1"))
        return word[:1] in {"","0","1","f"}
    def rank(word):
        if word.startswith(("t","2")):
            return 2
        return int(word.startswith(("1","ft","f2")))
    short = ["".join(w) for n in range(3) for w in product(alphabet, repeat=n)]
    edges = set()
    for tag,r in enumerate(rules):
        for prefix in ([""] if r.kind == "left" else short):
            for suffix in ([""] if r.kind == "right" else short):
                u, v = prefix+r.lhs+suffix, prefix+r.rhs+suffix
                assert rank(v)-rank(u) <= (2 if tag == 8 else -1 if tag in (9,10) else 0)
                if r.kind == "left":
                    assert region(r.lhs,v)
                    edges.update((old,r.lhs) for old in "012" if region(old,u))
                else:
                    assert all(not region(old,u) or region(old,v) for old in "012")
    # Saturating prefixes/suffixes at length two is exact: all monitored
    # predicates depend on at most two leading letters, including short words.
    assert edges == {("0","1"),("0","2"),("1","0"),("2","0"),("2","1")}
    witnesses = {}
    for first in [r for r in rules if r.kind=="left"]:
        for w in short:
            u = first.lhs+w
            todo = deque([[u,first.rhs+w]])
            seen = {first.rhs+w}
            while todo:
                path = todo.popleft()
                for r,v in local_rewrites(path[-1],rules):
                    if r.kind == "left":
                        key = (first.lhs,r.lhs)
                        cand = path+[v]
                        if key not in witnesses or len(cand)<len(witnesses[key]):
                            witnesses[key] = cand
                    elif v not in seen:
                        seen.add(v)
                        todo.append(path+[v])
    assert set(witnesses) == edges
    return {"unary_pairs": forward, "reversed_pairs": backward, "leading_witnesses": witnesses}


def signed_component(seed=17):
    """Entire finite minus-cycle word component; every conclusion has an exact graph check."""
    from collections import deque
    from functools import cache
    from wave2_2c import digit_rules, local_rewrites

    @cache
    def spellings(n):
        if n == 1:
            return [""]
        binary = [s+"ft"[n%2] for s in spellings(n//2)]
        ternary = [s+str(n%3) for s in spellings(n//3)] if n>=3 else []
        return binary+ternary
    ns = signed_control(seed)["values"][:-1]
    words = sorted(w for n in ns for w in spellings(n))
    ids = {w:i for i,w in enumerate(words)}
    rules = digit_rules(3,-1)
    graph = [[(ids[v],rules.index(r)) for r,v in local_rewrites(w,rules)] for w in words]
    def reachable(g):
        stack, seen = [0], {0}
        while stack:
            for v,tag in g[stack.pop()]:
                if v not in seen:
                    seen.add(v); stack.append(v)
        return len(seen)
    rev = [[] for _ in graph]
    for u,row in enumerate(graph):
        for v,tag in row:
            rev[v].append((u,tag))
    assert reachable(graph)==reachable(rev)==len(words)
    if seed != 17:
        return {"vertices":len(words),"edges":sum(map(len,graph))}
    # A coboundary gives the exact mean on all cycles, even with repeated vertices.
    pot, todo = {0:0}, [0]
    while todo:
        u = todo.pop()
        for v,tag in graph[u]:
            want = pot[u]+15*(tag==4)-1
            if v not in pot:
                pot[v]=want;todo.append(v)
            assert pot[v]==want
    incoming = [sum(tag!=4 for _,tag in row) for row in rev]
    todo = deque(i for i,d in enumerate(incoming) if d==0)
    dist, processed = [0]*len(words), 0
    while todo:
        u=todo.popleft(); processed+=1
        for v,tag in graph[u]:
            if tag==4: continue
            dist[v]=max(dist[v],dist[u]+1)
            incoming[v]-=1
            if not incoming[v]: todo.append(v)
    assert processed==len(words) and max(dist)==25
    # Find all odd-edge feedback sets of size <=3. Every such set must
    # intersect any cycle returned by DFS; branch on precisely those sources.
    def cycle_candidates(block):
        seen, active, path = set(), {}, []
        def dfs(u):
            seen.add(u); active[u]=len(path)
            for v,t in graph[u]:
                if t==1 and u in block: continue
                path.append((u,t))
                if v in active:
                    return {a for a,b in path[active[v]:] if b==1}
                if v not in seen:
                    found=dfs(v)
                    if found is not None: return found
                path.pop()
            del active[u]
        for u in range(len(words)):
            if u not in seen:
                result=dfs(u)
                if result is not None: return result
    todo, tried, cuts = [frozenset()], set(), set()
    while todo:
        block=todo.pop()
        if block in tried: continue
        tried.add(block)
        candidates=cycle_candidates(block)
        if candidates is None: cuts.add(tuple(sorted(words[u] for u in block)))
        elif len(block)<3: todo.extend(block|{u} for u in candidates)
    assert cuts=={("1ft","f2t","ffft")}
    return dict(vertices=len(words), edges=sum(map(len,graph)),
                odd_edges=sum(t==1 for row in graph for _,t in row),
                forced_f2_fraction="1/15", longest_without_f2=max(dist), odd_edge_cuts=sorted(cuts))

def main():
    import argparse
    from collections import Counter
    from pprint import pprint

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", nargs="?", default="core", choices=(
        "core", "all", "control", "dp", "matrix", "arctic", "context", "refine",
        "quadratic", "tiles", "height", "join-audit"))
    parser.add_argument("--depth", type=int, default=16)
    parser.add_argument("--width", type=int, choices=(2,3,4), default=3,
                        help="maximum factor width in the frequency LP")
    parser.add_argument("--bits", type=int, default=100, help="exclusive height is 2^bits")
    parser.add_argument("--bucket-bits", type=int, default=14)
    parser.add_argument("--conflicts", type=int, default=1000)
    parser.add_argument("--details", action="store_true", help="print individual witnesses and duals")
    args = parser.parse_args()
    if args.depth < 1:
        parser.error("--depth must be positive")
    modes = {args.mode}
    if args.mode in {"core", "all"}:
        modes.update(("control", "dp", "tiles", "matrix", "arctic", "quadratic", "context"))
    if args.mode == "all":
        modes.update(("refine", "join-audit", "height"))
    if "control" in modes:
        for seed in (5,17):
            result = signed_control(seed)
            if not args.details:
                result.pop("commands")
                result.pop("words")
            pprint(result)
        pprint(signed_component())
    if "dp" in modes:
        pprint(dependency_pairs())
    if "matrix" in modes:
        pprint(natural_matrix_search())
        pprint(nine_rule_certificate())
        pprint(arctic_ten_witness())
    if "arctic" in modes:
        pprint(arctic_search(conflicts=args.conflicts))
    if "quadratic" in modes:
        q = quadratic_search()
        if not args.details:
            core = q["f2_minimal_core"]
            q["f2_minimal_core"] = {k:v for k,v in core.items() if k != "ray"}
        pprint(q)
    if "context" in modes:
        for width in range(2,args.width+1):
            d = adjacency_density(width)
            assert d["optimal_frequency"] == {2:"1/18",3:"2/13",4:"82/391"}[width]
            if not args.details:
                for key in ("positive_weights","dual_support"):
                    d[key] = len(d[key])
            pprint(d)
        pprint([rotation_farkas(k) for k in (1,2,3,4,8,16,32)])
    if "refine" in modes:
        for width in (2,3):
            results = refined_f2_search(width)
            print("refined f2",width,results if args.details else dict(Counter(results.values())))
    if "tiles" in modes:
        linked_tiles(args.depth)
    if "join-audit" in modes:
        tile_join_audit()
    if "height" in modes:
        tile_height_sieve(args.bits,args.depth,args.bucket_bits)


if __name__ == "__main__":
    main()
