#!/usr/bin/env python3
"""Adaptive rewrite ranks and exact page joins for nine linked tiles.

The "frontier" mode exhausts six-term pages, "projected" indexes seventh-source
residues, "fixed" chooses the seventh tile, and "hunt" joins four two-tile lists.
"""

import argparse
from functools import lru_cache
from time import monotonic

from wave6_6c import B, M, raw_stopping, replay, tile_words


NINE_WITNESS = 122387416304408561016079870997849678733174072
FIXED_SEVENTH_WITNESS = 3112461555069875607170242380886278503616468184



def rewriting():
    """Compare the executable adaptive lexicographic rank on independent rewrite traces."""
    from itertools import product

    from wave2_2c import binary_suffix, digit_rules, digit_value, local_rewrites
    from wave4_4c import signed_control
    from wave5_5c import positive_trace

    def shortcut(n):
        return (3*n + 1)//2 if n % 2 else n//2

    @lru_cache(None)
    def rank(word, allowance=80):
        n = digit_value(3, word)
        weight = 0
        for digit in word:
            weight = weight+1 if digit in "ft" else 2*weight+3
        for time in range(allowance + n.bit_length() - 1):
            if n == 1:
                return 0, time, weight
            n = shortcut(n)
        return 1, 0, 0

    plus, minus = digit_rules(3, 1), digit_rules(3, -1)
    edges = strict = 0
    for length in range(6):
        for digits in product("ft012", repeat=length):
            word = "".join(digits)
            for _, target in local_rewrites(word, plus):
                assert rank(target) <= rank(word)
                strict += rank(target) < rank(word)
                edges += 1
    controls = [(27, 890), (27, 107), (515, 2051)]
    primary_drops = []
    for x, y in controls:
        a, b = rank(binary_suffix(x)), rank(binary_suffix(y))
        assert a[0] == b[0] == 0 and b < a
        primary_drops.append(a[1] - b[1])
    loop = signed_control(17)["words"]
    signed_deltas = []
    for u, v in zip(loop, loop[1:]):
        if (minus[1], v) in local_rewrites(u, minus):
            assert rank(v)[0] == rank(u)[0] == 0
            signed_deltas.append(rank(v)[1] - rank(u)[1])
    assert signed_deltas == [7,-1,56,-1,-55,45,-47]

    returns = captured = 0
    for seed in (7,17,27,85,97,515,871):
        y, time = seed, 0
        while y != 1:
            y, time = shortcut(y), time+1
        marks = [u for tag,u,_ in positive_trace(seed,time)
                 if tag == plus[8] and digit_value(3,u) % 3]
        for u,v in zip(marks,marks[1:]):
            assert rank(v) <= rank(u)
            if rank(u)[0] == 0:
                assert rank(v) < rank(u)
            captured += rank(v) < rank(u)
            returns += 1
    for h in range(257):
        for prefix, base_value in [("0t",7), ("0ttffttt",487)]:
            u = prefix + "f"*h
            v = "t" + u[1:]
            assert digit_value(3,u) == digit_value(3,v) == base_value << h
            assert (plus[8],v) in local_rewrites(u,plus)
            if base_value == 7:
                assert rank(u)[:2] == (0,11+h) and rank(v) < rank(u)
            else:
                assert rank(u) == rank(v) == (1,0,0)
                assert rank(u,83)[:2] == (0,90+h) and rank(v,83) < rank(u,83)
    print("positive edges", edges, "strict", strict, "weak violations", 0)
    print("primary drops", list(zip(controls,primary_drops)), "signed odd deltas", signed_deltas)
    print("strict unit returns",captured,"of",returns,"dyadic exponents checked",257)


def contributions(entries):
    period = B**9
    return [[(-c * B**j * pow(M, -j-1, period)) % period for _, _, c in entries]
            for j in range(8)]


def chop_at(bits):
    return min(152, bits-4)


def prepare(full, bits, page_bits):
    import numpy as np

    # For a cutoff below 156 bits the limb ends below bit 216. The final
    # arbitrary-precision check filters the additional candidates.
    chop = chop_at(bits)
    rows = [np.array([(v >> chop) % (1 << 64) for v in row], dtype=np.uint64)
            for row in full]
    f = bits - chop
    width = 1 << page_bits
    groups = []
    for j in range(0, 8, 2):
        values = (rows[j][:, None] + rows[j+1]).ravel()
        if j in (2, 6):
            bucket = ((values >> np.uint64(f)) & np.uint64(width-1)).astype(np.int32)
            order = np.argsort(bucket, kind="stable").astype(np.int32)
            ends = np.searchsorted(bucket[order], np.arange(width+1)).astype(np.int32)
            groups.append((values[order], order, ends))
        else:
            groups.append(values)
    return tuple(groups)


@lru_cache(maxsize=1)
def kernel():
    import numpy as np
    from numba import njit

    @njit(nogil=True)
    def join(groups, f, b, page):
        aa, (bb, bid, bend), cc, (dd, did, dend) = groups
        page_mask = (1 << b)-1
        shift = np.uint64(f)
        high_shift = np.uint64(f+b)
        threshold = np.uint64(1 << f)
        bucket_mask = np.uint64(page_mask)
        max_u64 = np.uint64(0xffffffffffffffff)
        upper_bits = 64-f-b
        # Chain equal upper keys. Hash collisions are filtered by the
        # full modular difference before a tuple ever leaves this join.
        slots = 8
        while slots < upper_bits and 1 << slots < len(aa)*len(bb) >> b:
            slots += 1
        heads = np.full(1 << slots, -1, dtype=np.int32)
        mask = np.uint64(len(heads)-1)
        # Count a conservative capacity for the two possible carry branches.
        capacity = 0
        for a in aa:
            r = int((a >> shift) & bucket_mask)
            for carry in range(2):
                k = (page-r-carry) & page_mask
                capacity += bend[k+1]-bend[k]
        if capacity >= 2**31:
            raise ValueError("page exceeds 32-bit chain capacity; increase --page-bits")
        lv = np.empty(capacity, dtype=np.uint64)
        lid = np.empty(capacity, dtype=np.int64)
        prev = np.empty(capacity, dtype=np.int32)
        count = 0
        for i in range(len(aa)):
            a = aa[i]
            r = int((a >> shift) & bucket_mask)
            for carry in range(2):
                k = (page-r-carry) & page_mask
                for j in range(bend[k], bend[k+1]):
                    total = a+bb[j]
                    if int((total >> shift) & bucket_mask) == page:
                        h = int((total >> high_shift) & mask)
                        prev[count] = heads[h]
                        heads[h] = count
                        lv[count] = total
                        lid[count] = np.int64(i)*len(bb)+bid[j]
                        count += 1
        results = []
        for i in range(len(cc)):
            c = cc[i]
            cr = int((c >> shift) & bucket_mask)
            # The right page is -page, -page-1 or -page-2.
            # Sum the two uncarried page digits first, then test the carry.
            for delta in range(4):
                k = (-page-cr-delta) & page_mask
                for j in range(dend[k], dend[k+1]):
                    right = c+dd[j]
                    dist = int((right >> shift) & bucket_mask)
                    if (page+dist+2) & page_mask > 2:
                        continue
                    # A+B must be in [-right-7,-right+threshold) on the
                    # 64-bit circle. This arc intersects at most two upper keys.
                    origin = np.uint64(0)-right
                    first = (origin-np.uint64(7)) >> high_shift
                    last = (origin+threshold-np.uint64(1)) >> high_shift
                    for branch in range(1 + int(first != last)):
                        high = first if branch == 0 else last
                        slot = heads[int(high & mask)]
                        while slot >= 0:
                            value = lv[slot]
                            if (value >> high_shift) == high:
                                diff = value+right
                                if diff < threshold or diff >= max_u64-np.uint64(6):
                                    results.append((lid[slot], np.int64(i)*len(dd)+did[j]))
                            slot = prev[slot]
        return count, results

    return join


def unpack(index, size):
    digits = []
    for _ in range(4):
        index, digit = divmod(index, size)
        digits.append(digit)
    return digits[::-1]


def scan_page(page, entries, full, groups, bits, page_bits, prepend=False):
    alphabet = {r for r, _, _ in entries}
    previous = {c % M: c for _, _, c in entries}
    assert len(previous) == len(entries)
    n = len(entries)
    scale = B**8
    gain8 = pow(M, 8, B)
    left_count, pairs = kernel()(groups, bits-chop_at(bits), page_bits, page)
    eight = 0
    low_eight = 0
    nine = []
    reverse = []
    for left, right in pairs:
        digits = unpack(left, n)+unpack(right, n)
        q, x = divmod(sum(row[d] for row, d in zip(full, digits)), scale)
        if 0 < x < 1 << bits:
            eight += 1
            low_eight += x < 1 << 148
            if (-gain8*q) % B in alphabet:
                assert len(replay(x, 9)) == 9
                nine.append(x)
            if prepend and (c := previous.get((B*x) % M)) is not None:
                parent = (B*x-c)//M
                if parent > 0:
                    assert len(replay(parent, 9)) == 9
                    reverse.append(parent)
    return left_count, eight, low_eight, sorted(nine), sorted(reverse)


def search(bits, page_bits, first, pages, jobs, prepend=False):
    from concurrent.futures import ThreadPoolExecutor

    if not (132 <= bits < 192 and 3 <= page_bits <= 26 and bits-chop_at(bits)+page_bits < 63
            and 0 <= first < first+pages <= 1 << page_bits and jobs > 0):
        raise ValueError("invalid bit widths, page interval or job count")
    entries = tile_words()
    full = contributions(entries)
    groups = prepare(full, bits, page_bits)
    t = monotonic()
    totals = [0, 0, 0]
    nine = []
    reverse = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        indices = range(first, first+pages)
        for p, (lc, num, low, hits, parents) in zip(indices, pool.map(
                lambda p: scan_page(p, entries, full, groups, bits, page_bits, prepend), indices)):
            totals = [x+y for x, y in zip(totals, (lc,num,low))]
            nine.extend(hits)
            reverse.extend(parents)
            print("page",p,"left",lc,"eight",num,"eight below 2^148",low,
                  "nine",hits,"prepended",parents,"seconds",round(monotonic()-t,2),flush=True)
    print("pages", (first,first+pages), "of", 1 << page_bits, "cutoff", bits,
          "left, eight, eight below 2^148", totals,
          "nine",len(nine),"least on pages",min(nine,default=None),
          "prepended",len(reverse),"least prepended",min(reverse,default=None),flush=True)


def audit():
    """Exhaust every page on a witness subalphabet; compare with digit lifting."""
    from wave6_6c import LEAST_EIGHT

    seed = LEAST_EIGHT
    original = {r: (r, w, c) for r, w, c in tile_words()}
    entries = [original[r] for r in sorted({t[0] for t in replay(seed, 8)})]
    full = contributions(entries)
    inverse = [pow(M, -i, B) for i in range(8)]
    for bits in (148, 160, 168):
        height = 1 << bits
        direct = set()

        def extend(j, x, y):
            if j == 8:
                direct.add(x)
                return
            for r, _, c in entries:
                digit = (r-y)*inverse[j] % B
                nx = x+digit*B**j
                if nx < height:
                    ny, rem = divmod(M*(y+M**j*digit)+c, B)
                    assert rem == 0
                    extend(j+1, nx, ny)

        extend(0, 0, 0)
        b = 3
        groups = prepare(full, bits, b)
        joined = []
        for page in range(1 << b):
            _, pairs = kernel()(groups, bits-chop_at(bits), b, page)
            for left, right in pairs:
                digits = unpack(left,len(entries))+unpack(right,len(entries))
                x = sum(row[d] for row,d in zip(full,digits)) % B**8
                if 0 < x < height:
                    joined.append(x)
        assert len(joined) == len(set(joined)) and set(joined) == direct and seed in direct
        print("restricted alphabet",len(entries),"bits",bits,"eight",len(joined),
              "all pages agree with direct digit lifting",flush=True)


def rounding_control():
    """Compare all emitted IDs with a full-precision brute-force cyclic sum."""
    from itertools import product
    from random import Random

    rng = Random(7)
    n, b, bits = 6, 3, 168
    modulus = B**8
    low_mask = (1 << 152)-1
    target = (0, 1, (1 << bits)-1, 1 << bits, (1 << bits)+1, modulus-1)
    terms = [[(rng.getrandbits(64) << 152) | low_mask for _ in range(n)] for _ in range(7)]
    terms.append([(v-sum(row[i] for row in terms)) % modulus for i,v in enumerate(target)])
    groups = prepare(terms, bits, b)
    joined = []
    for page in range(1 << b):
        _, pairs = kernel()(groups, bits-chop_at(bits), b, page)
        for left, right in pairs:
            ds = tuple(unpack(left,n)+unpack(right,n))
            if 0 < sum(row[d] for row,d in zip(terms, ds)) % modulus < 1 << bits:
                joined.append(ds)
    expected = {ds for ds in product(range(n),repeat=8)
                if 0 < sum(row[d] for row,d in zip(terms, ds)) % modulus < 1 << bits}
    assert len(joined) == len(set(joined)) and set(joined) == expected
    assert {(1,)*8,(2,)*8} <= expected
    print("circular carry control:",n**8,"tuples,",len(expected),"positive in range",
          flush=True)


@lru_cache(maxsize=1)
def projected_kernel():
    """Group by a height interval and by low digits of the seventh source."""
    import numpy as np
    from numba import njit
    from wave6_6c import CHOP, GAIN6_MOD, KEY_MOD, PAGE_COUNT

    @njit(nogil=True)
    def join(page, bits, p, left, right, legal, projections, offsets):
        lk, lt, li, lc, lct = left
        rk, rt, ri, rc, rct = right
        width = KEY_MOD//PAGE_COUNT
        threshold = 1 << (bits-CHOP)
        start = page*width
        anchor = np.uint64((start >> (152-CHOP)) & 1023)
        subwidth = max(threshold, 1 << 34)
        left_base = (start-3-lc) & (KEY_MOD-1)
        right_base = (start-rc) & (KEY_MOD-1)
        lp = np.empty(len(lc), dtype=np.int64)
        rp = np.empty(len(rc), dtype=np.int64)
        capacity = 0
        for k in range(len(lc)):
            lp[k] = np.searchsorted(lk,left_base[k])
            capacity += np.searchsorted(lk,left_base[k]+width+threshold+6)-lp[k]
            rp[k] = np.searchsorted(rk,right_base[k])
        gain = np.uint64(GAIN6_MOD)
        mask = (1 << (p-4))-1
        heads = np.empty(mask+1,dtype=np.int32)
        previous = np.empty(capacity,dtype=np.int32)
        xpart = np.empty(capacity,dtype=np.uint64)
        local = np.empty(capacity,dtype=np.int64)
        ids = np.empty(capacity,dtype=np.int64)
        candidates = []
        for sub in range(width//subwidth):
            heads[:] = -1
            count = 0
            for k in range(len(lc)):
                begin = left_base[k]+sub*subwidth
                i = lp[k]
                while i < len(lk) and lk[i] < begin+subwidth+threshold+6:
                    top = lt[i]+lct[k]
                    q = ((top-anchor+np.uint64(512)) >> np.uint64(10))+np.uint64(8)
                    u = np.uint64(0)-gain*q
                    bucket = int((u >> np.uint64(4)) & np.uint64(mask))
                    previous[count] = heads[bucket]
                    heads[bucket] = count
                    xpart[count] = u
                    local[count] = lk[i]-begin
                    ids[count] = li[i]*len(lc)+k
                    count += 1
                    if lk[i] < begin+subwidth:
                        lp[k] = i+1
                    i += 1
            for k in range(len(rc)):
                begin = right_base[k]+sub*subwidth
                i = rp[k]
                while i < len(rk) and rk[i] < begin+subwidth:
                    key = rk[i]-begin
                    top = rt[i]+rct[k]
                    q = (top-anchor+np.uint64(512)) >> np.uint64(10)
                    v = np.uint64(0)-gain*q
                    shift = int(((v+np.uint64(8)) >> np.uint64(4)) & np.uint64(mask))
                    for projection in projections:
                        position = heads[(shift+projection) & mask]
                        while position >= 0:
                            if key <= local[position] <= key+threshold+6:
                                endpoint = xpart[position]-v
                                r = (endpoint & np.uint64(B-1)) >> np.uint64(4)
                                if (endpoint & np.uint64(15) == np.uint64(8) and
                                    (legal[r >> np.uint64(6)] >> (r & np.uint64(63))) & np.uint64(1)):
                                    c = offsets[r]
                                    r7 = ((np.uint64(M)*endpoint+c) >> np.uint64(27)) & np.uint64(B-1)
                                    idx = r7 >> np.uint64(4)
                                    if (r7 & np.uint64(15) == np.uint64(8) and
                                        (legal[idx >> np.uint64(6)] >> (idx & np.uint64(63))) & np.uint64(1)):
                                        candidates.append((ids[position],ri[i]*len(rc)+k))
                            position = previous[position]
                    i += 1
                rp[k] = i
        return candidates

    return join


def projected_search(bits, p, first, pages, jobs, entries=None, expected=None, prepend=False):
    from concurrent.futures import ThreadPoolExecutor
    import numpy as np
    from wave6_6c import GAIN6_MOD, PAGE_COUNT, prepare as prepare_six, triplet

    if not (132 <= bits <= 148 and 8 <= p <= 23 and jobs > 0 and
            0 <= first < first+pages <= PAGE_COUNT):
        raise ValueError("invalid projected scan bounds")
    entries = tile_words() if entries is None else entries
    full, prepared = prepare_six(entries)
    by_residue = {r: c for r, _, c in entries}
    by_trits = {c % M: c for c in by_residue.values()}
    assert len(by_trits) == len(by_residue)
    projections = np.array(sorted({(r % (1 << p)) >> 4 for r in by_residue}), dtype=np.int32)
    offsets = np.zeros(B//16,dtype=np.uint64)
    for r,c in by_residue.items():
        offsets[r >> 4] = c

    def scan(page):
        found = []
        for l, r in projected_kernel()(page,bits,p,*prepared,projections,offsets):
            digits = triplet(l,len(entries))+triplet(r,len(entries))
            q,x = divmod(sum(row[d] for row,d in zip(full,digits)),B**6)
            end = (-GAIN6_MOD*q) % (B**2)
            c = by_residue.get(end % B)
            if 0 < x < 1 << bits and c is not None and ((M*end+c)//B) % B in by_residue:
                found.append(x)
        return found

    total, nine = 0, []
    t = monotonic()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        indices = range(first,first+pages)
        for page, found in zip(indices, pool.map(scan,indices)):
            assert len(found) == len(set(found))
            total += len(found)
            if expected is not None:
                assert pages == 1 and set(found) == set(expected)
            deep, reverse = [], []
            for x in found:
                depth = len(replay(x,9))
                assert depth >= 8
                if depth == 9:
                    deep.append(x)
                if prepend and (c := by_trits.get(B*x % M)) is not None and c < B*x:
                    pred = (B*x-c)//M
                    assert len(replay(pred,9)) == 9
                    reverse.append(pred)
            nine.extend(deep)
            nine.extend(reverse)
            print("projected page",page,"eight",len(found),"least",min(found,default=None),
                  "nine",sorted(deep),"prepended",sorted(reverse),"seconds",round(monotonic()-t,2),flush=True)
    print("projected pages",(first,first+pages),"of",PAGE_COUNT,"cutoff",bits,
          "projection",p,"classes",len(projections),"eight",total,"nine",sorted(nine),flush=True)
    return total, nine


def projected_control():
    """Revisit witness and wraparound pages with the unprojected six-term join."""
    from wave6_6c import (CHOP, KEY_MOD, LEAST_EIGHT, PAGE_COUNT, PERIOD, exact_page,
                          prepare as prepare_six)

    seed = LEAST_EIGHT
    by_residue = {r: (r,w,c) for r,w,c in tile_words()}
    path = replay(seed,8)
    entries = [by_residue[r] for r in sorted({row[0] for row in path})]
    ids = {r:i for i,(r,_,_) in enumerate(entries)}
    full, prepared = prepare_six(entries)
    key = sum((-full[j][ids[path[j][0]]] % PERIOD) >> CHOP for j in range(3,6)) % KEY_MOD
    witness_page = key//(KEY_MOD//PAGE_COUNT)
    for page in sorted({0,PAGE_COUNT-1,witness_page}):
        _, want = exact_page(page,148,entries,full,prepared)
        count, nine = projected_search(148,18,page,1,1,entries,expected=want)
        assert count == len(want) and not nine
        assert page != witness_page or want == [seed]
    print("projected seventh-source buckets agree on witness and boundary pages",flush=True)


def fixed_seventh(bits, tile, first, pages, jobs, entries=None, expected=None):
    """Fix tile seven; index its 31-bit cylinder including tile eight's marker."""
    from concurrent.futures import ThreadPoolExecutor
    import numpy as np
    from wave6_6c import KEY_MOD, PAGE_COUNT, compiled_join, triplet

    entries = tile_words() if entries is None else entries
    if not (138 <= bits <= 175 and 0 <= first < first+pages <= PAGE_COUNT
            and jobs > 0 and 0 <= tile < len(entries)):
        raise ValueError("invalid fixed-seventh search parameters")
    alphabet = {r:c for r,_,c in entries}
    period = B**9
    full = contributions(entries)
    fixed = full[6][tile]
    # The final term and marker shift can be attached to any left summand.
    lifted = [[(v + (fixed-8*B**7 if i == 2 else 0)) % period if i < 3
               else -v % period for v in row] for i,row in enumerate(full[:6])]
    keys = [np.array([(v >> 137) % KEY_MOD for v in row],dtype=np.int64) for row in lifted]
    tops = [np.array([v >> 179 for v in row],dtype=np.uint64) for row in lifted]

    def pairs(i):
        key = ((keys[i][:,None]+keys[i+1]) & (KEY_MOD-1)).ravel()
        order = np.argsort(key)
        val = key[order]
        top = (tops[i][:,None]+tops[i+1]).ravel()[order]
        return np.r_[val,val+KEY_MOD], np.tile(top,2), np.tile(order.astype(np.int32),2), keys[i+2],tops[i+2]

    legal = np.zeros(B//(16*64),dtype=np.uint64)
    # The inherited prefilter tests -M^6*q. Multiply its target residues
    # by M^-1 so it recognizes precisely the required -M^7*q at tile eight.
    inv = pow(M,-1,B)
    for r in alphabet:
        t = (r*inv) % B
        assert t % 16 == 8
        u = t >> 4
        legal[u >> 6] |= np.uint64(1 << (u & 63))
    left, right = pairs(0), pairs(3)
    gain = pow(M,7,B**2)
    reverse = {c % M:c for c in alphabet.values()}
    assert len(reverse) == len(alphabet)

    def scan(page):
        eight = 0
        checked = set()
        nine, prepended = [], []
        for a,b in compiled_join()(page,bits-27,left,right,legal):
            ds = triplet(a,len(entries))+triplet(b,len(entries))
            q,x = divmod(fixed+sum(row[d] for row,d in zip(full,ds)), B**7)
            y = -gain*q % (B**2)
            c = alphabet.get(y % B)
            if not 0 < x < 1 << bits or c is None:
                continue
            eight += 1
            if expected is not None:
                checked.add(x)
            if ((M*y+c)//B) % B in alphabet:
                assert len(replay(x,9)) == 9
                nine.append(x)
            if (prior := reverse.get(B*x % M)) is not None and B*x > prior:
                pred = (B*x-prior)//M
                assert len(replay(pred,9)) == 9
                prepended.append(pred)
        if expected is not None:
            assert pages == 1 and len(checked) == eight and checked == set(expected)
        return eight, nine, prepended

    total = 0
    nine, prepended = [], []
    t = monotonic()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        indices = range(first,first+pages)
        for page,(n,forward,back) in zip(indices,pool.map(scan,indices)):
            total += n
            nine.extend(forward)
            prepended.extend(back)
            if forward or back or (page-first+1) % 32 == 0:
                print("fixed seventh",tile,"page",page,"cumulative eight",total,
                      "new nine",forward,"prepended",back,"seconds",round(monotonic()-t,2),flush=True)
    print("fixed seventh",tile,"source residue",entries[tile][0],"pages",(first,first+pages),
          "cutoff",bits,"eight",total,"nine",sorted(nine),"prepended",sorted(prepended),flush=True)
    return total,nine,prepended


def fixed_control():
    from wave6_6c import KEY_MOD, LEAST_EIGHT, PAGE_COUNT

    by_residue = {r:(r,w,c) for r,w,c in tile_words()}
    path = replay(LEAST_EIGHT,8)
    entries = [by_residue[r] for r in sorted({t[0] for t in path})]
    ids = {r:i for i,(r,_,_) in enumerate(entries)}
    full = contributions(entries)
    triple = sum((-full[j][ids[path[j][0]]] % B**9) >> 137 for j in range(3,6))
    page = (triple % KEY_MOD)//(KEY_MOD//PAGE_COUNT)
    seven = ids[path[6][0]]
    eight,hits,reverse = fixed_seventh(148,seven,page,1,1,entries,expected=[LEAST_EIGHT])
    assert (eight,hits,reverse) == (1,[],[])
    print("fixed-seventh kernel replays the eight-symbol control",flush=True)

    path = replay(FIXED_SEVENTH_WITNESS,10)
    assert len(path) == 9 and raw_stopping(FIXED_SEVENTH_WITNESS) == 1568
    entries = [by_residue[r] for r in sorted({t[0] for t in path})]
    ids = {r:i for i,(r,_,_) in enumerate(entries)}
    full = contributions(entries)
    tail = path[1:]
    triple = sum((-full[j][ids[tail[j][0]]] % B**9) >> 137 for j in range(3,6))
    page = (triple % KEY_MOD)//(KEY_MOD//PAGE_COUNT)
    eight,hits,reverse = fixed_seventh(156,ids[tail[6][0]],page,1,1,entries,
                                       expected=[path[0][3]])
    assert (eight,hits,reverse) == (1,[],[FIXED_SEVENTH_WITNESS])
    print("fixed-seventh reverse lookup recovers the nine-tile witness",flush=True)


def target_zone_control():
    """Rejoin both nine-word alphabets on the original projected pages."""
    by_residue = {r: (r,w,c) for r,w,c in tile_words()}
    cases = [
        (NINE_WITNESS, 223, 1783, 1702515540463449983448622895614077018699666015302,
         (0x7abddb8, 0x775dd78, 0x5bbdee8, 0x7bb76e8, 0x577bd78,
          0x5ddedd8, 0x75d7778, 0x7abb778, 0x6dbd778)),
        (178664574236373362359414574646457102393622344, 211, 1463,
         2485379815610621956290159089540826153023680952546,
         (0x7b75de8, 0x77b5bd8, 0x6f6eeb8, 0x76af7b8, 0x76bb7b8,
          0x776eb78, 0x775db78, 0x7babd78, 0x7b6ed78)),
    ]
    for seed, page, first_hit, endpoint, masks in cases:
        path = replay(seed,10)
        assert tuple(int(w[::-1],2) for _,_,w,_ in path) == masks
        assert path[-1][3] == endpoint and raw_stopping(seed) == first_hit
        entries = [by_residue[r] for r in sorted({row[0] for row in path})]
        eight, nine = projected_search(148,20,page,1,1,entries,expected=[seed])
        assert eight == 1 and nine == [seed]
        print("target-zone witness",seed,"page",page,"bits",seed.bit_length(),
              "first ordinary hit",first_hit,flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("hunt","frontier","projected","fixed","replay","rewriting","audit"))
    parser.add_argument("--bits", type=int, help="exclusive power-of-two cutoff")
    parser.add_argument("--page-bits", type=int, default=22)
    parser.add_argument("--first-page", type=int, default=0)
    parser.add_argument("--pages", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--projection", type=int, default=20)
    parser.add_argument("--tile", type=int, default=0, help="zero-based seventh tile in source residue order")
    parser.add_argument("--seed", type=int, default=NINE_WITNESS, help="positive replay start")
    parser.add_argument("--prepend", action="store_true", help="also test exact tile predecessors")
    args = parser.parse_args()
    if args.mode == "hunt":
        search(168 if args.bits is None else args.bits, args.page_bits,
               args.first_page, args.pages, args.jobs, args.prepend)
    elif args.mode == "frontier":
        from wave6_6c import LEAST_EIGHT, PAGE_COUNT, search as six_term_search
        bits = 144 if args.bits is None else args.bits
        seven, eight = six_term_search(bits,args.first_page,args.pages,args.jobs)
        if (bits,args.first_page,args.pages) == (134,0,PAGE_COUNT):
            assert (seven,len(eight),min(eight)) == (4816291,69,LEAST_EIGHT)
            assert all(len(replay(x,9)) == 8 for x in eight)
    elif args.mode == "fixed":
        fixed_seventh(158 if args.bits is None else args.bits,args.tile,
                      args.first_page,args.pages,args.jobs)
    elif args.mode == "projected":
        projected_search(148 if args.bits is None else args.bits,args.projection,
                         args.first_page,args.pages,args.jobs,prepend=args.prepend)
    elif args.mode == "replay":
        if args.seed is None or args.seed <= 0:
            parser.error("replay requires a positive --seed")
        path = replay(args.seed, 10)
        print("tiles",len(path),"first raw hit",raw_stopping(args.seed))
        for r,c,w,y in path:
            print(r,c,hex(int(w[::-1],2)),y)
    elif args.mode == "rewriting":
        rewriting()
    else:
        audit()
        rounding_control()
        projected_control()
        fixed_control()
        target_zone_control()


if __name__ == "__main__":
    main()
