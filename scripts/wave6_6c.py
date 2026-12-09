#!/usr/bin/env python3
"""Wave 6C exact linked-tile join, independent controls, and trajectory replay."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from functools import lru_cache
from time import monotonic

from wave5_5c import B, M, tile_words


# Full modular terms are 216 bits. Retain [110,166) for the near join and
# [152,216) for its independent two-tile endpoint predictor.
PERIOD = B**8
CHOP = 110
KEY_MOD = 1 << 56
PAGE_COUNT = 4096
# Computational minimum from the exhaustive 132-bit run; replay checks its orbit.
LEAST_EIGHT = 485977965229965824089369059987345297272


def replay(seed, depth=9):
    if seed <= 0:
        raise ValueError('replay needs a positive integer')
    alphabet = {r: (w, c) for r, w, c in tile_words()}
    lo = Fraction(min(c for _, c in alphabet.values()), M-B)
    hi = Fraction(max(c for _, c in alphabet.values()), M-B)
    assert (lo, hi) == (Fraction(4147566280,253202761), Fraction(14836183480,253202761))
    rate = Fraction(M, B)
    interval = seed+lo, seed+hi
    x, path = seed, []
    for j in range(1, depth+1):
        if x % B not in alphabet:
            break
        source = x
        word, c = alphabet[x % B]
        for bit in word:
            assert x % 2 == int(bit)
            x = (3*x+1)//2 if x % 2 else x//2
        assert M*source+c == B*x and (B*x-c) % 243 == 0
        window = (x+lo)/rate**j, (x+hi)/rate**j
        assert interval[0] <= window[0] <= window[1] <= interval[1]
        interval = window
        path.append((source % B, c, word, x))
    return path


def raw_stopping(seed, limit=100000):
    for j in range(limit+1):
        if seed == 1:
            return j
        seed = 3*seed+1 if seed % 2 else seed//2
    return None


def terms_for(entries):
    return [[(-c * B**i * pow(M, -i-1, PERIOD)) % PERIOD for _, _, c in entries]
            for i in range(6)]


def prepare(entries):
    import numpy as np

    full = terms_for(entries)
    # D is the negative right triple. A seventh source has x6 congruent
    # to -M^6 floor(F/B^6) modulo B^2 and to 8 modulo 16. Thus subtract
    # 8 B^6 before the near join modulo 16 B^6.
    lifted = [[(v-(8*B**6 if i == 0 else 0)) % PERIOD if i < 3 else -v % PERIOD
               for v in row] for i, row in enumerate(full)]
    keys = [np.array([(v >> CHOP) % KEY_MOD for v in row], dtype=np.int64) for row in lifted]
    tops = [np.array([v >> 152 for v in row], dtype=np.uint64) for row in lifted]

    def pair_group(i):
        key = ((keys[i][:, None]+keys[i+1]) & (KEY_MOD-1)).ravel()
        order = np.argsort(key)
        key = key[order]
        top = (tops[i][:, None]+tops[i+1]).ravel()[order]
        return (np.r_[key, key+KEY_MOD], np.tile(top, 2), np.tile(order.astype(np.int32), 2),
                keys[i+2], tops[i+2])

    bits = np.zeros(B//(16*64), dtype=np.uint64)
    for r, _, _ in entries:
        assert r % 16 == 8
        index = r >> 4
        bits[index >> 6] |= np.uint64(1 << (index % 64))
    return full, (pair_group(0), pair_group(3), bits)


@lru_cache(maxsize=1)
def compiled_join():
    import numpy as np
    from numba import njit

    @njit(nogil=True)
    def join(page, bits, left, right, legal):
        lk, lt, li, lc, lct = left
        rk, rt, ri, rc, rct = right
        width = KEY_MOD//PAGE_COUNT
        tolerance = 1 << (bits-CHOP)
        start = page*width
        lower = start-3
        # Traverse sorted pair arrays in short consecutive subpages. The hash
        # chains for one subpage fit in cache. Advance cursors between subpages
        # so each of the 2,089 shifts needs only one initial binary search.
        subpages = 1 if len(lc) <= 32 else 32
        span = width//subpages
        shift = max(40 if len(lc) <= 32 else 22, bits-CHOP)
        length = span+tolerance+6
        heads = np.empty(1+(length >> shift), dtype=np.int32)
        lp = np.empty(len(lc), dtype=np.int64)
        rp = np.empty(len(rc), dtype=np.int64)
        lb = (lower-lc) & (KEY_MOD-1)
        rb = (start-rc) & (KEY_MOD-1)
        capacity = 0
        for k in range(len(lc)):
            lp[k] = np.searchsorted(lk, lb[k])
            capacity += np.searchsorted(lk, lb[k]+width+tolerance+6)-lp[k]
        for k in range(len(rc)):
            rp[k] = np.searchsorted(rk, rb[k])
        assert capacity < 2**31
        top = np.empty(capacity, dtype=np.uint64)
        ids = np.empty(capacity, dtype=np.int64)
        local = np.empty(capacity, dtype=np.int64)
        back = np.empty(capacity, dtype=np.int32)
        gain6 = np.uint64(GAIN6_MOD)
        hits = []
        for sub in range(subpages):
            heads[:] = -1
            slot = 0
            for k in range(len(lc)):
                begin = lb[k]+sub*span
                i = lp[k]
                stop = begin+length
                boundary = begin+span
                while i < len(lk) and lk[i] < stop:
                    key = lk[i]-begin
                    bucket = key >> shift
                    back[slot] = heads[bucket]
                    heads[bucket] = slot
                    top[slot] = lt[i]+lct[k]
                    ids[slot] = li[i]*len(lc)+k
                    local[slot] = key
                    slot += 1
                    if lk[i] < boundary:
                        lp[k] = i+1
                    i += 1
            for k in range(len(rc)):
                begin = rb[k]+sub*span
                i = rp[k]
                stop = begin+span
                while i < len(rk) and rk[i] < stop:
                    key = rk[i]-begin
                    high = rt[i]+rct[k]
                    last = key+tolerance+6
                    for bucket in range(key >> shift,1+(last >> shift)):
                        slot = heads[bucket]
                        while slot >= 0:
                            if key <= local[slot] <= last:
                                # 3+3 independent floors at bit 152 have error
                                # <3 in either direction. Round to nearest B^6.
                                q = ((top[slot]-high+np.uint64(512)) >> np.uint64(10))+np.uint64(8)
                                x6 = np.uint64(0)-gain6*q
                                r = (x6 & np.uint64(B-1)) >> np.uint64(4)
                                if (legal[r >> np.uint64(6)] >> (r & np.uint64(63))) & np.uint64(1):
                                    hits.append((ids[slot], ri[i]*len(rc)+k))
                            slot = back[slot]
                    i += 1
                rp[k] = i
        return hits

    return join


GAIN6_MOD = pow(M, 6, B**2)


def triplet(index, n):
    ij, k = divmod(index, n)
    i, j = divmod(ij, n)
    return i, j, k


def exact_page(page, bits, entries, full, prepared):
    alphabet = {r: c for r, _, c in entries}
    period6 = B**6
    seven = 0
    eight = []
    for left, right in compiled_join()(page, bits, *prepared):
        ks = triplet(left,len(entries))+triplet(right,len(entries))
        total = sum(row[k] for row,k in zip(full,ks))
        q, x = divmod(total,period6)
        if not 0 < x < 1 << bits:
            continue
        x6 = -GAIN6_MOD*q % (B**2)
        c = alphabet.get(x6 % B)
        if c is not None:
            seven += 1
            if ((M*x6+c)//B) % B in alphabet:
                eight.append(x)
    return seven, eight


def search(bits, first, pages, jobs):
    if not (CHOP <= bits <= 148 and 0 <= first < PAGE_COUNT and
            1 <= pages <= PAGE_COUNT-first and 1 <= jobs <= PAGE_COUNT):
        raise ValueError('unsupported height, page range or worker count')
    entries = tile_words()
    full, prepared = prepare(entries)
    seven, eight = 0, []
    start = monotonic()
    page_range = range(first,first+pages)
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        for page,(n,hits) in zip(page_range, workers.map(
                lambda p: exact_page(p,bits,entries,full,prepared), page_range)):
            seven += n
            eight.extend(hits)
            if hits:
                for x in sorted(hits):
                    assert len(replay(x,8)) == 8
                print('page',page,'eight-tile starts',sorted(hits),flush=True)
            if (page-first+1) % 32 == 0:
                print('completed',page-first+1,'pages, seven',seven,'eight',len(eight),
                      'seconds',round(monotonic()-start,1),flush=True)
    assert len(set(eight)) == len(eight)
    nine = [x for x in sorted(eight) if len(replay(x,9)) == 9]
    if (bits,first,pages) == (132,0,PAGE_COUNT):
        assert (seven,len(eight),min(eight),nine) == (1202986,16,LEAST_EIGHT,[])
    print('pages', (first,first+pages), 'of',PAGE_COUNT,'exclusive cutoff',2**bits,
          'seven',seven,'eight',len(eight),'least selected',min(eight,default=None),
          'nine-tile starts',nine,
          'seconds',round(monotonic()-start,1),flush=True)
    return seven, sorted(eight)


def audit():
    # Each control uses all eight tiles of a separately replayed witness.
    # Directly lift one base-B digit at a time, pruning on the monotonically
    # increasing nonnegative representatives. No modular-sum code is shared.
    alphabet = {r: (r, w, c) for r, w, c in tile_words()}
    for seed in (LEAST_EIGHT, 15154748726832997580278319524486882829016,
                 353200234152877260632160665531040103793368):
        entries = [alphabet[r] for r in sorted({row[0] for row in replay(seed,8)})]
        bits = seed.bit_length()
        height = 1 << bits
        levels = [1] + [0]*8
        exact = []

        def visit(j, x, y):
            if j == 8:
                exact.append(x)
                return
            for r, _, c in entries:
                digit = (r-y)*pow(M, -j, B) % B
                child = x+digit*B**j
                if child < height:
                    endpoint, rem = divmod(M*(y+M**j*digit)+c,B)
                    assert rem == 0 and child > 0
                    levels[j+1] += 1
                    visit(j+1, child, endpoint)

        visit(0,0,0)
        full, prepared = prepare(entries)
        count, found = 0, []
        for page in range(PAGE_COUNT):
            n, hits = exact_page(page,bits,entries,full,prepared)
            count += n
            found.extend(hits)
        assert count == levels[7] and sorted(found) == sorted(exact) and seed in exact
        print('restricted alphabet',len(entries),'bits',bits,'direct counts',levels,
              'join agrees; eight-tile starts',sorted(found),flush=True)
    audit_rounded_keys(alphabet)


def audit_rounded_keys(alphabet):
    """Compare the compiled prefilter with unchopped circular interval searches."""
    from bisect import bisect_left
    from itertools import product
    import numpy as np

    witness = 15154748726832997580278319524486882829016
    residues = {row[0] for row in replay(witness,8)}
    for r in sorted(alphabet):
        residues.add(r)
        if len(residues) == 33:
            break
    entries = [alphabet[r] for r in sorted(residues)]
    full, (left, right, legal) = prepare(entries)
    legal[:] = np.iinfo(np.uint64).max  # Exercise every near pair.
    modulus = 16*B**6
    bits = 148
    cutoff = 1 << bits
    triples = list(product(range(len(entries)),repeat=3))
    ls = [(sum(full[i][x] for i,x in enumerate(t))-8*B**6) % modulus for t in triples]
    ds = [-sum(full[i+3][x] for i,x in enumerate(t)) % modulus for t in triples]
    sorted_left = sorted((value,i) for i,value in enumerate(ls))
    sorted_left += [(value+modulus,i) for value,i in sorted_left]
    pages = {0,1,2,PAGE_COUNT-2,PAGE_COUNT-1,*range(0,PAGE_COUNT,97)}
    expected = {p: set() for p in pages}
    for j,(d,t) in enumerate(zip(ds,triples)):
        key = sum(((-full[i+3][x] % PERIOD) >> CHOP) for i,x in enumerate(t)) % KEY_MOD
        page = key//(KEY_MOD//PAGE_COUNT)
        if page in pages:
            low = bisect_left(sorted_left,(d,-1))
            high = bisect_left(sorted_left,(d+cutoff,-1))
            expected[page].update((i,j) for _,i in sorted_left[low:high])
    total = 0
    for p in sorted(pages):
        found = [(i,j) for i,j in compiled_join()(p,bits,left,right,legal)
                 if (ls[i]-ds[j]) % modulus < cutoff]
        assert len(found) == len(set(found)) and set(found) == expected[p]
        total += len(found)
    assert total > 0
    print('unchopped 33-symbol control',len(pages),'pages,',total,'near pairs',flush=True)


def rewriting():
    """Exact rejection tests for local and return features, followed by the proven clock rank."""
    from itertools import product
    from wave2_2c import binary_suffix, digit_rules, digit_value, local_rewrites
    from wave4_4c import signed_control
    from wave5_5c import carry_potential, positive_trace

    plus = digit_rules(3, 1)
    minus = digit_rules(3, -1)
    value = lru_cache(None)(lambda w: digit_value(3, w))
    words = [''.join(ds) for n in range(6) for ds in product('ft012', repeat=n)]
    edges = [(w, v) for w in words for _, v in local_rewrites(w, plus)]
    pairs = [(binary_suffix(n), binary_suffix(m)) for n, m in ((27,107),(27,890),(515,2051))]
    control = signed_control(17)['words']
    signed = [(u, v) for u, v in zip(control, control[1:]) if
              any(r == minus[1] and z == v for r, z in local_rewrites(u, minus))]

    # Consecutive unit L0 sources in the projection to actual marked firings;
    # include the first descent to one and force the intervening block nonempty.
    returns = []
    def step(n):
        return (3*n+1)//2 if n % 2 else n//2

    for seed in (7, 17, 27, 85, 97, 515, 871):
        n, length = seed, 0
        while n != 1:
            n, length = step(n), length+1
        marks = [u for rule,u,_ in positive_trace(seed,length) if rule == plus[8] and value(u)%3]
        returns.extend(zip(marks,marks[1:]))
    assert len(signed) == 7 and all(value(w)%3 for uv in returns for w in uv)

    @lru_cache(None)
    def weight(w):
        c = 0
        for d in w:
            c = c+1 if d in 'ft' else 2*c+3
        return c

    @lru_cache(None)
    def features(w, depth):
        n = y = value(w)
        for _ in range(depth):
            if y == 1:
                break
            y = step(y)
        return y*256//n, carry_potential(w), (n%9)-4

    # Bounded signed-coefficient family. All tests use exact integers.
    survivors = 0
    counts = dict(all=0, endpoint=0, signed=0, returns=0, weak=0)
    best = None
    for depth, a, b, c in product((1,2,4,8),(-2,-1,1,2),(-4,0,4),(-8,0,8)):
        def score(w):
            ratio, carry, unit = features(w,depth)
            return a*ratio + b*carry + c*unit + weight(w)
        counts['all'] += 1
        if any(score(u) <= score(v) for u,v in pairs):
            continue
        counts['endpoint'] += 1
        if sum(score(u)<score(v) for u,v in signed) < 3:
            continue
        counts['signed'] += 1
        if all(score(u)>score(v) for u,v in returns):
            counts['returns'] += 1
        bad = sum(score(u)<score(v) for u,v in edges)
        counts['weak'] += bad == 0
        survivors += all(score(u)>score(v) for u,v in returns) and bad == 0
        row = (bad,depth,a,b,c,next(((u,v) for u,v in edges if score(u)<score(v)),None))
        if best is None or row[:5] < best[:5]:
            best = row
    print('mixed words, positive edges, sampled unit return intervals',len(words),len(edges),len(returns))
    print('ratio/carry/residue family',counts,'all gates',survivors,'fewest failing edges',best)

    @lru_cache(None)
    def clock(h,n):
        if h == 0 or n == 1:
            return 0
        return 1+clock(h-1,step(n))

    W = 255
    def rank(h,w):
        d = clock(h,value(w))
        return d*(W+1) + (min(W,weight(w)) if d < h else W)

    def metrics(h):
        drops = [rank(h,u)-rank(h,v) for u,v in pairs]
        rises = [rank(h,v)-rank(h,u) for u,v in signed]
        return drops,rises

    chosen = next(h for h in range(101) if min(metrics(h)[0])>0 and
                  sum(z>0 for z in metrics(h)[1])>=3)
    for h in (chosen,80,160):
        drops,rises = metrics(h)
        weak_fail = sum(rank(h,u)<rank(h,v) for u,v in edges)
        strict_ret = sum(rank(h,u)>rank(h,v) for u,v in returns)
        print('clock horizon',h,'weight cap',W,'endpoint drops',drops,
              'signed odd deltas',rises,'positive failures',weak_fail,
              'strict unit returns',strict_ret,'of',len(returns))
        assert min(drops)>0 and sum(z>0 for z in rises)>=3 and weak_fail==0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['tiles','replay','audit','rewriting'])
    parser.add_argument('--bits',type=int,default=132)
    parser.add_argument('--first-page',type=int,default=0)
    parser.add_argument('--pages',type=int,default=32)
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--seed',type=int,default=LEAST_EIGHT,
                        help='positive start for replay, defaulting to the eight-tile minimum')
    args = parser.parse_args()
    if args.mode == 'tiles':
        search(args.bits,args.first_page,args.pages,args.jobs)
    elif args.mode == 'rewriting':
        rewriting()
    elif args.mode == 'audit':
        audit()
    else:
        print('source residues, offsets, chronological parities, endpoints', replay(args.seed))
        print('raw first hitting time', raw_stopping(args.seed))


if __name__ == '__main__':
    main()
