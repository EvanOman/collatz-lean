#!/usr/bin/env python3
"""Wave 5C integer joins and mixed-radix rewriting experiments."""

from fractions import Fraction
from functools import lru_cache
from itertools import product

B = 2**27
M = 3**18
PAGE_COUNT = 4096
KEY_BITS = 56
KEY_MOD = 1 << KEY_BITS
CHOP = 162 - KEY_BITS
# Exhaustive 4096-page search with cutoff 2^115; independently replayed below.
LEAST_SEVEN = 3024181670282637796159146197779288


@lru_cache(maxsize=1)
def tile_words():
    from wave2_2d import _greedy_alphabet
    from wave3_3c import tile_offset

    words = dict(item for group in _greedy_alphabet() for item in group)
    assert len(words) == 2089
    return [(r, word, tile_offset(word)) for r, word in sorted(words.items())]


def tile_replay(seed):
    """Replay the actual parity steps, the CRT check and all nested sharp real windows."""
    if seed < 1:
        raise ValueError("the tile replay requires a positive integer start")
    entries = {r: (word, c) for r, word, c in tile_words()}
    lower = Fraction(min(c for _, c in entries.values()), M-B)
    upper = Fraction(max(c for _, c in entries.values()), M-B)
    rate = Fraction(M, B)
    source = seed
    interval = seed + lower, seed + upper
    path = []
    for j in range(1, 8):
        r = source % B
        if r not in entries:
            break
        word, c = entries[r]
        x = source
        for digit in word:
            assert int(digit) == x % 2
            x = (3*x+1)//2 if x % 2 else x//2
        assert len(word) == 27 and word.count("1") == 18
        assert B*x == M*source+c and (B*x-c) % 243 == 0
        window = (x+lower)/rate**j, (x+upper)/rate**j
        assert interval[0] <= window[0] <= window[1] <= interval[1]
        interval = window
        path.append((r, c, int(word[::-1], 2), x))
        source = x
    return path


def _terms(entries):
    """If B*x[i+1]=M*x[i]+C[i], then x[0]=sum(-B^i*C[i]/M^(i+1)) mod B^6.

    All inverses are modular, and the tile offsets can be selected independently.
    The parity-to-residue bijection makes distinct six-word starts disjoint.
    """
    period = B**6
    return [[(-c * B**i * pow(M, -i-1, period)) % period for _, _, c in entries]
            for i in range(6)]


def _pair_index(a, b):
    """Double the sorted circular keys so each shifted page is a contiguous slice."""
    import numpy as np

    keys = (a[:, None] + b) & (KEY_MOD-1)
    flat = keys.ravel()
    order = np.argsort(flat)
    keys = flat[order]
    return (np.concatenate([keys, keys+KEY_MOD]), np.tile(order.astype(np.int32), 2))


@lru_cache(maxsize=1)
def _page_kernel():
    from numba import njit
    import numpy as np

    @njit(nogil=True)
    def join(page, tolerance, a, a_ids, b, b_ids, c, d):
        # The estimated keys A and D each omit a carry in [0,2] at the chopping
        # point. If the modular integer difference is in [0,H), A-D lies in
        # [-3,ceil(H/2^CHOP)+3]. The exact test is performed by the caller.
        page_width = KEY_MOD // PAGE_COUNT
        start = page*page_width
        low = start-3
        length = page_width+tolerance+6
        bin_bits = 40 if len(c) <= 32 else 23
        heads = np.full(1+(length >> bin_bits), -1, dtype=np.int32)
        bounds = np.empty((len(c), 2), dtype=np.int64)
        total = 0
        for k in range(len(c)):
            begin = (low-c[k]) & (KEY_MOD-1)
            i = np.searchsorted(a, begin)
            stop = np.searchsorted(a, begin+length)
            bounds[k, 0], bounds[k, 1] = i, stop
            total += stop-i
        assert total < 2**31  # Linked-list slots are signed int32.
        keys = np.empty(total, dtype=np.int64)
        ids = np.empty(total, dtype=np.int64)
        back = np.empty(total, dtype=np.int32)
        slot = 0
        for k in range(len(c)):
            begin = (low-c[k]) & (KEY_MOD-1)
            for i in range(bounds[k, 0], bounds[k, 1]):
                key = a[i]-begin
                bucket = key >> bin_bits
                back[slot] = heads[bucket]
                heads[bucket] = slot
                keys[slot] = key
                ids[slot] = a_ids[i]*len(c)+k
                slot += 1
        results = []
        for k in range(len(d)):
            begin = (start-d[k]) & (KEY_MOD-1)
            first = np.searchsorted(b, begin)
            stop = np.searchsorted(b, begin+page_width)
            for i in range(first, stop):
                key = b[i]-begin
                # Low is start-3, so relative candidate keys begin at key.
                last = key+tolerance+6
                for bucket in range(key >> bin_bits, 1+(last >> bin_bits)):
                    j = heads[bucket]
                    while j >= 0:
                        if key <= keys[j] <= last:
                            results.append((ids[j], b_ids[i]*len(d)+k))
                        j = back[j]
        return results

    return join


def _indices(packed, size):
    pair, k = divmod(packed, size)
    i, j = divmod(pair, size)
    return i, j, k


def _prepare(entries):
    import numpy as np

    terms = _terms(entries)
    chopped = [np.array([((v if i < 3 else -v) % B**6) >> CHOP for v in row],
                        dtype=np.int64) for i, row in enumerate(terms)]
    a, a_ids = _pair_index(*chopped[:2])
    b, b_ids = _pair_index(*chopped[3:5])
    full_terms = [[(-entry[2] * B**i * pow(M, -i-1, B**7)) % B**7
                   for entry in entries] for i in range(6)]
    return (terms, full_terms), (a, a_ids, b, b_ids, chopped[2], chopped[5])


def _page_candidates(page, bits, entries, terms, data):
    from bisect import bisect_left

    height = 1 << bits
    period = B**6
    size = len(entries)
    tolerance = (height+(1 << CHOP)-1) >> CHOP
    found = _page_kernel()(page, tolerance, *data)
    # The six-tile endpoint modulo B determines whether the seventh word is present.
    # That residue is obtained directly from the affine equality, taking
    # the signed difference between the seed and the full 189-bit lifted sum.
    residues = [r for r, _, _ in entries]
    seventh = []
    six_count = 0
    gain = pow(M, 6, B)
    _, full_terms = terms
    for packed_left, packed_right in found:
        indices = _indices(packed_left, size) + _indices(packed_right, size)
        full = sum(row[k] for row, k in zip(full_terms, indices))
        seed = full % period
        if 0 < seed < height:
            six_count += 1
            r = (-gain*(full//period)) % B
            k = bisect_left(residues, r)
            if k < size and residues[k] == r:
                seventh.append(seed)
    return six_count, sorted(seventh)


def search_tiles(bits=120, first_page=0, pages=32, jobs=1):
    """Partition by the estimated right-triple key; all pages cover all six-word prefixes."""
    from concurrent.futures import ThreadPoolExecutor
    from time import monotonic

    if not (1 <= bits <= 148 and 0 <= first_page < PAGE_COUNT
            and 1 <= pages <= PAGE_COUNT-first_page and jobs >= 1):
        raise ValueError("invalid height, page range, or job count")
    started = monotonic()
    entries = tile_words()
    terms, data = _prepare(entries)
    selected = range(first_page, first_page+pages)

    def run(page):
        return _page_candidates(page, bits, entries, terms, data)

    six, seven = 0, []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for page, (count, hits) in zip(selected, pool.map(run, selected)):
            six += count
            seven.extend(hits)
            if pages > 128 and (hits or (page+1) % 512 == 0):
                print("through page", page, "six", six, "best seven",
                      min(seven, default=None), flush=True)
    assert len(seven) == len(set(seven))
    if (bits, first_page, pages) == (115, 0, PAGE_COUNT):
        assert six == 591054 and len(seven) == 13 and min(seven) == LEAST_SEVEN
    print("pages", (first_page, first_page+pages), "of", PAGE_COUNT,
          "exclusive height", 2**bits, "six", six, "seven", len(seven),
          "seconds", round(monotonic()-started, 2), flush=True)
    if seven:
        seed = min(seven)
        print("least in selected pages", seed, "all seven-tile starts", sorted(seven))
        legal = {r for r, _, _ in entries}
        eight = []
        min_path = None
        for witness in sorted(seven):
            path = tile_replay(witness)
            assert len(path) == 7
            if witness == seed:
                min_path = path
            if path[-1][-1] % B in legal:
                eight.append(witness)
        print("replayed minimum (source residue, offset, parity mask, endpoint)", min_path)
        print("eight-tile starts in selected pages", eight)
    return six, sorted(seven)


def audit_tiles():
    """Exhaust all seven-tile words in the witness alphabets by direct radix lifts."""
    entries_by_r = {row[0]: row for row in tile_words()}
    controls = [
        ([67967960, 96183000, 59812408, 43377528, 127718616, 97882840], 100),
        ([110117688, 32151416, 88178520, 72794936, 50172632, 1409912, 8918232], 120),
        ([r for r, _, _, _ in tile_replay(LEAST_SEVEN)], 115),
    ]
    for residues, bits in controls:
        entries = [entries_by_r[r] for r in sorted(residues)]
        size = len(entries)
        terms, data = _prepare(entries)
        height = 2**bits
        expected_six, expected_seven = 0, []
        inverses = [pow(M, -i, B) for i in range(7)]
        # Build the start one base-B digit at a time, independently of the
        # modular-sum join and its truncated keys and page assignment.
        for ks in product(range(size), repeat=6):
            seed = endpoint = 0
            for i, k in enumerate(ks):
                r, _, c = entries[k]
                digit = (r-endpoint)*inverses[i] % B
                seed += digit*B**i
                endpoint, rem = divmod(M*(endpoint+M**i*digit)+c, B)
                assert rem == 0
            assert seed == sum(row[k] for row, k in zip(terms[0], ks)) % B**6
            if 0 < seed < height:
                expected_six += 1
            for r, _, c in entries:
                digit = (r-endpoint)*inverses[6] % B
                child = seed+digit*B**6
                assert (M*(endpoint+M**6*digit)+c) % B == 0
                if 0 < child < height:
                    expected_seven.append(child)
        six, seven = 0, []
        for page in range(PAGE_COUNT):
            n, hits = _page_candidates(page, bits, entries, terms, data)
            six += n
            seven.extend(hits)
        assert six == expected_six and sorted(seven) == sorted(expected_seven)
        assert six > 0 and (size != 7 or seven)
        print("control alphabet", size, "direct seven-tile lifts", size**7,
              "bits", bits, "six", six, "seven", sorted(seven))


def carry_columns(bits, digit, other):
    """Adjacent ternary inputs to the binary suffix; count columns until coalescence."""
    changed = 0
    for bit in reversed(bits):
        if digit == other:
            break
        b = int(bit == "t")
        digit, low = divmod(3*b+digit, 2)
        other, alt = divmod(3*b+other, 2)
        assert low != alt
        changed += 1
    return changed


def carry_potential(word):
    """Count all crossings, carry disagreements, and the positive odd-step valuation."""
    from wave2_2c import digit_value

    crossings = carry = binary = 0
    run = []
    for d in word:
        if d in "ft":
            binary += 1
            run.append(d)
        else:
            crossings += binary
            digit = int(d)
            carry += carry_columns(run, digit, digit-1 if digit else 1)
            run.clear()
    value = digit_value(3, word)+1
    v2 = (value & -value).bit_length()-1
    return crossings + carry + v2


def inversion_score(word):
    binary = total = 0
    for d in word:
        if d in "ft":
            binary += 1
        else:
            total += binary
    return total


def next_rise_carry(word):
    """Look ahead from the decoded value through even steps to its next binary odd boundary."""
    from wave2_2c import binary_suffix, digit_value

    n = digit_value(3, word)
    odd = n//(n & -n)
    return carry_columns(binary_suffix(odd)[:-1], 2, 1) if odd > 1 else 0


def return_score(word):
    return carry_potential(word) + next_rise_carry(word)


def residue_machine(word):
    """A non-reset affine score machine with the decoded prefix modulo seven as state."""
    state, score = 1, 0
    for d in word:
        binary = d in "ft"
        digit = int(d == "t") if binary else int(d)
        score = (2 if binary else 1)*score + state + digit
        state = ((2 if binary else 3)*state + digit) % 7
    return score


def positive_trace(seed, steps):
    from wave2_2c import binary_suffix, digit_rules, local_rewrites

    rules = digit_rules(3, 1)
    word = binary_suffix(seed)
    edges = []
    for _ in range(steps):
        rule, target = next((r, v) for r, v in local_rewrites(word, rules) if r.kind == "right")
        edges.append((rule, word, target))
        word = target
        while any(d in "012" for d in word):
            rule, target = next((r, v) for r, v in local_rewrites(word, rules) if r.kind != "right")
            edges.append((rule, word, target))
            word = target
    return edges


def rewriting():
    from collections import Counter, deque
    from wave2_2c import binary_suffix, digit_rules, digit_value, local_rewrites
    from wave4_4c import signed_component, signed_control

    plus, minus = digit_rules(3, 1), digit_rules(3, -1)
    loop = signed_control(17)["words"]
    assert len(loop) == 46 and loop[0] == loop[-1]
    signed = [(next(r for r, w in local_rewrites(a, minus) if w == b), a, b)  # pyward: ignore[PW042] -- generator eagerly consumed by next
              for a, b in zip(loop, loop[1:])]
    # For each signed redex also evaluate the corresponding positive-boundary output.
    positive = [(r, a, a[:-1]+"2" if r == minus[1] else b) for r, a, b in signed]
    path = positive_trace(27, 6)
    assert path[-1][2] == binary_suffix(107) and set(r for r, _, _ in path) == set(plus)
    long_path = positive_trace(515, 52)
    assert long_path[-1][2] == binary_suffix(2051) and len(long_path) == 308

    @lru_cache(maxsize=None)
    def spellings(n):
        if n == 1:
            return [""]
        out = [p+"ft"[n % 2] for p in spellings(n//2)]
        return out + ([p+str(n % 3) for p in spellings(n//3)] if n >= 3 else [])

    controls = [w for n in signed_control(17)["values"][:-1] for w in spellings(n)]
    odd_contexts = [w for w in controls if w.endswith("t")]
    assert len(controls) == 164 and len(odd_contexts) == 52

    def cuts_component(increases):
        graph = {w: [v for r, v in local_rewrites(w, minus) if r != minus[1] or w not in increases]
                 for w in controls}
        incoming = Counter(v for targets in graph.values() for v in targets)
        todo = deque(w for w in controls if incoming[w] == 0)
        removed = 0
        while todo:
            w = todo.popleft()
            removed += 1
            for v in graph[w]:
                incoming[v] -= 1
                if incoming[v] == 0:
                    todo.append(v)
        return removed == len(graph)

    print("signed component minimum odd-edge cuts", signed_component()["odd_edge_cuts"])
    print("27 to 107 positive labels", dict(Counter(r.label for r, _, _ in path)))
    marks = [i for i, (r, _, _) in enumerate(signed) if r == minus[8]]
    wrapped = marks[1:] + [marks[0]+len(signed)]
    print("cyclic signed L0-free gaps", [b-a-1 for a, b in zip(marks, wrapped)])

    def guarded(edges):
        return sum(r.kind == "left" and r.lhs == "0" and digit_value(3, w) % 3 != 0
                   for r, w, _ in edges)

    print("mod-3 guard excludes L0s (signed 17, positive 27)", guarded(signed), guarded(path))
    tracks = []
    for idx, (r, w, _) in enumerate(path):
        if r == plus[1]:
            digits = w[:-1]
            u = int("".join("1" if b == "t" else "0" for b in digits) or "0", 2)
            active = carry_columns(digits, 2, 1)
            actual = next(e[0] for e in path[idx+1:] if e[0].kind == "left")
            assert actual.lhs == str((3*u+2)//(2**len(digits)))
            tracks.append((digit_value(3, w), active, actual.label))
    print("27 normalized rises (value, changed binary outputs, eventual lead)", tracks)
    grids = []
    for m, n in [(1, 1), (2, 3), (4, 4), (8, 8)]:
        w = "fftt"*n+"0121"*m
        edges = []
        while (edge := next(((r, v) for r, v in local_rewrites(w, plus) if r.kind == "swap"), None)):
            r, v = edge
            edges.append((r, w, v))
            w = v
        assert w == "0121"*m+"fftt"*n and len(edges) == 16*m*n
        assert sum(r == plus[4] for r, _, _ in edges) == 4*m*n and guarded(edges) == 0
        grids.append((m, n, edges))
    for k in range(9):
        for digits in product("ft", repeat=k):
            u = int("".join("1" if d == "t" else "0" for d in digits) or "0", 2)
            for digit in (1, 2):
                v = 3*u+digit
                expected = min(k, (v & -v).bit_length())
                assert carry_columns(digits, digit, digit-1) == expected
    rise_family = []
    for j in (4, 8, 16, 32):
        q = (5*2**(4*j))//3**(2*j)
        x = 2**(2*j)*(q+1)-1
        y = 3**(2*j)*(q+1)-1
        assert 5*2**(4*j) <= y < 6*2**(4*j)
        val = x
        for _ in range(2*j):
            assert val % 2
            val = (3*val+1)//2
        assert val == y
        trace = positive_trace(x, 2*j)
        assert trace[-1][2] == binary_suffix(y)
        rise_family.append((j, binary_suffix(x), binary_suffix(y), guarded(trace)))
    for name, score in [("inversions", inversion_score), ("inversions+carry+v2", carry_potential),
                        ("return lookahead", return_score), ("prefix-mod-7 affine", residue_machine)]:
        signed_changes = [score(b)-score(a) for r, a, b in signed if r == minus[1]]
        increases = {w for w in odd_contexts if score(w[:-1]+"1") > score(w)}
        first_bad = {}
        for k in range(5):
            for ds in product("ft012", repeat=k):
                w = "".join(ds)
                for rule, v in local_rewrites(w, plus):
                    if score(v) > score(w):
                        first_bad.setdefault(rule.label, (w, v, score(w), score(v)))
        grid = [(m, n, score(edges[0][1])-score(edges[-1][2]),
                 sum(score(v)>score(w) for _, w, v in edges)) for m, n, edges in grids]
        rises = [(j, score(y)-score(x), excluded) for j, x, y, excluded in rise_family]
        print(name, "signed odd deltas", signed_changes, "signed component increases", len(increases),
              "cuts every signed cycle", cuts_component(increases), "positive failures at the 45 loop redexes", sum(score(b)>score(a) for _, a, b in positive))
        print("  positive failures by tag up to length 4", first_bad)
        print("  grid (m,n,drop,weak failures)", grid, "101 family (j,endpoint-start,excluded L0s)", rises,
              "27→107 endpoint-start", score(path[-1][2])-score(path[0][1]),
              "515→2051 endpoint-start", score(long_path[-1][2])-score(long_path[0][1]))

        def returns(edges, cyclic=False):
            after = [v for r, _, v in edges if r.kind == "left" and r.lhs == "0"]
            end = after[1:] + (after[:1] if cyclic else [])
            return [(next_rise_carry(u), next_rise_carry(v), score(v)-score(u))
                    for u, v in zip(after, end)]

        print("  consecutive L0 returns (carry lengths at ends, score delta)",
              "signed 17", returns(signed, cyclic=True), "positive 515", returns(long_path))
        for a in (3, 4, 7, 8):
            failures = [(u, v) for r, u, v in path if r == plus[a] and score(v) >= score(u)]
            print("  target", plus[a].label, "failed strict on 27 path", len(failures))
    return 0


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["tiles", "audit", "replay", "rewriting"])
    parser.add_argument("--bits", type=int, default=120)
    parser.add_argument("--first-page", type=int, default=0)
    parser.add_argument("--pages", type=int, default=32)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--seed", type=int, default=LEAST_SEVEN,
                        help="positive seed for replay (defaults to the computed minimum)")
    args = parser.parse_args()
    if args.mode == "tiles":
        search_tiles(args.bits, args.first_page, args.pages, args.jobs)
    elif args.mode == "replay":
        seed = args.seed
        path = tile_replay(seed)
        print("seed", seed, "surviving tiles (up to seven)", len(path))
        print("(source residue, offset, parity mask, endpoint)", path)
    elif args.mode == "audit":
        audit_tiles()
    else:
        rewriting()
