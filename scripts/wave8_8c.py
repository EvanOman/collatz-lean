#!/usr/bin/env python3
"""Continue the Wave 7C six-term projected search below an exclusive 147-bit cutoff."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from time import monotonic

from wave6_6c import (
    B, M, CHOP, GAIN6_MOD, KEY_MOD, PAGE_COUNT, PERIOD, prepare, replay, tile_words, triplet,
)
from wave7_7c import NINE_WITNESS, projected_kernel


def projected_rows(entries, bits, projection):
    """Prepare once for the entire interval. The page index is independent of bits."""
    import numpy as np

    full, prepared = prepare(entries)
    alphabet = {r: c for r, _, c in entries}
    projections = np.array(sorted({(r % (1 << projection)) >> 4 for r in alphabet}), dtype=np.int32)
    offsets = np.zeros(B // 16, dtype=np.uint64)
    for r, c in alphabet.items():
        offsets[r >> 4] = c
    kernel = projected_kernel()
    radix = len(entries)
    cutoff = 1 << bits

    def page_rows(page):
        starts = set()
        deep = []
        for left, right in kernel(page, bits, projection, *prepared, projections, offsets):
            digits = triplet(left, radix) + triplet(right, radix)
            q, x = divmod(sum(row[d] for row, d in zip(full, digits)), B**6)
            if not 0 < x < cutoff:
                continue
            residue = -GAIN6_MOD * q % (B**2)
            c = alphabet.get(residue % B)
            if c is None or ((M * residue + c) // B) % B not in alphabet:
                continue
            assert x not in starts
            # Reconstruct the actual centers with arbitrary precision; the projected
            # quotient only determines two base-B digits of the sixth center.
            y = x
            for j in range(8):
                r = y % B
                assert j >= 6 or r == entries[digits[j]][0]
                y, rem = divmod(M * y + alphabet[r], B)
                assert rem == 0
            starts.add(x)
            if y % B in alphabet:
                assert len(replay(x, 9)) == 9
                deep.append(x)
        return starts, sorted(deep)

    return page_rows


def scan(first, pages, jobs, seconds):
    entries = tile_words()
    get_page = projected_rows(entries, 147, 20)
    end = first + pages
    clock = monotonic()
    total = 0
    nine = []
    next_page = first
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while next_page < end and (not seconds or monotonic() - clock < seconds):
            batch = range(next_page, min(next_page + jobs, end))
            for page, (starts, hits) in zip(batch, pool.map(get_page, batch)):
                total += len(starts)
                nine.extend(hits)
                if hits:
                    print(f"page={page} nine={hits}", flush=True)
            next_page = batch.stop
            print(f"pages=[{first},{next_page}) eight={total} nine={sorted(nine)} "
                  f"seconds={monotonic()-clock:.1f}", flush=True)
    return total, nine


def window_control():
    """Exercise the actual four-list search with the 147-bit chop and omitted high bits."""
    from itertools import product
    from random import Random
    from wave7_7c import chop_at, kernel, prepare as prepare_eight, unpack

    bits, radix, page_bits = 147, 6, 3
    chop = chop_at(bits)
    height, period = 1 << bits, B**8
    assert chop == 143 and chop + 64 < 216
    lows = (1 << chop) - 1
    rng = Random(8)
    terms = [[(rng.getrandbits(216-chop) << chop) + lows for _ in range(radix)]
             for _ in range(7)]
    boundaries = (0, 1, height-1, height, height+1, period-1)
    terms.append([(boundary-sum(row[i] for row in terms)) % period
                  for i, boundary in enumerate(boundaries)])
    exact = {ds for ds in product(range(radix), repeat=8)
             if 0 < sum(row[d] for row, d in zip(terms, ds)) % period < height}
    assert {i for i in range(radix) if (i,)*8 in exact} == {1, 2}
    groups = prepare_eight(terms, bits, page_bits)
    found = set()
    for page in range(1 << page_bits):
        _, pairs = kernel()(groups, bits-chop, page_bits, page)
        for left, right in pairs:
            ds = tuple(unpack(left, radix)+unpack(right, radix))
            if 0 < sum(row[d] for row, d in zip(terms, ds)) % period < height:
                assert ds not in found
                found.add(ds)
    assert found == exact
    print(f"147-bit four-list wrap control: {radix**8} tuples, {len(found)} positive in range",
          flush=True)


def digit_lifts(entries, height):
    """Enumerate the eight-tile representatives of a restricted alphabet directly."""
    inverse = [pow(M, -i, B) for i in range(8)]

    def extend(i, x, y):
        if i == 8:
            yield x
            return
        for r, _, c in entries:
            digit = (r-y)*inverse[i] % B
            start = x + digit * B**i
            if start < height:
                end, rem = divmod(M * (y + M**i * digit) + c, B)
                assert rem == 0
                yield from extend(i+1, start, end)

    return set(extend(0, 0, 0))


def audit():
    """Cross-check the cutoff, page assignment, and both modular joins."""
    from wave6_6c import exact_page

    table = {row[0]: row for row in tile_words()}
    for seed, expected_page in ((NINE_WITNESS, 223), (178664574236373362359414574646457102393622344, 211)):
        path = replay(seed, 9)
        entries = [table[r] for r in sorted({row[0] for row in path})]
        ids = {r: i for i, (r, _, _) in enumerate(entries)}
        full, prepared = prepare(entries)
        key = sum((-full[j][ids[path[j][0]]] % PERIOD) >> CHOP for j in range(3, 6)) % KEY_MOD
        assert key // (KEY_MOD // PAGE_COUNT) == expected_page
        get_page = projected_rows(entries, 147, 20)
        direct = digit_lifts(entries, 2**147)
        assert direct == ({seed} if seed < 2**147 else set())
        for page in sorted({0, PAGE_COUNT-1, expected_page}):
            found, deep = get_page(page)
            _, independent = exact_page(page, 147, entries, full, prepared)
            assert found == set(independent) == (direct if page == expected_page else set())
            assert (seed in deep) == (page == expected_page and seed < 2**147)
    window_control()
    print("147-bit cutoff and both wrap pages agree with the independent six-term join", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("scan", "audit"))
    parser.add_argument("--first-page", type=int, default=228)
    parser.add_argument("--pages", type=int)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--seconds", type=int, default=900,
                        help="wall-time budget after preparation; finish the in-flight batch (0 = exhaustive)")
    args = parser.parse_args()
    if args.mode == "audit":
        audit()
        return
    pages = PAGE_COUNT-args.first_page if args.pages is None else args.pages
    if not (0 <= args.first_page < args.first_page + pages <= PAGE_COUNT
            and 1 <= args.jobs <= 4 and args.seconds >= 0):
        parser.error("invalid page interval, worker count or time budget")
    scan(args.first_page, pages, args.jobs, args.seconds)


if __name__ == "__main__":
    main()
