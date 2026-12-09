#!/usr/bin/env python3
"""Exact Wave 9C page census, reference-page comparison and witness replays."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from wave6_6c import B, CHOP, KEY_MOD, LEAST_EIGHT, M, PAGE_COUNT, PERIOD, replay, terms_for, tile_words

HERE = Path(__file__).resolve().parent
FLOOR = 1 << 71
HEIGHT = 1 << 147
OLD_WITNESS = 122387416304408561016079870997849678733174072


def compiler_input(entries, full):
    rows = [struct.pack('<2089I', *(r for r, _, _ in entries)),
            struct.pack('<2089Q', *(c for _, _, c in entries))]
    for row in full:
        assert all(0 <= x < PERIOD for x in row)
        rows.extend(x.to_bytes(32, 'little') for x in row)
    return b''.join(rows)


def audit_factor_cover(entries):
    """Reconstruct the 31-bit marker cylinders independently from the run lengths."""
    modulus = 16 * B
    inverse = pow(M, -1, modulus)
    prefixes, suffixes, cylinders = set(), set(), set()
    for r, word, c in entries:
        lengths = [len(run) for run in word[3:].split('0')]
        assert len(lengths) == 7 and sum(lengths) == 18
        terms = []
        ones = 0
        for h, length in enumerate(lengths[:-1], 1):
            ones += length
            terms.append(-(1 << (ones + h + 2)) * pow(3, -ones, modulus))
        prefix = (9 * B * inverse - 8 + sum(terms[:3])) % modulus
        suffix = sum(terms[3:]) % modulus
        extended = ((8 * B - c) * inverse) % modulus
        assert (prefix + suffix) % modulus == extended
        assert extended % B == r and prefix % 16 == 8 and suffix % 4096 == 0
        prefixes.add(prefix)
        suffixes.add(suffix)
        cylinders.add(extended)
    cover = {(a + b) % modulus for a in prefixes for b in suffixes}
    assert (len(prefixes), len(suffixes), len(cover), len(cylinders)) == (64, 64, 4096, 2089)
    assert cylinders <= cover


def run_c_scan(directory, first, end, jobs, data, logs):
    executable = directory / 'wave9_9c_scan'
    subprocess.run(['gcc', '-O3', '-std=gnu17', '-Wall', '-Wextra', '-Werror',
                    '-fopenmp', str(HERE / 'wave9_9c_scan.c'), '-o', str(executable)], check=True)
    files = []
    for lo, hi, bits in [(first, min(end, 228), 148), (max(first, 228), end, 147)]:
        if lo >= hi:
            continue
        path = (logs or directory) / f'pages-{lo}-{hi}-{bits}.txt'
        print(f'Scanning [{lo},{hi}) at {bits} bits with {jobs} workers', flush=True)
        with path.open('xb') as out:
            subprocess.run([str(executable), str(lo), str(hi), str(jobs), str(bits)],
                           input=data, stdout=out, check=True)
        files.append(path)
    return files


def read_logs(paths, expected):
    """Require one completed transaction per page. Disallow duplicate seeds."""
    rows = defaultdict(dict)
    done = set()
    for path in paths:
        with path.open() as source:
            for line in source:
                fields = line.split()
                if fields[0] == 'end':
                    _, number = fields
                    page = int(number)
                    assert page not in done and page in expected
                    done.add(page)
                    continue
                number, length, seed = fields
                page, depth, n = int(number), int(length), int(seed, 16)
                assert page in expected and page not in done and n not in rows[page]
                assert depth in (8, 9) and 0 < n < (2 * HEIGHT if page < 228 else HEIGHT)
                rows[page][n] = depth
    assert done == expected, f'missing pages {sorted(expected - done)}'
    return rows


def digest(rows, first, end, height=HEIGHT):
    """Canonical SHA-256 of ASCII lines 'page decimal_seed depth\n', numeric order."""
    out = hashlib.sha256()
    eight = nine = 0
    for page in range(first, end):
        for n, depth in sorted(rows[page].items()):
            if n >= height:
                continue
            out.update(f'{page} {n} {depth}\n'.encode('ascii'))
            eight += 1
            nine += depth == 9
    return eight, nine, out.hexdigest()


def check_origin(rows, entries, full):
    """Independently check every emitted 8-tile start, ninth decision and page."""
    alphabet = {r: (j, c) for j, (r, _, c) in enumerate(entries)}
    for page, items in rows.items():
        for n, depth in items.items():
            x = n
            right = 0
            for j in range(8):
                d, c = alphabet[x % B]
                if 3 <= j < 6:
                    right += ((-full[j][d]) % PERIOD) >> CHOP
                x, rem = divmod(M*x+c, B)
                assert rem == 0
            assert (right % KEY_MOD) // (KEY_MOD // PAGE_COUNT) == page
            assert depth == 8 + (x % B in alphabet)


def first_passages(n):
    x, k = n, 0
    first = None
    while True:
        if first is None and x < FLOOR:
            first = k, x
        if x == 1:
            return first, k
        x = 3*x+1 if x % 2 else x//2
        k += 1


def replay_nine(n):
    trace = replay(n, 10)
    assert len(trace) >= 9
    floor, hit = first_passages(n)
    centers = [n, *(row[3] for row in trace[:9])]
    spans = {}
    for k in (2, 3):
        keys = [x % B**k for x in centers[:10-k]]
        for m in (3, 4):
            spans[f'{k} tiles, {m} keys'] = [
                (i, keys[i+m-1]-keys[i]) for i in range(len(keys)-m+1)
                if all(keys[j] < keys[j+1] for j in range(i, i+m-1))]
    return {'n': n, 'bits': n.bit_length(), 'floor': floor, 'one': hit,
            'tenth_tile': len(trace) > 9,
            'centers': centers, 'increasing_spans': spans,
            'residues': [row[0] for row in trace[:9]],
            'parities': [row[2] for row in trace[:9]]}


def reference_check(rows, entries, jobs):
    from wave8_8c import projected_rows
    reference = projected_rows(entries, 147, 20)
    pages = range(220, 232)
    with ThreadPoolExecutor(max_workers=min(jobs, 4)) as workers:
        for p, (old, deep) in zip(pages, workers.map(reference, pages)):
            new = {n for n in rows[p] if n < HEIGHT}
            assert old == new and deep == sorted(n for n in new if rows[p][n] == 9)
    assert OLD_WITNESS in rows[223]
    print('Wave 8C agrees on all starts and ninth decisions for [220,232)', flush=True)


def report_scan(rows, first, end, entries, full, compare, jobs):
    check_origin(rows, entries, full)
    if first <= 220 and 232 <= end and compare:
        reference_check(rows, entries, jobs)
    intervals = [(first, end), (220, 232), (0, 228), (228, 292), (0, 292), (292, 4096)]
    for lo, hi in dict.fromkeys(intervals):
        if first <= lo and hi <= end:
            count, deep, sha = digest(rows, lo, hi)
            print(f'[{lo},{hi}) cutoff=2^147 eight={count} nine={deep} sha256={sha}')
    if first == 0 and end >= 228:
        count, deep, sha = digest(rows, 0, 228, 2*HEIGHT)
        assert (count, deep) == (69042, 2)
        print(f'[0,228) cutoff=2^148 eight={count} nine={deep} sha256={sha}')
        for page in range(228):
            for n, depth in rows[page].items():
                if n >= HEIGHT and depth == 9:
                    print(json.dumps({'historical_control': True, 'page': page, **replay_nine(n)},
                                     separators=(',', ':')))
    if first <= 228 and end >= 292:
        assert digest(rows, 228, 292)[:2] == (9670, 0)
    hits = sorted((n, p) for p in range(first, end) for n, depth in rows[p].items()
                  if n < HEIGHT and depth == 9)
    for n, page in hits:
        print(json.dumps({'page': page, **replay_nine(n)}, separators=(',', ':')))
    if first == 0 and end == PAGE_COUNT:
        assert min(n for page in rows.values() for n in page) == LEAST_EIGHT
        for bits, expected in [(132, 16), (134, 69)]:
            count, deep, sha = digest(rows, 0, PAGE_COUNT, 1 << bits)
            assert (count, deep) == (expected, 0)
            print(f'[0,4096) cutoff=2^{bits} eight={count} nine={deep} sha256={sha}')
    if first == 0 and end == PAGE_COUNT and hits:
        print(f'Computational global minimum {hits[0][0]}')


def overlap_census(k, count, ceiling, entries):
    """All consecutive increasing key runs with endpoint span at most ceiling."""
    from bisect import bisect_left, bisect_right
    import numpy as np

    B, M = 2**27, 3**18
    period, size = B**k, len(entries)
    mask = period - 1
    terms = [[-c * B**i * pow(M, -i-1, period) & mask for _, _, c in entries]
             for i in range(k)]
    zero = [0]*size
    differences = [[(a-b) & mask for a, b in zip(before, after)]
                   for before, after in zip([zero]+terms, terms+[zero])]
    # Floor each exact two-term left sum only after carrying the low limbs.
    # 57 retained bits leave room for both period copies in signed int64.
    chop = max(0, 27*k-57)
    low_mask, high_period = (1 << chop)-1, period >> chop
    def limbs(row):
        return (np.array([v >> chop for v in row], dtype=np.int64),
                np.array([v & low_mask for v in row], dtype=np.int64))
    ahi, alo = limbs(differences[0])
    bhi, blo = limbs(differences[1])
    high = (ahi[:, None]+bhi+((alo[:, None]+blo) >> chop)) & (high_period-1)
    order = high.ravel().argsort()
    high = high.ravel()[order]
    high = np.concatenate((high, high+high_period))
    order = np.tile(order, 2)

    last = sorted((v, j) for j, v in enumerate(terms[-1]))
    values = [v for v, _ in last] + [v+period for v, _ in last]
    ids = [j for _, j in last]*2
    hits = []
    def append_key(word, keys):
        if len(keys) == count:
            residues = tuple(entries[i][0] for i in word)
            modulus = B**len(word)
            n = sum(-entries[j][2]*B**i*pow(M,-i-1,modulus)
                    for i,j in enumerate(word)) % modulus
            hits.append((keys[-1]-keys[0], n, residues, tuple(keys)))
            return
        upper = min(mask, keys[0]+ceiling)
        if keys[-1] >= upper:
            return
        fixed = sum(terms[i][j] for i,j in enumerate(word[-(k-1):])) & mask
        start = (keys[-1]+1-fixed) & mask
        a = bisect_left(values, start)
        b = bisect_right(values, start + upper-keys[-1]-1, a)
        for p in range(a,b):
            append_key(word+[ids[p]], keys+[(fixed+values[p]) & mask])

    for c, dc in enumerate(differences[2]):
        right = [dc] if k == 2 else [(dc+dd) & mask for dd in differences[3]]
        starts = [(1-r) & mask for r in right]
        lower = high.searchsorted([v >> chop for v in starts])
        upper = high.searchsorted([(v+ceiling-1) >> chop for v in starts], side='right')
        for d in np.flatnonzero(upper > lower):
            for p in range(lower[d], upper[d]):
                a,b = divmod(int(order[p]),size)
                delta = (differences[0][a]+differences[1][b]+right[d]) & mask
                word = [a,b,c] if k == 2 else [a,b,c,int(d)]
                x = (terms[0][a]+terms[1][b]+(terms[2][c] if k == 3 else 0)) & mask
                if 0 < delta <= ceiling and x+delta < period:
                    append_key(word, [x,x+delta])
    return sorted(hits)


def audit_overlaps():
    from wave5_5c import tile_words
    from wave6_6c import replay

    entries = tile_words()
    for k,m,ceiling in [(2,3,3089345792), (2,4,45652898960),
                        (3,3,51497393437607520), (3,4,719730057125727344)]:
        hits = overlap_census(k, m, ceiling, entries)
        assert len(hits) == 1 and hits[0][0] == ceiling
        span,n,residues,keys = hits[0]
        trace = replay(n,len(residues))
        assert tuple(row[0] for row in trace) == residues
        assert tuple(x % (2**27)**k for x in [n]+[a[-1] for a in trace[:m-1]]) == keys
        print(f'block={k} keys={m} span={span} seed={n} residues={residues} keys={keys}',flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['scan', 'summarize', 'overlaps', 'replay'])
    parser.add_argument('files', type=Path, nargs='*', help='raw scanner logs for summarize')
    parser.add_argument('--first', type=int, default=0)
    parser.add_argument('--end', type=int, default=PAGE_COUNT)
    parser.add_argument('--jobs', type=int, choices=range(1, 7), default=4)
    parser.add_argument('--keep-logs', type=Path, help='write new raw files in this directory')
    parser.add_argument('--cross-check', action='store_true', help='also run the original 12 reference pages')
    parser.add_argument('--seed', type=int, default=OLD_WITNESS)
    args = parser.parse_args()
    if args.mode == 'overlaps':
        audit_overlaps()
        return
    if args.mode == 'replay':
        print(json.dumps(replay_nine(args.seed), indent=2))
        return
    if not 0 <= args.first < args.end <= PAGE_COUNT:
        parser.error('invalid page interval')
    if args.cross_check and not (args.first <= 220 and 232 <= args.end):
        parser.error('--cross-check requires coverage of [220,232)')
    entries = tile_words()
    audit_factor_cover(entries)
    full = terms_for(entries)
    with tempfile.TemporaryDirectory(prefix='wave9c-') as work:
        if args.mode == 'scan':
            if args.files:
                parser.error('scan accepts no input logs')
            if args.keep_logs:
                args.keep_logs.mkdir(parents=True, exist_ok=True)
            files = run_c_scan(Path(work), args.first, args.end, args.jobs,
                               compiler_input(entries, full), args.keep_logs)
        else:
            if not args.files:
                parser.error('summarize requires raw scanner logs')
            files = args.files
        data = read_logs(files, set(range(args.first, args.end)))
        report_scan(data, args.first, args.end, entries, full, args.cross_check, args.jobs)


if __name__ == '__main__':
    main()
