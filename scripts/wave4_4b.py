#!/usr/bin/env python3
"""Nested raw hitting-time experiments. Emit one JSON object per stage and map.

S_0 contains every start. Stage j >= 1 removes starts hitting 1 by raw time
j * 2 * max(1, ceil(log2 X)). Prefixes are censused, and the larger sample
is drawn uniformly without replacement with the same seed for all maps.
In row j>0, removed/previous is the hit fraction from j-1 to j. Each
final_marker histogram classifies that row's survivors by the first listed
cycle minimum witnessed by the last deadline; key 0 means unresolved.

Residues labelled "start" describe the original integers. "odd_endpoint" at
modulus 3**b means taking the odd part of each start and then b accelerated
odd steps, even if the raw orbit has previously hit 1. The common reference
law is the positive geometric Syracuse model. The minus map additionally
uses the reflected law. At --renewal-stages, "next_endpoint" applies the
same probe to the orbit state at the raw deadline instead of the start.
Distances are total variation, rounded to six places.
--histograms includes the integer counts needed to reproduce all distances.
"""

import argparse
from array import array
from fractions import Fraction
import json
import random

MAPS = {"3n+1": (3, 1, (1,)), "3n-1": (3, -1, (1, 5, 17)),
        "5n+1": (5, 1, (1, 13, 17))}
TERNARY = (3, 9, 27, 81)
BINARY = (2, 4, 8, 16)


def raw(n, q, offset):
    return q * n + offset if n & 1 else n >> 1


def cycle(marker, q, offset):
    states = [marker]
    n = raw(marker, q, offset)
    while n not in states:
        states.append(n)
        n = raw(n, q, offset)
    assert n == min(states) == marker
    return states


def syracuse_laws():
    """T4 syrLawQ, iterating its exact rational one-wait kernel."""
    laws = {}
    previous = [Fraction(1)]
    for modulus in TERNARY:
        period = 2 * modulus // 3
        denominator = 2 ** period - 1
        law = [Fraction(0)] * modulus
        for j in range(period):
            weight = Fraction(2 ** j, denominator)
            for x, mass in enumerate(previous):
                law[(3 * x + 1) * pow(2, j, modulus) % modulus] += mass * weight
        assert sum(law) == 1
        assert [sum(law[x::len(previous)]) for x in range(len(previous))] == previous
        laws[modulus] = previous = law
    assert [p * 63 for p in laws[9]] == [0, 8, 16, 0, 11, 4, 0, 2, 22]
    return laws


class HitTimes:
    """Cache the first marker and its exact raw time up to one fixed horizon."""

    def __init__(self, q, offset, markers, horizon, limit):
        self.q, self.offset = q, offset
        self.horizon = horizon
        self.cycles = {marker: cycle(marker, q, offset) for marker in markers}
        assert sum(map(len, self.cycles.values())) == len(set().union(*self.cycles.values()))
        self.cache = array("i", [0]) * (max(limit, max(markers)) + 1)
        for marker in markers:
            self.cache[marker] = marker
        # Ten shortcut steps (odd affine step followed by halving, or a single
        # halving) have the same parity word for all n = 1024*h + residue.
        # Their output is q**odd_steps*h + image(residue).
        self.width = 10
        self.block = 1 << self.width
        self.jump_floor = max(markers) * self.block
        self.table = []
        for residue in range(self.block):
            value, odd_steps = residue, 0
            for _ in range(self.width):
                if value & 1:
                    value = q * value + offset
                    odd_steps += 1
                value >>= 1
            self.table.append((q ** odd_steps, value, self.width + odd_steps))

    def first(self, start):
        n, time = start, 0
        while time <= self.horizon:
            entry = self.cache[n] if n < len(self.cache) else 0
            if entry:
                if entry < 0:
                    break
                elapsed, marker = divmod(entry, 32)
                if time + elapsed <= self.horizon:
                    time += elapsed
                    if start < len(self.cache):
                        self.cache[start] = time * 32 + marker
                    return marker, time
                break
            if n > self.jump_floor:
                # Each shortcut step maps n to >= n/2. No raw intermediate
                # can hit any marker in this block, even if it crosses horizon.
                mult, image, duration = self.table[n % self.block]
                n = mult * (n >> self.width) + image
                time += duration
            else:
                n = raw(n, self.q, self.offset)
                time += 1
        if start < len(self.cache):
            self.cache[start] = -1
        return 0, None

    def advance(self, n, steps):
        """Advance by exactly steps raw iterations, including inside a block."""
        while steps >= self.width:
            mult, image, duration = self.table[n % self.block]
            if duration > steps:
                break
            n = mult * (n >> self.width) + image
            steps -= duration
        for _ in range(steps):
            n = raw(n, self.q, self.offset)
        return n


def odd_part(n):
    return n // (n & -n)


def record_endpoints(counts, n, q, offset):
    odd = odd_part(n)
    for mod in TERNARY:
        odd = odd_part(q * odd + offset)
        counts[mod][odd % mod] += 1


class Bucket:
    """One first-hit stage or the residual set at the final deadline."""

    def __init__(self, markers):
        self.starts = {mod: [0] * mod for mod in (16, 81)}
        self.endpoints = {mod: [0] * mod for mod in TERNARY}
        self.labels = {marker: 0 for marker in (0, *markers)}

    def record(self, n, q, offset, marker):
        self.starts[16][n % 16] += 1
        self.starts[81][n % 81] += 1
        self.labels[marker] += 1
        record_endpoints(self.endpoints, n, q, offset)

    def add(self, other):
        for dest, src in ((self.starts, other.starts), (self.endpoints, other.endpoints)):
            for mod, counts in src.items():
                dest[mod] = [a + b for a, b in zip(dest[mod], counts)]
        for marker, count in other.labels.items():
            self.labels[marker] += count


def project(counts, mod):
    return [sum(counts[r::mod]) for r in range(mod)]


def tv(counts, law):
    n = sum(counts)
    if n:
        return round(float(sum(abs(c - n * p) for c, p in zip(counts, law)) / (2*n)), 6)
    return None


def cycle_comparison(histogram, labels, cycles):
    """Compare residues of witnessed non-1 basins to their mixture of uniform cycle times."""
    total = sum(histogram)
    if not total:
        return None
    weights = [Fraction(0)] * 81
    for marker, states in cycles.items():
        if marker != 1:
            for n in states:
                weights[n % 81] += Fraction(labels[marker], len(states) * total)
    assert sum(weights) == 1
    return tv(histogram, weights)


def experiment(name, x, starts, stages, sample_seed, laws, histograms, renewal_stages):
    q, offset, markers = MAPS[name]
    stride = 2 * max(1, (x - 1).bit_length())
    horizon = stride * stages
    search = HitTimes(q, offset, markers, horizon, min(x, max(65_536, len(starts))))
    # S_0 is the full cohort, including a possible time-zero hit at 1.
    buckets = [Bucket(markers) for _ in range(stages + 2)]
    final_cycle_states = [0] * 81
    known_non1_starts = [0] * 81
    next_endpoints = {j: {m: [0] * m for m in TERNARY}
                      for j in sorted(set(renewal_stages)) if j <= stages}
    for n in starts:
        marker, time = search.first(n)
        if marker == 1:
            stage = max(1, (time + stride - 1) // stride)
        else:
            stage = stages + 1
            if marker:
                states = search.cycles[marker]
                state = states[(horizon - time) % len(states)]
                final_cycle_states[state % 81] += 1
                known_non1_starts[n % 81] += 1
        buckets[stage].record(n, q, offset, marker)
        state, elapsed = n, 0
        for j, counts in next_endpoints.items():
            if j >= stage:
                break
            deadline = j * stride
            if marker and time <= deadline:
                states = search.cycles[marker]
                state = states[(deadline - time) % len(states)]
            else:
                state = search.advance(state, deadline - elapsed)
            record_endpoints(counts, state, q, offset)
            elapsed = deadline

    rows = []
    survivors = Bucket(markers)
    uniforms = {m: [Fraction(1, m)] * m for m in (*TERNARY, *BINARY)}
    reflected = {m: [law[-r % m] for r in range(m)] for m, law in laws.items()}
    for j in range(stages, -1, -1):
        survivors.add(buckets[j + 1])
        count = sum(survivors.labels.values())
        removed = sum(buckets[j].labels.values()) if j else None
        previous_count = count + removed if j else None
        row = dict(map=name, X=x, cohort=len(starts), seed=sample_seed, stage=j,
                   raw_deadline=j * stride if j else None, survivors=count,
                   removed=removed, previous=previous_count,
                   conditional_hit=round(removed / previous_count, 6) if previous_count else None,
                   final_marker=dict(survivors.labels))
        start_counts = {m: project(survivors.starts[81 if m in TERNARY else 16], m)
                        for m in (*TERNARY, *BINARY)}
        row["start_tv_uniform"] = {m: tv(h, uniforms[m]) for m, h in start_counts.items()}
        row["start_tv_syr"] = {m: tv(start_counts[m], laws[m]) for m in TERNARY}
        row["odd_endpoint_tv_syr"] = {m: tv(survivors.endpoints[m], laws[m]) for m in TERNARY}
        if name == "3n-1":
            row["odd_endpoint_tv_reflected_syr"] = {
                m: tv(survivors.endpoints[m], reflected[m]) for m in TERNARY}
        if histograms:
            row["start_hist"] = start_counts
            row["odd_endpoint_hist"] = {m: counts.copy() for m, counts in survivors.endpoints.items()}
        if j in next_endpoints:
            fresh = next_endpoints[j]
            assert all(sum(h) == count for h in fresh.values())
            row["next_endpoint_tv_syr"] = {m: tv(h, laws[m]) for m, h in fresh.items()}
            if name == "3n-1":
                row["next_endpoint_tv_reflected_syr"] = {
                    m: tv(h, reflected[m]) for m, h in fresh.items()}
            if histograms:
                row["next_endpoint_hist"] = fresh
        if j == stages and len(markers) > 1:
            row["known_non1_cycle_endpoint_tv81"] = cycle_comparison(
                final_cycle_states, survivors.labels, search.cycles)
            row["known_non1_start_vs_cycle_tv81"] = cycle_comparison(
                known_non1_starts, survivors.labels, search.cycles)
            if histograms:
                row["known_non1_cycle_endpoint_hist81"] = final_cycle_states
                row["known_non1_start_hist81"] = known_non1_starts
        assert all(sum(h) == count for h in (*start_counts.values(), *survivors.endpoints.values()))
        rows.append(row)
    assert rows[-1]["survivors"] == len(starts)
    return reversed(rows)


def self_check():
    """Compare cached/jumped paths to literal raw iteration, including time zero."""
    probes = list(range(1, 100)) + random.Random(14).sample(range(1, 250_000), 200)
    for q, offset, markers in MAPS.values():
        for horizon in (0, 13, 60, 640):
            search = HitTimes(q, offset, markers, horizon, 200_000)
            for start in probes + probes[:40]:
                n = start
                expected = (0, None)
                for time in range(horizon + 1):
                    if n in markers:
                        expected = n, time
                        break
                    n = raw(n, q, offset)
                assert search.first(start) == expected
                n = start
                for _ in range(horizon):
                    n = raw(n, q, offset)
                assert search.advance(start, horizon) == n


def positive(arg):
    n = int(arg)
    if n <= 0:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--maps", nargs="+", choices=MAPS, default=list(MAPS))
    parser.add_argument("--sizes", nargs="*", type=positive, default=[10_000, 100_000, 1_000_000])
    parser.add_argument("--sample-x", type=positive, default=10_000_000)
    parser.add_argument("--sample-size", type=int, default=100_000, help="0 disables sampling")
    parser.add_argument("--seed", type=int, default=4_002)
    parser.add_argument("--stages", type=positive, default=20)
    parser.add_argument("--histograms", action="store_true", help="include complete residue counts")
    parser.add_argument("--renewal-stages", nargs="*", type=positive, default=[4, 8, 20],
                        help="probe fresh odd-step blocks after these raw deadlines")
    args = parser.parse_args()
    if not 0 <= args.sample_size <= args.sample_x:
        parser.error("sample size must lie between 0 and sample-x")
    self_check()
    laws = syracuse_laws()
    cohorts = [(x, range(1, x + 1), None) for x in sorted(set(args.sizes))]
    if args.sample_size:
        starts = sorted(random.Random(args.seed).sample(range(1, args.sample_x + 1), args.sample_size))
        cohorts.append((args.sample_x, starts, args.seed))
    for name in args.maps:
        for x, starts, seed in cohorts:
            for row in experiment(name, x, starts, args.stages, seed, laws, args.histograms,
                                  args.renewal_stages):
                print(json.dumps(row, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
