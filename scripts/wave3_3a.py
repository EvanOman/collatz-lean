#!/usr/bin/env python3
"""Count fixed-target hits and orbit-minimum tails for three raw Collatz maps.

Each start is followed to a repeated state or the first state with more than
--bits binary digits, inclusive. Resolving a suffix once allows exact reuse.
A censored suffix can prove a visit, but does not exclude a later visit.
All count bounds use the full denominator X, including censored starts.

--pair-window FIRST COUNT instead draws two starts independently, with
replacement, from [FIRST,FIRST+COUNT). Meeting allows different times on
the two orbits. A start already at or below the floor has an empty prefix
above it. The denominator for both meeting events is COUNT squared.
"""

import argparse
import csv
import sys
from bisect import bisect_left
from collections import Counter
from dataclasses import dataclass


MAPS = {"3n+1": (3, 1), "3n-1": (3, -1), "5n+1": (5, 1)}
TARGETS = [1, 5, 7, 11, 13, 17, 19, 23, 31, 61, 127, 251, 509, 1021]
BARRIERS = [1, 4, 5, 16, 17, 32, 32767]


@dataclass(frozen=True, slots=True)
class Orbit:
    hits: int
    minimum: int
    cycle_min: int | None


class TruncatedGraph:
    def __init__(self, multiplier, offset, bits, max_start, targets, absorbing_floor=0):
        self.multiplier = multiplier
        self.offset = offset
        self.bits = bits
        self.absorbing_floor = absorbing_floor
        self.target_bits = {target: 1 << i for i, target in enumerate(targets)}
        self.cache = [None] * (max_start + 1)

    def trace(self, start):
        path = []
        index = {}
        n = start
        while True:
            if n < len(self.cache) and self.cache[n] is not None:
                result = self.cache[n]
                break
            if n <= self.absorbing_floor:
                # In the stopped map each floor state is its own fixed point.
                result = Orbit(self.target_bits.get(n, 0), n, n)
                break
            if n.bit_length() > self.bits:
                result = Orbit(self.target_bits.get(n, 0), n, None)
                break
            if n in index:
                cycle = path[index[n]:]
                mask = 0
                for x in cycle:
                    mask |= self.target_bits.get(x, 0)
                result = Orbit(mask, min(cycle), min(cycle))
                for x in cycle:
                    if x < len(self.cache):
                        self.cache[x] = result
                del path[index[n]:]
                break
            index[n] = len(path)
            path.append(n)
            n = self.multiplier * n + self.offset if n % 2 else n // 2

        for x in reversed(path):
            mask = result.hits | self.target_bits.get(x, 0)
            if x < result.minimum or mask != result.hits:
                result = Orbit(mask, min(x, result.minimum), result.cycle_min)
            if x < len(self.cache):
                self.cache[x] = result
        return result


def experiment(map_name, sizes, bits, targets, barriers):
    q, b = MAPS[map_name]
    graph = TruncatedGraph(q, b, bits, max(sizes), targets)
    sizes = set(sizes)
    # For a censored trace its prefix minimum is an upper bound on its true minimum.
    cycles = Counter()
    closed_masks, open_masks = Counter(), Counter()
    closed_bins, open_bins = Counter(), Counter()
    for start in range(1, max(sizes) + 1):
        orbit = graph.trace(start)
        cycles[orbit.cycle_min] += 1
        masks, bins = ((open_masks, open_bins) if orbit.cycle_min is None
                       else (closed_masks, closed_bins))
        masks[orbit.hits] += 1
        bins[bisect_left(barriers, orbit.minimum)] += 1
        if start not in sizes:
            continue
        censored = cycles[None]
        yield map_name, start, "censored", "", censored, censored
        for cycle, count in sorted((k, v) for k, v in cycles.items() if k is not None):
            yield map_name, start, "cycle_min", cycle, count, count + censored
        for i, target in enumerate(targets):
            bit = 1 << i
            closed_hits = sum(n for mask, n in closed_masks.items() if mask & bit)
            open_hits = sum(n for mask, n in open_masks.items() if mask & bit)
            lower, upper = closed_hits + open_hits, closed_hits + censored
            if target % q == 0:
                # An odd step cannot land on a multiple of q. Its full backward
                # basin consists exactly of target, 2*target, 4*target, ...
                exact = (start // target).bit_length()
                assert lower <= exact <= upper
                lower = upper = exact
            yield map_name, start, "hits_target", target, lower, upper
        for i, barrier in enumerate(barriers):
            lower = sum(n for j, n in closed_bins.items() if i < j)
            upper = lower + sum(n for j, n in open_bins.items() if i < j)
            yield map_name, start, "minimum_gt", barrier, lower, upper


def pair_experiment(map_name, first, count, bits, barriers):
    """Count ordered pairs meeting on their raw trajectories before a floor or eventually."""
    q, b = MAPS[map_name]
    end = first + count
    # The cache is optional. Bound its size even for a narrow window far from zero.
    cache_limit = min(end - 1, max(65536, 2 * count))
    for floor in [0, *barriers]:
        graph = TruncatedGraph(q, b, bits, cache_limit, [], absorbing_floor=floor)
        groups = Counter()
        for start in range(max(first, floor + 1), end):
            groups[graph.trace(start).cycle_min] += 1
        censored = groups.pop(None, 0)
        arrivals = sum(size for value, size in groups.items() if value <= floor)
        # Raw odd steps increase above every positive floor. Both starts enter
        # at y iff their pre-entry paths meet at or before the unique crossing
        # predecessor 2*y. A cycle above the floor is another disjoint group.
        known_pairs = sum(size * size for size in groups.values())
        lower = known_pairs + censored  # Every eligible start meets itself.
        # Different known groups cannot meet. The most favorable completion
        # attaches every unknown to the largest known group or to one another.
        upper = known_pairs + censored**2 + 2 * censored * max(groups.values(), default=0)
        event = "meet_before_floor" if floor else "meet_eventually"
        yield (map_name, first, count, event, floor or "", arrivals, censored,
               count**2, lower, upper)


def positive(value):
    result = int(value)
    if result < 1:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--maps", nargs="+", choices=MAPS, default=list(MAPS))
    parser.add_argument("--sizes", nargs="+", type=positive, default=[10000, 100000, 1000000])
    parser.add_argument("--bits", type=positive, default=128)
    parser.add_argument("--targets", nargs="+", type=positive, default=TARGETS)
    parser.add_argument("--barriers", nargs="+", type=positive, default=BARRIERS)
    parser.add_argument("--pair-window", nargs=2, type=positive, metavar=("FIRST", "COUNT"),
                        help="count ordered pairs from [FIRST,FIRST+COUNT) with replacement")
    args = parser.parse_args()
    targets = sorted(set(args.targets))
    barriers = sorted(set(args.barriers))
    writer = csv.writer(sys.stdout, lineterminator="\n")
    if args.pair_window is not None:
        writer.writerow(["map", "first", "count", "event", "barrier", "entries_from_above",
                         "censored_starts", "pair_denominator", "numerator_lower", "numerator_upper"])
        for name in dict.fromkeys(args.maps):
            writer.writerows(pair_experiment(name, *args.pair_window, args.bits, barriers))
        return
    writer.writerow(["map", "X", "event", "parameter", "count_lower", "count_upper"])
    for name in dict.fromkeys(args.maps):
        writer.writerows(experiment(name, args.sizes, args.bits, targets, barriers))


if __name__ == "__main__":
    main()
