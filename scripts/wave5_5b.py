"""Finite, exhaustive transfer-schedule experiments. Run with python3 -B.

A raw step is n/2 on even inputs and a*n+d on odd inputs. A drop leg from
y>B seeks x<=max(B,floor(y**(3/4))) by C*ceil(log2(y)) raw steps. At the
first such x the clock resets. Entry into [1,B] counts as a certificate only
at an integer independently witnessed to reach 1 for the chosen map.

The meeting test asks whether a forward orbit meets an exact integer in a
reverse tree of 1 by C*ceil(log2(n)) raw steps. Its reverse paths have at most
2*ceil(log2(X)) steps and stay in [1,X]. The experiment also classifies starts
by actual visits to 1 or witnessed cycles avoiding 1. Unresolved paths remain
unknown. All reported counts refer only to the stated starting interval.
"""
import argparse
from collections import Counter
import json
from math import isqrt


MAPS = ((3, 1), (3, -1), (3, 7), (3, 13), (3, 991), (5, 1))
UNKNOWN = 0
ROOT = 1
TRUTH_BITS = 96
TRUTH_STEPS = 4096


def raw(n, a, d):
    return a * n + d if n & 1 else n // 2


def ceil_log2(n):
    return (n - 1).bit_length()


def classify(X, a, d):
    """Label by first hit of 1 or a cycle minimum. Zero means unresolved."""
    known = {1: ROOT}
    cycles = {}
    labels = [UNKNOWN] * (X + 1)
    for start in range(1, X + 1):
        x = start
        path = []
        indices = {}
        while x not in known and x not in indices:
            if x.bit_length() > TRUTH_BITS or len(path) >= TRUTH_STEPS:
                break
            indices[x] = len(path)
            path.append(x)
            x = raw(x, a, d)
        if x in known:
            outcome = known[x]
        elif x in indices:
            cycle = path[indices[x]:]
            outcome = min(cycle)
            assert outcome > 1
            assert all(raw(y, a, d) == cycle[(i + 1) % len(cycle)]
                       for i, y in enumerate(cycle))
            cycles[outcome] = len(cycle)
        else:
            outcome = UNKNOWN
        for y in path:
            # Sharing an unfinished suffix only propagates an unknown label.
            if outcome != UNKNOWN or y <= 2 * X:
                known[y] = outcome
        labels[start] = outcome
    return labels, cycles


def inverse_bank(X, depth, a, d):
    """Breadth-first search from 1, with the reverse path inside [1,X]."""
    bank = {1}
    frontier = {1}
    for _ in range(depth):
        next_frontier = set()
        for y in frontier:
            odd, remainder = divmod(y - d, a)
            parents = [2 * y]
            if not remainder and odd & 1:
                parents.append(odd)
            for p in parents:
                if 1 <= p <= X and p not in bank:
                    assert raw(p, a, d) == y
                    next_frontier.add(p)
        if not next_frontier:
            break
        bank.update(next_frontier)
        frontier = next_frontier
    return bank


def descent_records(X, H, bank, a, d):
    """First strict record low and its time, plus first bank time clipped at H."""
    lower = [0] * (X + 1)
    duration = [H + 1] * (X + 1)
    meeting = [H + 1] * (X + 1)
    meeting[1] = 0
    for start in range(2, X + 1):
        x, t = start, 0
        seen = set()
        while True:
            if x in bank and t < meeting[start]:
                meeting[start] = t
            if x < start:
                lower[start], duration[start] = x, t
                meeting[start] = min(meeting[start], t + meeting[x])
                break
            if t == H or x in seen:
                break
            seen.add(x)
            x = raw(x, a, d)
            t += 1
    return lower, duration, meeting


def first_drop(n, floor, limit, lower, duration):
    threshold = max(floor, isqrt(isqrt(n ** 3)))
    x, t = n, 0
    while x > threshold:
        t += duration[x]
        if t > limit or not lower[x]:
            return 0, t
        x = lower[x]
    return x, t


def tally_meetings(X, budget, labels, meeting):
    counts = Counter()
    for n in range(1, X + 1):
        if meeting[n] <= budget * ceil_log2(n):
            assert labels[n] in (UNKNOWN, ROOT)
            counts["certified"] += 1
            counts["certified_truth_unresolved"] += labels[n] == UNKNOWN
        elif labels[n] == ROOT:
            counts["known_root_missed"] += 1
    return {"C": budget, "certified": counts["certified"],
            "survivors": X - counts["certified"],
            "known_root_missed": counts["known_root_missed"],
            "certified_truth_unresolved": counts["certified_truth_unresolved"]}


def tally_drops(X, floor, budgets, labels, lower, duration):
    # status[n] is positive for a failed leg number, -1 for a terminal miss,
    # and zero for a certified success. All earlier starts are already scored.
    statuses = [[0] * (X + 1) for _ in budgets]
    totals = [Counter() for _ in budgets]
    failures = [Counter() for _ in budgets]
    for n in range(1, X + 1):
        log_n = ceil_log2(n)
        x, t = (n, 0) if n <= floor else first_drop(
            n, floor, budgets[-1] * log_n, lower, duration)
        for C, status, counts, failed in zip(budgets, statuses, totals, failures):
            if n <= floor:
                status[n] = 0 if labels[n] == ROOT else -1
            elif x == 0 or t > C * log_n:
                status[n] = 1
            elif status[x] > 0:
                status[n] = 1 + status[x]
            else:
                status[n] = status[x]
            if status[n] > 0:
                failed[status[n]] += 1
            elif status[n] == -1:
                counts["uncertified_floor"] += 1
            else:
                assert labels[n] in (UNKNOWN, ROOT)
                counts["certified"] += 1
                counts["certified_truth_unresolved"] += labels[n] == UNKNOWN
            counts["known_root_missed"] += status[n] != 0 and labels[n] == ROOT
    rows = []
    for C, counts, failed in zip(budgets, totals, failures):
        reached = counts["certified"] + counts["uncertified_floor"]
        assert reached + sum(failed.values()) == X
        rows.append({"B": floor, "C": C, "reached_floor": reached,
                     "uncertified_floor": counts["uncertified_floor"],
                     "certified": counts["certified"], "survivors": X - counts["certified"],
                     "failed_legs": dict(sorted(failed.items())),
                     "known_root_missed": counts["known_root_missed"],
                     "certified_truth_unresolved": counts["certified_truth_unresolved"]})
    return rows


def transfer_loss(X, floor, C, lower, duration):
    """Empty-bank finite bound for 3n+1, with all starts in the floor certified."""
    stages = []
    T = X
    while T > floor:
        Y = max(floor, isqrt(isqrt(T ** 3)))
        fiber = Counter()
        exceptions = 0
        for n in range(1, T + 1):
            y, _ = first_drop(n, floor, C * ceil_log2(n), lower, duration)
            if y:
                assert y <= Y
                fiber[y] += 1
            else:
                exceptions += 1
        assert exceptions + sum(fiber.values()) == T
        stages.append({"from": T, "to": Y, "E": exceptions, "K": max(fiber.values())})
        T = Y
    loss = 0
    for row in reversed(stages):
        loss = row["E"] + row["K"] * loss
    return {"stages": stages, "loss": loss}


def check_direct(X, a, d, floor, budgets, labels, bank, meeting, lower, duration):
    """Replay small and evenly spaced starts without record-low compression."""
    starts = set(range(1, min(100, X) + 1)) | set(range(1, X + 1, max(1, X // 100)))
    for n in starts:
        x = n
        in_bank = False
        for _ in range(2 * ceil_log2(X) + 1):
            if x > X:
                break
            if x == 1:
                in_bank = True
                break
            x = raw(x, a, d)
        assert (n in bank) == in_bank
        for C in budgets:
            limit = C * ceil_log2(n)
            x = n
            clock = 0 if x in bank else None
            for t in range(1, limit + 1):
                if clock is not None:
                    break
                x = raw(x, a, d)
                if x in bank:
                    clock = t
            assert (meeting[n] if meeting[n] <= limit else None) == clock
            x = n
            while x > floor:
                y, elapsed = first_drop(x, floor, C * ceil_log2(x), lower, duration)
                threshold = max(floor, isqrt(isqrt(x ** 3)))
                z = x
                for t in range(1, C * ceil_log2(x) + 1):
                    z = raw(z, a, d)
                    if z <= threshold:
                        assert (z, t) == (y, elapsed)
                        break
                else:
                    assert y == 0
                if y == 0:
                    break
                assert y < x
                x = y
            if x <= floor and labels[x] == ROOT:
                assert labels[n] in (UNKNOWN, ROOT)


def census(X, a, d, floors, budgets):
    label = f"{a}n{d:+}"
    depth = 2 * ceil_log2(X)
    labels, cycles = classify(X, a, d)
    bank = inverse_bank(X, depth, a, d)
    assert all(labels[n] in (UNKNOWN, ROOT) for n in bank)
    H = budgets[-1] * ceil_log2(X)
    lower, duration, meeting = descent_records(X, H, bank, a, d)
    fate = Counter(labels[1:])
    permanent = X - fate[ROOT] - fate[UNKNOWN]
    if X == 100_000 and (a, d) == (3, 991):
        assert (permanent, fate[UNKNOWN]) == (12_174, 0)
    if X == 100_000 and (a, d) == (3, -1):
        assert (fate[5], fate[17], permanent) == (32_104, 34_866, 66_970)
    if d > 1:
        assert all(labels[n] != ROOT for n in range(d, X + 1, d))
    rows = []
    for B in floors:
        group = tally_drops(X, B, budgets, labels, lower, duration)
        if (a, d) == (3, 1) and all(v == ROOT for v in labels[1:B+1]):
            for row in group:
                bound = transfer_loss(X, B, row["C"], lower, duration)
                assert row["survivors"] <= bound["loss"]
                row["empty_bank_bound"] = bound
        rows.extend(group)
        check_direct(X, a, d, B, budgets, labels, bank, meeting, lower, duration)
    meets = [tally_meetings(X, C, labels, meeting) for C in budgets]
    known_roots = [n for n in range(2, X + 1) if labels[n] == ROOT]
    max_required = None
    if all(meeting[n] <= H for n in known_roots):
        max_required = max(((meeting[n] + ceil_log2(n) - 1) // ceil_log2(n)
                            for n in known_roots), default=0)
    return {"map": label, "X": X, "truth": {"root": fate[ROOT], "permanent": permanent,
            "unresolved": fate[UNKNOWN], "basins_by_cycle_min": {
                v: {"count": fate[v], "period": cycles[v]} for v in sorted(cycles)}},
            "truth_search": {"bits": TRUTH_BITS, "uncached_steps": TRUTH_STEPS},
            "drop": rows, "meeting": {"bank_height": X, "bank_depth": depth,
                                      "bank_size": len(bank), "rows": meets,
                                      "min_C_for_all_known_roots": max_required}}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cutoffs", type=int, nargs="+", default=[10_000, 100_000])
    p.add_argument("--floors", type=int, nargs="+", default=[32, 32_767])
    p.add_argument("--budgets", type=int, nargs="+", default=[4, 16, 64])
    args = p.parse_args()
    if min(args.cutoffs + args.floors + args.budgets) < 1:
        p.error("all cutoffs, floors and budgets must be positive")
    for X in sorted(set(args.cutoffs)):
        for a, d in MAPS:
            row = census(X, a, d, sorted(set(args.floors)), sorted(set(args.budgets)))
            print(json.dumps(row, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
