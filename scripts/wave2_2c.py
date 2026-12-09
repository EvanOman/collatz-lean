"""Exact integer experiments for Track 2C; no third-party dependencies."""

from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class DigitRule:
    kind: str
    lhs: str
    rhs: str

    @property
    def label(self):
        anchors = {"left": ("L", ""), "right": ("", "R"), "swap": ("", "")}
        left, right = anchors[self.kind]
        return f"{left}{self.lhs}{right}->{left}{self.rhs}{right}"


def binary_suffix(n):
    """MSB-first encoding with the leading 1 supplied by the left marker."""
    assert n > 0
    return bin(n)[3:].translate(str.maketrans("01", "ft"))


def digit_rules(a, b):
    odd_digit = str((a + b) // 2)
    dynamic = [DigitRule("right", "f", ""), DigitRule("right", "t", odd_digit)]
    swaps = []
    for i, bit in enumerate("ft"):
        for j in range(a):
            q, r = divmod(a * i + j, 2)
            swaps.append(DigitRule("swap", bit + str(j), str(q) + "ft"[r]))
    leading = [DigitRule("left", str(j), binary_suffix(a + j)) for j in range(a)]
    return dynamic + swaps + leading


def six_rules(rules):
    return [rule for rule in rules if rule.kind == "right"
            or (rule.kind == "swap" and rule.lhs in ("f1", "t1"))
            or (rule.kind == "left" and rule.lhs in ("0", "2"))]


def digit_value(a, word):
    value = 1
    for digit in word:
        if digit in "ft":
            value = 2 * value + (digit == "t")
        else:
            value = a * value + int(digit)
    return value


def local_rewrites(word, rules):
    for rule in rules:
        if rule.kind == "right":
            positions = (len(word) - len(rule.lhs),)
        elif rule.kind == "left":
            positions = (0,)
        else:
            positions = range(len(word) - len(rule.lhs) + 1)
        for i in positions:
            if i >= 0 and word.startswith(rule.lhs, i):
                yield rule, word[:i] + rule.rhs + word[i + len(rule.lhs):]


def check_rewrite_semantics(a, b, rules):
    """Check *every* redex of every mixed numeral with at most four digits."""
    alphabet = "ft" + "".join(map(str, range(a)))
    count = 0
    for size in range(5):
        for digits in product(alphabet, repeat=size):
            word = "".join(digits)
            n = digit_value(a, word)
            for rule, successor in local_rewrites(word, rules):
                expected = n
                if rule.kind == "right":
                    expected = ((a * n + b) if n % 2 else n) // 2
                assert digit_value(a, successor) == expected
                count += 1
    return count


def canonical_cycle(a, b, seed, rules):
    """Use one dynamic step followed by conversions to binary on each turn."""
    w = binary_suffix(seed)
    values = [seed]
    steps = 0
    while True:
        n = values[-1]
        assert n > 1 and steps < 10000
        dynamic, w = next((r, v) for r, v in local_rewrites(w, rules) if r.kind == "right")
        assert dynamic.lhs == "ft"[n % 2]
        steps += 1
        while any(c not in "ft" for c in w):
            _, w = next((r, v) for r, v in local_rewrites(w, rules) if r.kind != "right")
            steps += 1
        n1 = ((a * n + b) if n % 2 else n) // 2
        assert w == binary_suffix(n1)
        if n1 in values:
            assert n1 == seed
            return {"values": values + [n1], "local_steps": steps}
        values.append(n1)


def position_score(word, first, later):
    return first[word[0]] + sum(later[c] for c in word[1:]) if word else 0


def position_margins(rules, first, later):
    """First vs internal is an exhaustive split for this positional weight.

    Common following digits keep their 'later' status when a left or swap
    rule fires. A right rule has no following digits. An internal common
    prefix cancels, so a single binary letter represents all such prefixes.
    """
    margins = {}
    for rule in rules:
        prefixes = ("",) if rule.kind == "left" else ("", "f")
        margins[rule.label] = [
            position_score(p + rule.lhs, first, later) - position_score(p + rule.rhs, first, later)
            for p in prefixes
        ]
    return margins


def search_matrices(a, rules, restricted):
    """Enumerate the reported three-dimensional homogeneous matrix template."""
    alphabet = "ft" + "".join(map(str, range(a)))
    full = six = count = 0
    example = None
    six_names = {r.label for r in restricted}
    for odd_weight, lead_gap, tail_weight, one_weight in product(
            range(2, 7), range(3), range(1, 6), range(2, 13)):
        first = dict.fromkeys(alphabet, tail_weight)
        first.update({"f": 1, "t": odd_weight, "0": odd_weight + lead_gap, "1": one_weight})
        later = dict.fromkeys(alphabet, 0)
        later.update({"f": 1, "t": 1, "1": one_weight})
        # For initial column (S,I,C)=(0,1,1), update to
        # (S + (first[d] - later[d])*I + later[d]*C, 0, C).
        assert all(first[c] >= later[c] for c in alphabet)
        margins = position_margins(rules, first, later)
        fails = {rule for rule, delta in margins.items() if min(delta) <= 0}
        count += 1
        full += not fails
        if not (fails & six_names):
            six += 1
            if example is None:
                example = {"first": first, "later": later}
    return {"tested": count, "strict_full": full, "strict_six": six, "first_six_witness": example}


def interpreted_polynomial(word, coefficients):
    """Ascending coefficients of the univariate polynomial for the word."""
    p = [0, 1]
    for d in word:
        quadratic, linear, constant = coefficients[d]
        out = [0] * (2 * len(p) - 1 if quadratic else len(p))
        if quadratic:
            for i, x in enumerate(p):
                for j, y in enumerate(p):
                    out[i + j] += quadratic * x * y
        for i, x in enumerate(p):
            out[i] += linear * x
        out[0] += constant
        p = out
    return p


def positive_polynomial_on_naturals(p):
    """Exact strict positivity using Cauchy's bound on the moduli of roots."""
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    if len(p) == 1:
        return p[0] > 0
    if p[-1] < 0 or p[0] <= 0:
        return False
    if all(x >= 0 for x in p):
        return True
    bound = 2 + max(abs(x) for x in p[:-1]) // p[-1]
    for x in range(1, bound + 1):
        y = 0
        for coefficient in reversed(p):
            y = x * y + coefficient
        if y <= 0:
            return False
    return True


def scalar_strict(rule, coefficients):
    """Prefix accumulator x ranges over N, except x=0 at the left marker."""
    p = interpreted_polynomial(rule.lhs, coefficients)
    q = interpreted_polynomial(rule.rhs, coefficients)
    if rule.kind == "left":
        return p[0] > q[0]
    length = max(len(p), len(q))
    p += [0] * (length - len(p))
    q += [0] * (length - len(q))
    return positive_polynomial_on_naturals([x - y for x, y in zip(p, q)])


def search_scalar_polynomials(a, rules, restricted):
    """p_d(x)=Q*x²+L*x+c_d. Q and L are shared within each radix.

    Binary constants range independently from 0 to 3. Radix-a constants
    are uniform, rising, or falling with digit, from an offset in 0..4.
    Every digit map is strictly increasing, which licenses every suffix.
    """
    full = six = conversion = count = 0
    six_names = {r.label for r in restricted}
    for qb, qa, lb, la in product(range(2), range(2), (1, 2), (1, 2)):
        for bf, bt, base, pattern in product(range(4), range(4), range(5), range(3)):
            coeff = {"f": (qb, lb, bf), "t": (qb, lb, bt)}
            for j in range(a):
                extra = (0, j, a - 1 - j)[pattern]
                coeff[str(j)] = (qa, la, base + extra)
            failed = {r.label for r in rules if not scalar_strict(r, coeff)}
            count += 1
            full += not failed
            six += not (six_names & failed)
            conversion += all(r.kind == "right" or r.label not in failed for r in rules)
    return {"tested": count, "strict_full": full, "strict_six": six, "strict_conversions": conversion}


def rewrite_experiments():
    """Return deterministic, JSON-serializable results for the three maps."""
    output = {}
    for a, b, seeds in ((3, 1, ()), (3, -1, (5, 17)), (5, 1, (13, 17))):
        rules = digit_rules(a, b)
        restricted = six_rules(rules)
        stats = {
            "rules": len(rules),
            "checked_redexes": check_rewrite_semantics(a, b, rules),
            "matrix_template": search_matrices(a, rules, restricted),
            "scalar_template": search_scalar_polynomials(a, rules, restricted),
            "full_cycles": [canonical_cycle(a, b, n, rules) for n in seeds],
        }
        if a == 3:
            first = dict(zip("ft012", (1, 4, 5, 10, 3)))
            later = dict(zip("ft012", (1, 1, 0, 10, 0)))
            stats["lean_matrix_margins"] = position_margins(rules, first, later)
            if b == 1:
                assert all(min(d) > 0 for d in position_margins(restricted, first, later).values())
            else:
                # Least significant digit is printed on the right.
                words = ("ft", "f1", "0t", "01", "t1", "2f", "2", "ft")
                for u, v in zip(words, words[1:]):
                    assert any(w == v for _, w in local_rewrites(u, restricted))
                stats["six_rule_loop"] = words
        output[f"{a}n{b:+d}"] = stats
    return output


def shortcut(n, a=3, b=1):
    return (a * n + b) // 2 if n % 2 else n // 2


def mixed_seed(k, h, r, ternary_exponent=None):
    """Least positive n with 3^d | n, n+1=2^k*m, 3^k*m=r (mod 2^h)."""
    d = k if ternary_exponent is None else ternary_exponent
    two, three = 2**(k+h), 3**d
    m = r * pow(3**k, -1, 2**h) % 2**h
    return three * (((2**k*m-1)*pow(three, -1, two)) % two)


def trace(n, h, a=3, b=1):
    path = [n]
    for _ in range(h):
        path.append(shortcut(path[-1], a, b))
    return path


def inverse_join(n, horizon):
    """Return any smaller start with both clocks <= horizon, or None after exhaustive search."""
    for t, y in enumerate(trace(n, horizon)):
        level = {y}
        for s in range(horizon+1):
            if not level:
                break
            if min(level) < n:
                return t, s, min(level)
            if s == horizon:
                break
            next_level = set()
            for x in level:
                # Even/odd inverse steps both obey z+1 >= (2/3)*(x+1).
                # If even the relaxed bound stays above n, prune the entire subtree.
                if (2**(horizon-s))*(x+1) >= (3**(horizon-s))*(n+1):
                    continue
                next_level.add(2*x)
                if x%3 == 2:
                    next_level.add((2*x-1)//3)
            level = next_level
    return None

def valuation_two(n):
    assert n > 0
    return (n & -n).bit_length()-1


def adaptive_experiments():
    direct, predrop, residual = [], [], []
    for k in range(1, 33):
        n = mixed_seed(k, k, 1)
        # Select a large enough representative of the same CRT progression.
        period = 3**k * 2**(2*k)
        n += period
        path = trace(n, 2*k)
        peak = path[k]
        assert valuation_two(n+1) == k and n % 3**k == 0
        assert peak == 3**k * ((n+1)//2**k) - 1
        assert path[-1] == peak//2**k < n
        direct.append((k, n, path[-1]))
    for ell in range(2, 21, 2):
        k = 0
        while 3**k < 2**(k+ell):
            k += 1
        n = mixed_seed(k, ell, 1)
        period = 3**k * 2**(k+ell)
        if (n+1)//2**k <= 2**(ell+1):
            n += period
        path = trace(n, k+ell)
        y = path[-1]
        u = (2*y-1)//3
        assert valuation_two(n+1) == k and n % 3**k == 0
        assert min(path) == n and shortcut(u) == y and 0 < u < n
        predrop.append((ell,k,n,u,y))
    for n in range(3, 32768, 2):
        k = valuation_two(n+1)
        X = 3**k * ((n+1)//2**k)
        e = valuation_two(X-1)
        assert (min(trace(n,k+e)) == n) == (2**e*n+1 <= X)
        if e == 1:
            assert valuation_two((X-1)//2+1)+1 == valuation_two(X+1)
    # Check pruning against explicit enumeration of all smaller seeds at small sizes.
    for n in range(2, 80):
        for h in range(6):
            targets = set(trace(n,h))
            expected = any(targets.intersection(trace(m,h)) for m in range(1,n))
            assert expected == (inverse_join(n,h) is not None)
    for horizon in (12,20,28,36):
        for k in range(2,8):
            n = mixed_seed(k, horizon+2, 2**(horizon+1)-1, horizon)
            m = (n+1)//2**k
            X = 3**k*m
            assert n % 3**horizon == 0 and valuation_two(n+1) == k
            assert valuation_two(X-1) == 1 and valuation_two((X-1)//2+1) == horizon
            assert inverse_join(n, horizon) is None
            residual.append((k,horizon,n))
    fixed_valuations = []
    for horizon in (12, 24, 36):
        k = 3
        h = horizon + 2
        n0 = mixed_seed(k, h, 2**(horizon+1)-1, 3)
        stride = 27 * 2**(k+h)
        seeds = [n0 + i*stride for i in range(81) if (n0 + i*stride) % 81]
        assert len(seeds) == 54
        hard = [n for n in seeds if inverse_join(n, horizon) is None]
        fixed_valuations.append({"horizon": horizon, "sample": len(seeds),
                                 "no_join": len(hard), "first_witness": hard[0]})
    return {"drop_examples_k1_to_32": direct, "before_drop_joins": predrop,
            "two_sided_hard_examples": residual, "both_valuations_three": fixed_valuations}


def potential_experiments(limit=4096):
    """Check the non-monotone digit-length/valuation rank at an input-dependent horizon."""
    results = {}
    for a,b in ((3,1),(3,-1),(5,1)):
        failures = [0]*7
        first = [None]*7
        for n in range(2,limit+1):
            k = valuation_two((a-2)*n+b)
            path = trace(n, 2*(k+1), a, b)
            features = [(x.bit_length(), valuation_two((a-2)*x+b))
                        for x in path if x > 1]
            if 1 in path:
                continue
            for c in range(7):
                vals = [size+c*run for size,run in features]
                if min(vals[1:]) >= vals[0]:
                    failures[c] += 1
                    if first[c] is None:
                        first[c] = n
        results[f"{a}n{b:+d}"] = {"failures_by_c": failures, "first_by_c": first}
    return results


def minus_exclusion(horizon):
    """Replay the kernel checker's affine gap bound on both binary lifts."""
    nodes = 0

    def exclude(remaining, period, x, a, y, b):
        nonlocal nodes
        nodes += 1
        if period > a or 5*period*b*x > 5*period*a*y + remaining*a*b + 2*period*b:
            return True
        if a == b and x == y:
            return False
        if remaining == 0:
            return True
        for bit in (0, 1):
            u, v = x+a*bit, y+b*bit
            if not exclude(remaining-1, 2*period, shortcut(u,3,-1), a*(3 if u%2 else 1),
                           shortcut(v,3,-1), b*(3 if v%2 else 1)):
                return False
        return True

    for gap in range(1, (horizon+2)//5+1):
        if not exclude(horizon, 1, gap, 1, 0, 1):
            return False, nodes
    return True, nodes


def sieve_experiments(check_minus):
    # Reuse Wave 1's independent exhaustive dyadic algorithm for comparison.
    import runpy
    from pathlib import Path
    w1 = runpy.run_path(str(Path(__file__).with_name("wave1_1c.py")))
    rows = list(w1["sieve"](3,1,12,{12}))
    dyadic = set(rows[-1].merged_residues)
    joint = [n for n in range(4096*9) if n%4096 in dyadic and n%9 in (0,1,3,6,7)]
    assert (rows[-1].pure,len(dyadic),len(joint)) == (226,182,910)
    for a,b,h,r,smaller in ((3,1,6,15,14),(3,-1,29,282858841,282858839),
                             (5,1,13,1637,1635)):
        p,q = trace(r,h,a,b),trace(smaller,h,a,b)
        assert p[-1]==q[-1] and sum(x%2 for x in p[:-1]) == sum(x%2 for x in q[:-1])
        assert all(a**sum(x%2 for x in p[:i]) > 2**i for i in range(1,h+1))
        assert min(p)==r
    for a,h in ((3,6),(5,13)):
        counts = [(r.pure,r.merged) for r in w1["sieve"](a,1,h,set())]
        assert all(u==c for u,c in counts[:-1]) and counts[-1][0]>counts[-1][1]
    excluded, nodes = minus_exclusion(28)
    assert excluded
    result = {"pure12": 226, "merged12": len(dyadic), "joint_classes": len(joint),
              "joint_modulus": 4096*9, "minus_exclusion_nodes": nodes}
    if check_minus:
        from contextlib import redirect_stdout
        from io import StringIO
        report = StringIO()
        with redirect_stdout(report):
            w1["check_first_minus_merge"]()
        result["wave1_depth28_scan"] = report.getvalue().strip()
    return result


def main():
    from argparse import ArgumentParser
    import json
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--verify-minus-minimum", action="store_true",
                        help="also replay Wave 1's exhaustive 3n-1 depth-28 scan")
    args = parser.parse_args()
    results = {"adaptive": adaptive_experiments(), "sieve": sieve_experiments(args.verify_minus_minimum),
               "adaptive_potentials": potential_experiments(), "rewrite": rewrite_experiments()}
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()

