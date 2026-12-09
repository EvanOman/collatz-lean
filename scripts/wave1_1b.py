"""Exact finite Collatz transfer experiments. Run with python3 -B scripts/wave1_1b.py.

P acts on observables by averaging the two lifts r, r+M. Matrices below
use A=2P so traces, characteristic polynomials, and max-plus weights are
integral. A state's two edges are counted separately, even if they coincide.
The dense spectral and max-plus checks are intended for small quotients.
The inverse-branch operator L acts separately on rational Mahler polynomials
over Q_2; its action there is computed exactly by degree-preserving interpolation.
"""

import argparse
from collections import Counter
from fractions import Fraction as F
from math import comb, gcd, lcm


def step(x, q, d):
    return (q * x + d) // 2 if x % 2 else x // 2


def kernel(a, b, q, d):
    modulus = 2**a * 3**b
    return [
        [(step(x, q, d) % modulus, x % 2) for x in (r, r + modulus)]
        for r in range(modulus)
    ]


def transfer(edges, values):
    return [F(values[u] + values[v], 2) for (u, _), (v, _) in edges]


def parity(x, k, q, d):
    word = 0
    for j in range(k):
        word |= (x % 2) << j
        x = step(x, q, d)
    return word


def tilted_moment(m, height, q, d):
    """Relative to the exact full-block expectation of 2^(number of odd steps)."""
    total = sum(2 ** parity(x, m, q, d).bit_count() for x in range(1, height + 1))
    return F(total * 2**m, height * 3**m)


def check_reflection(edges, a, b, q, d):
    reflected = kernel(a, b, q, -d)
    n = len(edges)
    for x, choices in enumerate(edges):
        assert sorted(((-y) % n, odd) for y, odd in choices) == sorted(reflected[-x % n])


def differences(values):
    """Newton/Mahler coordinates on the representatives 0,...,len(values)-1."""
    row = list(values)
    coeffs = []
    while row:
        coeffs.append(row[0])
        row = [right - left for left, right in zip(row, row[1:])]
    return coeffs


def evaluate_newton(coeffs, x):
    return sum(c * comb(x, j) for j, c in enumerate(coeffs[: x + 1]))


def transfer_newton(edges, coeffs):
    """Action of P on rational coefficients in the finite binomial basis."""
    values = [evaluate_newton(coeffs, x) for x in range(len(edges))]
    return differences(transfer(edges, values))


def mahler_value(coeffs, x):
    """Evaluate sum c_j binom(x,j) by the generalized binomial recurrence."""
    basis, value = F(1), F(0)
    for j, c in enumerate(coeffs):
        value += c * basis
        basis *= F(x - j, j + 1)
    return value


def inverse_branch_value(coeffs, x, q, d):
    return (mahler_value(coeffs, 2 * x) + mahler_value(coeffs, F(2 * x - d, q))) / 2


def inverse_branch_mahler(coeffs, q, d):
    """L on polynomials over Q_2. Both inverse branches carry Z_2 into Z_2."""
    return differences(inverse_branch_value(coeffs, x, q, d) for x in range(len(coeffs)))


def check_inverse_branch_mahler(q, d):
    assert inverse_branch_mahler([1], q, d) == [1]
    for j in range(5):
        coeffs = [0] * j + [1]
        image = inverse_branch_mahler(coeffs, q, d)
        # The triangular operator on degrees <=j has this entry on degree j.
        assert image[-1] == F(2**j, 2) * (1 + F(1, q**j))
        for x in [F(-7), F(-2, 3), F(9, 5), F(17)]:
            assert mahler_value(image, x) == inverse_branch_value(coeffs, x, q, d)
        if j == 3:
            print("  Mahler(L binom(x,3)):", ", ".join(map(str, image)))


def check_direct_lifts(edges, q, d, depth=4):
    """Compare P^depth with genuine orbits of the 2^depth lifts per residue."""
    n = len(edges)
    for r in range(n):
        law = Counter({r: 1})
        for _ in range(depth):
            updated = Counter()
            for u, count in law.items():
                for v, _ in edges[u]:
                    updated[v] += count
            law = updated
        direct = Counter()
        for h in range(2**depth):
            x = r + h * n
            for _ in range(depth):
                x = step(x, q, d)
            direct[x % n] += 1
        assert law == direct


def char_from_traces(traces):
    """Monic coefficients in descending powers via Newton's identities."""
    coeffs = [1]
    for k in range(1, len(traces) + 1):
        total = -sum(coeffs[k - j] * traces[j - 1] for j in range(1, k + 1))
        assert total % k == 0
        coeffs.append(total // k)
    return coeffs


def characteristic(edges):
    n = len(edges)
    power = [[int(x == y) for y in range(n)] for x in range(n)]
    traces = []
    for _ in range(n):
        power = [
            [i + j for i, j in zip(power[u], power[v])]
            for (u, _), (v, _) in edges
        ]
        traces.append(sum(row[i] for i, row in enumerate(power)))
    return char_from_traces(traces)


def divide_linear(coeffs, root):
    quotient = [coeffs[0]]
    for c in coeffs[1:-1]:
        quotient.append(c + quotient[-1] * root)
    assert coeffs[-1] + quotient[-1] * root == 0
    return quotient


def primitive(coeffs):
    """Clear denominators and content without changing the polynomial's sign."""
    denom = lcm(*(F(c).denominator for c in coeffs))
    integers = [int(c * denom) for c in coeffs]
    while integers and integers[0] == 0:
        integers.pop(0)
    content = gcd(*integers)
    return [c // content for c in integers]


def sturm(coeffs):
    degree = len(coeffs) - 1
    seq = [primitive(coeffs), primitive([c * (degree - j) for j, c in enumerate(coeffs[:-1])])]
    while seq[-1]:
        p, divisor = seq[-2:]
        while len(p) >= len(divisor):
            multiple = F(p[0], divisor[0])
            p = primitive(
                [c - multiple * divisor[j] if j < len(divisor) else c
                 for j, c in enumerate(p)]
            )
        seq.append([-c for c in p])
    return seq[:-1]


def evaluate(coeffs, x):
    value = 0
    for c in coeffs:
        value = value * x + c
    return value


def right_variations(seq, x):
    """Signs just to the right of x also work at a repeated-root endpoint."""
    signs = []
    for p in seq:
        v = evaluate(p, x)
        while not v:
            degree = len(p) - 1
            p = [c * (degree - j) for j, c in enumerate(p[:-1])]
            v = evaluate(p, x)
        signs.append(v > 0)
    return sum(left != right for left, right in zip(signs, signs[1:]))


def modulus_product(chi):
    """Polynomial with roots lambda_i lambda_j (i<=j), omitting zeros and Perron 2."""
    reduced = divide_linear(chi, 2)
    while reduced[-1] == 0:
        reduced.pop()
    m = len(reduced) - 1
    n = m * (m + 1) // 2
    powers = [m]
    for k in range(1, 2 * n + 1):
        s = sum(reduced[j] * powers[k - j] for j in range(1, min(m, k - 1) + 1))
        if k <= m:
            s += k * reduced[k]
        powers.append(-s)
    sym_traces = []
    for k in range(1, n + 1):
        t = powers[k] ** 2 + powers[2 * k]
        assert t % 2 == 0
        sym_traces.append(t // 2)
    return char_from_traces(sym_traces)


def gap_bracket(chi):
    """Certified rational enclosure of 1-max|lambda(P)| to six decimals.

    For real matrices the largest nonnegative root of the product polynomial
    equals the squared largest remaining eigenvalue modulus of A. Test that
    root against rational squares using Sturm sign variations. The upper
    endpoint 4 (corresponding to |lambda(P)|=1) must not be a root.
    """
    p = modulus_product(chi)
    if len(p) == 1:
        return "1"
    assert evaluate(p, 4) != 0
    seq = sturm(p)
    final = right_variations(seq, 4)
    scale = 10**6
    lo, hi = 0, scale
    while hi - lo > 1:
        mid = (lo + hi) // 2
        rad_squared = 4 * F(mid, scale) ** 2
        if right_variations(seq, rad_squared) > final:
            lo = mid
        elif not evaluate(p, rad_squared):
            return str(F(scale - mid, scale))
        else:
            hi = mid
    assert right_variations(seq, 4 * F(lo, scale) ** 2) > final
    assert right_variations(seq, 4 * F(hi, scale) ** 2) == final
    return f"[{F(scale-hi, scale)}, {F(scale-lo, scale)}]"


def stationary(edges):
    """Solve (A^t-2I) pi=0 and sum(pi)=1 exactly. Assumes simple eigenvalue 2."""
    n = len(edges)
    rows = [[F(-2 * (y == x)) for x in range(n)] + [F(0)] for y in range(n)]
    for x, choices in enumerate(edges):
        for y, _ in choices:
            rows[y][x] += 1
    rows[-1] = [F(1)] * (n + 1)
    for i in range(n):
        j = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(n):
            if j != i and rows[j][i]:
                rows[j] = [x - rows[j][i] * y for x, y in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def check_law(edges, pi):
    assert sum(pi) == 1 and min(pi) >= 0
    updated = [F(0)] * len(edges)
    for x, choices in enumerate(edges):
        for y, _ in choices:
            updated[y] += pi[x] / 2
    assert updated == pi


def max_cycle_mean(edges, bit):
    """Karp max-plus cycle mean, implicit zero initial cost at every vertex."""
    n = len(edges)
    dp = [[0] * n]
    for _ in range(n):
        best = [None] * n
        for x, choices in enumerate(edges):
            if dp[-1][x] is None:
                continue
            for y, label in choices:
                score = dp[-1][x] + (label == bit)
                if best[y] is None or score > best[y]:
                    best[y] = score
        dp.append(best)
    return max(min(F(dp[n][x] - dp[k][x], n - k)
                   for k in range(n) if dp[k][x] is not None)
               for x in range(n) if dp[n][x] is not None)


def odd_witness(a, b, q, d, edges):
    # Fixed all-odd point in Z_2. Its 3-adic coordinate is independent.
    two, three = 2**a, 3**b
    r2 = (-d * pow(q - 2, -1, two)) % two
    y = (-d if q == 3 else 0) % three
    start = y
    path = []
    while True:
        x = r2 + two * ((y - r2) * pow(two, -1, three) % three)
        path.append(x)
        y = (q * y + d) * pow(2, -1, three) % three
        if y == start:
            break
    for u, v in zip(path, path[1:] + path[:1]):
        assert (v, 1) in edges[u]
    return path


def parity_experiment(k, q, d):
    n = 2**k
    words = [parity(r, k, q, d) for r in range(n)]
    assert len(set(words)) == n
    assert all(words[r] == parity(-r, k, q, -d) for r in range(n))
    assert Counter(w.bit_count() for w in words) == {i: comb(k, i) for i in range(k + 1)}
    prefix = words[1 : min(33, n)]
    hist = [sum(w.bit_count() == i for w in prefix) for i in range(k + 1)]
    rational_coeffs = differences(words)
    coeffs = [c % n for c in rational_coeffs]
    assert all(evaluate_newton(coeffs, r) % n == words[r] for r in range(n))
    # A finite Mahler-basis transfer on Q_k, using the least integer
    # representative of each output as a rational-valued observable.
    edges = kernel(k, 0, q, d)
    the_image = transfer(edges, words)
    image_coeffs = transfer_newton(edges, rational_coeffs)
    assert all(evaluate_newton(image_coeffs, r) == the_image[r] for r in range(n))
    # At half-grid boundaries finite binomial interpolation is only asserted
    # on the given residue representatives. No infinite-space spectrum is inferred.
    print(f"  Q_{k}(0..7)={words[:8]}, popcounts(n=1..{len(prefix)})={hist}")
    print(f"  Mahler(Q) mod {n}, j<8: {coeffs[:8]}")
    print("  Mahler(PQ), j<8:", ", ".join(map(str, image_coeffs[:8])))


def word_cycle_candidates(limit, q, d):
    """Exact primitive positive integer cycles ordered by their smallest member."""
    cycles = set()
    for depth in range(1, limit + 1):
        for word in range(2**depth):
            slope, intercept = 1, 0
            for j in range(depth):
                if word >> j & 1:
                    slope *= q
                    intercept = q * intercept + d * 2**j
            denominator = 2**depth - slope
            if intercept % denominator:
                continue
            x = intercept // denominator
            if x <= 0:
                continue
            start = x
            orbit = []
            for j in range(depth):
                assert x % 2 == (word >> j & 1)
                orbit.append(x)
                x = step(x, q, d)
            assert x == start
            if len(set(orbit)) == depth:
                cycles.add((min(orbit), depth, word.bit_count()))
    return sorted(cycles)


def run(a, b, q, d, k, period):
    print(f"q={q} d={d:+}")
    parity_experiment(k, q, d)
    check_inverse_branch_mahler(q, d)
    assert tilted_moment(8, 2**8, q, d) == 1
    for m in (8, 16, 32):
        row = [str(tilted_moment(m, h, q, d)) for h in (1, 16, 64)]
        print(f"  R_{m}(H), H=1,16,64: " + ", ".join(row))
    print(f"  positive cycles through period {period} (min, period, odd):",
          word_cycle_candidates(period, q, d))
    tested_a = sorted({0, a})
    for j in range(b + 1):
        three = 3**j
        small = kernel(0, j, q, d)
        chi = characteristic(small)
        pi = stationary(small)
        check_law(small, pi)
        if q == 5:
            assert pi == [F(1, three)] * three
        if q == 3:
            predicted = [1, -2]
            for level in range(1, j + 1):
                order = 2 * 3 ** (level - 1)
                ext = predicted + [0] * order
                for i, c in enumerate(predicted):
                    ext[i + order] -= c
                predicted = ext
            assert chi == predicted
        print(f"  mod 3^{j}: chi(2P)={chi}, pi=" + ",".join(map(str, pi)))
        if three <= 9:
            print("    absolute spectral gap, exact or enclosed:", gap_bracket(chi))
        for i in tested_a:
            edges = kernel(i, j, q, d)
            n = len(edges)
            pi_joint = [pi[r % three] / 2**i for r in range(n)]
            check_law(edges, pi_joint)
            check_reflection(edges, i, j, q, d)
            check_direct_lifts(edges, q, d)
            assert (characteristic(edges) if i else chi) == chi + [0] * (n - three)
            lo, hi = 1 - max_cycle_mean(edges, 0), max_cycle_mean(edges, 1)
            witness = odd_witness(i, j, q, d, edges)
            assert (lo, hi) == (0, 1) and (0, 0) in edges[0]
            print(f"    M={n}: odd cycle means [{lo},{hi}], all-odd witness {witness}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--a", type=int, default=2, help="joint 2-exponent")
    parser.add_argument("--b", type=int, default=2, help="highest 3-exponent")
    parser.add_argument("--bits", type=int, default=6, help="2-adic parity/Mahler bits")
    parser.add_argument("--period", type=int, default=12, help="enumerate all cycles to this period")
    args = parser.parse_args()
    if min(args.a, args.b, args.period, args.bits) < 0:
        parser.error("exponents and period must be nonnegative")
    for q, d in [(3, 1), (3, -1), (5, 1)]:
        run(args.a, args.b, q, d, args.bits, args.period)


if __name__ == "__main__":
    main()
