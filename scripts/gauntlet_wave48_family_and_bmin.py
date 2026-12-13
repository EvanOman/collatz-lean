#!/usr/bin/env python3
"""Wave 48 Track 2 Executable Exact-Arithmetic Gauntlet:
  Probe 1: Family-wide K_{8/9} cap (1/d)Z outside [-1, 0] for all odd d <= 10,000
           with gcd(d, 6) = 1 (periodic rational cycles in [-1, 0], exact involution
           symmetry, full 3.58e12-pair survival census, and m = 20, 24, 28 MITM).
  Probe 2: Exact b_min(K, S) spectrum & prime-order rigidity for 3n + d, 3n - d,
           5n + d, and carry-free F_2[t] (exhaustive K <= 19 + K = 22, targeted
           high-K MITM up to K = 31, and K = 41, S = 65, b = 29 verification).

Pure stdlib Python, exact integer arithmetic, zero Lean dependencies.
Exit code 0 certifies every assertion and prints reproducible tables.
"""

from __future__ import annotations

import math
import time
from collections import Counter


# ---------------------------------------------------------------------------
# Shared exact number-theory helpers
# ---------------------------------------------------------------------------


def is_prime(n: int) -> bool:
    """Deterministic Miller-Rabin primality test for n < 3.3e24."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard_rho(n: int) -> int:
    """Deterministic Pollard-rho factor finder for composite odd n."""
    if n % 2 == 0:
        return 2
    for c in range(1, 50):
        x = 2
        y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
    raise RuntimeError(f"pollard_rho failed on {n}")


def factorize(n: int) -> list[tuple[int, int]]:
    """Return sorted prime-power factorization [(p, e), ...] of n >= 1."""
    if n <= 1:
        return []
    counts: Counter[int] = Counter()
    d = 2
    while d * d <= n and d <= 10000:
        while n % d == 0:
            counts[d] += 1
            n //= d
        d += 1 if d == 2 else 2
    stack = [n] if n > 1 else []
    while stack:
        x = stack.pop()
        if x == 1:
            continue
        if is_prime(x):
            counts[x] += 1
        else:
            f = pollard_rho(x)
            stack.append(f)
            stack.append(x // f)
    return sorted(counts.items())


def fmt_factors(facs: list[tuple[int, int]]) -> str:
    if not facs:
        return "1"
    return " * ".join(f"{p}^{e}" if e > 1 else str(p) for p, e in facs)


def mult_order(a: int, p: int) -> int:
    """Exact multiplicative order of a mod prime p."""
    assert is_prime(p) and a % p != 0
    order = p - 1
    for q, _ in factorize(p - 1):
        while order % q == 0 and pow(a, order // q, p) == 1:
            order //= q
    assert pow(a, order, p) == 1
    return order


def ceil_s(q: int, k: int) -> int:
    """Smallest integer S with 2^S > q^k."""
    qk = q**k
    s = qk.bit_length()
    if (1 << (s - 1)) > qk:
        s -= 1
    assert qk < (1 << s) < 2 * qk
    return s


def bin_entropy(p: float) -> float:
    return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)


# ---------------------------------------------------------------------------
# PROBE 1: Family-Wide K_{8/9} cap (1/d)Z Outside [-1, 0] (d <= 10,000)
# ---------------------------------------------------------------------------


def tau_d(w: int, d: int, max_steps: int = 2000) -> int:
    """Exact D_2 = {0, 1} survival time of integer w under 8 w' = 9 w + d * b."""
    t = 0
    while t < max_steps:
        if (w & 7) == 0:
            w = (9 * w) >> 3
            t += 1
        elif ((w + d) & 7) == 0:
            w = (9 * w + d) >> 3
            t += 1
        else:
            return t
    raise RuntimeError(f"Exceeded max_steps={max_steps} for w={w}, d={d}")


def build_S_m_with_jump(m: int) -> list[tuple[int, int]]:
    """Build all 2^m pairs (s, B_s) for S_m^(2) mod 8^m where:
       s = (-9^{-1} sum_{r<m} b_r (8/9)^r) mod 8^m,
       B_s = sum_{r<m} b_r 8^r 9^{m-1-r},
    satisfying 8^m w_m = 9^m w_0 + d * B_s for w_0 = (d * s) mod 8^m.
    """
    mod = 1 << (3 * m)
    mask = mod - 1
    inv9 = pow(9, -1, mod)
    step = (8 * inv9) & mask
    cur = (-inv9) & mask
    items = [(0, 0)]
    for r in range(m):
        add_B = (1 << (3 * r)) * (9 ** (m - 1 - r))
        items = items + [((s + cur) & mask, B + add_B) for s, B in items]
        cur = (cur * step) & mask
    assert len(items) == (1 << m)
    return items


def mitm_min_w_d(d: int, m: int) -> tuple[int, int]:
    """Exact w_min(d, m) = min((d * S_m^(2) mod 8^m) \\ {0}) and its survival time."""
    mod = 1 << (3 * m)
    mask = mod - 1
    inv9 = pow(9, -1, mod)
    step = (8 * inv9) & mask
    w: list[int] = []
    cur = (-d * inv9) & mask
    for _ in range(m):
        w.append(cur)
        cur = (cur * step) & mask

    m1 = m // 2
    L = [0]
    for r in range(m1):
        wr = w[r]
        L = L + [(x + wr) & mask for x in L]
    R = [0]
    for r in range(m1, m):
        wr = w[r]
        R = R + [(x + wr) & mask for x in R]

    L.sort()
    R.sort()

    best = mod
    nL = len(L)
    if nL > 1 and L[1] < best:
        best = L[1]
    j = nL - 1
    for y in R:
        if 0 < y < best:
            best = y
        target = mod - y
        while j >= 0 and L[j] > target:
            j -= 1
        if j + 1 < nL:
            val = L[j + 1] + y - mod
            if 0 < val < best:
                best = val

    assert 0 < best < mod
    t = tau_d(best, d)
    assert t >= m
    # Verify exact involution symmetry on the record itself
    assert tau_d(-d - best, d) == t
    return best, t


def run_probe1() -> None:
    print("=" * 78)
    print("PROBE 1: Family-Wide K_{8/9} cap (1/d)Z Outside [-1, 0] (d <= 10,000)")
    print("=" * 78)
    t0 = time.time()

    ds = [d for d in range(1, 10001, 2) if d % 3 != 0]
    assert len(ds) == 3333

    # 1A. Verify exact involution symmetry tau_d(-d - w) == tau_d(w)
    for d in (1, 5, 7, 17, 29, 145, 217, 1241, 2465, 9997):
        for w in range(1, 200):
            assert tau_d(w, d) == tau_d(-d - w, d)
    print("[1A] Exact involution symmetry w <-> -d - w (u <-> -1 - u, b <-> 1 - b,")
    print("     lambda <-> -lambda) verified: u_0 > 0 and u_0 < -1 have IDENTICAL")
    print("     survival-time spectra for every odd d with gcd(d, 6) = 1.")

    # 1B. Exhaustive periodic rational cycles in (-1, 0) for ALL d <= 10,000, ALL periods
    t1 = time.time()
    total_cycles = 0
    ds_with_cycles: set[int] = set()
    prim_cycles: list[tuple[int, int, int, str]] = []
    max_nonper_interior_tau = 0
    max_nonper_interior_info: tuple[int, int, int] = (0, 0, 0)

    for d in ds:
        d_mod8 = d & 7
        state = bytearray(d)  # 0=unvisited, 1=on current path, 2=done
        # Only k = -w in [1, d-1] with k == 0 or d mod 8 can take >= 1 step
        for start_base in (8, d_mod8):
            for k0 in range(start_base, d, 8):
                if state[k0] != 0:
                    continue
                # Fast 1-step check before allocating path
                kn0 = (9 * k0) >> 3 if (k0 & 7) == 0 else (9 * k0 - d) >> 3
                if kn0 <= 0 or kn0 >= d:
                    state[k0] = 2
                    # Escaped [-d, 0] after 1 step; check full tau if escaped outside [-d, 0]
                    if kn0 < 0 or kn0 > d:
                        t_esc = 1 + tau_d(-kn0, d)
                        if t_esc > max_nonper_interior_tau:
                            max_nonper_interior_tau = t_esc
                            max_nonper_interior_info = (t_esc, d, -k0)
                    continue
                r1 = kn0 & 7
                if r1 != 0 and r1 != d_mod8:
                    state[k0] = 2
                    continue

                path = [k0]
                state[k0] = 1
                k = kn0
                while 0 < k < d and state[k] == 0:
                    r = k & 7
                    if r == 0:
                        kn = (9 * k) >> 3
                    elif r == d_mod8:
                        kn = (9 * k - d) >> 3
                    else:
                        break
                    state[k] = 1
                    path.append(k)
                    k = kn

                if 0 < k < d and state[k] == 1:
                    idx = path.index(k)
                    cyc = path[idx:]
                    total_cycles += 1
                    ds_with_cycles.add(d)
                    if math.gcd(d, cyc[0]) == 1:
                        # Rotate to min k = |-w| and extract binary word b
                        mi = min(range(len(cyc)), key=lambda i: cyc[i])
                        cyc = cyc[mi:] + cyc[:mi]
                        bword = "".join("0" if (v & 7) == 0 else "1" for v in cyc)
                        # Verify exact rational cycle equation
                        w = -cyc[0]
                        for ch in bword:
                            bval = 1 if ch == "1" else 0
                            assert (9 * w + d * bval) % 8 == 0
                            w = (9 * w + d * bval) // 8
                        assert w == -cyc[0]
                        prim_cycles.append((len(cyc), d, cyc[0], bword))
                else:
                    # Non-periodic interior orbit starting at k0; measure full tau if escaped
                    if k < 0 or k > d:
                        t_esc = len(path) + tau_d(-k, d)
                        if t_esc > max_nonper_interior_tau:
                            max_nonper_interior_tau = t_esc
                            max_nonper_interior_info = (t_esc, d, -k0)
                for node in path:
                    state[node] = 2

    dt_1b = time.time() - t1
    prim_cycles.sort()
    assert len(prim_cycles) == 7
    assert total_cycles == 254
    assert len(ds_with_cycles) == 232

    # Verify d=17 cycle matches 3n - 17 cycle 101 -> 143 -> 103 -> 73 -> 101 via n = 5d - 2w
    n17 = 5 * 17 - 2 * (-8)
    assert n17 == 101
    orb17 = []
    cur_n = n17
    for _ in range(4):
        orb17.append(cur_n)
        y = 3 * cur_n - 17
        while (y & 1) == 0:
            y >>= 1
        cur_n = y
    assert orb17 == [101, 143, 103, 73] and cur_n == 101

    # Verify self-dual infinite family u_0 = -8^m / (9^m + 8^m) for m = 1..5
    for m_sd in range(1, 6):
        d_sd = 9**m_sd + 8**m_sd
        w_sd = -(8**m_sd)
        w_cur = w_sd
        for r in range(2 * m_sd):
            bval = 0 if r < m_sd else 1
            assert (9 * w_cur + d_sd * bval) % 8 == 0
            w_cur = (9 * w_cur + d_sd * bval) // 8
        assert w_cur == w_sd

    print(
        f"\n[1B] Exact periodic rational cycles in K_{{8/9}} cap (-1, 0) for ALL 3,333"
        f" d <= 10,000 ({dt_1b:.2f}s):"
    )
    print(
        f"     Total cycles: {total_cycles} across {len(ds_with_cycles)} denominators;"
        f" exact primitive cycles: {len(prim_cycles)} (ALL periods p >= 1)."
    )
    print("     p |    d |   min |-w| | word b | d factorization       | 3n-d start n=5d-2w")
    for p, d, mk, bw in prim_cycles:
        n_start = 5 * d + 2 * mk
        print(
            f"     {p} | {d:4d} | {mk:10d} | {bw:6s} | {fmt_factors(factorize(d)):21s} | {n_start}"
        )
    print(
        f"     Self-dual family u_0 = -8^m/(9^m+8^m) verified m=1..5 (next d=10,657 > 10,000)."
    )
    print(
        f"     Deepest non-periodic interior escape from (-d, 0): tau={max_nonper_interior_info[0]}"
        f" at d={max_nonper_interior_info[1]}, w_0={max_nonper_interior_info[2]}."
    )

    # 1C. Full family-wide positive survivor census for 1 <= w_0 < 8^10 across ALL 3,333 d <= 10,000
    t2 = time.time()
    m0 = 10
    mod = 1 << (3 * m0)
    mask = mod - 1
    shift = 3 * m0
    pow9 = 9**m0
    S10_jump = [(s, B) for s, B in build_S_m_with_jump(m0) if s != 0]
    assert len(S10_jump) == (1 << m0) - 1

    dist_A: Counter[int] = Counter()
    dist_B: Counter[int] = Counter()
    dist_C: Counter[int] = Counter()
    dist_cyc_d: Counter[int] = Counter()
    dist_nocyc_d: Counter[int] = Counter()
    top_A: list[tuple[int, int, int]] = []
    top_B: list[tuple[int, int, int]] = []
    top_C: list[tuple[int, int, int]] = []
    min_top_A = 0
    min_top_B = 0
    min_top_C = 0

    for d in ds:
        has_cyc = d in ds_with_cycles
        d_ten = 10 * d
        for s, B_s in S10_jump:
            w0 = (d * s) & mask
            if w0 == 0:
                continue
            # Jump straight to step m0 in one exact operation
            wm = (pow9 * w0 + d * B_s) >> shift
            r = wm & 7
            if r == 0:
                t = m0 + 1 + tau_d((9 * wm) >> 3, d)
            elif ((wm + d) & 7) == 0:
                t = m0 + 1 + tau_d((9 * wm + d) >> 3, d)
            else:
                t = m0

            dist_A[t] += 1
            if has_cyc:
                dist_cyc_d[t] += 1
            else:
                dist_nocyc_d[t] += 1

            if t >= min_top_A:
                if len(top_A) < 8 or t > min_top_A:
                    top_A.append((t, d, w0))
                    top_A.sort(key=lambda x: (-x[0], x[2]))
                    if len(top_A) > 8:
                        top_A.pop()
                    min_top_A = top_A[-1][0] if len(top_A) == 8 else 0

            if w0 <= d_ten:
                dist_B[t] += 1
                if t >= min_top_B:
                    if len(top_B) < 6 or t > min_top_B:
                        top_B.append((t, d, w0))
                        top_B.sort(key=lambda x: (-x[0], x[2]))
                        if len(top_B) > 6:
                            top_B.pop()
                        min_top_B = top_B[-1][0] if len(top_B) == 6 else 0
                if w0 <= d:
                    dist_C[t] += 1
                    if t >= min_top_C:
                        if len(top_C) < 6 or t > min_top_C:
                            top_C.append((t, d, w0))
                            top_C.sort(key=lambda x: (-x[0], x[2]))
                            if len(top_C) > 6:
                                top_C.pop()
                            min_top_C = top_C[-1][0] if len(top_C) == 6 else 0

    dt_1c = time.time() - t2

    # Independently verify every top record directly with tau_d (both + and - side!)
    for t, d, w0 in top_A + top_B + top_C:
        assert tau_d(w0, d) == t
        assert tau_d(-d - w0, d) == t

    tot_pairs_A = len(ds) * (mod - 1)
    tot_pairs_B = sum(10 * d for d in ds)
    tot_pairs_C = sum(d for d in ds)
    max_tau_A = max(dist_A)
    assert sum(dist_A.values()) == len(ds) * ((1 << m0) - 1)

    print(
        f"\n[1C] Exact family-wide positive scan [1, 8^10) across ALL 3,333 d <= 10,000"
        f" ({tot_pairs_A:.3e} pairs, {dt_1c:.2f}s):"
    )
    print("     m |   obs(tau>=m) |    exp(4^-m) |  ratio | cyc-d(232) rate | noncyc-d(3101) rate")
    for m in range(10, max_tau_A + 2):
        obs = sum(v for k, v in dist_A.items() if k >= m)
        exp = tot_pairs_A * (0.25**m)
        obs_c = sum(v for k, v in dist_cyc_d.items() if k >= m)
        obs_nc = sum(v for k, v in dist_nocyc_d.items() if k >= m)
        rate_c = obs_c / (len(ds_with_cycles) * (mod - 1) * (0.25**m))
        rate_nc = obs_nc / ((len(ds) - len(ds_with_cycles)) * (mod - 1) * (0.25**m))
        print(
            f"    {m:2d} | {obs:13d} | {exp:12.2f} | {obs/exp:6.4f} | {rate_c:15.4f} | {rate_nc:19.4f}"
        )

    print(f"\n     Box A (1 <= w_0 < 8^10, {tot_pairs_A:.2e} pairs) top 5: {top_A[:5]}")
    print(
        f"     Box B (0 < u_0 <= 10, {tot_pairs_B:.2e} pairs, exp@15={tot_pairs_B*0.25**15:.3f})"
        f" top 5: {top_B[:5]}"
    )
    print(
        f"     Box C (0 < u_0 <= 1, {tot_pairs_C:.2e} pairs, exp@12={tot_pairs_C*0.25**12:.3f})"
        f" top 5: {top_C[:5]}"
    )

    # 1D. High-depth exact MITM at m = 20, 24, 28 across 16 key denominators
    t3 = time.time()
    key_ds = [
        (1, "3n+1 baseline"),
        (5, "3n+5 control"),
        (17, "prim cyc p=2"),
        (145, "prim cyc p=4 (self-dual)"),
        (217, "prim cyc p=3"),
        (1241, "prim cyc p=6 (self-dual)"),
        (2465, "prim cyc p=4"),
        (7, "factor of 217"),
        (29, "factor of 145"),
        (31, "factor of 217"),
        (73, "factor of 1241"),
        (5123, "Box B record d"),
        (7567, "Box A record d"),
        (9359, "Box C record d"),
        (9997, "largest d<=10000"),
    ]
    print("\n[1D] High-depth exact MITM w_min(d, m) = min((d * S_m^(2) mod 8^m) \\ {0}):")
    print(
        "       d | role                     | log2(w_20)/20 | log2(w_24)/24 | log2(w_28)/28"
        " | w_min(d, 28)               | tau"
    )
    ratios_28: list[float] = []
    for d, role in key_ds:
        w20, _ = mitm_min_w_d(d, 20)
        w24, _ = mitm_min_w_d(d, 24)
        w28, t28 = mitm_min_w_d(d, 28)
        r20 = math.log2(w20) / 20.0
        r24 = math.log2(w24) / 24.0
        r28 = math.log2(w28) / 28.0
        ratios_28.append(r28)
        print(
            f"    {d:4d} | {role:24s} | {r20:13.4f} | {r24:13.4f} | {r28:13.4f}"
            f" | {w28:26d} | {t28:2d}"
        )
    dt_1d = time.time() - t3
    mean_r28 = sum(ratios_28) / len(ratios_28)
    assert 1.80 < min(ratios_28) and max(ratios_28) < 2.20
    assert 1.95 < mean_r28 < 2.05
    print(
        f"     m=28 mean log2(w_min)/28 = {mean_r28:.4f} (range [{min(ratios_28):.4f},"
        f" {max(ratios_28):.4f}], theory 2.0000) ({dt_1d:.2f}s; Probe 1 total {time.time()-t0:.2f}s)"
    )


# ---------------------------------------------------------------------------
# PROBE 2: Exact b_min(K, S) Spectrum & Prime-Order Rigidity
# ---------------------------------------------------------------------------


def cyc_q(q: int, a: list[int]) -> int:
    """Exact Q_q(a) = sum_{j < K} q^{K - 1 - j} 2^{sum_{i < j} a_i}."""
    res = 0
    s = 0
    for aj in a:
        res = q * res + (1 << s)
        s += aj
    return res


def is_strict_raney(a: list[int]) -> bool:
    k = len(a)
    s_tot = sum(a)
    pref = 0
    for j in range(1, k):
        pref += a[j - 1]
        if not (k * pref < j * s_tot):
            return False
    return True


def is_primitive(a: list[int]) -> bool:
    n = len(a)
    for i in range(1, n):
        if a[i:] + a[:i] == a:
            return False
    return True


def run_count(a: list[int]) -> int:
    """Exact number of cyclic 1-runs (= Simons-de Weger waves) for S > K."""
    return sum(1 for x in a if x >= 2)


def enum_strict_raney_top(
    q: int, K: int, S: int, top_k: int = 5
) -> tuple[int, int, list[tuple[int, int, list[int]]]]:
    """Exhaustively enumerate ALL strict Raney words of (K, S) and return
    (D, count, top_k smallest (b, run_count, word)).
    """
    D = abs((1 << S) - (q**K))
    pows2 = [1 << i for i in range(S)]
    top: list[tuple[int, int, list[int]]] = []
    max_b_keep = D + 1
    count = 0
    a = [0] * K

    def dfs(j: int, pref: int, qmod: int, runs: int) -> None:
        nonlocal count, max_b_keep
        if j == K - 1:
            aj = S - pref
            a[j] = aj
            r = runs + (1 if aj >= 2 else 0)
            qm = (q * qmod + pows2[pref]) % D
            count += 1
            g = math.gcd(D, qm)
            b = D // g
            if len(top) < top_k or b < max_b_keep:
                top.append((b, r, a[:]))
                top.sort(key=lambda x: (x[0], x[1]))
                if len(top) > top_k:
                    top.pop()
                max_b_keep = top[-1][0] if len(top) == top_k else D + 1
            return
        hi = min(((j + 1) * S - 1) // K - pref, S - (K - 1 - j) - pref)
        qm_base = (q * qmod + pows2[pref]) % D
        for aj in range(1, hi + 1):
            a[j] = aj
            dfs(j + 1, pref + aj, qm_base, runs + (1 if aj >= 2 else 0))

    dfs(0, 0, 0, 0)
    # Verify top entries exactly against full-precision cyc_q
    for b, r, w in top:
        assert is_strict_raney(w) and is_primitive(w) and len(w) == K and sum(w) == S
        assert run_count(w) == r
        Q = cyc_q(q, w)
        assert D // math.gcd(D, Q) == b
    return D, count, top


def enum_weak_raney_prim_check(q: int, K: int, S: int) -> tuple[int, int]:
    """Check if non-strict-Raney primitive necklaces (only possible when gcd(K, S) > 1)
    achieve any smaller b(a) than strict Raney words.
    """
    D = abs((1 << S) - (q**K))
    pows2 = [1 << i for i in range(S)]
    best_b = D + 1
    prim_cnt = 0
    a = [0] * K

    def dfs(j: int, pref: int, qmod: int) -> None:
        nonlocal best_b, prim_cnt
        if j == K - 1:
            aj = S - pref
            a[j] = aj
            if is_primitive(a):
                prim_cnt += 1
                qm = (q * qmod + pows2[pref]) % D
                b = D // math.gcd(D, qm)
                if b < best_b:
                    best_b = b
            return
        hi = min(((j + 1) * S) // K - pref, S - (K - 1 - j) - pref)
        qm_base = (q * qmod + pows2[pref]) % D
        for aj in range(1, hi + 1):
            a[j] = aj
            dfs(j + 1, pref + aj, qm_base)

    dfs(0, 0, 0)
    return best_b, prim_cnt


def mitm_exhaustive_mod_M(
    K: int, S: int, M: int, stop_after: int | None = None
) -> tuple[int, list[list[int]]]:
    """Exhaustive MITM over ALL strict Raney words of (K, S) finding those with M | Q_3(a)."""
    K1 = K // 2
    K2 = K - K1
    S1_hi = (K1 * S - 1) // K
    pows2_M = [pow(2, i, M) for i in range(S + 1)]
    pow3_K2 = pow(3, K2, M)
    total_words = 0
    hits: list[list[int]] = []

    for S1 in range(S1_hi, K1 - 1, -1):
        S2 = S - S1
        left_map: dict[int, list[list[int]]] = {}
        left_cnt = 0
        aL = [0] * K1

        def dfsL(j: int, pref: int, qm: int) -> None:
            nonlocal left_cnt
            if j == K1 - 1:
                aj = S1 - pref
                if aj >= 1:
                    aL[j] = aj
                    qf = (3 * qm + pows2_M[pref]) % M
                    left_cnt += 1
                    lst = left_map.get(qf)
                    if lst is None:
                        left_map[qf] = [aL[:]]
                    else:
                        lst.append(aL[:])
                return
            hi = min(((j + 1) * S - 1) // K - pref, S1 - (K1 - 1 - j) - pref)
            qb = (3 * qm + pows2_M[pref]) % M
            for aj in range(1, hi + 1):
                aL[j] = aj
                dfsL(j + 1, pref + aj, qb)

        dfsL(0, 0, 0)
        if left_cnt == 0:
            continue

        inv2_S1 = pow(pows2_M[S1], -1, M)
        factor = (-pow3_K2 * inv2_S1) % M
        target_map = {(factor * qL) % M: ws for qL, ws in left_map.items()}

        aR = [0] * K2
        rcnt = 0

        def dfsR(j: int, pref: int, qm: int) -> None:
            nonlocal rcnt
            if stop_after is not None and len(hits) >= stop_after:
                return
            if j == K2 - 1:
                aj = S2 - pref
                if aj >= 1:
                    aR[j] = aj
                    qf = (3 * qm + pows2_M[pref]) % M
                    rcnt += 1
                    ws = target_map.get(qf)
                    if ws is not None:
                        for wL in ws:
                            hits.append(wL + aR[:])
                            if stop_after is not None and len(hits) >= stop_after:
                                return
                return
            hi = min(((K1 + j + 1) * S - 1) // K - S1 - pref, S2 - (K2 - 1 - j) - pref)
            qb = (3 * qm + pows2_M[pref]) % M
            for aj in range(1, hi + 1):
                aR[j] = aj
                dfsR(j + 1, pref + aj, qb)
                if stop_after is not None and len(hits) >= stop_after:
                    return

        dfsR(0, 0, 0)
        total_words += left_cnt * rcnt
        if stop_after is not None and len(hits) >= stop_after:
            break

    for w in hits:
        assert is_strict_raney(w) and is_primitive(w) and len(w) == K and sum(w) == S
        assert cyc_q(3, w) % M == 0
    return total_words, hits


def mitm_bounded_mod_M(
    K: int, S: int, M: int, max_left: int = 80000, max_right: int = 80000
) -> list[int] | None:
    """Bounded MITM search for a strict Raney word of (K, S) with M | Q_3(a)."""
    K1 = K // 2
    K2 = K - K1
    S1_hi = (K1 * S - 1) // K
    pows2_M = [pow(2, i, M) for i in range(S + 1)]
    pow3_K2 = pow(3, K2, M)

    for S1 in range(S1_hi, K1 - 1, -1):
        S2 = S - S1
        left_map: dict[int, list[int]] = {}
        aL = [0] * K1

        def dfsL(j: int, pref: int, qm: int) -> None:
            if len(left_map) >= max_left:
                return
            if j == K1 - 1:
                aj = S1 - pref
                if aj >= 1:
                    aL[j] = aj
                    qf = (3 * qm + pows2_M[pref]) % M
                    if qf not in left_map:
                        left_map[qf] = aL[:]
                return
            hi = min(((j + 1) * S - 1) // K - pref, S1 - (K1 - 1 - j) - pref)
            qb = (3 * qm + pows2_M[pref]) % M
            for aj in range(1, hi + 1):
                aL[j] = aj
                dfsL(j + 1, pref + aj, qb)
                if len(left_map) >= max_left:
                    return

        dfsL(0, 0, 0)
        if not left_map:
            continue

        inv2_S1 = pow(pows2_M[S1], -1, M)
        factor = (-pow3_K2 * inv2_S1) % M
        target_map = {(factor * qL) % M: wL for qL, wL in left_map.items()}

        aR = [0] * K2
        found: list[int] | None = None
        rcnt = 0

        def dfsR(j: int, pref: int, qm: int) -> None:
            nonlocal found, rcnt
            if found is not None or rcnt >= max_right:
                return
            if j == K2 - 1:
                aj = S2 - pref
                if aj >= 1:
                    aR[j] = aj
                    qf = (3 * qm + pows2_M[pref]) % M
                    rcnt += 1
                    wL = target_map.get(qf)
                    if wL is not None:
                        found = wL + aR[:]
                return
            hi = min(((K1 + j + 1) * S - 1) // K - S1 - pref, S2 - (K2 - 1 - j) - pref)
            qb = (3 * qm + pows2_M[pref]) % M
            for aj in range(1, hi + 1):
                aR[j] = aj
                dfsR(j + 1, pref + aj, qb)
                if found is not None or rcnt >= max_right:
                    return

        dfsR(0, 0, 0)
        if found is not None:
            assert is_strict_raney(found) and is_primitive(found)
            assert len(found) == K and sum(found) == S and cyc_q(3, found) % M == 0
            return found
    return None


def poly_mul_f2(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def run_probe2() -> None:
    print("\n" + "=" * 78)
    print("PROBE 2: Exact b_min(K, S) Spectrum, Prime-Order Rigidity & F_2[t] Contrast")
    print("=" * 78)
    t0 = time.time()

    # Exact asymptotic entropy gap constants
    alpha3 = math.log2(3.0)
    gap3 = 1.0 - bin_entropy(1.0 / alpha3)
    exp3_K = alpha3 * gap3
    alpha5 = math.log2(5.0)
    gap5 = 1.0 - bin_entropy(1.0 / alpha5)
    exp5_K = alpha5 * gap5
    print(
        f"[2.0] Exact Stirling entropy margins D / N(K, S) ~ 2^(c*K) ~ D^(theta):"
    )
    print(
        f"      3n +/- d: theta = 1 - H_2(log_3 2) = {gap3:.6f}, c = {exp3_K:.6f}"
        f" (D/N ~ 2^{exp3_K:.5f}K ~ D^{gap3:.5f})"
    )
    print(
        f"      5n + d:   theta = 1 - H_2(log_5 2) = {gap5:.6f}, c = {exp5_K:.6f}"
        f" (D_5/N ~ 2^{exp5_K:.5f}K ~ D_5^{gap5:.5f})"
    )

    # 2A. Exhaustive exact b_min(K, S) for 3n + d, S = ceil(K log_2 3), K = 2..17
    t1 = time.time()
    print("\n[2A] Exhaustive exact b_min(K, S) for 3n + d (S = ceil(K log_2 3), K = 2..17):")
    print(
        "      K |  S |    N(K,S) |        D |    D/N |    b_min | logb/logD |"
        " r (E[r]) | top-5 b(a) | gcd(D,Q) / b_min factors"
    )
    exact_records: dict[int, tuple[int, int, str, int, int]] = {}
    for K in range(2, 18):
        S = ceil_s(3, K)
        D, cnt, top5 = enum_strict_raney_top(3, K, S, top_k=5)
        if math.gcd(K, S) == 1:
            assert cnt == math.comb(S - 1, K - 1) // K
        bmin, rmin, wmin = top5[0]
        gmin = D // bmin
        ratio = math.log(bmin) / math.log(D)
        er = K * (S - K) / (S - 1)
        top_bs = [x[0] for x in top5]
        p_max_k = factorize(D)[-1][0]
        hit_str = "YES (exact)" if gmin % p_max_k == 0 else "NO (exact)"
        exact_records[K] = (S, D, hit_str, bmin, rmin)
        print(
            f"     {K:2d} | {S:2d} | {cnt:9d} | {D:8d} | {D/cnt:6.2f} | {bmin:8d} |"
            f" {ratio:9.4f} | {rmin:2d} ({er:4.1f}) | {str(top_bs):28s} |"
            f" g={fmt_factors(factorize(gmin))}; b={fmt_factors(factorize(bmin))}"
        )
        # Verify 3n+5 (187) & (347) appear at K=17, S=27
        if K == 17:
            assert bmin == 5 and top_bs[:2] == [5, 5]
            assert 187 in [5 * cyc_q(3, wmin[i:] + wmin[:i]) // D for i in range(17)] or any(
                187 in [5 * cyc_q(3, w[i:] + w[:i]) // D for i in range(17)]
                for b, _, w in top5
                if b == 5
            )
    dt_2a = time.time() - t1

    # Check weak-Raney primitive necklaces when gcd(K, S) > 1 for K <= 15
    weak_diffs = []
    for K in (6, 9, 10, 12, 15):
        S = ceil_s(3, K)
        D, _, top5 = enum_strict_raney_top(3, K, S, top_k=1)
        b_weak, _ = enum_weak_raney_prim_check(3, K, S)
        if b_weak < top5[0][0]:
            weak_diffs.append((K, S, top5[0][0], b_weak))
    print(
        f"     Weak-Raney primitive check (gcd(K,S)>1, K in {{6,9,10,12,15}}):"
        f" differences={weak_diffs} ({dt_2a:.2f}s)"
    )

    # Also exact K = 18, 19, 22 via exhaustive MITM!
    print("\n[2A+] Exact b_min(K, S) for K = 18, 19, 22 via EXHAUSTIVE MITM:")
    for K in (18, 19, 22):
        S = ceil_s(3, K)
        D = (1 << S) - 3**K
        facs = factorize(D)
        p_max = facs[-1][0]
        N_exact = math.comb(S - 1, K - 1) // K
        t_m = time.time()
        tot, hits = mitm_exhaustive_mod_M(K, S, p_max)
        assert tot == N_exact
        if hits:
            best_w = min(hits, key=lambda w: (D // math.gcd(D, cyc_q(3, w)), run_count(w)))
            best_b = D // math.gcd(D, cyc_q(3, best_w))
            best_r = run_count(best_w)
            assert best_b <= D // p_max
            exact_records[K] = (S, D, "YES (exact)", best_b, best_r)
            print(
                f"     K={K:2d} S={S:2d} N={N_exact:8d} D={D:10d} ({fmt_factors(facs)})"
                f" | hits(p_max)={len(hits)} (exp {N_exact/p_max:.2f})"
                f" => EXACT b_min={best_b} (r={best_r}, logb/logD={math.log(best_b)/math.log(D):.4f})"
                f" ({time.time()-t_m:.2f}s)"
            )
        else:
            rem = D // p_max
            _, hits2 = mitm_exhaustive_mod_M(K, S, rem, stop_after=1)
            assert len(hits2) >= 1
            best_b = p_max
            best_r = run_count(hits2[0])
            exact_records[K] = (S, D, f"NO (N/p={N_exact/p_max:.2f})", best_b, best_r)
            print(
                f"     K={K:2d} S={S:2d} N={N_exact:8d} D={D:10d} ({fmt_factors(facs)})"
                f" | hits(p_max)=0 (exp {N_exact/p_max:.2f}) & {rem}|Q(a) hits"
                f" => EXACT b_min={best_b} (r={best_r}, logb/logD={math.log(best_b)/math.log(D):.4f})"
                f" ({time.time()-t_m:.2f}s)"
            )

    # S = ceil(K log_2 3) + 1 comparison for K = 2..14
    print("\n[2A++] Exact b_min(K, S+1) for 3n + d (S = ceil(K log_2 3) + 1, K = 2..14):")
    for K in range(2, 15):
        S = ceil_s(3, K) + 1
        D, cnt, top5 = enum_strict_raney_top(3, K, S, top_k=3)
        bmin, rmin, _ = top5[0]
        print(
            f"     K={K:2d} S={S:2d} N={cnt:6d} D={D:9d} D/N={D/cnt:7.2f}"
            f" b_min={bmin:8d} r={rmin:2d} logb/logD={math.log(bmin)/math.log(D):.4f}"
        )

    # 2B. Exact control comparisons: 3n - d (K = 2..17) and 5n + d (K = 2..10)
    print("\n[2B] Exact Controls: 3n - d (S = floor(K log_2 3), K = 2..17):")
    for K in range(2, 18):
        S = ceil_s(3, K) - 1
        D, cnt, top5 = enum_strict_raney_top(3, K, S, top_k=3)
        bmin, rmin, _ = top5[0]
        if K == 2:
            assert bmin == 1  # 3n-1 cycle 5
        if K == 7:
            assert bmin == 1  # 3n-1 cycle 17
        ratio = math.log(bmin) / math.log(D) if D > 1 else 0.0
        print(
            f"     3n-d K={K:2d} S={S:2d} N={cnt:6d} D^-={D:9d} D^-/N={D/cnt:7.2f}"
            f" b_min={bmin:9d} r={rmin:2d} logb/logD={ratio:.4f}"
        )

    print("\n[2B+] Exact Controls: 5n + d (S = ceil(K log_2 5), K = 2..10):")
    for K in range(2, 11):
        S = ceil_s(5, K)
        D, cnt, top5 = enum_strict_raney_top(5, K, S, top_k=3)
        bmin, rmin, _ = top5[0]
        if K == 3:
            assert bmin == 1  # 5n+1 cycles 13, 17
        ratio = math.log(bmin) / math.log(D) if D > 1 else 0.0
        print(
            f"     5n+d K={K:2d} S={S:2d} N={cnt:6d} D_5={D:8d} D_5/N={D/cnt:7.2f}"
            f" b_min={bmin:8d} r={rmin:2d} logb/logD={ratio:.4f}"
        )

    # 2C. Targeted High-K Prime-Order Rigidity Probe (K = 12, 17, 19, 22, 24, 27, 29, 31, 41)
    print("\n[2C] High-K Prime-Order Rigidity Probe (testing largest prime p | D with ord_p(2) >> K):")
    print(
        "      K |  S |     D/N |         p_max |    ord_p(2) | p_max|Q(a)? |"
        " best b found | logb/logD | r (E[r])"
    )
    high_k_targets = [
        (24, 39, [2113 * 77569, 77569]),
        (27, 43, [513600499]),
        (29, 46, [44110909]),
        (31, 50, [5581410661]),
    ]
    # Include exact lower-K records directly from [2A]/[2A+] in summary table
    for K in (12, 17, 19, 22):
        S, D, hit_flag, best_b, best_r = exact_records[K]
        p_max = factorize(D)[-1][0]
        ord2 = mult_order(2, p_max)
        N_est = math.comb(S - 1, K - 1) // K
        er = K * (S - K) / (S - 1)
        print(
            f"     {K:2d} | {S:2d} | {D/N_est:7.2f} | {p_max:13d} | {ord2:11d} |"
            f" {hit_flag:13s} | {best_b:12d} | {math.log(best_b)/math.log(D):9.4f} |"
            f" {best_r:2d} ({er:4.1f})"
        )

    for K, S, Ms in high_k_targets:
        D = (1 << S) - 3**K
        p_max = factorize(D)[-1][0]
        ord2 = mult_order(2, p_max)
        assert ord2 > K
        N_est = math.comb(S - 1, K - 1) // K
        er = K * (S - K) / (S - 1)
        found_w = None
        for M in Ms:
            w = mitm_bounded_mod_M(K, S, M, max_left=80000, max_right=80000)
            if w is not None:
                found_w = w
                break
        assert found_w is not None
        Q = cyc_q(3, found_w)
        assert Q % p_max == 0
        b = D // math.gcd(D, Q)
        r = run_count(found_w)
        print(
            f"     {K:2d} | {S:2d} | {D/N_est:7.2f} | {p_max:13d} | {ord2:11d} |"
            f" {'YES (MITM)':13s} | {b:12d} | {math.log(b)/math.log(D):9.4f} |"
            f" {r:2d} ({er:4.1f})"
        )

    # Verify Wave 45B K=41, S=65, b=29 witness
    w41 = [
        1, 1, 1, 1, 1, 1, 1, 2, 3, 1,
        1, 1, 2, 1, 1, 2, 1, 1, 1, 1,
        1, 1, 2, 1, 1, 1, 3, 1, 1, 5,
        1, 2, 2, 1, 1, 1, 1, 6, 2, 3, 3,
    ]
    D41 = (1 << 65) - 3**41
    Q41 = cyc_q(3, w41)
    assert is_strict_raney(w41) and is_primitive(w41)
    assert D41 // math.gcd(D41, Q41) == 29
    fac41 = factorize(D41)
    pmax41 = fac41[-1][0]
    assert pmax41 == 44835377399 and Q41 % pmax41 == 0
    ord41 = mult_order(2, pmax41)
    N41 = math.comb(64, 40) // 41
    er41 = 41 * 24 / 64
    r41 = run_count(w41)
    print(
        f"     41 | 65 | {D41/N41:7.2f} | {pmax41:13d} | {ord41:11d} |"
        f" {'YES (W45B)':13s} | {29:12d} | {math.log(29)/math.log(D41):9.4f} |"
        f" {r41:2d} ({er41:4.1f})"
    )

    # 2D. Direct Carry-Free F_2[t] Comparison (5n + 1 vs 3n + b)
    print("\n[2D] Carry-Free F_2[t] Comparison (how removing carries breaks b_min -> inf):")
    # (i) F_2[t] 5n + 1: D(2^{m-1}, 2^m) = t^{2^m} + (t^2 + 1)^{2^{m-1}} = 1 => b_min = 1 forever!
    f2t_5_verified = []
    for m in range(1, 8):  # K = 1, 2, 4, 8, 16, 32, 64
        S = 1 << m
        K = 1 << (m - 1)
        # Balanced word: K ones followed by K zeros -> composition [1]*(K-1) + [K+1]
        # Verify polynomial denominator (t^2 + 1)^K + t^S == 1
        pow_tp = 1
        for _ in range(K):
            pow_tp = poly_mul_f2(pow_tp, 5)  # 5 = t^2 + 1
        assert (pow_tp ^ (1 << S)) == 1
        # Construct exact cycle start x0 = Q_{F_2[t]}(w) with b = 1 and replay S compressed steps
        w_bits = [1] * K + [0] * K
        c = 0
        for j in range(S):
            if w_bits[j]:
                c = poly_mul_f2(c, 5) ^ (1 << j)
        x = c
        seen = set()
        for j in range(S):
            assert x not in seen and (x & 1) == w_bits[j]
            seen.add(x)
            x = (x >> 1) if (x & 1) == 0 else ((x ^ (x << 2)) ^ 1) >> 1
        assert x == c
        f2t_5_verified.append((K, S, c.bit_length() - 1))
    print("     F_2[t] 5n + 1 ((t^2+1)P + 1): D(2^{m-1}, 2^m) = 1 => b_min = 1 (deg 0) FOREVER!")
    print(f"     Verified primitive b=1 cycles (K, S, deg x_0): {f2t_5_verified}")

    # (ii) F_2[t] 3n + b ((t+1)P + b): degree monotonicity forces K <= 2^(deg b - 1),
    #      yet deg b_min ~ log_2 K (only linear in K, vs exponential 2^(0.0793 K) in Z!)
    best_by_deg: dict[int, tuple[int, int, int]] = {}
    for b in range(1, 256, 2):
        deg_b = b.bit_length() - 1
        seen_all: set[int] = set()
        for x0 in range(1, max(2, 1 << deg_b), 2):
            if x0 in seen_all:
                continue
            path: dict[int, int] = {}
            seq: list[tuple[int, int]] = []
            x = x0
            while x not in path and x not in seen_all:
                path[x] = len(seq)
                y = ((x << 1) ^ x) ^ b
                a = 0
                while y and (y & 1) == 0:
                    y >>= 1
                    a += 1
                seq.append((x, a))
                x = y
            if x in path:
                cyc = seq[path[x] :]
                K_c = len(cyc)
                S_c = sum(a for _, a in cyc)
                if S_c > K_c:
                    assert all((v.bit_length() - 1) < deg_b for v, _ in cyc)
                    if deg_b not in best_by_deg or K_c > best_by_deg[deg_b][0]:
                        best_by_deg[deg_b] = (K_c, S_c, b)
            seen_all.update(path.keys())
    print("     F_2[t] 3n + b ((t+1)P + b): b=1 has 0 nontrivial cycles (no carries => deg non-increasing),")
    print("     and max K(deg b) grows exponentially in deg b (b_min ~ O(K), not 2^(cK)):")
    for deg_b, (K_c, S_c, b_val) in sorted(best_by_deg.items()):
        print(
            f"       deg(b)={deg_b}: max K={K_c:2d} (S={S_c:2d}, b={b_val:3d},"
            f" upper bound 2^(deg b - 1)={1<<(deg_b-1):2d})"
        )
    print(f"     (Probe 2 total {time.time()-t0:.2f}s)")


def main() -> None:
    t_start = time.time()
    run_probe1()
    run_probe2()
    elapsed = time.time() - t_start
    print("\n" + "=" * 78)
    print(f"ALL WAVE 48 TRACK 2 ASSERTIONS PASSED CLEANLY (total runtime: {elapsed:.2f}s)")
    print("=" * 78)


if __name__ == "__main__":
    main()
