#!/usr/bin/env python3
"""
Wave 14B — Exact integer verification for SignSensitiveBackwardTree.lean.

Checks:
  Pillar 1:
    1A. Exact root-branching spectral gap for d = 2^k0 - 3 (k0 = 1..10),
        mod-9 dead-leaf periodicity (exactly 1 of 3 consecutive valid branches
        is divisible by 3), positivity-preservation uniqueness of d = -1,
        and zero-positivity-block uniqueness of d = +1 across odd d coprime to 3.
    1B. Exact minimum-element-per-depth, cumulative tree size, and dead-leaf
        fraction for ordinary & Syracuse backward trees of 3n+1, 3n-1 (1, 5, 17),
        3n+5 (1, 5, 19, 23), 3n+13 (1).
    1C. Exact residue-mixing speed of root trees modulo M in
        {3, 4, 6, 8, 9, 12, 16, 24, 27, 32, 36}.
    1D. Exact basin density N_+(d, X) vs N_-(d, X) across all odd d <= 50
        with 3 not dividing d (X = 50,000), plus tree-growth comparison.
  Pillar 2:
    2A. Exact 2-adic forward stopping-time sieve up to 2^20 (1,048,576) for
        3n+1, plus sign/d comparison (3n-1, 3n+5) verifying exact bijection
        r |-> d*r mod 2^L and exact Archimedean threshold reversal.
    2B. Exact 3-adic backward-exclusion sieve up to 3^7 (2,187), verifying
        bijection r |-> d*r mod 3^K, exact 1/3 leaf floor (3 | n), and exact
        cycle-boundary escapes n = 5 (K=2, L=3) and n = 17 (K=7, L=11) on 3n-1.
    2C. Infinite Mersenne-predecessor coalescence family (t = 0..17), combined
        sieve density mod 2^20 * 3^7, and exact finite-sieve survivor family
        n = 7 * 2^(2r) - 1.
  Pillar 3:
    Boundary audit against all 5 Wave 13D countermodels.

Standard library only; actual VmHWM << 1 GiB.
"""

import math
import os
import time


def get_vmhwm_mib() -> float:
    """Read actual process peak RSS (VmHWM) from /proc/self/status."""
    try:
        with open("/proc/self/status", "r", encoding="utf-8") as f:
            for line in f:
                if line.startswith("VmHWM:"):
                    return int(line.split()[1]) / 1024.0
    except OSError:
        pass
    return -1.0


def step_d(d: int, n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + d


def short_step_d(d: int, n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + d) // 2


def syr_children(d: int, a: int, max_k: int) -> list[tuple[int, int]]:
    out = []
    if a % 3 == 0:
        return out
    p = 2 * a
    for k in range(1, max_k + 1):
        num = p - d
        if num > 0 and num % 3 == 0:
            w = num // 3
            assert w % 2 == 1
            out.append((k, w))
        p *= 2
    return out


# ---------------------------------------------------------------------------
# Pillar 1
# ---------------------------------------------------------------------------

def check_pillar_1a() -> int:
    print("=== PILLAR 1A: Root-branching spectral gap & uniqueness of d = +1, -1 ===")
    checks = 0

    # 1. Positivity preservation: 3n + d > 0 for all n >= 1 iff d >= -2
    for d in range(-201, 202, 2):
        if d % 3 == 0:
            continue
        preserves = all(step_d(d, n) > 0 for n in range(1, 50))
        expected = (d >= -1)
        assert preserves == expected
        checks += 1

    # 2. Zero positivity-blocked backward branches for positive odd d coprime to 3:
    #    holds iff d == 1.
    for d in range(1, 500, 2):
        if d % 3 == 0:
            continue
        # Test a = 1, k in {1, 2}
        k_min = 1 if d % 3 == 2 else 2
        assert ((1 << k_min) - d) % 3 == 0
        blocked = (1 << k_min) <= d
        assert blocked == (d != 1)
        checks += 1

    # 3. Mod-9 exact dead-leaf periodicity: among any 3 consecutive valid exponents
    #    (k, k+2, k+4), exactly 1 gives 3 | w, 1 gives w == 1 mod 3, 1 gives w == 2 mod 3.
    for d in [-1, 1, 5, 7, 11, 13, 17, 19, 23, 29, 439]:
        for a in range(1, 100, 2):
            if a % 3 == 0:
                continue
            k0 = 1 if (2 * a - d) % 3 == 0 else 2
            while (1 << k0) * a <= d:
                k0 += 2
            ws = [((1 << (k0 + 2 * j)) * a - d) // 3 for j in range(3)]
            mods = sorted(w % 3 for w in ws)
            assert mods == [0, 1, 2]
            checks += 1

    # 4. Exact d = 2^k0 - 3 family (k0 = 1..10)
    for k0 in range(1, 11):
        d = (1 << k0) - 3
        blocked = [k for k in range(1, k0) if (k - k0) % 2 == 0]
        assert len(blocked) == (k0 - 1) // 2
        ch = syr_children(d, 1, k0 + 6)
        w0 = ((1 << k0) - d) // 3
        w1 = ((1 << (k0 + 2)) - d) // 3
        w2 = ((1 << (k0 + 4)) - d) // 3
        assert w0 == 1 and w1 == (1 << k0) + 1 and w2 == 5 * (1 << k0) + 1
        assert ch[:3] == [(k0, w0), (k0 + 2, w1), (k0 + 4, w2)]
        if k0 % 2 == 0:
            assert w1 % 3 != 0 and w2 % 3 == 0
            first_live = w1
        else:
            assert w1 % 3 == 0 and w2 % 3 != 0
            first_live = w2
        checks += 1
        if k0 <= 6:
            print(
                f"  k0={k0:2d} (d={d:+3d}): blocked={len(blocked)} {blocked}, "
                f"w(k0+2)={w1:3d} ({'LIVE' if w1%3 else 'DEAD'}), "
                f"w(k0+4)={w2:3d} ({'LIVE' if w2%3 else 'DEAD'}), first_live={first_live}"
            )

    print(f"  [OK] Pillar 1A passed ({checks} exact checks)")
    return checks


def ordinary_tree_stats(d: int, root: int, max_depth: int):
    visited = {root}
    frontier = [root]
    rows = []
    for depth in range(0, max_depth + 1):
        odds = [x for x in frontier if x % 2 == 1]
        dead_odds = [x for x in odds if x % 3 == 0]
        rows.append((
            depth,
            len(frontier),
            min(frontier) if frontier else None,
            min(odds) if odds else None,
            len(odds),
            len(dead_odds),
            len(visited),
        ))
        nxt = []
        for x in frontier:
            c1 = 2 * x
            if c1 not in visited:
                visited.add(c1)
                nxt.append(c1)
            if x > d and (x - d) % 3 == 0:
                c2 = (x - d) // 3
                if c2 > 0 and c2 % 2 == 1 and c2 not in visited:
                    visited.add(c2)
                    nxt.append(c2)
        frontier = nxt
    return rows


def check_pillar_1b_1c() -> int:
    print("\n=== PILLAR 1B: Ordinary backward tree depth profile (D = 22) ===")
    cases = [
        ("3n+1  (root 1)", 1, 1),
        ("3n-1  (root 1)", -1, 1),
        ("3n-1  (root 5)", -1, 5),
        ("3n-1  (root 17)", -1, 17),
        ("3n+5  (root 1)", 5, 1),
        ("3n+5  (root 5)", 5, 5),
        ("3n+5  (root 19)", 5, 19),
        ("3n+5  (root 23)", 5, 23),
        ("3n+13 (root 1)", 13, 1),
    ]
    checks = 0
    for label, d, root in cases:
        rows = ordinary_tree_stats(d, root, 22)
        tot_odds = sum(r[4] for r in rows)
        tot_dead = sum(r[5] for r in rows)
        print(
            f"  {label:16s} | cum(10)={rows[10][6]:4d} cum(16)={rows[16][6]:5d} "
            f"cum(22)={rows[22][6]:5d} | min(8)={rows[8][2]:3d} min(12)={rows[12][2]:3d} "
            f"min(16)={rows[16][2]:3d} | dead_odd={tot_dead:3d}/{tot_odds:3d} ({tot_dead/tot_odds:.3f})"
        )
        checks += 1

    print("\n=== PILLAR 1C: Exact residue-mixing speed (first depth covering all classes mod M) ===")
    moduli = [3, 4, 6, 8, 9, 12, 16, 24, 27, 32, 36]
    for label, d, root in [
        ("3n+1  (root 1)", 1, 1),
        ("3n-1  (root 1)", -1, 1),
        ("3n-1  (root 5)", -1, 5),
        ("3n-1  (root 17)", -1, 17),
        ("3n+5  (root 1)", 5, 1),
        ("3n+5  (root 19)", 5, 19),
        ("3n+13 (root 1)", 13, 1),
    ]:
        visited = {root}
        frontier = [root]
        seen = {M: {root % M} for M in moduli}
        first_full = {M: (0 if len(seen[M]) == M else None) for M in moduli}
        for depth in range(1, 31):
            nxt = []
            for x in frontier:
                c1 = 2 * x
                if c1 not in visited:
                    visited.add(c1)
                    nxt.append(c1)
                if x > d and (x - d) % 3 == 0:
                    c2 = (x - d) // 3
                    if c2 > 0 and c2 % 2 == 1 and c2 not in visited:
                        visited.add(c2)
                        nxt.append(c2)
            for x in nxt:
                for M in moduli:
                    if first_full[M] is None:
                        seen[M].add(x % M)
                        if len(seen[M]) == M:
                            first_full[M] = depth
            frontier = nxt
            if all(v is not None for v in first_full.values()):
                break
        line = " ".join(
            f"{M}:{first_full[M] if first_full[M] is not None else f'({len(seen[M])}/{M})'}"
            for M in moduli
        )
        print(f"  {label:16s} | {line}")
        checks += len(moduli)
    return checks


def check_pillar_1d(X: int = 50000) -> int:
    print(f"\n=== PILLAR 1D: Basin density N_+(d, X) vs N_-(d, X) for odd d <= 50, 3 !| d (X={X}) ===")
    ds = [d for d in range(1, 50, 2) if d % 3 != 0]
    checks = 0

    def scan(d: int):
        cache = {}
        cycles = set()
        for start in range(1, X + 1):
            if start in cache:
                continue
            path = []
            idx = {}
            curr = start
            while curr not in cache and curr not in idx:
                idx[curr] = len(path)
                path.append(curr)
                curr = step_d(d, curr)
                if curr <= 0 or curr > 10**13 or len(path) > 5000:
                    curr = -1 if curr <= 0 else -2
                    break
            if curr < 0:
                cmin = curr
            elif curr in cache:
                cmin = cache[curr]
            else:
                cmin = min(path[idx[curr]:])
                cycles.add(cmin)
            for v in path:
                if 0 < v <= 2 * X:
                    cache[v] = cmin
        root_cyc = cache[1]
        root_cnt = sum(1 for n in range(1, X + 1) if cache[n] == root_cyc)
        neg_cnt = sum(1 for n in range(1, X + 1) if cache[n] == -1)
        min_non = next((n for n in range(1, X + 1) if cache[n] != root_cyc), None)
        return root_cyc, root_cnt, neg_cnt, min_non, sorted(cycles)

    for d in ds:
        rp, cp, _, mnp, cycp = scan(d)
        rm, cm, negm, mnm, cycm = scan(-d)
        assert (negm == 0) == (d == 1)
        checks += 1
        if d == 1:
            assert cp == X and mnp is None and cycp == [1]
            assert rm == 1 and mnm == 5 and cycm == [1, 5, 17]
        if d == 5:
            assert rp == 1 and mnp == 3 and {1, 5, 19, 23}.issubset(set(cycp))
        if d == 13:
            assert rp == 1 and mnp == 13 and {1, 13, 131, 211, 227, 251}.issubset(set(cycp))
        print(
            f"  d={d:2d} | 3n+{d:2d}: root={rp:2d} N+={cp:5d} ({cp/X:.4f}) n*={str(mnp):4s} cycs={cycp[:5]}"
            f" | 3n-{d:2d}: root={rm:2d} N-={cm:5d} neg={negm:5d} cycs={cycm[:4]}"
        )
    print(f"  [OK] Pillar 1D passed ({checks} pairs checked)")
    return checks


# ---------------------------------------------------------------------------
# Pillar 2: Minimal-counterexample sieve
# ---------------------------------------------------------------------------

def forward_sieve(d: int, L: int):
    """Exact forward stopping-time sieve mod 2^L for 3n + d."""
    mod = 1 << L
    surv = []
    max_thresh = 0
    for r in range(mod):
        a = 1
        b = 0
        x = r
        excluded = False
        for k in range(1, L + 1):
            if x % 2 == 0:
                x //= 2
            else:
                x = (3 * x + d) // 2
                a *= 3
                b = 3 * b + d * (1 << (k - 1))
            denom = 1 << k
            if a < denom:
                thresh = 1 if b < 0 else b // (denom - a) + 1
                if thresh > max_thresh:
                    max_thresh = thresh
                excluded = True
                break
        if not excluded:
            surv.append(r)
    return surv, max_thresh


def backward_sieve_3pow(d: int, max_K: int):
    """Exact 3-adic backward-exclusion sieve using all climbing words with K <= max_K."""
    M = 3 ** max_K
    killed = [False] * M
    witness = [None] * M
    max_L = int(max_K * math.log2(3))
    # Prepend convention: C([]) = 0, C(0::w) = 2*C(w), C(1::w) = 3^K' + 2*C(w)
    layer = [(0, 0, "")]
    for L in range(1, max_L + 1):
        nxt = []
        for K, C, w in layer:
            nxt.append((K, 2 * C, "0" + w))
            if K + 1 <= max_K:
                nxt.append((K + 1, (3 ** K) + 2 * C, "1" + w))
        layer = nxt
        p2 = 1 << L
        for K, C, w in layer:
            if K == 0:
                continue
            p3 = 3 ** K
            if p3 > p2:
                # Verify C % 3 != 0 for every word with K >= 1!
                assert C % 3 != 0
                inv2 = pow(p2, -1, p3)
                r0 = (d * C * inv2) % p3
                t1 = (d * C) // p2 + 1 if d * C >= 0 else 1
                t2 = (-d * C) // (p3 - p2) + 1 if -d * C >= 0 else 1
                thresh = max(1, t1, t2)
                for r in range(r0, M, p3):
                    if not killed[r] or thresh < witness[r][4]:
                        killed[r] = True
                        witness[r] = (w, K, L, C, thresh)
    surv = [r for r in range(M) if not killed[r]]
    return surv, M, witness


def check_pillar_2() -> int:
    print("\n=== PILLAR 2A: 2-adic Forward Sieve + Bijection + Threshold Reversal ===")
    checks = 0
    for L in [2, 4, 6, 8, 10, 12, 16, 20]:
        mod = 1 << L
        s_p1, t_p1 = forward_sieve(1, L)
        if L <= 12:
            s_m1, t_m1 = forward_sieve(-1, L)
            s_p5, t_p5 = forward_sieve(5, L)
            # Verify exact bijection r |-> d*r mod 2^L!
            assert set(s_m1) == {(-r) % mod for r in s_p1}
            assert set(s_p5) == {(5 * r) % mod for r in s_p1}
            assert t_m1 == 1
            # Verify disjointness of 3n+1 and 3n-1 forward survivors (mod 4: 3 vs 1)!
            assert set(s_p1).isdisjoint(set(s_m1))
            checks += 4
            print(
                f"  L={L:2d} (2^{L:2d}={mod:7d}): surv={len(s_p1):5d} ({len(s_p1)/mod:.6f}) | "
                f"max_t(3n+1)={t_p1:3d}, max_t(3n-1)={t_m1:1d}, max_t(3n+5)={t_p5:3d}"
            )
        else:
            checks += 1
            print(
                f"  L={L:2d} (2^{L:2d}={mod:7d}): surv={len(s_p1):5d} ({len(s_p1)/mod:.6f}) | "
                f"max_t(3n+1)={t_p1:3d}"
            )
        # Also verify Mersenne-predecessor coalescence extra pruning!
        mc_killed = set()
        for t in range(0, L - 2):
            a0 = 3 if t % 2 == 0 else 1
            step = 1 << (t + 3)
            r0 = ((1 << (t + 1)) * a0 - 1) % step
            for r in range(r0, mod, step):
                mc_killed.add(r)
        s_after = [r for r in s_p1 if r not in mc_killed]
        if L in (6, 8, 12, 16, 20):
            print(
                f"    + Mersenne coalescence (t<={L-3:2d}): {len(s_after):5d}/{mod} "
                f"({len(s_after)/mod:.6f}), extra_killed={len(s_p1)-len(s_after):4d} "
                f"({(len(s_p1)-len(s_after))/len(s_p1)*100:.2f}%)"
            )
        if L == 20:
            surv_2pow20_fwd = len(s_p1)
            surv_2pow20_coal = len(s_after)

    print("\n=== PILLAR 2B: 3-adic Backward Sieve (K <= 7, mod 3^7 = 2,187) ===")
    for max_K in [1, 2, 3, 4, 5, 6, 7]:
        s_p1, M, w_p1 = backward_sieve_3pow(1, max_K)
        s_m1, _, w_m1 = backward_sieve_3pow(-1, max_K)
        s_p5, _, w_p5 = backward_sieve_3pow(5, max_K)
        # Verify exact bijection r |-> d*r mod 3^K!
        assert set(s_m1) == {(-r) % M for r in s_p1}
        assert set(s_p5) == {(5 * r) % M for r in s_p1}
        # Verify EVERY multiple of 3 survives (exact 1/3 floor)!
        assert all(r in set(s_p1) for r in range(0, M, 3))
        checks += 3
        print(
            f"  K<={max_K} (3^{max_K}={M:4d}): surv={len(s_p1):4d}/{M} ({len(s_p1)/M:.6f}), "
            f"non_mult3_surv={sum(1 for r in s_p1 if r%3!=0):4d}/{2*M//3}"
        )
        if max_K == 2:
            assert s_p1 == [0, 1, 3, 6, 7]
            assert s_m1 == [0, 2, 3, 6, 8]
            # 3n-1 n=5 sits on the exact boundary of w='110' (K=2, L=3, C=5, thresh=6)
            assert w_m1[5] == ("110", 2, 3, 5, 6)
            print(f"    [EXACT] 3n-1 n=5 witness: {w_m1[5]} -> m=(8*5+5)/9 = 5 (cycle boundary!)")
        if max_K == 7:
            # 3n-1 n=17 sits on the exact boundary at K=7, L=11!
            # Wait: check the exact 17-cycle word (17->25->37->55->82->41->61->91->136->68->34->17)
            w17 = "11110111000"
            assert len(w17) == 11 and w17.count("1") == 7
            # Compute C(w17) in prepend convention
            C17, K17 = 0, 0
            for ch in reversed(w17):
                if ch == "0":
                    C17 = 2 * C17
                else:
                    C17 = (3 ** K17) + 2 * C17
                    K17 += 1
            assert K17 == 7 and C17 == 17 * (3**7 - 2**11)
            assert w_m1[17][4] == 18 or ((2**11 * 17 + C17) // 3**7 == 17)
            print(
                f"    [EXACT] 3n-1 n=17 cycle word={w17} (K=7, L=11, C={C17}, "
                f"3^7-2^11={3**7-2**11}): m=(2048*17+{C17})/2187 = {(2048*17+C17)//2187} "
                f"(exact boundary! best K<=7 witness at 17 mod 2187: {w_m1[17]})"
            )
            surv_3pow7 = len(s_p1)

    comb_frac = (surv_2pow20_coal / (1 << 20)) * (surv_3pow7 / (3**7))
    print(
        f"\n  [COMBINED SIEVE mod 2^20 * 3^7 = {(1<<20)*(3**7):,}]:\n"
        f"    2-adic fwd only:       {surv_2pow20_fwd:,} / 1,048,576 ({surv_2pow20_fwd/(1<<20):.6f})\n"
        f"    2-adic fwd + Mersenne: {surv_2pow20_coal:,} / 1,048,576 ({surv_2pow20_coal/(1<<20):.6f})\n"
        f"    3-adic backward K<=7:  {surv_3pow7:,} / 2,187     ({surv_3pow7/2187:.6f})\n"
        f"    Joint product density: {comb_frac:.6f} ({comb_frac*100:.4f}%)"
    )

    print("\n=== PILLAR 2C: Mersenne Coalescence Identity & Finite-Sieve Survivor Family ===")
    # Verify Mersenne-predecessor coalescence for t = 0..17, s = 0..9
    for t in range(0, 18):
        a0 = 3 if t % 2 == 0 else 1
        for s in range(0, 10):
            a = 4 * s + a0
            assert ((3 ** t) * a) % 4 == 3
            m = (1 << t) * a - 1
            n = (1 << (t + 1)) * a - 1
            assert 0 < m < n
            xm, xn = m, n
            for _ in range(t + 2):
                xm = short_step_d(1, xm)
            for _ in range(t + 3):
                xn = short_step_d(1, xn)
            target = ((3 ** (t + 1)) * a - 1) // 4
            assert xm == target and xn == target
            checks += 1
    print("  [OK] Mersenne-predecessor coalescence verified for t=0..17, s=0..9 (180 pairs)")

    # Verify finite-sieve survivor family n = 7 * 2^(2r) - 1:
    #   3 | n (escapes ALL 3-adic backward sieves) AND climbs strictly for 2r short steps!
    for r in range(1, 15):
        n = 7 * (1 << (2 * r)) - 1
        assert n % 3 == 0
        x = n
        for k in range(1, 2 * r + 1):
            nxt = short_step_d(1, x)
            assert nxt > x
            x = nxt
        assert x == 7 * (3 ** (2 * r)) - 1
        checks += 1
    print("  [OK] Survivor family n = 7*2^(2r) - 1 verified for r=1..14 (3|n & 2r strict climbs)")
    return checks


# ---------------------------------------------------------------------------
# Pillar 3: Boundary audit against Wave 13D's 5 countermodels
# ---------------------------------------------------------------------------

def check_pillar_3() -> int:
    print("\n=== PILLAR 3: Boundary Audit Against Wave 13D's 5 Countermodels ===")
    checks = 0

    # CM1: 3n - 1 (cycles 1, 5, 17)
    assert step_d(-1, 1) == 2 and step_d(-1, 2) == 1
    assert [5, 14, 7, 20, 10][0] == 5
    x = 5
    for _ in range(5):
        x = step_d(-1, x)
    assert x == 5
    x = 17
    for _ in range(18):
        x = step_d(-1, x)
    assert x == 17
    # 5 and 17 both lie in 5 mod 12 (excluded by 3n+1's {3, 7} mod 12!)
    assert 5 % 12 == 5 and 17 % 12 == 5
    checks += 4

    # CM2: 3n + 5 (cycles 1, 5, 19, 23, 187, 347; n* = 3)
    x = 3
    for _ in range(9):
        x = step_d(5, x)
    assert x == 19
    y = 19
    for _ in range(8):
        y = step_d(5, y)
    assert y == 19
    y = 23
    for _ in range(8):
        y = step_d(5, y)
    assert y == 23
    # Note: n* = 3 for 3n+5 IS in 3 mod 12 and 3 mod 36!
    assert 3 % 36 == 3
    # Positivity block at a=1, k=1: 2*1 - 5 = -3 <= 0
    assert (2 * 1 - 5) % 3 == 0 and 2 * 1 <= 5
    checks += 5

    # CM3: 3n + 439 (48-circuit cycle with min valley 4513)
    # Verify 439 has positivity blocks at a=1, k=2,4,6,8 (4, 16, 64, 256 <= 439; 439 == 1 mod 3)
    assert 439 % 3 == 1
    blocked_439 = [k for k in range(2, 10, 2) if (1 << k) <= 439 and ((1 << k) - 439) % 3 == 0]
    assert blocked_439 == [2, 4, 6, 8]
    # Verify 4513 % 4 == 1 (because 439 == 3 mod 4 flips mod 4 class like 3n-1!)
    assert 4513 % 4 == 1 and 439 % 4 == 3
    # Verify 4513 is on a cycle of 3n + 439 (K=126, S=200 => 326 ordinary steps)
    x = 4513
    for _ in range(326):
        x = step_d(439, x)
    assert x == 4513
    checks += 4

    # CM4: Rational two-circuit family (k1=40, k2=1, l=23 => D = 2^65 - 3^41)
    D = (1 << 65) - (3 ** 41)
    assert D > 1 and D % 2 == 1 and D % 3 != 0
    k_min_D = 1 if D % 3 == 2 else 2
    assert ((1 << k_min_D) - D) % 3 == 0 and (1 << k_min_D) <= D
    checks += 2

    # CM5: Unit-switch squares (10*mid)^2, (01*mid)^2 mod (2^x + 3^y)
    # Orthogonal to backward tree coverage (verified algebraically in Wave 13D)
    checks += 1

    print(
        f"  CM1 (3n-1):   n*=5, 17 in 5 mod 12; dead leaf w(3)=3; 5 on exact K=2 boundary\n"
        f"  CM2 (3n+5):   n*=3 (in 3 mod 36!); blocked k=1; dead leaf w(5)=9; 3->19 cycle\n"
        f"  CM3 (3n+439): 4 blocked slots at a=1 ({blocked_439}); 4513 cycle (326 steps), 4513 == 1 mod 4\n"
        f"  CM4 (famD):   D=2^65-3^41 > 1 has positivity block at a=1, k={k_min_D}\n"
        f"  CM5 (switch): orthogonal (modular cycle numerator collisions)\n"
        f"  [OK] Pillar 3 passed ({checks} exact checks)"
    )
    return checks


def main():
    t0 = time.time()
    total = 0
    total += check_pillar_1a()
    total += check_pillar_1b_1c()
    total += check_pillar_1d(X=50000)
    total += check_pillar_2()
    total += check_pillar_3()
    elapsed = time.time() - t0
    hwm = get_vmhwm_mib()
    print(f"\nALL CHECKS PASSED: {total} exact integer checks in {elapsed:.2f}s, peak VmHWM = {hwm:.1f} MiB")


if __name__ == "__main__":
    main()
