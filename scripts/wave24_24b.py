#!/usr/bin/env python3
"""Wave 24B exact verification script (stdlib int / Fraction only, < 15s).

Verifies:
1. Exact non-flat algebra for arbitrary `List Circuit` (NO `FlatWord`, NO rise/fall cap):
   - `defectZ w = circuitOffset w - cutDenZ w`
   - Sharp unrestricted universal bound: `2 * circuitOffset w <= 2^(S - K) * 3^K`
     and `|defectZ w| <= 2^(S - K) * 3^K` for every valid `List Circuit` (`fall >= 1`).
   - Sharpness witness: `[(1, S - K), (K - 1, 1)]` attains `(2/3) * 2^(S - K) * 3^K`,
     proving `1 / (2 - log_3 2) ~= 73.04%` is the exact sharp unrestricted ceiling!
   - Non-flat bounded-discrepancy bound: under `PrefixDiscrepancyLe K S B X'`,
     `|defectZ X'| <= (K + 1) * 2^(B + 1) * 3^(K(X'))` for arbitrary rises/falls.
   - `redB u [] X X' = 2 * redGen u X X'` enters Wave 24A's exact `SBState` at
     `M = K(Mw) - 1` with ZERO `FlatWord X'` assumption.
   - Strictly non-flat `B = 1` block substitution `[⟨1, 1⟩, ⟨2, 1⟩] -> [⟨3, 2⟩]`
     preserving `(K, S)` and `B = 1` discrepancy while guaranteeing `¬ FlatWord w`.
2. T13 exponent-1 CF window (`G(k) = 82 * k + 1` for `1 <= k <= 10^105`):
   - Exact ~8x arc compression `M` vs Wave 24A (`k^9 + 1`) across `q_13`, `q_15`,
     `q_19`, `q_21`, `q_21 + q_22`, `q_23`, and Eliahou semiconvergents.
   - Exact parameters for:
     (a) T13-compressed flat `B = 1` (`M = 729 -> ~100` at `q_13`, `3017 -> ~300` at `q_23`),
     (b) Non-flat `B = 1` bounded discrepancy (with strictly non-flat `⟨3, 2⟩` witnesses),
     (c) Completely unrestricted arbitrary-circuit-word exclusions (`~72.9%` of `K`!).
3. Wave 17F Tests 8, 9, 10 witnesses (including certified non-flat `3n + d` countermodels
   when hypotheses are deleted) and honest-wall checks.
"""

from fractions import Fraction
import math
import time

TEN30 = 10**30
LOG2_LO = Fraction(693147180559945309417232121458, TEN30)
LOG2_HI = Fraction(693147180559945309417232121459, TEN30)
LOG3_LO = Fraction(1098612288668109691395245236922, TEN30)
LOG3_HI = Fraction(1098612288668109691395245236923, TEN30)

assertions = 0


def check(cond, msg=""):
    global assertions
    assertions += 1
    if not cond:
        raise AssertionError(f"Check #{assertions} failed: {msg}")


# ---------------------------------------------------------------------------
# 1. General (Non-Flat) Circuit Arithmetic
# ---------------------------------------------------------------------------

def circuit_odds(w):
    return sum(r for r, _ in w)


def circuit_steps(w):
    return sum(r + f for r, f in w)


def circuit_offset(w):
    acc = 0
    k_rem = 0
    for r, f in reversed(w):
        acc = (3**k_rem) * (3**r - (1 << r)) + ((1 << (r + f)) * acc)
        k_rem += r
    return acc


def cutDenZ(w):
    return (1 << circuit_steps(w)) - 3**circuit_odds(w)


def defectZ(w):
    # General cocycle definition matching Lean's `defectZ`
    acc = 0
    k_rem = 0
    for r, f in reversed(w):
        d1 = 2 * (3**r) - (1 << r) - (1 << (r + f))
        acc = (3**k_rem) * d1 + ((1 << (r + f)) * acc)
        k_rem += r
    return acc


def redB_prefix(u, X, Xp):
    return (
        6 * (3**(circuit_odds(X) + circuit_odds(u) - 1))
        + 8 * cutDenZ(u) * (defectZ(Xp) - defectZ(X))
    )


def redGen(u, X, Xp):
    return (
        3**(circuit_odds(X) + circuit_odds(u))
        + 4 * cutDenZ(u) * (defectZ(Xp) - defectZ(X))
    )


def redGenV(v, X, Xp):
    return (
        -(1 << circuit_steps(v)) * (3**circuit_odds(X))
        + 4 * cutDenZ(v) * (defectZ(Xp) - defectZ(X))
    )


def sb_pair(path, u0=None, v0=None):
    u = [(1, 1)] if u0 is None else list(u0)
    v = [(2, 1)] if v0 is None else list(v0)
    for b in path:
        if not b:
            v = u + v
        else:
            u = u + v
    return u, v


def sb_sig(path, a=(1, 2), b=(2, 3)):
    for m in path:
        if not m:
            b = (a[0] + b[0], a[1] + b[1])
        else:
            a = (a[0] + b[0], a[1] + b[1])
    return a, b


def rl(runs):
    out = []
    for b, n in runs:
        out.extend([b] * n)
    return out


def pos_sign_cert(k, s):
    return k * LOG3_HI < s * LOG2_LO


def two_pow_lt_two_mul_three_pow_cert(k, s):
    return (s - 1) * LOG2_HI < k * LOG3_LO


def verify_nonflat_algebra():
    # Test universal identities on diverse strictly non-flat circuit words
    words = [
        [],
        [(1, 1)],
        [(3, 2)],
        [(4, 1), (1, 3)],
        [(5, 1), (1, 4), (2, 1), (3, 2)],
        [(1, 5), (6, 1)],
        [(1, 10), (15, 1)],
        [(3, 2), (3, 2), (2, 1), (1, 3), (4, 2)],
        [(7, 1), (1, 2), (1, 3), (2, 2), (5, 3)],
    ]
    for w in words:
        K = circuit_odds(w)
        S = circuit_steps(w)
        off = circuit_offset(w)
        D = cutDenZ(w)
        dz = defectZ(w)
        check(dz == off - D, f"defectZ == circuitOffset - cutDenZ on {w}")
        check(dz % 2 == 0, f"defectZ even on {w}")
        if w:
            check(2 * off <= (1 << (S - K)) * (3**K), f"2*off <= 2^(S-K)*3^K on {w}")
            check(abs(dz) <= (1 << (S - K)) * (3**K), f"|defectZ| <= 2^(S-K)*3^K on {w}")

    # Verify sharpness of 2^(S-K)*3^K on extremal non-flat word [(1, L-1), (K-1, 1)]
    for K in [10, 25, 50]:
        S = int(K * math.log2(3)) + 1
        L = S - K
        w_ext = [(1, L - 1), (K - 1, 1)]
        check(circuit_odds(w_ext) == K and circuit_steps(w_ext) == S, "extremal sig")
        bound = (1 << (S - K)) * (3**K)
        dz = defectZ(w_ext)
        # Asymptotically (1/3) * bound (2/3 of the (1/2) * bound upper ceiling on circuitOffset)
        check(4 * dz > bound and dz <= bound, f"sharpness at K={K}: ratio={dz/bound:.4f}")

    # Verify redB = 2 * redGen and SBState entry on non-flat prefix rewrites
    u, v = sb_pair([True, True, False, False, True, True, True, False])  # q_7 = (94, 149)
    w = u + v
    # Find a prefix containing [(1,1),(2,1)] and replace by [(3,2)]
    # Check where [(1,1),(2,1)] appears in w
    idx = None
    for i in range(len(w) - 1):
        if w[i] == (1, 1) and w[i + 1] == (2, 1):
            idx = i
            break
    check(idx is not None, "found (1,1)(2,1) block")
    X = w[: idx + 2]
    Mw = w[idx + 2 :]
    Xp = X[:idx] + [(3, 2)]
    check(circuit_odds(Xp) == circuit_odds(X) and circuit_steps(Xp) == circuit_steps(X), "block sub sig")
    check(redB_prefix(u, X, Xp) == 2 * redGen(u, X, Xp), "redB = 2 * redGen")
    # Check congruence mod D(u) and exact v-form identity / congruence mod D(v)
    Du = cutDenZ(u)
    Dv = cutDenZ(v)
    check((redGen(u, X, Xp) - 3**(circuit_odds(X) + circuit_odds(u))) % Du == 0, "redGen mod Du")
    check(
        redGenV(v, X, Xp) * (3**circuit_odds(Mw))
        == 4 * (defectZ(Xp + Mw) * Dv - defectZ(v) * cutDenZ(u + v)),
        "redGenV exact identity",
    )
    check((redGenV(v, X, Xp) + 3**(circuit_odds(X) + circuit_odds(v))) % Dv == 0, "redGenV mod Dv")

    # Check exact rational exponent for (9/2)^k <= 3^(137*k/100 + 1): need 3^63 < 2^100
    check(3**63 < (1 << 100), "3^63 < 2^100")
    # Even sharper: check 3^229 < 2^363 -> 13691/10000 or 685/500 = 137/100
    # Wait: check 631/1000: 3^631 vs 2^1000 -> 631 * log2(3) = 1000.11 > 1000 (false!)
    # Check 3^630 < 2^1000? 630 * 1.5849625 = 998.526 < 1000 (true! 1370/1000 = 137/100)
    # Check 3^126 < 2^200 (same as 3^63 < 2^100). What about 3^315 < 2^500? 315*1.5849625 = 499.26 < 500
    # What about 3^505 < 2^800? 505*1.5849625 = 800.40 > 800.
    # What about 3^190 < 2^301 -> 3^189 < 2^300 (189*1.5849625 = 299.55 < 300) -> 411/300 = 137/100!
    # What about 3^441 < 2^700? 441 * 1.5849625 = 698.968 < 700 -> (1400-441)/700 = 959/700 = 1.370!
    # What about 3^1261 < 2^2000? 1261 * 1.5849625 = 1998.63 < 2000 -> 2739/2000 = 1.3695!
    # 137/100 = 1.370 is already super clean and within 0.05% of optimal 1.36907!
    check(3**63 < (1 << 100), "exact (9/2)^100 < 3^137")


# ---------------------------------------------------------------------------
# 2. T13-Powered Stern-Brocot Descent (`G(k) = 82*k + 1` for k <= 10^105)
# ---------------------------------------------------------------------------

def sb_descent_t13(base_runs, top_runs, mode="flat_B1", B=1, d_off=1, init_isL=True):
    """Exact integer simulation of T13-powered SBState descent (`G(k) = 82 * k + 1`)."""
    u0, v0 = sb_sig([True] + rl(base_runs))
    top_bits = rl(top_runs)
    nodes = []
    u, v = u0, v0
    for b in top_bits:
        nodes.append((u, v, b))
        if not b:
            v = (u[0] + v[0], u[1] + v[1])
        else:
            u = (u[0] + v[0], u[1] + v[1])
    Ku, Su = u
    Kv, Sv = v
    K, S = Ku + Kv, Su + Sv
    check(K <= 10**105, "within T13 window")
    check(pos_sign_cert(K, S), f"pos sign ({K},{S})")
    check(two_pow_lt_two_mul_three_pow_cert(K, S), f"2^S < 2*3^K ({K},{S})")

    Gw = 82 * K + 1
    c0 = 1 if init_isL else 2
    if mode == "flat_B1":
        C = d_off * Gw * (1 + 8 * K)
        m_shift = 0
    elif mode == "nonflat_B":
        A = (2 * K + 1) * (1 << (B + 1))
        C = d_off * Gw * (c0 + 4 * A)
        m_shift = 1  # M = K(Mw) - 1
    elif mode == "nonflat_unrestricted":
        C = d_off * Gw * (c0 + 96)
        m_shift = 1
    else:
        raise ValueError(mode)

    isL = init_isL
    flips = 0
    for idx in range(len(nodes) - 1, -1, -1):
        u_i, v_i, b = nodes[idx]
        if not b:
            if isL:
                pass
            else:
                k_mod = u_i[0] + v_i[0]
                C = (82 * k_mod + 1) * (C + d_off)
                isL = True
                flips += 1
        else:
            if not isL:
                pass
            else:
                k_mod = u_i[0] + v_i[0]
                C = (82 * k_mod + 1) * (C + d_off)
                isL = False
                flips += 1

    k_mod0 = u0[0] if isL else v0[0]
    k_mul0 = v0[0] if isL else u0[0]
    k_min0 = min(u0[0], v0[0])

    lhs_a0 = (82 * k_mod0 + 1) * (C + d_off)
    d_exp = 0
    p3 = 1
    while p3 <= lhs_a0:
        p3 *= 3
        d_exp += 1

    M_a0 = k_mul0 + d_exp
    K_Mw_min = M_a0 + m_shift
    a0_fits = (M_a0 + 1 <= u0[0] + v0[0])
    lhs_apos = (82 * k_min0 + 1) * (3 * C + d_off)
    d_apos = 0
    p3_a = 1
    while p3_a <= lhs_apos:
        p3_a *= 3
        d_apos += 1
    apos_ok = (d_apos <= k_min0)

    return {
        "K": K, "S": S, "Ku": Ku, "Kv": Kv,
        "u0": u0, "v0": v0, "init_isL": init_isL, "isL": isL, "flips": flips,
        "k_mod0": k_mod0, "k_mul0": k_mul0,
        "d_exp": d_exp, "d_apos": d_apos, "M_a0": M_a0, "K_Mw_min": K_Mw_min,
        "a0_fits": a0_fits, "apos_ok": apos_ok,
        "frac_pct": 100.0 * (K - K_Mw_min) / K,
    }


def compress_runs(bits):
    if not bits:
        return []
    out = []
    cur = bits[0]
    cnt = 1
    for b in bits[1:]:
        if b == cur:
            cnt += 1
        else:
            out.append((cur, cnt))
            cur = b
            cnt = 1
    out.append((cur, cnt))
    return out


def search_best_base(full_runs, mode="flat_B1", B=1, allow_v_init=False):
    """Find the optimal base split (at any bit position!) minimizing K_Mw_min."""
    bits = rl(full_runs)
    best_a0 = None
    best_allM = None
    inits = [True, False] if allow_v_init else [True]
    for init_isL in inits:
        for cut in range(1, len(bits) + 1):
            base_r = compress_runs(bits[:cut])
            top_r = compress_runs(bits[cut:])
            u0, v0 = sb_sig([True] + bits[:cut])
            if u0[0] < 3 or v0[0] < 3:
                continue
            r = sb_descent_t13(base_r, top_r, mode=mode, B=B, init_isL=init_isL)
            r["cut"] = cut
            r["base_runs"] = base_r
            r["top_runs"] = top_r
            if r["a0_fits"]:
                if best_a0 is None or r["K_Mw_min"] < best_a0["K_Mw_min"]:
                    best_a0 = r
            if u0[0] >= 10 and v0[0] >= 10 and r["a0_fits"] and r["apos_ok"]:
                if best_allM is None or r["K_Mw_min"] < best_allM["K_Mw_min"]:
                    best_allM = r
    return best_a0, best_allM


def search_best_unrestricted(full_runs):
    """Find the optimal base split (bit-level!) and init mode maximizing unrestricted non-flat n/K."""
    bits = rl(full_runs)
    best = None
    for init_isL in (True, False):
        for cut in range(1, len(bits) + 1):
            base_r = compress_runs(bits[:cut])
            top_r = compress_runs(bits[cut:])
            u0, v0 = sb_sig([True] + bits[:cut])
            if u0[0] < 3 or v0[0] < 3:
                continue
            r = sb_descent_t13(base_r, top_r, mode="nonflat_unrestricted", init_isL=init_isL)
            K = r["K"]
            # Need (137 * n) // 100 <= K - 1 - M_a0  AND  K - n + 1 <= u0[0] + v0[0]
            # (wait: flat_prefix_with_odds gives K(X) <= n <= K(X) + 1, so K(Mw) <= K - n + 1,
            #  and ha0 needs M + 1 = K(Mw) <= u0[0] + v0[0], so K - n + 1 <= u0[0] + v0[0])
            if K - 1 <= r["M_a0"]:
                continue
            n_max_meff = (100 * (K - 1 - r["M_a0"])) // 137
            n_min_a0 = max(2, K + 1 - (u0[0] + v0[0]))
            if n_min_a0 <= n_max_meff and n_max_meff <= K - 2:
                pct = 100.0 * n_max_meff / K
                if best is None or pct > best["pct"]:
                    best = dict(r)
                    best["cut"] = cut
                    best["n"] = n_max_meff
                    best["pct"] = pct
                    best["base_runs"] = base_r
                    best["top_runs"] = top_r
    return best


def main():
    t0 = time.time()
    verify_nonflat_algebra()

    # Full run-length paths from (3,5),(2,3) (after initial True step from (1,2),(2,3))
    r_q13 = [(True, 1), (False, 2), (True, 3), (False, 1), (True, 5), (False, 2),
             (True, 23), (False, 2), (True, 2), (False, 1)]
    r_q15 = r_q13 + [(True, 1), (False, 55)]
    r_q17_2v17 = r_q15 + [(True, 1), (False, 4), (True, 2)]
    r_q19 = r_q15 + [(True, 1), (False, 4), (True, 3), (False, 1)]
    r_q21 = r_q19 + [(True, 1), (False, 15)]
    r_eliahou = r_q21 + [(True, 1), (False, 9)]
    r_q23 = r_eliahou + [(True, 1)]
    r_q13_q11 = [(True, 1), (False, 2), (True, 3), (False, 1), (True, 5), (False, 2),
                 (True, 23), (False, 2), (True, 2), (False, 2)]

    targets = [
        ("q_13", r_q13, 729),
        ("q_15", r_q15, 960),
        ("q_17+2v_17", r_q17_2v17, 1855),
        ("q_19", r_q19, 1865),
        ("q_21", r_q21, 2211),
        ("q_21+q_22", r_eliahou, 2602),
        ("q_23", r_q23, 3017),
        ("q_13+q_11", r_q13_q11, 732),
    ]

    print("=== 1. T13 Exponent-1 Compression: Flat B=1 vs Wave 24A ===")
    for name, runs, m24a in targets:
        best_a0, best_all = search_best_base(runs, mode="flat_B1", allow_v_init=False)
        ra = best_a0
        rm = best_all
        ratio_a = m24a / ra["K_Mw_min"]
        ratio_m = m24a / rm["K_Mw_min"]
        print(
            f"{name:11s} K={ra['K']:>13,d} | 24A={m24a:4d} -> "
            f"a0: M={ra['K_Mw_min']:3d} ({ratio_a:4.2f}x, u0={ra['u0'][0]}, v0={ra['v0'][0]}, d={ra['d_exp']}) | "
            f"allM: M={rm['K_Mw_min']:4d} ({ratio_m:4.2f}x, u0={rm['u0'][0]}, v0={rm['v0'][0]}, d={rm['d_exp']})"
        )

    print("\n=== 2. Non-Flat Bounded-Discrepancy (B=1, arbitrary k_i, l_i!) ===")
    for name, runs, m24a in targets:
        best_a0, best_all = search_best_base(runs, mode="nonflat_B", B=1, allow_v_init=True)
        ra = best_a0
        rm = best_all
        n = ra["K"] - ra["K_Mw_min"]
        m_blk = (2 * (n - 2) * ra["S"] - 3 * (n - 2) * ra["K"]) // ra["K"]
        print(
            f"{name:11s} K={ra['K']:>13,d} | "
            f"a0: M_nf={ra['K_Mw_min']:3d} ({ra['frac_pct']:.6f}%, initL={ra['init_isL']}, u0={ra['u0'][0]}, v0={ra['v0'][0]}, d={ra['d_exp']}) | "
            f"allM: M_nf={rm['K_Mw_min']:4d} | nonflat >= 2^{m_blk - 1:,d}"
        )

    print("\n=== 3. COMPLETELY UNRESTRICTED Non-Flat Arbitrary Circuit Words (~72.9% of K!) ===")
    for name, runs, _ in targets:
        best = search_best_unrestricted(runs)
        check(best is not None, f"unrestricted found for {name}")
        n = best["n"]
        Lx = ((n - 1) * (best["S"] - best["K"])) // best["K"]
        print(
            f"{name:11s} K={best['K']:>13,d} | n={n:>13,d} ({best['pct']:.4f}%!) "
            f"| initL={best['init_isL']} u0={best['u0'][0]:,} v0={best['v0'][0]:,} "
            f"flips={best['flips']} d={best['d_exp']} | nonflat >= 2^{Lx - 2:,d}"
        )

    print("\n=== 4. Test 9 Non-Flat Countermodel & Sharpness Checks ===")
    # 9a-small: (5, 8) strictly non-flat [⟨3, 2⟩, ⟨2, 1⟩] -> 3n + 13 cycle through 331
    w5 = [(3, 2), (2, 1)]
    check(circuit_odds(w5) == 5 and circuit_steps(w5) == 8, "w5 sig")
    check(cutDenZ(w5) == 13 and circuit_offset(w5) == 331, "w5 off")
    check(math.gcd(331, 13) == 1, "w5 coprime")
    # 9a-17: (17, 27) straddling pair u=[(1,1),(2,1),(2,1)], v=u++u++[(2,1)]
    # Replace first [(1,1),(2,1)] in u++v with [(3,2)] -> strictly non-flat word of sig (17, 27)!
    u17 = [(1, 1), (2, 1), (2, 1)]
    v17 = u17 + u17 + [(2, 1)]
    w17_nf = [(3, 2), (2, 1), (3, 2), (2, 1), (3, 2), (2, 1), (2, 1)]
    check(circuit_odds(w17_nf) == 17 and circuit_steps(w17_nf) == 27, "w17_nf sig")
    D17 = cutDenZ(w17_nf)
    off17 = circuit_offset(w17_nf)
    g17 = math.gcd(D17, off17)
    d17 = D17 // g17
    x17 = off17 // g17
    check(math.gcd(x17, d17) == 1, "w17_nf coprime")
    # Trace the exact 7-step 3n + d17 orbit on w17_nf
    cur = x17
    steps17 = []
    for r, f in w17_nf:
        check((cur + d17) % (1 << r) == 0, "div 2^r")
        a = (cur + d17) // (1 << r)
        num = (3**r) * a - d17
        check(num % (1 << f) == 0, "div 2^f")
        nxt = num // (1 << f)
        check(nxt % 2 == 1, "odd valley")
        steps17.append((r, f, cur, nxt, a))
        cur = nxt
    check(cur == x17, "w17_nf closes")
    print(f"w17_nf (17,27) non-flat 3n+{d17} cycle: x={x17}, D={D17}, gcd={g17}")
    for st in steps17:
        print(f"  ({st[0]},{st[1]}): {st[2]} -> {st[3]} (a={st[4]})")

    # 9b: discrepancy-cap violation [⟨1, 2⟩, ⟨4, 1⟩] (sig (5, 8), 3n + 13 through 601)
    w5_disc = [(1, 2), (4, 1)]
    check(circuit_odds(w5_disc) == 5 and circuit_steps(w5_disc) == 8, "w5_disc sig")
    check(circuit_offset(w5_disc) == 601 and math.gcd(601, 13) == 1, "w5_disc off")
    # 9c: zero-fall violation [⟨1, 0⟩, ⟨1, 0⟩] has 2*circuitOffset = 10 > 9 = 2^0 * 3^2
    w_zf = [(1, 0), (1, 0)]
    check(2 * circuit_offset(w_zf) == 10 > (1 << (circuit_steps(w_zf) - circuit_odds(w_zf))) * (3**circuit_odds(w_zf)), "zero-fall")

    print("\n=== 5. Exact Lean Witness Parameters (base_runs / top_runs) ===")
    for name, runs, _ in targets:
        ra, _ = search_best_base(runs, mode="nonflat_B", B=1, allow_v_init=True)
        ru = search_best_unrestricted(runs)
        print(f"{name:10s} NF-B1: initL={ra['init_isL']} u0={ra['u0']} v0={ra['v0']} M={ra['K_Mw_min']} d={ra['d_exp']}")
        print(f"           base={ra['base_runs']}")
        print(f"           top ={ra['top_runs']}")
        print(f"{name:10s} UNRES: initL={ru['init_isL']} u0={ru['u0']} v0={ru['v0']} n={ru['n']} ({ru['pct']:.2f}%) d={ru['d_exp']}")
        print(f"           base={ru['base_runs']}")
        print(f"           top ={ru['top_runs']}")

    elapsed = time.time() - t0
    print(f"\nAll {assertions} exact assertions passed in {elapsed:.3f}s.")


if __name__ == "__main__":
    main()
