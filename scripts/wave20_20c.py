#!/usr/bin/env python3
"""Wave 20C red-team cross-checks for Waves 18A-18D, 19A-19G and T17.

Exact arithmetic only (int / fractions.Fraction), standard library only.
Run from anywhere:  timeout 30 python3 scripts/wave20_20c.py

Sections
  0  static audit of the audited Lean sources (forbidden constructs, monolithic
     imports, EOF `#print axioms` coverage, certificate-table declarations)
  1  Strike 1: 18A-18D (anchoring, 18C determinant-2 free bound, 18D multiplier
     blindness, threshold constants, 4x+1 escape invariance)
  2  Strike 2: 19A (exceptional counts, triviality thresholds, Korec wall,
     envelope families against the 18A pin)
  3  Strike 3: 19B/19F constants against the floor, 19F k = 11 certificate
     re-verified from the Lean source, mass inequality, backward-closed sets,
     19C Bernstein rationals, 19E Syracuse measures, 19G constants
"""

from __future__ import annotations

import re
import sys
from fractions import Fraction
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

RESULTS: list[tuple[str, bool, str]] = []
NOTES: list[str] = []


def check(name: str, ok: bool, detail: str = "") -> None:
    RESULTS.append((name, bool(ok), detail))


def note(text: str) -> None:
    NOTES.append(text)


# --------------------------------------------------------------------------
# Section 0: static audit
# --------------------------------------------------------------------------

MODULES = {
    "18A": "Collatz/Wave18/SeventyThreeCorridorAndDensity.lean",
    "18B": "Collatz/Wave18/SeventyThreeExcluded.lean",
    "18C": "Collatz/Wave18/EscapeDriftAndUniversalMultiSwap.lean",
    "18D": "Collatz/Wave18/SeventyFourPinningAndEscapeDecay.lean",
    "19A": "Collatz/Wave19/TerrasKorecPowerSavingAndEnvelopes.lean",
    "19B": "Collatz/Wave19/ReachOnePowerLowerBound.lean",
    "19C": "Collatz/Wave19/TwoAdicConjugacyAndBohmSontacchi.lean",
    "19D": "Collatz/Wave19/ConwayFractranAndStoppingBounds.lean",
    "19E": "Collatz/Wave19/TaoSyracuseMarkovAndLogDensity.lean",
    "19F": "Collatz/Wave19/KrasikovLagariasLPAndReachOne81.lean",
    "19G": "Collatz/Wave19/EliahouHercherCyclesAndThreeNPlusD.lean",
    "T17": "Collatz/Theory/SharperThreeLogBaker.lean",
    "20C": "Collatz/Wave20/Wave20RedTeam.lean",
}

COMMENT_TOKEN_RE = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"')
FORBIDDEN_RE = re.compile(r"\b(sorry|admit|native_decide)\b")
AXIOM_DECL_RE = re.compile(
    r"^\s*(?:(?:private|protected|local|scoped|noncomputable|unsafe)\s+)*axiom\b", re.M
)
PUBLIC_THM_RE = re.compile(r"^(?:protected\s+)?(?:theorem|lemma)\s+([^\s:({\[]+)", re.M)
PRINT_AXIOMS_RE = re.compile(r"^#print axioms\s+(\S+)", re.M)


def strip_comments(text: str) -> str:
    """Remove nested block comments and line comments (string literals kept)."""
    out: list[str] = []
    depth = 0
    pos = 0
    for m in COMMENT_TOKEN_RE.finditer(text):
        tok = m.group(0)
        if depth == 0:
            out.append(text[pos:m.start()])
        if tok == "/-":
            depth += 1
        elif tok == "-/":
            depth = max(0, depth - 1)
        elif tok.startswith('"') and depth == 0:
            out.append(tok)
        pos = m.end()
    if depth == 0:
        out.append(text[pos:])
    return "".join(out)


def static_audit() -> dict[str, str]:
    sources: dict[str, str] = {}
    for tag, rel in MODULES.items():
        path = ROOT / rel
        if not path.exists():
            check(f"static/{tag}: source present", False, rel)
            continue
        text = path.read_text(encoding="utf-8")
        sources[tag] = text
        code = strip_comments(text)
        bad = sorted(set(FORBIDDEN_RE.findall(code)))
        check(f"static/{tag}: no sorry/admit/native_decide", not bad, ",".join(bad))
        check(f"static/{tag}: no custom axiom", AXIOM_DECL_RE.search(code) is None)
        check(
            f"static/{tag}: no monolithic import Mathlib",
            re.search(r"^import Mathlib\s*$", text, re.M) is None,
        )
        public = PUBLIC_THM_RE.findall(code)
        printed = PRINT_AXIOMS_RE.findall(code)
        missing = [
            n for n in public if not any(p == n or p.endswith("." + n) for p in printed)
        ]
        check(
            f"static/{tag}: EOF #print axioms covers all {len(public)} public theorems",
            not missing,
            "missing: " + ", ".join(missing[:6]) if missing else f"{len(printed)} printed",
        )
    return sources


# --------------------------------------------------------------------------
# Shared exact helpers
# --------------------------------------------------------------------------


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


def iterate(k: int, n: int) -> int:
    for _ in range(k):
        n = step(n)
    return n


def two_val(n: int) -> int:
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    return v


def syr_c(c: int, x: int) -> tuple[int, int]:
    y = c * x + 1
    v = two_val(y)
    return y >> v, v


def syr_val_sum(c: int, x: int, k: int) -> tuple[int, int]:
    total = 0
    for _ in range(k):
        x, v = syr_c(c, x)
        total += v
    return total, x


FLOOR = 6174023680
PIN_LO = 15849625007
PIN_HI = 15849625008
TEN10 = 10**10

# Partial quotients of log2(3) and the resulting convergents p_n / q_n.
CF_LOG2_3 = [1, 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55, 1, 4, 3, 1, 1, 15, 1, 9, 2]


def convergents(cf: list[int]) -> list[tuple[int, int]]:
    out = []
    p0, q0, p1, q1 = 1, 0, cf[0], 1
    out.append((p1, q1))
    for a in cf[1:]:
        p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
        out.append((p1, q1))
    return out


CONV = convergents(CF_LOG2_3)


def side(p: int, q: int) -> int:
    """+1 if p/q > log2(3) (that is 2^p > 3^q), -1 otherwise (exact)."""
    return 1 if (1 << p) > 3**q else -1


# --------------------------------------------------------------------------
# Section 1: Strike 1
# --------------------------------------------------------------------------


def strike1() -> None:
    # 18B anchoring: periodic points of small period among small n are {1, 2, 4}.
    periodic = set()
    for n in range(1, 20001):
        x = n
        for _ in range(60):
            x = step(x)
            if x == n:
                periodic.add(n)
                break
    check("18B: periodic points n <= 20000 with period <= 60 are {1,2,4}", periodic == {1, 2, 4})
    check("18B: 2 and 4 are periodic points above 1", iterate(3, 2) == 2 and iterate(3, 4) == 4)

    # Period arithmetic used in seventy_three_anchored_to_frozen_iter.
    k_min = 190537
    s_min = PIN_LO * k_min // TEN10 + 1
    check("18A pin: K >= 190537 forces S >= 301994", s_min == 301994, str(s_min))
    check("anchoring: minimal period 190537 + 301994 = 492531", k_min + s_min == 492531)
    k74, s74 = 397573379, 630138897
    check("18D: 74-circuit period = 1,027,712,276", k74 + s74 == 1027712276)
    check("18D: (397573379, 630138897) obeys the 18A pin",
          PIN_LO * k74 < TEN10 * s74 < PIN_HI * k74)
    check("18D: (K, S) of the 74-circuit pin is convergent index 19 (0-based)",
          CONV[19] == (s74, k74), str(CONV[19]))

    # 18C: standard pairs over (3,2), (4,2). Track (K_u, S_u, len_u, K_v, S_v, len_v).
    base = (3, 5, 1, 4, 6, 1)
    frontier = [base]
    pairs = [base]
    for _ in range(11):
        nxt = []
        for (ku, su, lu, kv, sv, lv) in frontier:
            nxt.append((ku, su, lu, ku + kv, su + sv, lu + lv))  # left:  (u, u ++ v)
            nxt.append((ku + kv, su + sv, lu + lv, kv, sv, lv))  # right: (u ++ v, v)
        pairs.extend(nxt)
        frontier = nxt
    det_ok = all(su * kv - ku * sv == 2 for (ku, su, _, kv, sv, _) in pairs)
    check(f"18C: determinant S(u)K(v) - K(u)S(v) = 2 on {len(pairs)} standard pairs", det_ok)
    in_class = 0
    free_ok = True
    silent_ok = True
    worst = Fraction(0)
    for (ku, su, lu, kv, sv, lv) in pairs:
        k_tot, s_tot, length = ku + kv, su + sv, lu + lv
        if not (3**k_tot < 2**s_tot and 2**sv < 3**kv):
            continue
        in_class += 1
        gap = 3**kv - 2**sv
        free_ok &= 112 * k_tot * gap < 243 * 2**sv
        # 18C conclusion with l_n = l_d = u_n = u_d = 1 and t = 0 swaps.
        silent_ok &= 112 * length * gap < 81 * 2**sv
        worst = max(worst, Fraction(112 * length * gap, 2**sv))
    check(f"18C: sign-only class non-empty ({in_class} pairs)", in_class > 0)
    check("18C: free bound 112*K*(3^Kv - 2^Sv) < 243*2^Sv on the whole class", free_ok)
    check("18C: band-strip bound holds strictly with no band/prefix/cycle hypothesis", silent_ok,
          f"max 112*|w|*gap/2^Sv = {worst.numerator * 1000 // worst.denominator}/1000 of 81")
    a32, b42 = 67557657, 48725102
    check("18C: {(3,2),(4,2)} reaches the convergent signature (397573379, 630138897)",
          3 * a32 + 4 * b42 == k74 and 5 * a32 + 6 * b42 == s74)

    # 18D: multiplier blindness of syrShortCount and the two thresholds.
    def short_count(c: int, k: int, m: int) -> int:
        return sum(1 for j in range(2**m) if syr_val_sum(c, 2 * j + 1, k)[0] <= m)

    blind = True
    for k in range(1, 5):
        for m in range(k, 10):
            want = sum(comb(m, j) for j in range(k, m + 1))
            for c in (3, 5, 7, 9, 11):
                blind &= short_count(c, k, m) == want
    check("18D: syrShortCount c K M = sum_{j>=K} C(M,j) for c in {3,5,7,9,11}", blind)
    decay = True
    half = True
    for k in range(1, 400):
        m = PIN_HI * k // TEN10
        tail = sum(comb(m, j) for j in range(k, m + 1))
        decay &= Fraction(tail, 2**m) <= Fraction(19, 20) ** k
        tail2 = sum(comb(2 * k, j) for j in range(k, 2 * k + 1))
        half &= 2 * tail2 > 2 ** (2 * k)
    check("18D: binomial tail at M = floor(1.5849625008 K) <= (19/20)^K for K < 400 "
          "(same count for 3n+1 and 5n+1)", decay)
    check("18D: binomial tail at M = 2K exceeds 1/2 for K < 400 (same count for both maps)",
          half)
    check("18D: 3^190537 < 2^301994, so log2(3) < 301994/190537 <= 1.5849625008",
          side(301994, 190537) == 1 and 301994 * TEN10 <= PIN_HI * 190537)
    check("18D: threshold 1.5849625008 < 2 and 4 < 5 (so 2 < log2 5)", PIN_HI < 2 * TEN10)

    # 18D: 4x+1 invariance used in escaping_integers_outside_every_nondecreasing_cylinder.
    inv = all(
        syr_c(3, 4 * n + 1)[0] == syr_c(3, n)[0] and iterate(3, 4 * n + 1) == iterate(1, n)
        for n in range(1, 20001, 2)
    )
    check("18D: syr(4n+1) = syr(n) and iter 3 (4n+1) = iter 1 n for odd n < 20000", inv)
    # A point that rises for K = 3 steps (n = 31) has a lift that drops at once.
    n = 31
    lifted = n
    target = syr_val_sum(3, n, 3)[1]
    while lifted <= target:
        lifted = 4 * lifted + 1
    check("18D: lift of 31 under x -> 4x+1 leaves the non-decreasing cylinder at K = 3",
          syr_val_sum(3, lifted, 3)[1] == target and target < lifted, f"lift = {lifted}")


# --------------------------------------------------------------------------
# Section 2: Strike 2
# --------------------------------------------------------------------------


def strike2() -> None:
    # Exceptional counts below a small bound: only n = 1 has no finite stopping time.
    bad = 0
    for n in range(1, 30001):
        x = n
        dropped = False
        for _ in range(400):
            x = step(x)
            if x < n:
                dropped = True
                break
        bad += 0 if dropped else 1
    check("19A: terrasBadCount 30000 = 1 (only n = 1)", bad == 1, str(bad))

    t = 3**24
    check("19A: 3^24 = 282,429,536,481", t == 282429536481)
    check("19A: N^24 <= 3^24 N^23 iff N <= 3^24 (Terras bound trivial up to 3^24)",
          t**24 <= 3**24 * t**23 and (t + 1) ** 24 > 3**24 * (t + 1) ** 23)
    check("19A: 8^25000 = 2^75000 (Korec bound trivial up to 2^75000)", 8**25000 == 2**75000)

    # Korec wall: exponents p/q with 2^(2p) <= 3^q, on the class valsum <= 2K.
    wall_ok = True
    half_ok = True
    for k in range(1, 6):
        modulus = 2 ** (2 * k + 1)
        members = 0
        for r in range(1, modulus, 2):
            vs, _ = syr_val_sum(3, r, k)
            if vs > 2 * k:
                continue
            members += 1
            for tmul in range(0, 3):
                n = r + modulus * tmul
                if n < 4**k:
                    continue
                _, y = syr_val_sum(3, n, k)
                for (p, q) in ((3, 4), (19, 24), (7, 9)):
                    assert 2 ** (2 * p) <= 3**q
                    wall_ok &= n**p < y**q
        half_ok &= 2 * members > modulus // 2
    check("19A: Korec wall n^p < syr^K(n)^q on the class valsum <= 2K, K <= 5", wall_ok)
    check("19A: that class holds more than half of the odd residues mod 2^(2K+1)", half_ok)
    check("19A: 4/5 is above the wall (2^8 > 3^5) and 19/24 is below it (2^38 <= 3^24)",
          2**8 > 3**5 and 2**38 <= 3**24)

    # Envelope families against the 18A pin.
    check("19A flat family: pin coefficients",
          2 * TEN10 - PIN_HI == 4150374992 and 2 * PIN_HI - 3 * TEN10 == 1699250016
          and 2 * PIN_LO - 3 * TEN10 == 1699250014 and 2 * TEN10 - PIN_LO == 4150374993)
    check("19A non-flat family: pin coefficients",
          5 * TEN10 - 3 * PIN_HI == 2451124976 and 4 * PIN_HI - 6 * TEN10 == 3398500032
          and 4 * PIN_LO - 6 * TEN10 == 3398500028 and 5 * TEN10 - 3 * PIN_LO == 2451124979)

    def min_a(k_a: int, k_b: int, coef_b: int, coef_a: int) -> int:
        """Least a admitting b with coef_b*b < coef_a*a and k_a*a + k_b*b > 10^10."""
        lo, hi = 1, TEN10
        while lo < hi:
            mid = (lo + hi) // 2
            b_max = (coef_a * mid - 1) // coef_b
            if k_a * mid + k_b * b_max > TEN10:
                hi = mid
            else:
                lo = mid + 1
        return lo

    flat = min_a(2, 1, 4150374992, 1699250016)
    nonflat = min_a(4, 3, 2451124976, 3398500032)
    check("19A flat family: doubling + pin force a > 4*10^9 (19A range: a <= 170)",
          flat > 4 * 10**9, f"least admissible a = {flat}")
    check("19A non-flat family: doubling + pin force a > 1.2*10^9 (19A range: a <= 84)",
          nonflat > 12 * 10**8, f"least admissible a = {nonflat}")
    # a = 1 members of both signature families violate the pin for every b.
    a1_flat = any(
        1699250014 < 4150374993 * b and 4150374992 * b < 1699250016 for b in range(0, 10)
    )
    a1_nonflat = any(
        3398500028 < 2451124979 * b and 2451124976 * b < 3398500032 for b in range(0, 10)
    )
    check("19A: a = 1 signatures violate the pin for every b (both families)",
          not a1_flat and not a1_nonflat)
    check("19A: sign-only witness a = 1, b = 3 (3^5 < 2^9 and 486 <= 512)",
          3**5 < 2**9 and 2 * 9 * 27 <= 8 * 64)
    check("19A: convergent signature is a flat-family member (a, b) = (165007861, 67557657)",
          2 * 165007861 + 67557657 == 397573379 and 3 * 165007861 + 2 * 67557657 == 630138897)


# --------------------------------------------------------------------------
# Section 3: Strike 3
# --------------------------------------------------------------------------

TREE_TOKEN_RE = re.compile(r"\(N|\(L 0x([0-9a-f]+)\)|\)")
SUB_RE = re.compile(r"^private (noncomputable )?def sub_(\d)_(\d)_(\d) : PTree := (.*)$", re.M)
BASE = 262144


def parse_tree(text: str):
    stack: list[list] = []
    result = None
    for m in TREE_TOKEN_RE.finditer(text):
        tok = m.group(0)
        if tok == "(N":
            stack.append([])
        elif tok == ")":
            node = stack.pop()
            if stack:
                stack[-1].append(node)
            else:
                result = node
        else:
            leaf = int(m.group(1), 16)
            if stack:
                stack[-1].append(leaf)
            else:
                result = leaf
    return result


def tree_get(node, r: int) -> int:
    while isinstance(node, list):
        node = node[r % 3]
        r //= 3
    return node


def min_n_for_bound(num: int, den: int, p: int, q: int, target: int) -> int:
    """Least N with (num/den)^q * N^p >= target^q, i.e. c * N^(p/q) >= target
    where c^q = num/den (exact integers)."""
    lo, hi = 1, 1
    while num * hi**p < den * target**q:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if num * mid**p >= den * target**q:
            hi = mid
        else:
            lo = mid + 1
    return lo


def strike3(sources: dict[str, str]) -> None:
    # ---- 19B / 19F explicit constants against the unconditional floor ----
    # cTree78^50 = 769^50 * 3^234 / (26303^50 * 2^3744)   (exponent 39/50)
    num78 = 769**50 * 3 ** (6 * 39)
    den78 = 26303**50 * 2 ** (16 * 6 * 39)
    n1_78 = min_n_for_bound(num78, den78, 39, 50, 1)
    nf_78 = min_n_for_bound(num78, den78, 39, 50, FLOOR - 1)
    # cKL84^25 = 55327^25 / ((10^6 * 261510)^25 * 2^21)   (exponent 21/25)
    num84 = 55327**25
    den84 = (10**6 * 261510) ** 25 * 2**21
    n1_84 = min_n_for_bound(num84, den84, 21, 25, 1)
    nf_84 = min_n_for_bound(num84, den84, 21, 25, FLOOR - 1)
    check("19B: cTree78 * N^0.78 < 1 for all N < 10^28", n1_78 > 10**28, f"first N = {n1_78}")
    check("19B: cTree78 * N^0.78 stays below the floor count for all N < 10^40",
          nf_78 > 10**40, f"first N = {nf_78}")
    check("19F: cKL84 * N^0.84 < 1 for all N < 10^8", n1_84 > 10**8, f"first N = {n1_84}")
    check("19F: cKL84 * N^0.84 stays below the floor count for all N < 10^19",
          nf_84 > 10**19, f"first N = {nf_84}")
    note(f"19B bound first reaches 1 at N = {n1_78}, first exceeds the floor count at N = {nf_78}")
    note(f"19F bound first reaches 1 at N = {n1_84}, first exceeds the floor count at N = {nf_84}")

    # ---- 19F: re-verify the k = 11 certificate from the Lean source ----
    text = sources.get("19F", "")
    subs = {}
    noncomputable = 0
    for m in SUB_RE.finditer(text):
        noncomputable += 1 if m.group(1) else 0
        subs[(int(m.group(2)), int(m.group(3)), int(m.group(4)))] = parse_tree(m.group(5))
    check("19F: 18 certificate subtrees parsed", len(subs) == 18, str(len(subs)))
    if noncomputable != len(subs):
        note(f"19F hygiene: {len(subs) - noncomputable} of {len(subs)} certificate tables are "
             "`private def`, not `private noncomputable def` (AGENTS.md rule 5)")
    if len(subs) == 18:
        k = 11
        mod = 3**k
        third = 3 ** (k - 1)

        def get_q(a: int) -> int:
            m0, m1, m2 = a % 3, (a // 3) % 3, (a // 9) % 3
            if m0 == 0:
                return 0
            chunk = tree_get(subs[(m0, m1, m2)], a // 27)
            return (chunk // BASE ** (a // 6561)) % BASE

        q_tab = [get_q(a) for a in range(mod)]
        d_, a_, b_, e_, qmax = 1000000, 1405777, 558643, 55327, 261510
        residues = [a for a in range(mod) if a % 3 != 0]
        ok = True
        max_q = 0
        min_slack = None
        sum_m = 0
        for a in residues:
            two_a = 2 * a % mod
            if two_a % 3 == 1 and ((two_a - 1) // 3) % 3 != 0:
                r = (two_a - 1) // 3
                m_val = min(q_tab[r], q_tab[r + third], q_tab[r + 2 * third])
            else:
                m_val = 0
            sum_m += m_val
            slack = a_ * m_val + b_ * q_tab[two_a] - d_ * q_tab[a] - e_
            ok &= slack >= 0
            min_slack = slack if min_slack is None else min(min_slack, slack)
            max_q = max(max_q, q_tab[a])
        sum_q = sum(q_tab[a] for a in residues)
        check("19F: 118,098 residues prime to 3 at k = 11", len(residues) == 118098)
        check("19F: all 118,098 dual inequalities hold (re-verified from the source)", ok,
              f"min slack = {min_slack}")
        check("19F: max Q = Qmax = 261510", max_q == qmax, str(max_q))
        check("19F: scalar constraints A^25 2^21 <= D^25 3^21 and B^25 2^21 <= D^25",
              a_**25 * 2**21 <= d_**25 * 3**21 and b_**25 * 2**21 <= d_**25)
        check("19F: multipliers are tight: (A+1) and (B+1) violate the scalar constraints",
              (a_ + 1) ** 25 * 2**21 > d_**25 * 3**21 and (b_ + 1) ** 25 * 2**21 > d_**25)
        check("19F: 3 * sum M <= sum Q", 3 * sum_m <= sum_q, f"{3 * sum_m} <= {sum_q}")
        check("19F: mass inequality 3 D sum Q + 3 E |R| <= (A + 3B) sum Q",
              3 * d_ * sum_q + 3 * e_ * len(residues) <= (a_ + 3 * b_) * sum_q)
        check("19F: 3D = 3,000,000 < A + 3B = 3,081,706; exponent 1 gives A + 3B <= 3D",
              3 * d_ < a_ + 3 * b_ == 3081706)
        check("19F: no N = 1 gap: Q(1) > 0 and the flagship is stated for all N >= 1",
              q_tab[1] > 0 and "N ≥ 1 → c * (N : ℝ) ^ ((21 : ℝ) / 25)" in text)
        # Largest additive constant the mass inequality allows for these multipliers.
        e_cap = (a_ + 3 * b_ - 3 * d_) * sum_q // (3 * len(residues))
        note(f"19F: mass inequality caps E at {e_cap} for this (A, B, D, Q); certificate uses {e_}")

    # ---- KL difference inequality on backward-closed sets other than the 1-basin ----
    k = 2
    mod = 3**k
    third = 3 ** (k - 1)
    limit = 3000
    hits5 = [False] * (limit + 1)
    for n in range(1, limit + 1):
        x = n
        seen5 = False
        for _ in range(300):
            if x == 5:
                seen5 = True
                break
            if x == 1:
                break
            x = step(x)
        hits5[n] = seen5
    prefix5 = [[0] * (limit + 1) for _ in range(mod)]
    prefix_bad = [[0] * (limit + 1) for _ in range(mod)]
    for n in range(1, limit + 1):
        for r in range(mod):
            prefix5[r][n] = prefix5[r][n - 1] + (1 if hits5[n] and n % mod == r else 0)
            prefix_bad[r][n] = prefix_bad[r][n - 1] + (1 if n <= 100 and n % mod == r else 0)

    def dual_ok(prefix, q) -> bool:
        res = [a for a in range(mod) if a % 3 != 0]
        m_tab = {}
        for a in res:
            two_a = 2 * a % mod
            if two_a % 3 == 1 and ((two_a - 1) // 3) % 3 != 0:
                r = (two_a - 1) // 3
                m_tab[a] = min(q[r], q[r + third], q[r + 2 * third])
            else:
                m_tab[a] = 0
        for x in range(1, (2 * limit - 1) // 3):
            lhs = sum(m_tab[a] * prefix[a][(3 * x + 1) // 2] for a in res)
            lhs += sum(q[2 * a % mod] * prefix[a][x // 2] for a in res)
            rhs = sum(q[a] * prefix[a][x] for a in res)
            if lhs > rhs:
                return False
        return True

    seed = 12345
    all5 = True
    some_bad = False
    for _ in range(12):
        q = []
        for _ in range(mod):
            seed = (seed * 1103515245 + 12345) % 2**31
            q.append(seed % 50)
        all5 &= dual_ok(prefix5, q)
        some_bad |= not dual_ok(prefix_bad, q)
    check("19F: the k = 2 dual weighted inequality holds for the backward tree of 5 "
          "(a backward-closed set that omits 1, 2, 4, 8, 16)", all5)
    check("19F: the same inequality fails on a set that is not backward closed "
          "(negative control)", some_bad)

    # ---- 19C: Bernstein rationals agree with integers modulo 2^K ----
    def t_map(n: int) -> int:
        return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

    def word_num(w: list[bool]) -> int:
        if not w:
            return 0
        rest = w[1:]
        return (3 ** sum(rest) if w[0] else 0) + 2 * word_num(rest)

    def t_rat(x: Fraction) -> Fraction:
        return x / 2 if x.numerator % 2 == 0 else (3 * x + 1) / 2

    cong = True
    cyc = True
    for n in range(1, 60):
        for kk in range(1, 9):
            w = []
            x = n
            for _ in range(kk):
                w.append(x % 2 == 1)
                x = t_map(x)
            den = 2**kk - 3 ** sum(w)
            num = word_num(w)
            cong &= (den * n - num) % 2**kk == 0
            xr = Fraction(num, den)
            y = xr
            for _ in range(kk):
                y = t_rat(y)
            cyc &= y == xr
    check("19C: (2^K - 3^k) n = wordBohmNum (mod 2^K) for n < 60, K <= 8", cong)
    check("19C: the Bernstein rational of each parity word is K-periodic", cyc)
    check("19C: Boehm-Sontacchi instance at n = 1: (2^2 - 3) * 1 = 3^0 * 2^0", (4 - 3) * 1 == 1)
    check("19C: compressed period bound: ceil(492531 / 2) = 246266", (492531 + 1) // 2 == 246266)

    # ---- 19D: the frozen map is not homogeneous ----
    check("19D: Collatz.step 1 = 4 (a homogeneous map with b = 0 fixing 1 cannot equal it)",
          step(1) == 4)

    # ---- 19E: Syracuse measures recomputed from Tao's definition ----
    def syrac(modulus_exp: int, mult: int, base: int) -> list[Fraction]:
        """Distribution of sum_{j=1..m} mult^(j-1) 2^(-a_[j,m]) mod base^m, a_i iid Geom(1/2)."""
        m = modulus_exp
        modulus = base**m
        order = 1
        while pow(2, order, modulus) != 1:
            order += 1
        geo = [Fraction(2 ** (order - a), 2**order - 1) for a in range(1, order + 1)]
        inv2 = pow(2, -1, modulus)
        dist = {0: Fraction(1)}
        # One Markov step: x -> (mult * x + 1) * 2^(-a).
        for _ in range(m):
            new: dict[int, Fraction] = {}
            for x, px in dist.items():
                for a in range(1, order + 1):
                    y = (mult * x + 1) * pow(inv2, a, modulus) % modulus
                    new[y] = new.get(y, Fraction(0)) + px * geo[a - 1]
            dist = new
        return [dist.get(r, Fraction(0)) for r in range(modulus)]

    mu1 = syrac(1, 3, 3)
    mu2 = syrac(2, 3, 3)
    mu5 = syrac(1, 5, 5)
    f = Fraction
    check("19E: taoMu 1 = (0, 1/3, 2/3)", mu1 == [f(0), f(1, 3), f(2, 3)])
    check("19E: taoMu 2 = (0, 8/63, 16/63, 0, 11/63, 4/63, 0, 2/63, 22/63)",
          mu2 == [f(0), f(8, 63), f(16, 63), f(0), f(11, 63), f(4, 63), f(0), f(2, 63),
                  f(22, 63)])
    check("19E: syr5Mu = (0, 1/15, 2/15, 8/15, 4/15)",
          mu5 == [f(0), f(1, 15), f(2, 15), f(8, 15), f(4, 15)])
    src_e = sources.get("19E", "")
    check("19E: the Lean source lists the same mod-9 values",
          all(s in src_e for s in ("8 / 63", "16 / 63", "11 / 63", "4 / 63", "2 / 63",
                                   "22 / 63")))

    # ---- 19G: constants and convergents ----
    conv_ok = True
    for i in range(1, 14):
        p, q = CONV[i]
        conv_ok &= side(p, q) == (1 if i % 2 == 1 else -1)
        if i + 1 < len(CONV) and i + 1 <= 13:
            a_next = CF_LOG2_3[i + 1]
            pp, qp = CONV[i - 1]
            # Intermediate fractions stay on the side of convergent i-1 up to a_next, then cross.
            conv_ok &= side(pp + a_next * p, qp + a_next * q) == side(pp, qp)
            conv_ok &= side(pp + (a_next + 1) * p, qp + (a_next + 1) * q) != side(pp, qp)
    check("19G: convergents of log2(3) through q_13 = 190537 verified by exact powers", conv_ok)
    check("19G: recurrence gives q_13, q_19, q_21, q_22, q_23",
          CONV[13] == (301994, 190537) and CONV[19] == (630138897, 397573379)
          and CONV[21] == (10439860591, 6586818670)
          and CONV[22] == (103768467013, 65470613321) and CONV[23][1] == 137528045312)
    dets = all(
        abs(CONV[i][0] * CONV[i - 1][1] - CONV[i - 1][0] * CONV[i][1]) == 1
        for i in range(1, len(CONV))
    )
    check("19G: consecutive convergents have determinant +-1", dets)
    k_g = CONV[21][1] + CONV[22][1]
    s_g = CONV[21][0] + CONV[22][0]
    check("19G: K >= 72,057,431,991 = q_21 + q_22 and S >= 114,208,327,604 = p_21 + p_22",
          k_g == 72057431991 and s_g == 114208327604)
    check("19G: cycle length 186,265,759,595 = K + S", k_g + s_g == 186265759595)
    check("19G: unconditional length 492,531 = 190,537 + 301,994", 190537 + 301994 == 492531)
    check("19G: 186,265,759,595 is conditional on RawFloor 71 in the Lean statement",
          "eliahou_hercher_barina_cycle_length_ge_186_billion" in sources.get("19G", "")
          and "RawFloor 71" in sources.get("19G", ""))
    src_g = sources.get("19G", "")
    stated = "2 ^ 71 + 144114863980 ≤" in src_g
    documented = "144,114,863,981" in src_g
    check("19G: statement proves x_max >= 2^71 + 144114863980 = 2^71 + 2K - 2",
          stated and 2 * k_g - 2 == 144114863980)
    if stated and documented:
        note("19G docstring advertises 2^71 + 144,114,863,981; the theorem states "
             "2^71 + 144114863980 (docstring is one larger than what is proved)")


def main() -> int:
    sources = static_audit()
    strike1()
    strike2()
    strike3(sources)
    failed = [r for r in RESULTS if not r[1]]
    for name, ok, detail in RESULTS:
        line = f"[{'PASS' if ok else 'FAIL'}] {name}"
        if detail:
            line += f"  ({detail})"
        print(line)
    print()
    for text in NOTES:
        print(f"[NOTE] {text}")
    print()
    print(f"wave20_20c: {len(RESULTS) - len(failed)}/{len(RESULTS)} checks passed, "
          f"{len(NOTES)} notes")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
