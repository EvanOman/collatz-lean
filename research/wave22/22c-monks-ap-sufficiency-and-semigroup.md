# Wave 22C — Monks (2006) Universal AP Sufficiency, `N^{17/20}` AP Basin Density, Farkas (2005) Inverse Semigroups & Multi-Basin AP Mixing Barrier

**Owned Deliverables:**
- Lean 4 module: [`Collatz/Wave22/MonksAPSufficiencyAndInverseSemigroup.lean`](../../Collatz/Wave22/MonksAPSufficiencyAndInverseSemigroup.lean) (**52 public theorems**, zero `sorry` / `admit` / `native_decide` / custom `axiom`, zero warnings, `28.7s` compile time, targeted imports only)
- Python verification script: [`scripts/wave22_22c.py`](../../scripts/wave22_22c.py) (`1.38s` runtime, pure stdlib)

---

## Executive Summary

Wave 22C proves four interconnected structural and quantitative results directly on top of frozen `Collatz.Statement` (`Collatz.iter`) and Wave 21A (`Collatz.Wave21.KrasikovBeyond84AndPrimalWall`), all driven by a single unified parametric backward-lifting engine for generalized Collatz maps $T_{p,\pm}(n) = n/2$ (even), $pn \pm 1$ (odd) at odd primes $p$ where $2$ is a primitive root modulo $p^2$ ($p \in \{3, 5\}$):

1. **Full Universal Monks (2006) Arithmetic-Progression Sufficiency (`monks_every_ap_sufficient`, `monks_cofinite_ap_sufficient`):**
   For **every** $A \ge 1$ and **every** $B \in \mathbb{N}$ (including even $A$, $3 \mid A$, $6 \mid A$, and $B = 0$), if all (or all sufficiently large) positive integers in $A\mathbb{N} + B$ reach $1$ under frozen `Collatz.iter`, then **`Collatz.Conjecture`** holds. Stronger orbit-level theorems prove that for every $m \ge 1$ with $3 \nmid m$, there exist infinitely many $x \equiv B \pmod A$ reaching $m$ (`collatz_ap_infinitely_many_ancestors`), and for every $m \ge 1$ (including $3 \mid m$), infinitely many $x \equiv B \pmod A$ coalesce with the orbit of $m$ (`collatz_ap_infinitely_many_coalesce`).
2. **Quantitative `Basin(1) ∩ (A ℕ + B)` Power-Law Density Past `0.84` to `17 / 20 = 0.85` (`collatz_ap_reach_one_lower_bound_85`, `collatz_ap_basin_one_beyond_84`):**
   The constructive backward lift produces a **uniform finite affine family** (`collatz_ap_uniform_affine_lift`) on `Finset.range Q` with a fixed linear multiplier $D(A, B)$ mapping every residue class $m \equiv r \pmod Q$ ($3 \nmid r$) injectively into $A\mathbb{N} + B$ while preserving `ReachesOne`. Wiring this lift via pigeonhole to Wave 21A's `krasikov_lagarias_nonMult3_lower_85` proves that **every** arithmetic progression $A\mathbb{N} + B$ satisfies
   $$\#\{x \in [1, N] : x \equiv B \pmod A \land \mathrm{ReachesOne}(x)\} \ge c_{A,B} \cdot N^{17/20} \qquad (\forall N \ge N_0(A, B)),$$
   along with exact integer power bounds $N^{17} \le C_{A,B} \cdot (\mathrm{apReachOneCount}\; A\; B\; N)^{20}$ and index-count bounds for $n \in [1, N]$ (`collatz_ap_index_reach_one_lower_bound_85`).
3. **Inverse Collatz Semigroup & Farkas (2005) Exact Solvable Twins (`InvCollatzSet`, `Farkas2m1Set`, `Farkas3m1Set`, `MultClosure`):**
   The inductive set `InvCollatzSet` generated from $1$ by $n \mapsto 2n$ and $(3n+1) \mapsto n$ ($n$ odd) equals `ReachesOne` (`invCollatzSet_iff_reachesOne`), so `Collatz.Conjecture` holds iff `InvCollatzSet` covers $\mathbb{N}^+$. Adding **just one extra backward generator** — either $(2n - 1) \mapsto n$ (`Farkas2m1Set`, Farkas 2005) or $(3n - 1) \mapsto n$ (`Farkas3m1Set`) — immediately collapses the generated set to **all of $\mathbb{N}^+$** in 4 lines of strong induction (`farkas2m1Set_eq_pos`, `farkas3m1Set_eq_pos`), together with the corresponding multiplicative subsemigroup containments in $\mathbb{Q}_{>0}$ (`farkas2m1_multSemigroup_contains_all_pos`, `farkas3m1_multSemigroup_contains_all_pos`).
4. **Productive Tension / Red-Team Control — `3n - 1` & `5n + 1` Universal Multi-Basin AP Mixing Barrier (`ap_sufficiency_basin_mixing_barrier`):**
   Instantiating the exact same parametric lifting engine at $(p, \varepsilon) = (3, -1)$ and $(5, +1)$ proves:
   - Under `3n - 1`, **every** arithmetic progression $A\mathbb{N} + B$ hits all three disjoint cycle basins $\mathrm{Basin}^-(1)$, $\mathrm{Basin}^-(5)$, and $\mathrm{Basin}^-(17)$ infinitely often (`three_n_minus_one_ap_hits_all_three_basins`), so **no** AP lies inside $\mathrm{Basin}^-(1)$ (`three_n_minus_one_no_ap_in_basin_one`).
   - Under `5n + 1`, **every** arithmetic progression $A\mathbb{N} + B$ hits all three disjoint cycle basins $\mathrm{Basin}_5(1)$, $\mathrm{Basin}_5(13)$, and $\mathrm{Basin}_5(17)$ infinitely often (`five_n_plus_one_ap_hits_all_three_basins`), so **no** AP lies inside $\mathrm{Basin}_5(1)$ (`five_n_plus_one_no_ap_in_basin_one`).
   - Yet **Monks AP sufficiency still holds** for `3n - 1` (for the 3-cycle union $\{1, 5, 17\}$) and for `5n + 1` (for $\{1, 13, 17\}$). Backward-tree AP transitivity is therefore a generic algebraic property of $(2, p)$-primitive-root affine semigroups and cannot by itself exclude nontrivial cycles or divergent trajectories.

---

## 1. Unified Parametric `(p, ±1)` Constructive Backward-Lifting Engine

For any odd prime $p \ge 3$ and sign $\varepsilon \in \{+1, -1\}$ (`plus : Bool`), define `stepGen p plus` and `iterGen p plus`. The engine rests on four completely elementary, self-contained lemmas:

1. **Exact Backward Characterization (`iterGen_exact_backward_eq`):**
   For any $K \in \mathbb{N}$, strictly decreasing exponents $L > f_0 > f_1 > \dots > f_{K-1} \ge 0$, and $y, m \ge 1$, letting $C := \sum_{j=0}^{K-1} p^j 2^{f_j}$ (`backSum p K f`):
   $$p^K y + C = 2^L m \quad (\varepsilon = +1) \qquad \text{or} \qquad p^K y = 2^L m + C \quad (\varepsilon = -1)$$
   implies $\mathrm{iterGen}(p, \varepsilon, L + K, y) = m$. (The proof factors $2^{f_{K-1}}$ at each step by coprimality with $p^K$, forces oddness of the quotient $u$, applies one odd step $pu \pm 1$, and inducts on $K$.)
2. **Forward $2^a$-Elimination (`iterGen_forward_two_pow_elim`):**
   Writing $A = 2^a d$ ($d$ odd) and $B' = B + A \ge 1$, induction on $a$ yields fixed $L_{\mathrm{fwd}}, K_{\mathrm{fwd}}, B_1 \ge 1$ such that for every $q \in \mathbb{N}$,
   $$\mathrm{iterGen}(p, \varepsilon, L_{\mathrm{fwd}}, B' + 2^a d q) = B_1 + p^{K_{\mathrm{fwd}}} d q,$$
   reducing any arbitrary modulus $A$ to an **odd** modulus $M = p^{K_{\mathrm{fwd}}} d$.
3. **Lifting the Exponent & Primitive Root $2 \pmod{p^e}$ (`two_pow_phi_pow_exact`, `two_pow_surj_mod_pow`, `two_pow_eq_one_mod_pow_dvd`, `two_pow_lift_mod_pow`):**
   For any `IsPrimRoot2Prime p` (certified by `decide` for $p = 3$ and $p = 5$), $v_p(2^{(p-1)p^{e-1}} - 1) = e$ for all $e \ge 1$, so $2$ has exact multiplicative order $(p-1)p^{e-1} = \varphi(p^e)$ modulo $p^e$. Crucially, if $P = (p-1)p^v p_{\mathrm{cop}}$ with $p \nmid p_{\mathrm{cop}}$, then multiplying by $2^{t P}$ lifts **any** congruence modulo $p^{v+1}$ to **any** target modulo $p^n$ ($n \ge v+1$) while leaving residue classes modulo $c$ (where $\varphi(c) \mid P$) **completely invariant**.
4. **3-Step Uniform Odd-Modulus Lift (`iterGen_uniform_odd_mod_lift`):**
   Factor odd $M = p^b c$ with $\gcd(c, 2p) = 1$, set $P := (p-1)\varphi(c) = (p-1)p^v p_{\mathrm{cop}}$ ($p \nmid p_{\mathrm{cop}}$), and set $K := (v + 1) + c\varphi(c)$ and $Q_{\mathrm{mod}} := p^{K+b} c$:
   - **Step 1 ($\bmod\, p^{v+1}$):** With base exponents $f_{\mathrm{base}}(j) = (K - j)P$, the low prefix $C_0 = \sum_{j=0}^{v} p^j 2^{f_{\mathrm{base}}(j)}$ satisfies $p \nmid C_0$. Pick $L_0$ so $2^{L_0} r \equiv \pm C_0 \pmod{p^{v+1}}$.
   - **Step 2 ($\bmod\, c$, freezing $\bmod\, p^{v+1}$):** For $R \in \{0, \dots, c-1\}$, incrementing $f(j) \mapsto f_{\mathrm{base}}(j) + 1$ at the $R$ indices $j_i = (v+1) + i\varphi(c)$ ($0 \le i < R$) keeps $f$ strictly decreasing (since $P \ge 2$), leaves $C \bmod p^{v+1}$ completely unchanged (since $j_i \ge v+1$), and shifts $C \bmod c$ by $+R \cdot p^{v+1}$ (a unit mod $c$), matching the target residue modulo $c$ exactly.
   - **Step 3 ($\bmod\, p^{K+b}$, freezing $\bmod\, c$):** Apply `two_pow_lift_mod_pow` with $L = L_0 + (t_0 + s \cdot p^{K+b-(v+1)}) P$. Because $2^P \equiv 1 \pmod c$, every $s \in \mathbb{N}$ preserves the congruence modulo $c$ while matching modulo $p^{K+b}$, yielding by CRT an exact linear lift $y(m) = (2^L m \mp C)/p^K \equiv B_1 \pmod M$ with $\mathrm{iterGen}(p, \varepsilon, L+K, y(m)) = m$ uniformly for all $m \equiv r \pmod{Q_{\mathrm{mod}}}$, and arbitrarily large as $s \to \infty$.

---

## 2. Pillar 2: Uniform Lifting & `N^{17/20}` (`0.85`) Density in Every Arithmetic Progression

Because $K$ and $Q_{\mathrm{mod}}$ in `iterGen_uniform_odd_mod_lift` depend **only on $A$** (not on $m$), for each residue class $r < Q_{\mathrm{mod}}$ with $3 \nmid r$ we obtain a strictly increasing linear map
$$\mathrm{lift}_r(m) = (B + A) + A \cdot \frac{(2^{L_r} m - C_r)/3^K - B_1}{M} \le D \cdot m,$$
where $D := \max\bigl(1, \max_{r < Q_{\mathrm{mod}}} (B + A + A \cdot 2^{L_r})\bigr)$. For any $N \ge 2D$:
1. By Wave 21A (`krasikov_lagarias_nonMult3_lower_85`), the set $S = \{m \in [1, \lfloor N/D \rfloor] : 3 \nmid m \land \mathrm{ReachesOne}(m)\}$ has cardinality $\ge c_{\mathrm{KL85}} \cdot \lfloor N/D \rfloor^{17/20}$.
2. Partitioning $S$ across the $Q_{\mathrm{mod}}$ fibers $m \bmod Q_{\mathrm{mod}} = r$, pigeonhole gives a nonempty fiber $S_{r_0}$ ($3 \nmid r_0$) of size $\ge |S| / Q_{\mathrm{mod}}$.
3. `lift_{r_0}` injects $S_{r_0}$ into $\{x \in [1, N] : x \equiv B \pmod A \land \mathrm{ReachesOne}(x)\}$, yielding
   $$\mathrm{apReachOneCount}\; A\; B\; N \ge \frac{c_{\mathrm{KL85}}}{Q_{\mathrm{mod}} \cdot (2D)^{17/20}} \cdot N^{17/20} \qquad (\forall N \ge 2D).$$
4. Splitting `[1, A * N + B]` at `B` and subtracting the $O(B)$ tail gives the matching index-count lower bound `collatz_ap_index_reach_one_lower_bound_85` for `apIndexReachOneCount A B N`.

---

## 3. Pillar 3: Inverse Collatz Semigroup vs. Farkas (2005) Solvable Twins

Comparing the exact inductive generators pinpoints the algebraic bottleneck of `Collatz.Conjecture`:

| Inductive Set | Generators (from `1`) | Status | Resolution of `n ≡ 3 (mod 4)` (`n = 4k + 3`) |
|---|---|---|---|
| `InvCollatzSet` | `n ↦ 2n`, `(3n+1) ↦ n` (`n` odd) | Equivalent to `Collatz.Conjecture` (`collatz_iff_invCollatzSet_univ`) | Open (`3n+1 = 2(6k+5)` increases odd core) |
| `Farkas2m1Set` | `InvCollatzSet` + **`(2n-1) ↦ n`** (`n ≥ 1`) | **All of `ℕ⁺`** (`farkas2m1Set_eq_pos`) | `8(3k+2) = 3(2n-1)+1`, `3k+2 < 4k+3` |
| `Farkas3m1Set` | `InvCollatzSet` + **`(3n-1) ↦ n`** (`n` odd) | **All of `ℕ⁺`** (`farkas3m1Set_eq_pos`) | `4(3k+2) = 3n-1`, `3k+2 < 4k+3` |

Notably, `3n + 1` alone is open and `3n - 1` alone fails to cover `Basin^-(1)` on every AP (Pillar 4), yet combining their two backward rules in `Farkas3m1Set` collapses instantly to all of $\mathbb{N}^+$.

---

## 4. Pillar 4: Multi-Basin AP Mixing Barrier (`3n - 1` and `5n + 1`)

In both `3n - 1` and `5n + 1`, we certify three pairwise disjoint closed cycles by kernel `decide`:
- **`3n - 1`:** $\{1, 2\}$ (period $2$), $\{5, 14, 7, 20, 10\}$ (period $5$), and $\{17, 50, \dots, 34\}$ (period $18$), all coprime to $3$.
- **`5n + 1`:** $\{1, 6, 3, 16, 8, 4, 2\}$ (period $7$), $\{13, 66, \dots, 26\}$ (period $10$), and $\{17, 86, \dots, 34\}$ (period $10$), all coprime to $5$.

Applying `iterGen_ap_infinitely_many_ancestors` to each representative proves `three_n_minus_one_ap_hits_all_three_basins` and `five_n_plus_one_ap_hits_all_three_basins`, while `iterGen_cofinite_ap_sufficient` proves Monks sufficiency for the 3-cycle union in both maps (`three_n_minus_one_ap_sufficient_for_three_basins`, `five_n_plus_one_ap_sufficient_for_three_basins`). Python verification (`scripts/wave22_22c.py`) further confirms all 680 modular lift instances across $3n+1$, $3n-1$, and $5n+1$, plus concrete 3-basin mixing witnesses across 135 APs for `3n - 1` (worst witness $\le 265$ up to $A = 30$) and 92 APs for `5n + 1` (worst witness $\le 5578$ up to $A = 20$).

---

## 5. Verification & Axiom Audit

- **Lean compile & audit:** `systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean Collatz/Wave22/MonksAPSufficiencyAndInverseSemigroup.lean` — zero errors, zero warnings, zero `sorry` / `admit` / `native_decide` / custom `axiom`.
- **Axiom check:** Every single one of the **52 public theorems** prints strictly a subset of `[propext, Classical.choice, Quot.sound]`.
- **Python verification:** `python3 scripts/wave22_22c.py` passes all checks in `1.38s`.
