# Wave 62 Synthesis & Autopsy — `CSR × ABC` (`Master Theorem 7`, `√L` Ceiling), `GRH` Kill, & Continents 29–30 (Proof Theory & Disproof Anatomy, `Test 55`)

> **Epistemic Status:** **`Master Theorem 7` (`CSR` under `H(ψ)` / `RST` `ABC` → `j(L) = c_* √L` on ALL scales `𝓑 = ∅`) at `STAGE-1` (queued for Wave 63 Stage-2 adversarial referee); `GRH` & Unconditional All-Scale `CSR` `KILLED`; Continent 29 (`Shadowing Lemma`, `Kills 29a/29b`) `KILLED` (sole formal survivor: large-`d` matrix interpretations); Continent 30 (`Corridor Lemma`, first live pair `K = 72.06B`) settled** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 55** in [`docs/STATUS.md`](../../docs/STATUS.md).
> **Companion Executable Gauntlet:** [`scripts/gauntlet_wave62_abc_csr_and_convergents.py`](../../scripts/gauntlet_wave62_abc_csr_and_convergents.py) & [`research/experiments/wave62-abc-csr-and-convergents.md`](../experiments/wave62-abc-csr-and-convergents.md) (`14.71s`).

Tags: `[P]` proved, `[C]` computed, `[R]` cited literature, `[H]` heuristic/conjecture.

---

## 1. Part A — `CSR × ABC` (`Master Theorem 7`, Stage-1) & the Exact `√L` Ceiling

### 1.1 `ABC` Stay Bounds (`Lemmas A1–A2`, `[P]` modulo `ABC`/`RST`)
For a black cell `(n, J)` with signed residue `0 < |r| < ε_0 · 3^J`, wall `D`, and `r · 2^n - q · 3^D = c` (`3 ∤ q`, `q ≠ 0`, `g = gcd(r · 2^n, q · 3^D) ∣ c`), applying coprime `ABC` to `(r 2^n / g, -q 3^D / g, c / g)` with `|q| ≤ 2 |r| 2^n / 3^D` gives:
- **Lemma A1 (Standard `ABC`):** `D - J ≤ log_3 |c| + ε(J + α n)/(1 + ε) + log_3 C'_ε`. In the bulk (`J ≤ K/2`, `n ≤ L`) the middle term is up to `≈ 0.95 ε L`, forcing `R = N/ℓ = O(1/ε)`. Hence standard `ABC` is **exactly `RidoutTwoThreeHyp` with `δ ≍ ε`**, yielding an all-scale rate `exp(-c/ε*(L))` with `ε*(L) := inf{ε : log_3 C_ε ≤ ε L}` (no explicit rate without specifying `C_ε`; Stewart–Tijdeman `[R]` forces `ψ ≳ √L / log L`).
- **Baker's Explicit `ABC` `[R]`:** Worst-case `ω ≍ log rad / log log rad` yields `ψ ≍ L log log log L / log log L`, removing the exceptional set `𝓑` at `j ≍ log log L / log log log L`.
- **Lemma A2 (Sharp `RST` `ABC`, Robert–Stewart–Tenenbaum 2014 `[R]`):** `max ≤ rad · exp(4√(3 log rad / log log rad)(1 + o(1)))` gives `D - J ≤ log_3(6|c|) + C √(L / log L)`.

### 1.2 Master Theorem 7 (Stage-1, `[P]` modulo `H(ψ)` + Rhin + certified `CSR` chain)
Let `H(ψ)` be the hypothesis that every `r · 2^n - q · 3^D = c` with `n, λ D ≤ 2L` satisfies `3^D ≤ |r| · |c| · 3^{ψ(L)}`. Then:
- Stay length `ℓ(c) ≤ ½(log_3 |c| + ψ(L)) + 1`, giving `U_K(c) ≤ C(C_0 + 2) exp(-c_1 N / ℓ(c))` (`N = K/8`, `γ = 3.36 × 10^{-7}` at `M_0 = 8`).
- With smoothing budget `η = 2^{-2j - ω}` (`log_3 |c| ≤ α(3.1 j + ω)`), for every `j` satisfying **`j · (j + ψ(L)) ≤ c_* L`** and all `L ≥ L_1` (**effective, `𝓑 = ∅`**):
  $$\#\!\left\{1 \le x < 2^L : \sigma(x) > L + j\right\} \;=\; (1 + o(1))\,2^{-j} N_{\mathrm{adm}}(L + j) \;\asymp\; |E_1(L)|\,2^{-\kappa j}\!\left(\frac{L}{L + j}\right)^{3/2}.$$
- **Corollary `7-RST`:** Under `RST` `ABC`, **`j(L) = c_* √L` on ALL scales `𝓑 = ∅`** with stretched-exponential survival `≤ C |E_1(L)| · 2^{-κ c_* √L}` and first-bit rate **`|S(L)|/|E_1(L)| ≤ exp(-c √L)`**. Every `ψ ≤ √L` (even `ψ = O(1)`) hits the same `√L` ceiling.

### 1.3 Proof of the Exact `√L` Barrier (`B1`, `B2`, `B2′`) & Permanent Structural Lemmas
- **B1 (`[P]`, Minkowski / van der Corput):** For every cell `(n, J)` and depth `d`, the lattice `{(r, c) : c ≡ r 2^n mod 3^{J+d}}` has `≳ ε X 3^{-d}/2` nonzero points in `|r| < ε 3^J, |c| ≤ X`. Hence no true single-triangle hypothesis can beat `D - J ≥ log_3 |c| - O(1)` uniformly across `|c| ≤ X`.
- **B2 & `B2′` (`[P]`):** With `ℓ_max ≥ ½ log_3(ε X)` and `N / ℓ_max` accounting, `min_T (1/T + e^{-c N / log T}) = e^{-Θ(√L)}` (`j ≤ C √L`); Cauchy–Schwarz averaging over `a` (`B2′`) improves `c_*` but cannot change exponent `1/2`. Reaching `j = ε L` (`MPT(1 + ε)`) requires **rank-`(k + 1)` simultaneous lattice short-vector bounds** (`k`-fold simultaneous Ridout / `(k + 2)`-term `abc`, unbounded rank `F5b`). *(Empirical truth is far stronger: exact scans up to `c = 2^{60} - 1, L = 512` show `max(D - J)` stays completely flat at `4..11`, independent of `|c|`.)*
- **Lemma `T` (Triangle = Wedge, `[P]`):** With meander height `f_m := n_m + λ J_m - L ≥ 0`, a walk is black in triangle `X = r_0 2^{n_0} ≡ c (mod 3^{D_X})` iff `b_X < f_m ≤ n_0 + λ J - L` and `J ≤ D_X` (`b_X := log_2 |X| + M_0 + 3 - L`). Thus `CSR`'s loss at scale `L` is purely the `{2, 3}`-part excess of `X(X - c)`.
- **Repulsion Lemma (`[P]`):** Distinct triangles `X ≠ X' < ε 2^L` satisfy `min(n_0, n_0') + λ min(D, D') < L - M_0 - 2`, separating their all-walk-dead row intervals by at least `α(M_0 + 2) ≈ 6.3` rows.

### 1.4 `GRH`, Unconditional All-Scale `CSR`, & Non-Terras Targets: **`KILLED`**
- **`GRH` adds nothing (`[P]/[R]`):** `S'` has no `L`-function (Roth/Subspace ineffectivity is not a Siegel-zero effect); `2` generating `(ℤ/3^D)^×` is already unconditional; Hooley/Chebotarev acts prime-by-prime (`F1`); character sums are statistical (`F4`); `ABC` on `2^S - 3^K` is weaker than Rhin's unconditional `3^K K^{-13.3}`.
- **Unconditional effective all-scale `CSR` blocked (`[P]/[R]`):** By Lemma `T`, it requires effective `[X(X - c)]_{2,3} ≤ C |X|^{1 + δ}` vs. best known `2(1 - κ_1)` (Gross–Vincent / Bugeaud–Evertse–Győry); Matveev/Yu clear only the corners `|r|` or `|q| ≤ exp(c L / log L)`, not bulk `|r| ≈ 3^J`.
- **Non-Terras targets:** `CSR` cannot sharpen Tao (2019)'s `n^{-A}` (which needs all `ξ mod 3^n` at non-critical slope; `B1` kills unbounded-height families); joint `(T^L x mod 2^j, mod 3^m)` is asymptotically `Unif(ℤ/2^j) × μ_m` (small permanent fact); `σ ≤ L + j` / `τ` density reduces to Theorem 3 (`F4`).

---

## 2. Part B — Continent 29 (Proof Theory & Termination Certificates): **`KILLED` (1 Formal Survivor)**

- **Ordinal analysis / reverse math / WQO (`[P]/[H]`):** Unprovability via fast-growing Skolem functions fails (`τ(x)` is conjecturally `O(log x)`); Kruskal/Higman/RPO/LPO/KBO simplification orders die immediately to the self-embedding `7 = 111 → 11 = 1011` (`F2`).
- **Shadowing Lemma (`[P]`):** For every expanding word `A` (`3^K > 2^S`), every `N`, and every modulus `M`, there exist positive integers `x ≡ x_A (mod 2^{NS})` in any prescribed class mod `M` with `T^{kS}(x) - x_A = (3^K/2^S)^k (x - x_A)` for `k ≤ N` (`2`-adically and `3`-adically shadowing `x_A`).
- **Kill `29a` (`[P]`):** No `ℕ`- or lexicographic `ℕ^d`-valued `m`-step ranking function that is piecewise-polynomial on residue classes (Presburger) exists (`x + 1 = 2^{mN} M u` grows inside a single residue class, forcing every component constant — `F1` via `-1`).
- **Kill `29b` (`[P]`):** Adding finitely many valuation atoms `v_p(a_i x + b_i)` (any primes) is equally dead: choose an expanding `A` whose orbit avoids the finitely many roots, freezing all atoms along the shadowing chain (`F1 + F5a`).
- **Backward invariants (`[P]`):** Any definable `I ≠ ℕ` with `1 ∈ I, T^{-1}(I) ⊆ I` proves nothing; `I = ℕ` is circular (`F6`).
- **Sole formal survivor (`[H]`):** A finite natural or arctic matrix interpretation of large dimension `d ≥ 3` (not class-uniform under `Theorem M`; `Test 41` killed `d = 2`; shadowing dimension lower bound queued for Wave 63).

### Minimal Signature of Any Future Proof of `NoNontrivialCycles` (`K ≥ K_0`) or `NoDivergence`
1. Contains an exact global step false for some bounded-offset or 2-point edit, specific to `(2, 3, +1)` (anti-`F0/F2/F3`).
2. Uses integrality at infinitely many primes outside `{2, 3}` jointly, coupled to Archimedean sign separating `+1` from `-1, -5, -17` (anti-`F1`).
3. Fails on rational cycles `Q/D ∉ ℤ` — genuinely uses quotient size `x = Q/D`, not divisibility patterns (anti-`F5a`).
4. Is uniform in unbounded rank and lookahead — no fixed `m`, finite valuation atoms, or single-solution Diophantine input (anti-`F5b`, Shadowing, `√L` ceiling).
5. Acts exactly on density `2^{-0.95 S}` or single orbits, neither statistical nor an equivalence (anti-`F4/F6`).

*(No mechanism in Continents 1–29 simultaneously satisfies conditions 2 and 4.)*

---

## 3. Part B — Continent 30 (Disproof Anatomy): Exact Convergent Ceilings & Corridor Lemma

Exact cycle-minimum ceiling `x_min < K / (3 Λ) ≤ K · 3^{K-1} / D` (`Λ = S ln 2 - K ln 3`, independently computed in Track 1 & Track 2):
- `(665, 1054)` has `D < 0` (`3n - 1` side, not a positive-cycle candidate).
- All positive convergents up to `K = 6,586,818,670` (`2^{67.56}`) — including `(306, 485)` (`2^{16.61}`) and `(15601, 24727)` (`2^{28.09}`) — are **already ruled out** by Barina's `x_min > 2^{71}` (explaining why Waves 50/52/58 searches at `K ≤ 512` were in a provably empty zone).
- **First live positive pair:** upper semiconvergent `(72,057,431,991, 114,208,327,604)` (`x_min < 2^{71.884}`, `S + K = 186.27B`, matching Wave 19 `RawFloor 71`); **first live convergent:** `(137,528,045,312, 217,976,794,617)` (`x_min < 2^{75.433}`).
- **Corridor Lemma (`[P]`):** At the first live pair, `∑ 1/x_i > 3 Λ` forces harmonic mean `≤ 2^{71.884}`, so with `x_min > 2^{71}` at least **`47%`** of the `7.2 × 10^{10}` odd elements must lie inside the ultra-flat `2.88`-bit band `[2^{71}, 2^{73.884})`.
- **Divergence vs `Antihydra (BB(6))` vs `5n + 1`:** All three share indistinguishable i.i.d. `Bern(1/2)` parity statistics (`LZ76 ≈ 1.018`), differing only in Archimedean drift (`-0.206`, `+0.585`, `+0.161`); none has a known single-orbit parity certificate, and no divergence mechanism beyond `M1–M6` was found.
