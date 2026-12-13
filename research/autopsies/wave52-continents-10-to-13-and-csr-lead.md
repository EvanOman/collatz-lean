# Wave 52 Autopsy & Lead Spec — Continents 10–13 (`L8`, `A1–A8`) & The `CSR` (`p = 1` Wall-Crossing) Lead

> **Epistemic Status:** **Continents 10, 11, 12A (as posed), 12B, 13A `KILLED` (`Test 44`); `CSR` (Critical-Slope Renewal + Ridout) `ALIVE` as Stage-0 Permanent-Theory Benchmark Lead** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 44** in [`docs/STATUS.md`](../../docs/STATUS.md).
> **Companion Wave 52 Disproof Seal:** [`research/experiments/wave52-regeneration-probe.md`](../experiments/wave52-regeneration-probe.md) (`Test 43`, sealing `M6`).

---

## 1. Verdict Summary

Four further orthogonal continents — (10) analytic shifted convolutions / Collatz Dirichlet series / multiplicative detectors, (11) 2D deterministic carry-vertex statistical mechanics & Yang–Baxter integrability, (12A/12B) Type-II bilinear word splitting & Gowers `U^2/U^3` norms on `S(L) = ∑_{x ∈ E_1} (-1)^{T^L(x)}`, and (13A) Wasserstein/Ollivier curvature on `ℤ_2 × ℝ × ℤ_3` — were stress-tested and **killed**, yielding a striking new structural kill lemma (**`L8`: particle–hole duality `~(3n + 1) = 3(~n) + 1`**) and the **8-axiom specification (`A1–A8`)** of any future theorem capable of closing `Collatz.Conjecture`.

While refuting 12A, **one genuine wall-crossing lead emerged (`CSR`: Critical-Slope Renewal + Ridout)** — the **first construction in 52 waves to clear BOTH Test 38's offset-scramble depth wall `T_g` AND Rényi-2 criticality (`H_2 = log₂ 3`) simultaneously**. Numerically its majorant decays exponentially (`U(ξ_0) = 6.1 × 10^{-7}`, `|Φ|/N = 2.0 × 10^{-19}` at `L = 128`, rate `≈ 2^{-0.16 L}`), offering a plausible path to proving **`S(L) = o(|E_1|)`** and joint equidistribution of any fixed number `j` of deterministic continuation bits past Terras's `p = 1` ceiling (a Permanent-Theory breakthrough, though sign-blind and not a global closure engine).

---

## 2. Kills Across Continents 10, 11, 12A/12B, and 13A (`Test 44`)

| Continent & Mechanism | Verdict | Exact Kill Reason |
|---|---|---|
| **10** Collatz Dirichlet series `D_T(s)`, two-variable `∑ n^{-w} Syr(n)^{-s}`, shifted convolutions, multiplicative `λ/μ/Ω` detectors | **`KILLED`** | `D_T(s)` diverges for every `s` (infinitely many preimages `(2^a m - 1)/3`); two-variable leading term has identical poles for `3n ± 1` (`L(z, χ_{-3})` just flips sign); `k`-step iteration reproduces `Syrac(ℤ/3^k)` (Test 38); shifted convolutions stay below `p = 1` (`2^k ≤ X^{1-ε}`); `gcd(n, Syr n) = 1` gives Chowla-type noise across `n ≤ 3×10^5` (`3n+1` mean `ΔΩ = -0.4802` vs `3n-1` `-0.4800`; all three `3n-1` basins indistinguishable). |
| **11** 2D carry-vertex model (`3b + c = b' + 2c'`), Yang–Baxter / Bethe / local charges | **`KILLED` (`L8`)** | Radix swap satisfies braid relation trivially (commuting family `qx + (q-1)/2`, only charge is `n`). **New Lemma `L8` (Particle–Hole Duality):** bulk commutes with `(b, c) ↦ (1 - b, 2 - c)` and `c_0 = 1` is the unique self-dual boundary (`~(3n + 1) = 3(~n) + 1`), so `3n - 1` Syracuse equals `3m + 1` followed by stripping trailing ones (`m = n - 1`, verified `n < 2×10^4`): `3n + 1` and `3n - 1` share bulk weights, `c_0`, and left boundary. Zero local conserved densities for window widths `1..5` across all maps. |
| **12A** Type-II bilinear word splitting `w = u · v` with Cauchy–Schwarz | **`KILLED`** | Exact identity `T^L(x_0(uv)) ≡ y_0(v) + bit_{L_2}[3^{-k}(x_0(v) - y_0(u)) mod 2^{L_2+1}] (mod 2)` produces a half-circle square-wave kernel `φ` (`8/π² = 81.06%` energy in `h = ±1`), defeating operator-norm Cauchy–Schwarz. Differencing in `v` requires depth-`(L_2+1)` 2-adic characters of `y_0(u)` (settable by `T_g`; equals `S(L_1)` at `L_2 = 0`); differencing in `u` recovers `S(L_2)` on progressions `r + 3^k m` (renormalization fixed point, verbatim sign-blind `S_{3n-1}(L) = -S_{3n+1}(L)`). |
| **12B** Gowers `U^2` / `U^3` norms on `f = (-1)^{T^L} 1_{E_1}` | **`KILLED`** | `f` has a large `U^2` peak (`0.20–0.26 |E_1|` at `L = 12..20`), **but** pinned strictly to `ξ ≡ ±3^k / 2 (mod 2^{L-2})` (Theorem C dyadic resonance), far from `ξ = 0`, saying nothing about `S(L) = f̂(0)`. |
| **13A** Wasserstein / Ollivier curvature on `ℤ_2 × ℝ × ℤ_3` | **`KILLED`** | `2`-adic `κ = 1 - 2^a < 0`; log-height `κ = 0`; `3`-adic `κ = 2/3 > 0` gives `W_1` contraction `3^{-n}`, whose conversion to TV costs `3^n` (Rényi-2 criticality, Test 38; identical on `3n - 1`, `κ = 4/5` on `5n + 1`). |

---

## 3. Surviving Stage-0 Benchmark Lead — `CSR` (Critical-Slope Renewal + Ridout)

- **Exact Integer-Frequency Factorization (`PROVED` + Verified at `L = 18`):**
  For integer $\xi$ and odd-step positions $i_0 < \dots < i_{K-1}$,
  $$\frac{\xi y_0(w)}{3^K} \;\equiv\; \sum_{j=0}^{K-1} \frac{\xi \cdot 2^{-(L - i_j)}}{3^{j+1}} \pmod 1.$$
  Freeing every other position $i_j$ factorizes $\Phi_K(\xi) := \sum_w e(\xi y_0 / 3^K) = \sum_{\text{fixed}} \prod_{\text{free } j} G_j$, where each $G_j$ is a short geometric-window sum of $e(2^i \varphi_J)$.
- **Smoothed Half-Frequency Reduction (`PROVED`):**
  Writing $(-1)^y = e(\xi_0 y / M) e(y / 2M)$ ($M = 3^K$, $\xi_0 = (M - 1)/2$) and smoothly excising $y/M \in [0, \eta) \cup (1 - \eta, 1)$ bounds $|S_K|/N_K$ by $4\eta$ plus finitely many Tao-style majorants $U(\xi_0 + t)$ and $U(t)$ ($U(\xi) = \sum_{\text{fixed}} \prod |G_j| / N_K$).
- **Observed Exponential Decay (`COMPUTATIONAL_EVIDENCE`, `K = K*(L)`):**
  `L = 24 (K=16): U(ξ_0) = 9.5e-2, |Φ|/N = 7.0e-3`; `L = 48 (K=31): 5.4e-3, 7.2e-7`; `L = 96 (K=61): 9.7e-6, 4.8e-15`; `L = 128 (K=81): 6.1e-7, 2.0e-19` (rate `≈ 2^{-0.16 L}`), while the dyadic resonance remains `U(2^{L-2}) = 0.972`.
- **Two Core Lemmas + Load-Bearing Gaps:**
  - **Lemma S (`PROVED` modulo Ridout / `p`-adic Subspace):** No linear-size black triangle ($\|c_0 2^{-n}/3^J\| < \varepsilon$ of depth $\ge \delta K$) survives past $J_0(\delta, t)$ (observed $s_{\max} = 9.4, 13.4, 11.5, 13.2$ at $K = 32..253$).
  - **White-Wall Lemma (`PROVED` + `0/87` violations at `L = 120`):** The column immediately right of any maximal black segment has $\|v\| \ge 1/3 - \varepsilon/3$, forcing a cancelling exit.
  - **Gap Ledger (Wave 53 Target):** `G1` (Highest Risk — Exit Lemma under the uniform measure on admissible compositions `E_K`), `G2` (Medium — uniformity over `K ∈ [K*, K* + κ L]` and non-primitive `t`), `G3` (Open — quantitative/effective version via Evertse–Schlickewei or averaging to push `j(L) → ∞` / `p = 1 + η`).

---

## 4. Eight-Axiom Specification (`A1–A8`) of Any Global Collatz Proof Engine

Any future theorem `M` capable of proving `Collatz.Conjecture` must simultaneously satisfy:
- **`A1`:** Uses $n > 0$ and $d = +1$ jointly; breaks under $n \mapsto -n$ and under particle–hole duality (`L1, L5b, L7b, L8`).
- **`A2`:** Uses integer carries; false in $\mathbb{F}_2[t]$.
- **`A3`:** Pointwise along a single orbit; breaks under sparse bounded-offset edits (`N5`, Tests 36, 39).
- **`A4`:** Couples full-depth ternary digits, binary digits, and size without being a product-formula identity (`T_g`, `N2`).
- **`A5`:** Goes beyond second moments on $\mathbb{Z}/3^n\mathbb{Z}$ (Rényi-2 criticality, Test 38).
- **`A6`:** Is not a Rosetta equivalence; survives $K(x_{\min}) = O(1)$ (Test 35, `L4, L6`).
- **`A7`:** Supplies an effective exponential margin above $\delta_0$ per halving.
- **`A8`:** Specific to $q = 3, d = 1$; fails on $5n + 1$ and $3n + 5$.

(`CSR` is the first construction in 52 waves to satisfy **`A4` and `A5` simultaneously**, while failing `A1, A3, A7, A8`.)
