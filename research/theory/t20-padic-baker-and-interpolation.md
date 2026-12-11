# Theory Track T20: Non-Archimedean `p`-Adic Baker & Interpolation Determinant

**Lean module:** [`Collatz/Theory/PadicBakerAndInterpolation.lean`](../../Collatz/Theory/PadicBakerAndInterpolation.lean)  
**Verification script:** [`scripts/theory_t20.py`](../../scripts/theory_t20.py)  
**Namespace:** `Collatz.Theory.PadicBakerAndInterpolation`

---

## 1. Headline Results (23 Public Theorems, Zero `sorry`, Zero Warnings, Standard Axioms Only)

All theorems are completely unconditional, built from scratch over exact `ℤ` and `p`-local rational arithmetic (`ℤ_{(p)} ⊂ ℚ`, zero `ℚ_p` completion bloat, zero floating-point arithmetic, zero unproved Baker/Yu axioms), reusing T1 (`ValuationsAndOrders`), T10 (`InterpolationDeterminantTwoLogs`), T13 (`EffectiveLinearFormsAndPade`), and T19 (`PadicLinearFormsAndPrimePowerDens`).

### Pillar 1 — Pure Algebraic `p`-Adic Interpolation Determinant Engine (Sections 1–3)

| Lean Theorem | Statement |
| :--- | :--- |
| `det_pLocalDvd` | Row-wise `PLocalDvd p (e i) (A i j)` on `A : Matrix (Fin N) (Fin N) ℚ` implies `PLocalDvd p (∑ i, e i) A.det` |
| `mul_padicVal_factorial_le` | Elementary proof of Legendre's bound `(p - 1) * padicVal p k.factorial ≤ k` for every prime `p` |
| `one_add_mul_pow_prime_pow_dvd` | Principal-unit exponent order: `(p : ℤ)^V ∣ (1 + p * u)^(p^(V - 1)) - 1` (`V ≥ 1`) |
| `exists_common_base_mod_pow` | If `γ₁ ≡ γ₂ ≡ 1 (mod p)`, `Nat.Coprime b₁ b₂`, and `p^V ∣ γ₁^{b₁} - γ₂^{b₂}`, then `∃ u : ℤ, ∀ r s, p^V ∣ γ₁^r γ₂^s - (1 + p u)^{r b₂ + s b₁}` |
| `padic_exp_poly_det_dvd` | **Core non-Archimedean interpolation determinant:** if `M_{i,c} ≡ x_c^{d_i} (1 + p u_i)^{x_c} (mod p^V)` with `d_i < N` and `valExp p N ≤ V`, then `p^{valExp p (N.choose 2 - ∑ d_i)} ∣ M.det` |
| `twoLog_rect_grid_minor` | Rectangular two-block zero estimate on `Fin R1 × Fin R2` for arbitrary integer bases `γ₁ ≥ 2, γ₂ ≥ 1` (via T10's `gridInterpolation_independent`) |
| `padic_grid_leibniz_upper` | Pure-`ℕ` Leibniz upper bound on `M.det.natAbs` for the rectangular minor |
| `padic_two_log_grid_contradiction` | Pure-`ℕ` determinant budget inequality forces `¬ (p^{valExp p (J * L)} ∣ γ₁^{b₁} - γ₂^{b₂})` |

### Pillar 2 — Unconditional `O((log B)^2)` Effective `p`-Adic Linear Forms in Two Logarithms (Section 4)

| Lean Theorem | Statement |
| :--- | :--- |
| `padic_baker_of_admissible_profile` | Reusable parametric engine for principal units `γ₁, γ₂ ≥ 2`, handling both primitive and non-primitive `(b₁, b₂)` via T1's `lte_odd_prime_sub_int` and all heights `B ≥ 1` |
| `padic_baker_principal_units_general` | For every prime `p ≥ 5`, every principal units `γ₁, γ₂ ≥ 2` with `γ₁, γ₂ ≤ p^H`, and all `b₁, b₂ ≥ 1`: `v_p(γ₁^{b₁} - γ₂^{b₂}) ≤ (valExp p (576 H^2) + 1) · max(Nat.log p (max b₁ b₂) + 1, 8 Nat.log p H + 36)^2` |
| `padic_baker_general_bases` | Arbitrary integer bases `α₁, α₂ ≥ 2` coprime to any prime `p ≥ 5` (via Fermat's Little Theorem `α_i^{p-1} ≡ 1 (mod p)`) |
| `padic_baker_two_three_all_primes` | **Universal all-primes bound:** for EVERY prime `p ≥ 5` and ALL `S, K ≥ 1`, `padicValInt p (2^S - 3^K) ≤ (192 (p - 2)(p - 1) + 1) · max(Nat.log p (max S K) + 1, 24)^2` |
| `padic_baker_two_three_real_log` | Clean `Real.log` form for EVERY prime `p ≥ 5` and ALL `S, K ≥ 1`: `v_p(2^S - 3^K) ≤ 193 (p - 1)^2 · max(Real.log (max S K) / Real.log p + 1, 24)^2` |
| `padic_baker_two_three_specialized_primes` | Tight order-aware bounds for `p ∈ {5, 7, 11, 13, 17, 19, 23}` (see table below) |
| `padic_baker_beats_trivial_bound` | Explicit numeric crossovers proving `p^(T20_bound) < 3^K` (strictly beating the trivial linear valuation bound) for all 7 primes `p ∈ {5, 7, 11, 13, 17, 19, 23}` |

### Pillar 3 — Unconditional Collatz Prime-Power Exclusion, `P`-Smooth Finiteness, `Collatz.iter` Bridge, & Honest Wall (Section 5)

| Lean Theorem | Statement |
| :--- | :--- |
| `collatz_den_archimedean_lower_bound` | From T13: `3^K ≤ K^9 (2^S - 3^K)` (`K ≥ 2, 3^K < 2^S`), unified `3^S ≤ S^{18} (2^S - 3^K)^2` (`S ≥ 4, K ≥ 1, 3^K < 2^S`), and `3 K < 2 S` |
| `collatz_den_not_prime_pow_specialized` | Unconditional `2^S - 3^K ≠ p^e` for all 7 primes `p ∈ {5, 7, 11, 13, 17, 19, 23}` — conquering ALL THREE stubborn T19 classes `{5, 13, 23} mod 24` above explicit concrete heights |
| `collatz_den_not_smooth_large` | **Effective `P`-smooth finiteness:** for ANY finite set `P` of primes `≥ 5`, `2^S - 3^K` is never `P`-smooth for `S ≥ smoothCutoff P` |
| `collatz_den_not_prime_pow_large_all_primes` | Unconditional `2^S - 3^K ≠ p^e` for EVERY prime `p ≥ 5` when `S ≥ smoothCutoff {p}` |
| `collatz_den_not_smooth_concrete_sets` | Concrete `P`-smoothness exclusions for `{5, 7}`, `{5, 13, 23}`, `{5, 7, 11, 13}`, and `{5, 7, 11, 13, 17, 19, 23}` |
| `collatz_iter_nontrivial_cycle_padic_and_smooth_exclusions` | Direct bridge on frozen `Collatz.iter` combining T19's mod-24 classification with T20's `p`-adic valuation, prime-power, and `P`-smooth exclusions |
| `t20_sign_blindness_control` | **Honest red-team control:** exact symmetry `v_p(3^K - 2^S) = v_p(2^S - 3^K)` plus nontrivial `3n - 1` cycle witnesses `n = 5` (period 5) and `n = 17` (period 18, `3^7 - 2^{11} = 139` prime) |
| `t20_wall_unbounded_prime_factor_growth` | Proves `2^S - 3^K` must have a prime factor `q > B` for `S ≥ smoothCutoff P_B`, while characterizing the honest `t20_wall` |

---

## 2. Mathematical Highlights

### 2.1 Why Pure Integer Binomial Expansion Avoids `ℚ_p` Completely

Suppose $p \ge 3$ is prime, $\gamma_1 \equiv \gamma_2 \equiv 1 \pmod p$, $\gcd(b_1, b_2) = 1$, and $p^V \mid (\gamma_1^{b_1} - \gamma_2^{b_2})$. Because $(1 + p\mathbb{Z}) / (1 + p^V\mathbb{Z})$ has exponent $p^{V-1}$ (`one_add_mul_pow_prime_pow_dvd`) and at least one of $b_1, b_2$ is coprime to $p$, inverting that exponent modulo $p^{V-1}$ produces a single integer $u_0$ such that
$$\gamma_1^r \gamma_2^s \equiv (1 + p u_0)^{r b_2 + s b_1} \pmod{p^V} \qquad (\forall r, s \in \mathbb{N}).$$
On an $N \times N$ rectangular grid minor ($N = J L$) with rows $(d_i, j_i) \in \{0,\dots,J-1\} \times \{0,\dots,L-1\}$ and columns $(r_c, s_c)$ giving $x_c = r_c b_2 + s_c b_1$, each entry satisfies
$$M_{i, c} = x_c^{d_i} (\gamma_1^{r_c} \gamma_2^{s_c})^{j_i} \equiv x_c^{d_i} (1 + p u_i)^{x_c} \pmod{p^V}, \qquad 1 + p u_i = (1 + p u_0)^{j_i}.$$
Truncating the exact integer binomial expansion $(1 + p u_i)^{x_c} = \sum_{k=0}^{x_c} \binom{x_c}{k} (p u_i)^k$ at $k < N - d_i$:
- The tail $k \ge N - d_i$ is an integer sum divisible by $p^{N - d_i}$ (hence by $p^{\operatorname{valExp}(p, N - d_i)}$).
- For $k < N - d_i$, $x_c^{d_i} \binom{x_c}{k} = \frac{1}{k!} \sum_{m=0}^{N-1} \operatorname{coeff}_m(X^{d_i} \cdot \operatorname{fallingPoly}_k)\, x_c^m$, where every nonzero term has $m \ge d_i$ and $k \ge m - d_i$.
- By Legendre's bound $(p - 1) v_p(k!) \le k$, every coefficient of $x_c^m$ lies in $p^{\operatorname{valExp}(p, m - d_i)} \mathbb{Z}_{(p)}$ where $\operatorname{valExp}(p, r) = \lceil \frac{p-2}{p-1} r \rceil$.
- In the multilinear row expansion of $\det(M)$ over modes $\mu : \operatorname{Fin} N \to \operatorname{Fin}(N + 1)$, any assignment with $\mu(i) < d_i$ or with a repeated mode $< N$ has vanishing determinant; every surviving assignment satisfies $\sum_i \mu(i) \ge \binom{N}{2}$, forcing
  $$p^{\operatorname{valExp}\!\left(p,\; \binom{N}{2} - \sum_i d_i\right)} \;\Big|\; \det(M)$$
  whenever $V \ge \operatorname{valExp}(p, N)$.

Comparing this lower bound $p^{E_{\min}} \le |\det M|$ with the pure-`ℕ` Leibniz upper bound (`padic_grid_leibniz_upper`) yields a completely discrete contradiction with zero real analysis or `ℚ_p` completions.

---

## 3. Exact Constants, Crossovers, and Exclusion Thresholds

### 3.1 Specialized Order-Aware Primes (`p ∈ {5, 7, 11, 13, 17, 19, 23}`)

Each prime uses exact multiplicative orders $(g_1, g_2) = (\operatorname{ord}_p(2), \operatorname{ord}_p(3))$, tight rational height bounds $(2^{g_1})^d \le p^{h_1}$, $(3^{g_2})^d \le p^{h_2}$, and rectangular box $(R_1, R_2) = (c_{R1} T, c_{R2} T)$ with $L = 3 T$, $J = c_J T$, $T = \max(\operatorname{Nat.log} p (\max S K) + 2, t_0)$:

| Prime $p$ | $p \bmod 24$ | $(g_1, g_2)$ | $(h_1, h_2)/d$ | Bound $v_p(2^S - 3^K) \le c_V T^2$ | Trivial Crossover & $K_0(p)$ ($S \le 2K$) | Unconditional $S_0(p)$ (all $S, K$) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **$5$** | **5** (stubborn T19) | $(4, 4)$ | $(7, 11)/4$ | $1455 \cdot \max(\lfloor \log_5 M \rfloor + 2, 20)^2$ | **$873{,}370$** | **$1{,}746{,}739$** |
| $7$ | 7 | $(3, 6)$ | $(11, 34)/10$ | $806 \cdot \max(\lfloor \log_7 M \rfloor + 2, 16)^2$ | $367{,}117$ | $734{,}234$ |
| $11$ | 11 | $(10, 5)$ | $(29, 23)/10$ | $1152 \cdot \max(\lfloor \log_{11} M \rfloor + 2, 12)^2$ | $365{,}287$ | $730{,}574$ |
| **$13$** | **13** (stubborn T19) | $(12, 3)$ | $(33, 13)/10$ | $755 \cdot \max(\lfloor \log_{13} M \rfloor + 2, 12)^2$ | **$257{,}308$** | **$514{,}616$** |
| $17$ | 17 | $(8, 16)$ | $(8, 25)/4$ | $1934 \cdot \max(\lfloor \log_{17} M \rfloor + 2, 12)^2$ | $724{,}423$ | $1{,}448{,}846$ |
| $19$ | 19 | $(18, 18)$ | $(17, 27)/4$ | $4351 \cdot \max(\lfloor \log_{19} M \rfloor + 2, 12)^2$ | $1{,}692{,}002$ | $3{,}384{,}004$ |
| **$23$** | **23** (stubborn T19) | $(11, 11)$ | $(20, 31)/8$ | $1430 \cdot \max(\lfloor \log_{23} M \rfloor + 2, 12)^2$ | **$588{,}676$** | **$1{,}177{,}352$** |

### 3.2 Concrete Effective `P`-Smooth Denominator Exclusions (`collatz_den_not_smooth_concrete_sets`)

For all $S, K \ge 1$ with $3^K < 2^S$:

| Smooth Prime Set $P$ | Excluded for all $S \ge S_0(P)$ | Implied $K$-Cutoff (via $3K < 2S$) |
| :--- | :---: | :---: |
| $\{5, 7\}$ | $S \ge 2{,}907{,}379$ | $K \ge 1{,}938{,}253$ |
| **$\{5, 13, 23\}$ (all three stubborn T19 classes)** | **$S \ge 6{,}513{,}939$** | **$K \ge 4{,}342{,}627$** |
| $\{5, 7, 11, 13\}$ | $S \ge 6{,}384{,}499$ | $K \ge 4{,}256{,}333$ |
| $\{5, 7, 11, 13, 17, 19, 23\}$ (all odd primes $\le 23$) | $S \ge 23{,}122{,}979$ | $K \ge 15{,}415{,}320$ |

---

## 4. Honest Red-Team Control Check & `t20_wall`

1. **Sign-Blindness (`t20_sign_blindness_control`):** Every bound in T20 applies verbatim to $|3^K - 2^S|$ because `padicValInt p (3^K - 2^S) = padicValInt p (2^S - 3^K)`. Yet the `3n - 1` map has explicit nontrivial cycles — including `n = 5` (period `5`, `3^2 - 2^3 = 1`) and `n = 17` (period `18`, `K = 7, S = 11`, prime denominator `3^7 - 2^{11} = 139`). Thus `p`-adic linear forms in two logarithms cannot distinguish `3n + 1` from `3n - 1`.
2. **Exact Scope & Wall (`t20_wall_unbounded_prime_factor_growth`):** Combining T20 with T13's Archimedean lower bound proves that the largest prime factor $P^+(2^S - 3^K)$ grows unboundedly with $S$ (ruling out any bounded-prime-support denominator $D = \prod_{p \in P} p^{e_p}$ above an effective cutoff `smoothCutoff P`). However, T20 bounds each valuation $v_p(2^S - 3^K)$ *individually* at a fixed prime $p$: it cannot exclude composite denominators that factor into many distinct large primes $p > B$ (or single large primes like $139$ in `3n - 1`).

---

## 5. Verification & Resource Audit

- **Python verification (`python3 scripts/theory_t20.py`):** Passed all checks in **0.015s** (`< 50 MiB` RAM), including Legendre/valExp inequalities, 4 concrete $6 \times 6$ integer determinant divisibility tests (covering both $p \nmid b_2$ and $p \mid b_2$), universal all-primes and general principal-unit profiles, all 7 specialized prime profiles, pure-`ℕ` exclusion thresholds, and `3n - 1` cycle controls.
- **Lean kernel verification (`systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 /usr/bin/time -v lake env lean Collatz/Theory/PadicBakerAndInterpolation.lean`):**
  - **Exit status:** `0` (zero errors, zero warnings).
  - **Wall time:** **1m 17.41s** (`74.70s` user + `2.81s` sys).
  - **Peak RSS:** **7,115,068 kB (6.79 GiB)** (of which ~6.43 GiB is the shared T13/Mathlib import; well below the 12 GiB cgroup cap).
  - **Axiom audit (`#print axioms` on all 23 public theorems):** Every single theorem depends strictly on `[propext, Classical.choice, Quot.sound]`; zero `sorryAx`, zero `native_decide`, zero custom axioms.
