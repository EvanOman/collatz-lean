# Theory Track T19: Exact `p`-Adic Logarithm & Linear-Form Valuation Theory on `1 + p ℤ` (`p ≥ 5`) + Unconditional Classification of Square & Prime-Power Collatz Denominators

**Lean module:** [`Collatz/Theory/PadicLinearFormsAndPrimePowerDens.lean`](../../Collatz/Theory/PadicLinearFormsAndPrimePowerDens.lean)  
**Verification script:** [`scripts/theory_t19.py`](../../scripts/theory_t19.py)  
**Namespace:** `Collatz.Theory.PadicLinearFormsAndPrimePowerDens`

---

## 1. Headline Results (19 Public Theorems, Zero `sorry`, Zero Warnings, Standard Axioms Only)

### Pillar 1 — Exact `p`-Adic Logarithm & Linear-Form Valuation Theory on `1 + p ℤ` (Zero `ℚ_p` Bloat)

All results use pure exact `p`-local rational arithmetic (`ℤ_{(p)} ⊂ ℚ`, `IsPLocal p q := ¬ (p ∣ q.den)`) and exact integer reduction modulo `p^N` (`ratModPow`, `padicLogMod`) via `bezoutCoeffs` from `Collatz.Theory.ValuationsAndOrders`:

| Lean Theorem | Statement |
| :--- | :--- |
| `one_add_mul_powUnit` | `1 + p * powUnit p u k = (1 + p * u) ^ k` |
| `padic_log_isPLocal` | For every odd prime `p ≥ 3`, `padicLogTrunc p N u ∈ p · ℤ_{(p)}` |
| `padic_log_congr_modEq` | `p^N ∣ p(a - b) → log_p(1 + p a) ≡ log_p(1 + p b) (mod p^N)` (both `PLocalModEq` and `padicLogMod`) |
| `padic_log_mul_modEq` | Exact homomorphism mod `p^N`: `log_p((1 + p u)(1 + p v)) ≡ log_p(1 + p u) + log_p(1 + p v) (mod p^N)` |
| `padic_log_pow_modEq` | Exact power law mod `p^N`: `log_p((1 + p u)^k) ≡ k · log_p(1 + p u) (mod p^N)` |
| `padic_log_valuation_isometry` | For odd prime `p ≥ 3`, `N ≥ 1`, `u ≠ 0`: `v_p(padicLogTrunc p N u) = 1 + v_p(u)` (and `v_p(padicLogMod p N u) = 1 + v_p(u)` whenever `p^N ∤ p u`) |
| `padic_val_shifted_linear_form` | For prime `p ≥ 5`, `2^r = 1 + p u`, `3^s = 1 + p v`, `(1 + p w₀) 3^{b₀} ≡ 2^{a₀} (mod p^N)`, `N > v_p(2^{a₀+q₁ r} - 3^{b₀+q₂ s})`: `v_p(2^{a₀+q₁ r} - 3^{b₀+q₂ s}) = v_p(log_p(1 + p w₀) + q₁ log_p(2^r) - q₂ log_p(3^s))` |
| `padic_val_two_pow_sub_three_pow_linear_form` | Unshifted specialization (`a₀ = b₀ = w₀ = 0`): `v_p(2^{q₁ r} - 3^{q₂ s}) = v_p(q₁ log_p(2^r) - q₂ log_p(3^s))` |
| `padic_hensel_lift_criterion_shifted` | For `1 ≤ e ≤ N`: `p^e ∣ (2^{a₀+q₁ r} - 3^{b₀+q₂ s}) ↔ log_p(1 + p w₀) + q₁ log_p(2^r) ≡ q₂ log_p(3^s) (mod p^e)` |
| `padic_hensel_lift_criterion` | Unshifted Hensel-lift lattice equivalence: `p^e ∣ (2^{q₁ r} - 3^{q₂ s}) ↔ q₁ log_p(2^r) ≡ q₂ log_p(3^s) (mod p^e)` |
| `padic_hensel_nonwieferich_congruence` | Non-Wieferich reduction (`e₀ = v_p(2^r - 1) ≤ e < N`): divides out `p^{e₀}` to yield an invertible linear congruence on `q₁ mod p^{e - e₀}` (density `p^{-(e - e₀)}`) |
| `padic_hensel_concrete_witnesses` | Kernel-verified exact valuations on major Collatz convergents via Hensel lifting (milliseconds, zero big-integer exponentiation): `v_5(2^{24727} - 3^{15601}) = 2`, `v_5(2^{630138897} - 3^{397573379}) = 1`, `v_7(2^{149} - 3^{94}) = 3` |

### Pillar 2 — Unconditional Zero-Floor/Zero-Baker Classification of Square & Prime-Power Collatz Denominators

Directly anchored to frozen `Collatz.iter` via `bohm_sontacchi_equivalence` and `catalan_two_pow_sub_three_pow_eq_one` from `Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi`:

| Lean Theorem | Statement |
| :--- | :--- |
| `collatz_den_mod_eight_classes` | For all `S ≥ 3` with `3^K < 2^S`: `(2^S - 3^K) % 8 = 5` (odd `K`) or `7` (even `K`) |
| `collatz_den_never_perfect_square` | For all `K, S ≥ 1` with `3^K < 2^S`: `2^S - 3^K = m^2 ↔ (K = 1 ∧ S = 2 ∧ m = 1)` |
| `collatz_den_prime_pow_classification_mod_24` | For every prime `p` and `K, S, e ≥ 1` with `3^K < 2^S` and `2^S - 3^K = p^e`: `e` is odd, `p ∉ {2, 3}`, `p % 8 ∉ {1, 3}`, and `p % 24 = 7 → (K, S, p, e) = (2, 4, 7, 1)` |
| `no_nontrivial_cycle_den_seven` | Exhaustive check of all 6 pairs `0 ≤ d₀ < d₁ < 4` at `(K, S) = (2, 4)` (`D = 7`): for odd `n`, `7 * n = bohmNum 2 d ↔ (n = 1 ∧ d₀ = 0 ∧ d₁ = 2)` (zero nontrivial cycles) |
| `no_nontrivial_cycle_square_or_five_eighths_prime_pow_den` | In every nontrivial odd Böhm–Sontacchi cycle (`n > 1`), `2^S - 3^K` is never `m^2`, never `p^e` with even `e`, and never `p^e` for `p ∈ {2, 3}` or any prime with `p % 24 ∈ {1, 7, 11, 17, 19}` |
| `collatz_iter_nontrivial_cycle_den_restrictions` | Direct bridge on frozen `Collatz.iter`: every nontrivial odd periodic point (`n > 1`, `∃ t ≥ 1, Collatz.iter t n = n`) admits a Böhm–Sontacchi equation obeying all square and `5/8` prime-power exclusions |
| `surviving_mod_24_boundary_witnesses` | Sharpness certification on all 3 surviving prime classes `{5, 13, 23} mod 24`: `2^3 - 3^1 = 5`, `2^7 - 3^1 = 5^3`, `2^4 - 3^1 = 13`, `2^8 - 3^5 = 13`, `2^5 - 3^2 = 23`, together with primitive compressed `3n + d` cycles for `d ∈ {5, 125, 13, 23}` |

---

## 2. Mathematical Highlights

### 2.1 Zero-Power-Series Homomorphism Proof via Closed-Form Binomial Identity

Define the truncated logarithm of degree $M = 2N$:
$$P_M(T) = \sum_{j=0}^{M-1} \frac{(-1)^j}{j+1} T^{j+1} \in \mathbb{Q}.$$
Instead of importing formal power series or $\mathbb{Q}_p$, we prove the exact rational identity (`log_trunc_add_law_identity`) by elementary binomial expansion and Pascal's recurrence (`log_trunc_coeff_identity`):
$$P_M(X + Y + XY) - P_M(X) - P_M(Y) = \sum_{k=0}^{M-1} \frac{X^{k+1}}{k+1} \sum_{i=0}^{k} (-1)^{k + 1 + M - i} \binom{M}{i} Y^{M-i} (1 + Y)^i.$$
Substituting $X = p u$, $Y = p v$ for an odd prime $p \ge 3$:
- Every summand carries $p^{(k+1) + (M-i)}$ with $i \le k$, hence exponent $\ge M + 1 = 2N + 1$.
- For $p \ge 3$ and $j \ge 1$, $p^{v_p(j)} \ge 3^{v_p(j)} \ge 2 v_p(j) + 1$, so $2 v_p(k+1) + 1 \le k + 1 \le M$, giving $v_p(k+1) \le N$ and thus $(k+1) + (M-i) - v_p(k+1) \ge N + 1 > N$.
- Therefore every term lies in $p^N \cdot \mathbb{Z}_{(p)}$, proving `padic_log_mul_modEq` unconditionally in pure rational arithmetic.

Similarly, for $j \ge 2$ and $p \ge 3$, $j - v_p(j) \ge 2$, so every tail term $(j \ge 2)$ of `padicLogTrunc p N u` has $p$-adic valuation $\ge (1 + v_p(u)) + 1$, giving `padic_log_valuation_isometry` immediately by the ultrametric strict-minimum law.

### 2.2 Exact Residue-Class Density Mod 24 (`5 / 8 = 62.5%` Unconditionally Excluded)

Among the $\varphi(24) = 8$ coprime residue classes $\{1, 5, 7, 11, 13, 17, 19, 23\} \pmod{24}$:
- **Excluded (5 of 8 = `62.5%` Dirichlet density, plus $p = 2, 3$):**
  - $p \equiv 1, 17 \pmod{24}$ ($p \equiv 1 \pmod 8$): impossible since $2^S - 3^K \equiv 5, 7 \pmod 8$ for $S \ge 3$ and $e$ is odd.
  - $p \equiv 11, 19 \pmod{24}$ ($p \equiv 3 \pmod 8$): impossible for the same reason.
  - $p \equiv 7 \pmod{24}$ ($p \equiv 7 \pmod 8$ and $p \equiv 1 \pmod 3$): forces both $K = 2m$ and $S = 2n$ even, so $(2^n - 3^m)(2^n + 3^m) = p^e$ with $\gcd = 1$, forcing $2^n - 3^m = 1$, which by `catalan_two_pow_sub_three_pow_eq_one` uniquely forces $(K, S, p, e) = (2, 4, 7, 1)$. Exhaustive verification of all 6 pairs at $(2, 4)$ shows $7 \cdot n = \text{bohmNum}(2, d)$ has only the trivial odd solution $n = 1$ ($d = (0, 2)$).
- **Surviving (3 of 8 = `37.5%` Dirichlet density, odd exponent $e$ only):**
  - $p \equiv 5, 13, 23 \pmod{24}$ — all three are sharp, realized by $2^3 - 3^1 = 5$, $2^7 - 3^1 = 5^3$, $2^4 - 3^1 = 13$, $2^8 - 3^5 = 13$, and $2^5 - 3^2 = 23$.

### 2.3 Concrete Convergent Audit (Verified Both in Python and Lean Kernel)

| Prime $p$ | $(S, K)$ | $(r, s)$ | $(a_0, b_0)$ | $(q_1, q_2)$ | Exact $v_p(2^S - 3^K)$ | Linear-Form Residue |
| :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| $5$ | $(24727, 15601)$ | $(4, 4)$ | $(3, 1)$ | $(6181, 3900)$ | **$2$** | $35 + 6181 \cdot 90 - 3900 \cdot 5 \equiv 75 \pmod{125}$ |
| $5$ | $(630138897, 397573379)$ | $(4, 4)$ | $(1, 3)$ | $(157534724, 99393344)$ | **$1$** | $0 + 157534724 \cdot 15 - 99393344 \cdot 5 \equiv 15 \pmod{25}$ |
| $7$ | $(149, 94)$ | $(3, 6)$ | $(2, 4)$ | $(49, 15)$ | **$3$** | $777 + 49 \cdot 497 - 15 \cdot 532 \equiv 343 \pmod{2401}$ |

---

## 3. Verification & Resource Audit

- **Python verification (`timeout 30 python3 scripts/theory_t19.py`):** Passed all assertions in **0.388s** (`< 100 MiB` RAM), including exact binomial identity checks ($M = 1 \dots 7$), 1,550 logarithm axiom checks, 486 unshifted linear-form/Hensel checks, 8 convergent witnesses, exhaustive scan of $2^S - 3^K$ for $1 \le S \le 50, 1 \le K \le 32$ (72 prime-power hits $< 10^{12}$, unique square $(1, 2, 1)$), and exhaustive $D = 7$ word check.
- **Lean kernel verification (`systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean Collatz/Theory/PadicLinearFormsAndPrimePowerDens.lean`):**
  - **Exit status:** `0` (zero errors, zero warnings).
  - **Wall time:** **20.63s** (`19.13s` user + `1.57s` sys).
  - **Peak RSS:** **2,196,412 kB** (**2.09 GiB**, well under 6 GiB target and 12 GiB cgroup cap).
  - **Axiom audit (`#print axioms` on all 19 public theorems):** Strictly subsets of `[propext, Classical.choice, Quot.sound]`; zero `sorryAx`, zero `native_decide`, zero custom axioms.
