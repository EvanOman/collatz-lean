# Theory Track T21: Linear-in-`p` (`O(p / (log₃ p)²)`) `p`-Adic Baker, Wieferich Primes (`1093`, `3511`), & Unconditional `P⁺(2^S - 3^K) ≥ 4001` on Frozen `Collatz.iter`

**Lean module:** [`Collatz/Theory/SharpPadicBakerAndWieferich.lean`](../../Collatz/Theory/SharpPadicBakerAndWieferich.lean)  
**Verification & certificate script:** [`scripts/theory_t21.py`](../../scripts/theory_t21.py)  
**Namespace:** `Collatz.Theory.SharpPadicBakerAndWieferich`

---

## 1. Headline Results (23 Public Theorems, Zero `sorry`, Zero Warnings, Standard Axioms Only)

Theory T21 sharpens Theory T20's quadratic-in-$p$ (`O(p²)`) non-Archimedean Baker bound to true **linear-in-$p$** (`O(p / (log₃ p)²)`) Yu / Bugeaud–Laurent scaling, formalizes both known Wieferich primes (`1093` and `3511`) and the first Mirimanoff prime (`11`), generalizes Wave 22D's 2D `p`-adic Gauss lattice engine to handle Wieferich primes symmetrically, and raises the 100% unconditional largest-prime-factor floor on frozen `Collatz.iter` denominators by nearly $4\times$ — from $1013$ to **$P^+(2^S - 3^K) \ge 4001$** (strictly crossing both `1093` and `3511`, zero `RawFloor`, zero shards, standard axioms only).

### Pillar 1 — Linear-in-`p` (`O(p / (log₃ p)²)`) Non-Archimedean `p`-Adic Baker (Sections 1–2)

| Lean Theorem | Statement |
| :--- | :--- |
| `exists_reduced_rel_lattice_basis` | For every prime $p \ge 5$, builds a weighted 2D Gauss-reduced $\mathbb{Z}$-basis $(v_1, v_2)$ of $\Lambda_p = \{(r, s) \in \mathbb{Z}^2 : 2^r \equiv 3^s \pmod p\}$ (covolume $M \le p - 1$) under $Q(r, s) = 4 r^2 + 9 s^2$, proving $h_i = 2|r_i| + 3|s_i| \ge 3\lfloor \log_3 p\rfloor + 1$, $h_1 h_2 < 14 M \le 14(p - 1)$, and Cramer coordinates $|B_1|, |B_2| < 2\max(S, K)$ |
| `twoLog_rational_grid_minor` | Nonzero rectangular grid minor for rational principal units $u_1/w_1 \ne 1$, $u_2/w_2$ cleared column-wise to an integer matrix `ratClearedMatrix` |
| `padic_rational_grid_leibniz_upper` | Zero-loss pure-`ℕ` Leibniz upper bound via `Fin.rev` pairing $\prod_{j < L} u_i^j w_i^{L-1-j} = (u_i w_i)^{\binom{L}{2}}$ |
| `padic_rational_two_log_grid_contradiction` | Lifts T20's `padic_exp_poly_det_dvd` and `exists_common_base_mod_pow` to rational principal units $u_i/w_i \equiv 1 \pmod p$ via unit-inverse column scaling |
| `padic_baker_rational_units` | Parametric rational `p`-adic Baker theorem with sharpened symmetric small-exponent criterion $c_{R1} h_1 + c_{R2} h_2 + d \le d(\operatorname{valExp}(p, c_J c_L) + 1) t_0$ (eliminating skew blowup when $h_2 \gg h_1$) |
| `sharp_padic_baker_linear_in_p` | **Flagship Pillar 1 theorem:** for EVERY prime $p \ge 5$ and ALL $S, K \ge 1$, $v_p(2^S - 3^K) \le \bigl(\lfloor 753(p-1) / (\lfloor \log_3 p \rfloor)^2 \rfloor + 1\bigr) \cdot \max(\lfloor \log_p(\max(S, K))\rfloor + 2, 24)^2$ |
| `sharp_padic_baker_linear_in_p_real_log` | Clean `Real.log` form of `sharp_padic_baker_linear_in_p` for every prime $p \ge 5$ and all $S, K \ge 1$ |
| `sharp_padic_baker_beats_t20` | Proves `sharpPadicCoeff p < 192(p-2)(p-1) + 1` for EVERY $p \ge 7$, and certifies exact gains of **$> 10{,}000\times$ at $p = 1093$**, **$> 43{,}000\times$ at $p = 3511$**, and **$> 49{,}000\times$ at $p = 4001$** |
| `collatz_den_not_smooth_large_sharp` | Sharp `O(p / (log₃ p)²)` effective `P`-smoothness exclusion for ANY finite set $P$ of primes $\ge 5$ (shrinking the 548-prime cutoff by **$55{,}743\times$**: $2.75 \times 10^{11}$ vs T20's $1.53 \times 10^{16}$) |

### Pillar 2 — Wieferich Primes (`1093`, `3511`), Mirimanoff Prime (`11`), & Unified Wieferich-Safe Lattice Engine (Section 3)

| Lean Theorem | Statement |
| :--- | :--- |
| `wieferich_prime_1093` | `Nat.Prime 1093 ∧ 1093^2 ∣ (2^1092 - 1) ∧ ¬ (1093^3 ∣ (2^1092 - 1)) ∧ 1093 ∣ (3^1092 - 1) ∧ ¬ (1093^2 ∣ (3^1092 - 1))` |
| `wieferich_prime_3511` | `Nat.Prime 3511 ∧ 3511^2 ∣ (2^3510 - 1) ∧ ¬ (3511^3 ∣ (2^3510 - 1)) ∧ 3511 ∣ (3^3510 - 1) ∧ ¬ (3511^2 ∣ (3^3510 - 1))` |
| `mirimanoff_prime_11` | `Nat.Prime 11 ∧ 11^2 ∣ (3^10 - 1) ∧ ¬ (11^3 ∣ (3^10 - 1)) ∧ ¬ (11^2 ∣ (2^10 - 1))` |
| `wieferichSafeCert_excludes_prime_pow_dvd` | Unified symmetric soundness for `WieferichSafePrimeCert`: handles BOTH ordinary (`swapBase = false`, $S \equiv \alpha K \pmod{p^{e-1}}$) AND Wieferich (`swapBase = true`, $K \equiv \alpha S \pmod{p^{e-1}}$) primes via Wave 22D's `lattice_short_vector_lower_bound` |
| `pow9_lt_three_pow_from_32000` | Pure-`ℕ` induction proving $(32000 + m)^9 < 3^{96 + m}$ for all $m$, giving $3^{31904} < 2^S - 3^K$ for all $K \ge 32{,}000$ |
| `diophantine_largest_prime_of_sharp_suite` | Master pure-Diophantine engine uniting `collatz_den_not_smooth_large_sharp` ($S \ge S_0$) with the Wieferich-safe 2D Gauss lattice suite ($S < S_0$) and T13's Archimedean bound ($K \ge 32{,}000$) |

### Pillar 3 — Unconditional `P⁺(2^S - 3^K) ≥ 4001` Directly on Frozen `Collatz.iter` & Sign-Breaking Control (Sections 4–5)

| Lean Theorem | Statement |
| :--- | :--- |
| `diophantine_largest_prime_ge_4001_of_K_ge_32000` | Pure Diophantine all-$(K, S)$ theorem (NO upper bound on $S$): for EVERY $K \ge 32{,}000$ and $3^K < 2^S$, $\exists q$ prime, $4001 \le q \land q \mid (2^S - 3^K)$ |
| `diophantine_largest_prime_ge_3517_of_K_ge_32000` | Pure Diophantine corollary $P^+(2^S - 3^K) \ge 3517$ (crossing both `1093` and `3511`) |
| `diophantine_not_smooth_and_not_prime_pow_le_3989` | Excludes all $P$-smooth denominators over primes $< 4001$ and all powers $m^e$ ($m \le 4000$) for all $K \ge 32{,}000$, $3^K < 2^S$ |
| `collatz_cycle_den_largest_prime_ge_4001` | **Flagship unconditional frozen-`Collatz.iter` theorem:** every nontrivial cycle `IsNontrivialFrozenCycle n L` has a prime divisor $q \mid (2^S - 3^K)$ with **$q \ge 4001$** |
| `collatz_cycle_den_largest_prime_ge_3517` | Corollary $P^+(2^S - 3^K) \ge 3517$ directly on frozen `Collatz.iter` |
| `collatz_cycle_den_not_wieferich_prime_pow` | Unconditionally excludes $D = 1093^e$, $D = 3511^e$, $D = 11^e$, ALL $D = m^e$ ($m \le 4000$), ALL $3989$-smooth $D$, and ALL $p^e$ with $p \bmod 24 \notin \{5, 13, 23\}$ directly on frozen `Collatz.iter` |
| `collatz_bohm_sontacchi_largest_prime_ge_4001` | Universal Böhm–Sontacchi form for every odd $n > 1$ and $(2^S - 3^K) n = \operatorname{bohmNum} K d$ |
| `t21_sign_breaking_and_3n_minus_1_comparison` | Honest red-team comparison contrasting `3n + 1` ($P^+(D) \ge 4001 > 28 \cdot 139$) vs `3n - 1` (`iterMinus 18 17 = 17`, $3^7 - 2^{11} = 139 \mid 2363 = 17 \cdot 139$), while proving `sharp_padic_baker_linear_in_p` remains sign-symmetric on $|2^S - 3^K|$ |

---

## 2. Mathematical Highlights: Collapsing `O(p²)` to `O(p / (log₃ p)²)`

### 2.1 Why T20 Lost a Factor of `p · (log₃ p)²`
In Theory T20, raising both bases to the Fermat power $p - 1$ yielded integer principal units $\gamma_1 = 2^{p-1}$ and $\gamma_2 = 3^{p-1}$ of logarithmic height $O(p)$ each. In the 2D interpolation determinant, the product of heights $h(\gamma_1) \cdot h(\gamma_2)$ enters linearly into the parameter $J \cdot L$, producing an $O(p^2)$ upper bound `192 (p - 2)(p - 1) + 1`.

### 2.2 Weighted 2D Gauss Reduction on the Multiplicative-Relation Lattice $\Lambda_p$
Whenever $p \mid (2^S - 3^K)$, the exponent pair $(S, K)$ belongs to the 2D lattice
$$\Lambda_p := \{(r, s) \in \mathbb{Z}^2 : 2^r \equiv 3^s \pmod p\} = \ker\bigl(\mathbb{Z}^2 \to (\mathbb{Z}/p\mathbb{Z})^\times,\; (r, s) \mapsto 2^r 3^{-s}\bigr),$$
whose covolume is $M = |\langle 2, 3 \rangle| = g_2 d_3 \le p - 1$ (proved elementarily by `Nat.find` on $g_2 = \operatorname{ord}_p(2)$ and the minimal index $d_3$ of $3$ into $\langle 2 \rangle$, plus injectivity into `Units (ZMod p)`).

Minimizing $Q(v_1) + Q(v_2)$ over $\mathbb{Z}$-bases of $\Lambda_p$ for the weighted quadratic form $Q(r, s) = 4 r^2 + 9 s^2$ (matching $2^{3k} \le p^2$ and $3^{3k} \le p^3$ with $k = \lfloor \log_3 p \rfloor \ge 1$, $d = 3k$) gives $|2\langle v_1, v_2\rangle_Q| \le Q(v_1)$ and the weighted Lagrange identity
$$Q(v_1) Q(v_2) - \langle v_1, v_2\rangle_Q^2 = 36 M^2 \implies Q(v_1) Q(v_2) \le 48 M^2.$$
For the exact integer heights $h_i = 2|r_i| + 3|s_i|$, Cauchy–Schwarz gives $h_i^2 \le 2 Q(v_i)$, so
$$h_1 \cdot h_2 < 14 M \le 14(p - 1), \qquad\text{and}\qquad h_1, h_2 \ge d + 1 = 3\lfloor\log_3 p\rfloor + 1$$
(since $u_i = 2^{r_i^+} 3^{s_i^-}$ and $w_i = 2^{r_i^-} 3^{s_i^+}$ satisfy $u_i \ne w_i$ and $p \mid u_i - w_i$, forcing $u_i w_i > p$ and hence $(u_i w_i)^d > p^d$).
By Cramer's rule, $(S, K) = B_1 v_1 + B_2 v_2$ satisfies $|B_1|, |B_2| < 2\max(S, K)$ (zero $p$-dependence in the height of the new exponents!).

### 2.3 Zero-Loss Column Clearing for Rational Principal Units
To feed rational principal units $\beta_i = u_i / w_i \equiv 1 \pmod p$ into T20's integer engine `padic_exp_poly_det_dvd` without losing a factor of $2$ in the Leibniz height, we multiply each column $t = (r_t, s_t)$ of the rational interpolation minor by $(w_1^{r_t} w_2^{s_t})^{L-1}$, giving integer entries
$$M_{(i, j), t} = x_t^i \cdot u_1^{r_t j} w_1^{r_t (L - 1 - j)} \cdot u_2^{s_t j} w_2^{s_t (L - 1 - j)}.$$
Because `Fin.rev` pairs $j$ with $L - 1 - j$, the row-wise Leibniz product simplifies **identically** to
$$\prod_{j=0}^{L-1} \left(u_i^j w_i^{L - 1 - j}\right) = (u_i w_i)^{\binom{L}{2}} = \left(2^{|r_i|} 3^{|s_i|}\right)^{\binom{L}{2}}.$$
Setting $c_L = 3$, $q_b = 4$, $t_0 = 24$, $c_{R1} = \lfloor 21 h_2 / d \rfloor + 1$, $c_{R2} = \lfloor 21 h_1 / d \rfloor + 1$, and $c_J = \lfloor c_{R1} c_{R2} / 3 \rfloor$ yields
$$(c_J \cdot 3) \cdot 9 k^2 \le (22 h_2)(22 h_1) = 484 h_1 h_2 < 6776(p - 1) < 9 \cdot 753(p - 1),$$
proving `sharpPadicCoeff p = 753 * (p - 1) / (Nat.log 3 p)^2 + 1` for **every** prime $p \ge 5$.

---

## 3. Quantitative Gains Over T20 & 548-Prime Suite Summary

### 3.1 Per-Prime `p`-Adic Baker Constant Comparison (T20 vs T21)

| Prime $p$ | $\lfloor \log_3 p \rfloor$ | T20 Coeff `192(p-2)(p-1)+1` | T21 Coeff `sharpPadicCoeff p` | Improvement Factor |
| :---: | :---: | :---: | :---: | :---: |
| $5$ | $1$ | $2{,}305$ | $3{,}013$ | $0.8\times$ |
| $7$ | $1$ | $5{,}761$ | $4{,}519$ | **$1.3\times$** |
| $11$ (Mirimanoff) | $2$ | $17{,}281$ | $1{,}883$ | **$9.2\times$** |
| $13$ | $2$ | $25{,}345$ | $2{,}260$ | **$11.2\times$** |
| $23$ | $2$ | $88{,}705$ | $4{,}142$ | **$21.4\times$** |
| $139$ (`3n-1` den) | $4$ | $3{,}629{,}953$ | $6{,}495$ | **$558.9\times$** |
| $1009$ (Wave 22D max) | $6$ | $194{,}890{,}753$ | $21{,}085$ | **$9{,}243.1\times$** |
| **$1093$ (Wieferich #1)** | $6$ | $228{,}743{,}425$ | **$22{,}842$** | **$10{,}014.2\times$** |
| **$3511$ (Wieferich #2)** | $7$ | $2{,}364{,}785{,}281$ | **$53{,}940$** | **$43{,}841.0\times$** |
| $3989$ (T21 suite max) | $7$ | $3{,}052{,}829{,}953$ | $61{,}285$ | **$49{,}813.7\times$** |
| **$4001$ (new $P^+$ floor)** | $7$ | $3{,}071{,}232{,}001$ | **$61{,}470$** | **$49{,}963.1\times$** |

### 3.2 Wieferich & Mirimanoff Valuation Audit

| Prime $p$ | $v_p(2^{p-1} - 1)$ | $v_p(3^{p-1} - 1)$ | $\operatorname{ord}_p(2)$ | $\operatorname{ord}_p(3)$ | Lattice Mode |
| :---: | :---: | :---: | :---: | :---: | :---: |
| $11$ | $1$ | **$2$ (Mirimanoff)** | $10$ | $5$ | `swapBase = false` ($a = 2^m$ generator) |
| **$1093$** | **$2$ (Wieferich)** | $1$ | $364$ | $7$ | **`swapBase = true`** ($b = 3^{364}$ generator, $e = 9$) |
| **$3511$** | **$2$ (Wieferich)** | $1$ | $1755$ | $270$ | **`swapBase = true`** ($b = 3^{3510}$ generator, $e = 8$) |

### 3.3 548-Prime Smooth Cutoff & Exponent Budget (`5 ≤ p ≤ 3989`)

- **Prime set $P$:** all **548** odd primes $5 \le p \le 3989$ (next prime: **$4001$**).
- **`sharpSmoothWeight P`:** `268,161,936` (`L5 = 12`, `m₁ = 32`).
- **`sharpSmoothCutoff P`:** **`274,597,823,635`** (38 bits) — **$55{,}743.3\times$ smaller** than T20's `15,306,989,331,884,995`!
- **`B_sq = 2 * S₀²`:** `150,807,929,490,157,129,226,450` (77 bits).
- **Exponent budget:** `wCertExpSum = 31,465 ≤ 31,904` (closing all $K \ge 32{,}000$ in pure Diophantine form, with a **$6.0\times$ margin** below frozen `Collatz.iter`'s unconditional $K \ge 190{,}537$).
- **Max certificate bit widths:** `max(p^e) = 108 bits`, `max(alpha) = 95 bits` — verified in 8 single-file kernel `decide` chunks of 69 primes each (~1.5–2.1s per chunk, zero shards).

---

## 4. Verification & Resource Audit

- **Python audit (`python3 scripts/theory_t21.py`):** Passed all symbolic Pillar 1 checks, weighted Gauss reduction checks, Wieferich/Mirimanoff audits, truncated `p`-adic logarithm series cross-checks, and full 548-prime suite generation + verification in **0.221s** (`< 50 MiB` RAM).
- **Lean kernel build (`systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean Collatz/Theory/SharpPadicBakerAndWieferich.lean`):**
  - **Exit status:** `0` (zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).
  - **Wall time:** **1m 32.05s** (`88.85s` user + `3.31s` sys).
  - **Peak RSS:** **8,108,980 kB (7.73 GiB)** (of which `7.09 GiB` is the imported Wave 19G/Mathlib `.olean` mmap; only **`+0.64 GiB`** incremental memory for all 23 theorems and 548 prime certificates).
  - **Axiom audit (`#print axioms` on all 23 public theorems):** Every single theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.
