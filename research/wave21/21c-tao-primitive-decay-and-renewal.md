# Wave 21C — Exact Cube-Root-of-Unity Fiber-Folding on Tao Eq. (6.1), Strict Level Contraction (`≤ 1/31` for All `m ≥ 4`), Finite Fourier/TV Discrepancy & Two-Stage `3`-Adic Log-Density Pooling Bridge

**Target:** Open PR Target #4 in [`docs/STATUS.md`](../../docs/STATUS.md) — advancing Tao (2022) pointwise `3`-adic Fourier decay on primitive frequencies `3 ∤ ξ` and connecting exact Syracuse `3`-adic pushforward multiplicity (`syr_pushforward_exact_multiplicity`) to logarithmic-density transfer beyond Korec's `log₂(3)/2` cylinder-entropy wall.

**Owned Deliverables:**
- Lean 4 module: [`Collatz/Wave21/TaoPrimitiveDecayAndRenewal.lean`](../../Collatz/Wave21/TaoPrimitiveDecayAndRenewal.lean) (**7 public theorems**, zero `sorry` / `admit` / `native_decide` / custom `axiom`, zero warnings)
- Python verification script: [`scripts/wave21_21c.py`](../../scripts/wave21_21c.py) (`< 1s` wall time, exact `int` / `Fraction` arithmetic)

---

## 1. Pillar 1 — Exact Cube-Root-of-Unity Fiber-Folding, Strict Level Contraction & `≤ 1/31` Primitive Bound for All `m ≥ 4`

### 1.1 Exact LTE Lift & Triple Fiber-Folding on Tao (2022) Eq. (6.1)
Let $L_m = \mathrm{ord}_{3^m}(2) = 2 \cdot 3^{m-1}$ ($m \ge 1$), so $L_{m+1} = 3 L_m$.
1. **`two_pow_ord3_lte_lift`:** By induction on $m \ge 1$ via the binomial cube expansion $(1 + (1 + 3q)3^m)^3$, we prove the **exact constant-$1$ Lifting-the-Exponent identity**:
   $$2^{L_m} \equiv 1 + 3^m \pmod{3^{m+1}}, \qquad 2^{-L_m} \equiv 1 + 2 \cdot 3^m \pmod{3^{m+1}} \qquad (\forall m \ge 1).$$
   Consequently, for every $a \in \{1, \dots, L_m\}$ and $j \in \{0, 1, 2\}$:
   - $\mathrm{inv2}(m+1, a + j L_m) \equiv \mathrm{inv2}(m, a) \pmod{3^m}$ (**independent of $j$**), so $\widehat{\mu}_m(2^{-(a + j L_m)}\xi) = \widehat{\mu}_m(2^{-a}\xi)$ factors completely out of the triple sum;
   - $\mathrm{inv2}(m+1, a + j L_m)\xi \equiv \mathrm{inv2}(m+1, a)\xi + j \cdot (2\,\mathrm{inv2}(m+1, a)\xi) \cdot 3^m \pmod{3^{m+1}}$, multiplying the phase $e_{3^{m+1}}(2^{-a}\xi)$ by the three cube roots of unity $\{1, \omega_a, \omega_a^2\}$ with $\omega_a = e_3(2\,\mathrm{inv2}(m+1, a)\xi)$ whenever $3 \nmid \xi$.
2. **`tao_fourier_triple_fiber_fold`:** Grouping $\{a, a + L_m, a + 2 L_m\}$ in Tao Eq. (6.1) produces the exact algebraic factor
   $$F_m(\omega_a) := 2^{2 L_m} + 2^{L_m} \omega_a + \omega_a^2$$
   with **exact squared modulus** for any primitive cube root $\omega_a$ ($\omega_a^2 + \omega_a + 1 = 0$):
   $$|F_m(\omega_a)|^2 = \left(2^{2 L_m} + 2^{L_m} + 1\right)\left(2^{L_m} - 1\right)^2, \qquad \gamma_m^2 := \frac{(2^{L_m} - 1)^2}{2^{2 L_m} + 2^{L_m} + 1} = 1 - \frac{3 \cdot 2^{L_m}}{2^{2 L_m} + 2^{L_m} + 1} < 1.$$
   This yields the exact fiber-folded triangle inequality for all $m \ge 1$ and $3 \nmid \xi$:
   $$|\widehat{\mu}_{m+1}(\xi)| \le \sqrt{\gamma_m^2} \cdot \frac{1}{2^{L_m} - 1} \sum_{a = 1}^{L_m} 2^{L_m - a} |\widehat{\mu}_m(2^{-a}\xi)|.$$
3. **`tao_fourier_strict_level_contraction`:** Any uniform primitive bound $B$ at level $m$ contracts **strictly** to $\sqrt{\gamma_m^2} \cdot B < B$ (and $B^2 \mapsto \gamma_m^2 B^2$) at level $m + 1$. At $m = 1$ ($L_1 = 2$), $\gamma_1^2 = 9/21 = 3/7$, immediately recovering Wave 20D's $m = 2$ bound $\frac{3}{7} \cdot \frac{1}{3} = \frac{1}{7}$ in one purely algebraic step without trigonometry.

### 1.2 Purely Algebraic `m = 4` (`mod 81`) Certificate (`≤ 1/31` for ALL `m ≥ 4`)
At $m = 4$ ($\bmod\; 81$), the exact maximum primitive squared modulus is $|\widehat{\mu}_4(65)|^2 = |\widehat{\mu}_4(16)|^2 \approx 0.03132860 < 1/31 \approx 0.03225806$.
- **`tao_fourier_m4_strict_primitive_drop`:** Rather than materializing `taoMu 4` (with $2^{54}-1$ denominators across $81 \times 54$ pullbacks), we apply our exact fiber-folded recursion at $m = 3 \to 4$ (`L_3 = 18` terms!), where $|F_3(\omega_a)/(2^{36}+2^{18}+1) - 1| \le 10^{-5}$.
- Using three purely algebraic steps of $\cos(3\theta) = 4\cos^3\theta - 3\cos\theta$ ($\pi/3 \to \pi/9 \to \pi/27 \to \pi/81$, zero $\pi$ approximations, zero calculus), we certify a $10^6$-scaled table `z81Half` (41 entries, error $\le 24 \times 10^{-5}$) and rounded `f3Half` table (14 entries, error $\le 25 \times 10^{-5}$), then verify all 27 primitive conjugate-pair representatives $\xi \in \{1, \dots, 40\}$ ($3 \nmid \xi$) via kernel `decide` (`approx4_prim_bound_aux`, 1.80s) to bound $|\widehat{\mu}_4(\xi)| \le 1795/10000$, hence
  $$\forall m \ge 4,\;\forall \xi,\; 3 \nmid \xi \implies |\widehat{\mu}_m(\xi)|^2 \le \frac{1}{31} \quad \text{and} \quad |\widehat{\mu}_m(\xi)| \le \frac{1}{\sqrt{31}},$$
  cutting Wave 20D's $1/15$ bound by more than $2\times$ uniformly for all $m \ge 4$.

| Level $m$ | Modulus $3^m$ | Exact $\max_{3 \nmid \xi} |\widehat{\mu}_m(\xi)|^2$ | Kernel-Certified Uniform Primitive Ceiling ($\forall k \ge m$) | Source |
|---:|---:|---:|---:|---|
| 1 | 3 | $1/3 \approx 0.333333$ | $1/3$ (sharp) | Wave 20A/20D |
| 2 | 9 | $0.141918$ | $1/7 \approx 0.142857$ (also instant from $\gamma_1^2 \cdot \frac{1}{3}$) | Wave 20D / 21C |
| 3 | 27 | $0.064236$ | $1/15 \approx 0.066667$ | Wave 20D |
| **4** | **81** | **$0.031329$** | **$1/31 \approx 0.032258$** | **Wave 21C** |

### 1.3 Exact Finite Plancherel, `L^1`/`L^2` Discrepancy & Total-Variation Bound
- **`tao_mu_total_variation_and_l1_fourier_bound`:** Proves exact Plancherel and Parseval on $\mathbb{Z}/3^m\mathbb{Z}$, the `L^1` and `L^2` Fourier discrepancy inequalities for arbitrary real test functions $f$ and probability distributions $\nu$, the total-variation bound $\mathrm{TV}(\nu, U_{3^m}) \le \frac{1}{2}\big(\sum_{\xi=1}^{3^m-1} |\widehat{\nu}(\xi)|^2\big)^{1/2}$, exact Parseval energy $\sum_{\xi=1}^{3^m-1} |\widehat{\mu}_m(\xi)|^2 \le (5/3)^m - 1$, and the direct bridge to Wave 20D's finite-cutoff pushforward density `syrPushforwardDensity K M`:
  $$\left|\sum_{r \in E} \mathrm{syrPushforwardDensity}(K, M, r) - \frac{|E|}{3^K}\right| \le \frac{1}{3^K} \sum_{\xi = 1}^{3^K - 1} |\widehat{\mu}_K(\xi)| \cdot |\widehat{1_E}(\xi)| + 2^K \left(\frac{3}{4}\right)^M.$$

---

## 2. Pillar 2 — Exact Two-Stage `3`-Adic Pooling & Logarithmic-Density Transfer Bridge

### 2.1 Exact Cancellation of $2^S$ in Cylinder Logarithmic Pushforward
- **`syr_log_weight_pushforward_identity`:** On any $K$-step Syracuse cylinder `pat` ($S = \sum \mathrm{pat}$, odd residue $r_{\mathrm{pat}} < 2^{S+1}$, $n_t = r_{\mathrm{pat}} + 2^{S+1}t$, $y_t = \mathrm{syrIter}\; K\; n_t = y_{\mathrm{pat}} + 2\cdot 3^K t$), we prove:
  1. Universal carry ceiling $\mathrm{syrCarry}(r_{\mathrm{pat}}, K) \le 3^K \cdot 2^S$;
  2. Exact pointwise pushforward identity:
     $$\frac{1}{n_t} - \frac{3^K}{2^S}\cdot \frac{1}{y_t} = \frac{\mathrm{syrCarry}(r_{\mathrm{pat}}, K)}{2^S \, n_t \, y_t} \ge 0;$$
  3. Explicit finite-$t$ ratio convergence $0 \le 1 - \frac{3^K}{2^S}\frac{n_t}{y_t} \le \frac{3^K}{y_t} \le \frac{1}{2t}$ ($t \ge 1$);
  4. For every $C \ge 1$ and $n \ge C \cdot 2^S$ in the cylinder, $\frac{1}{n} \le \left(1 + \frac{1}{C}\right)\frac{3^K}{2^S}\frac{1}{\mathrm{syrIter}\; K\; n}$.

### 2.2 Exact `3`-Adic Pooling & Why Fourier Cancellation Beats $L^\infty$ and $L^2$
- **`tao_pushforward_log_weight_transfer_theorem`:** Summing over all $K$-step cylinders with $S \le M$ on the Stage-1 bulk $n \in [C\cdot 2^M, N]$ cancels the cylinder step factor $2^{-S}$ identically into `syrPushforwardDensity K M r` (via `syracuse_prefix_residue_count`):
  $$\mathrm{stage1BulkLogWeight}(K, M, C, N, Q) \le \left(1 + \frac{1}{C}\right) 3^K \sum_{r \in \mathbb{Z}/3^K\mathbb{Z}} \mathrm{syrPushforwardDensity}(K, M, r) \cdot w_Q(r) \le \left(1 + \frac{1}{C}\right) 3^K \sum_{r} \mu_K(r) \cdot w_Q(r),$$
  where $w_Q(r) := \sum_{1 \le y \le 3^K N,\; y \equiv r \pmod{3^K},\; Q(y)} \frac{1}{y}$ satisfies $\sum_r w_Q(r) = \mathrm{logWeight}\; Q\; (3^K N)$.
- This immediately yields **three quantitative transfer regimes** and full `HasLogDensityZero` transfer (including Korec exceptional sets `¬ DropsBelowPower p q` on frozen `Collatz.iter`):

| Transfer Bound | Explicit Prefactor on $\mathrm{logWeight}\; Q\; (3^K N)$ | Cost at $K = 4$ | Cost at $K = 20$ | Survives Growing $K \asymp \log N$? |
|---|---|---:|---:|---|
| $L^\infty$ (`taoMu K r ≤ (2/3)^K`) | $2^K$ | $16.00$ | $1.05 \times 10^6$ | No (polynomial blowup $N^{1/2}$) |
| $L^2$ Cauchy–Schwarz (`‖taoMu K‖₂ ≤ (5/9)^{K/2}`) | $(\sqrt{5})^K$ (raw), $(\sqrt{5/3})^K$ (equidistributed $w_Q$) | $25.00$ / $2.78$ | $9.77 \times 10^6$ / $165.38$ | No (polynomial blowup) |
| **Exact $L^1$ Fourier Discrepancy** | **$1$ + $\sum_{\xi=1}^{3^K-1} \|\widehat{\mu}_K(\xi)\| \cdot \|\widehat{w_Q}(\xi)\| / \mathrm{logWeight}\; Q$** | **Leading $1.00$** | **Leading $1.00$** | **Yes**, once $|\widehat{\mu}_K(\xi)| \le C_A K^{-A}$ controls the $\xi \ne 0$ sum |

This pinpoints the exact mathematical gap remaining in Open PR Target #4: fiber-folding gives universal strict contraction $\gamma_m < 1$ at every single level, and our two-stage pooling theorem gives the exact leading-constant-$1$ Fourier transfer on frozen `Collatz.iter`; closing growing-$K$ iterated renewal below Korec's $\log_2(3)/2$ wall requires upgrading level-by-level $\gamma_m$ (which approaches $1$ doubly-exponentially as $1 - \frac{3}{2} \cdot 2^{-L_m}$) to Tao (2022) §7's multi-step renewal-triangle / pair-splitting super-polynomial decay $|\widehat{\mu}_m(\xi)| \le C_A m^{-A}$.

---

## 3. Verification & Proof-Audit Summary

- **Python verification (`scripts/wave21_21c.py`):** Passed all assertions (`exit 0`, `< 1s`).
- **Single-file Lean verification (`MemoryMax=12G`):**
  - Command: `systemd-run --user --scope -p MemoryMax=12G /usr/bin/time -v lake env lean Collatz/Wave21/TaoPrimitiveDecayAndRenewal.lean`
  - Exit status: `0` (**0 errors, 0 warnings**)
  - Wall time: **49.48 s** (`<= 60s` target)
  - Peak RSS: **7,582,240 KB (7.23 GiB)** (`<= 8 GiB` target)
- **Exhaustive EOF `#print axioms` audit (all 7 public theorems):**
  1. `two_pow_ord3_lte_lift` — `[propext, Classical.choice, Quot.sound]`
  2. `tao_fourier_triple_fiber_fold` — `[propext, Classical.choice, Quot.sound]`
  3. `tao_fourier_strict_level_contraction` — `[propext, Classical.choice, Quot.sound]`
  4. `tao_fourier_m4_strict_primitive_drop` — `[propext, Classical.choice, Quot.sound]`
  5. `tao_mu_total_variation_and_l1_fourier_bound` — `[propext, Classical.choice, Quot.sound]`
  6. `syr_log_weight_pushforward_identity` — `[propext, Classical.choice, Quot.sound]`
  7. `tao_pushforward_log_weight_transfer_theorem` — `[propext, Classical.choice, Quot.sound]`
