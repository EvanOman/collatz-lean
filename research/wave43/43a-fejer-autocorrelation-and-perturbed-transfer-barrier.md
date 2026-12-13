# Wave 43A: Exact Fejér–Mellin Autocorrelation Expansion, Remaining-Phase Localization, and the Test 28 Perturbed Transfer Countermodel

**Module:** `Collatz/Wave43/FejerAutocorrelationAndPerturbedTransferBarrier.lean` (12,882 lines, 64 public declarations: 13 public theorems and 51 public definitions)  
**Verification script:** `scripts/wave43_43a.py` (286 lines, exact and high-precision verification, exit code `0`)  
**Kernel verification:** `lake env lean Collatz/Wave43/FejerAutocorrelationAndPerturbedTransferBarrier.lean` — `9m07.74s` (`543.30s` user, `4.60s` sys), `9.98 GiB` peak RSS (`10,459,736 KB`), exit code `0`, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`, zero custom axioms, all 13 public theorems strictly within `[propext, Classical.choice, Quot.sound]`.

`Collatz.Conjecture` remains **open**. Every spectral identity, localization theorem, and perturbed-transfer barrier below is 100% unconditional and kernel-verified directly in Lean 4 + Mathlib4 (`v4.36.0`).

---

## Executive Summary

Building directly on Waves 42A, 41A, 40A, 34A, 31B, and `Collatz/Theory/EffectiveLinearFormsAndPade.lean`, Wave 43A establishes three global pillars:

1. **Pillar 1 — Exact Fejér–Mellin Two-Frequency Autocorrelation Expansion, Exact-Collision Criterion, and Logarithmic Raw-Diagonal Growth:**
   - With $\alpha = \log 3 / \log 2$, $M(L) = \max(1, \lfloor L^{1/10} \rfloor)$, and $P_L(t) = \left\|\frac{1}{L}\sum_{k=0}^{L-1} e^{2\pi i k t}\right\|^2$, defines the exact two-frequency correlation kernel
     $$T_L(\beta) := \sum_{j \in (-M(L), M(L))} \left(1 - \frac{|j|}{M(L)}\right) P_L(\beta + j\alpha).$$
   - **Basic bounds & single-moving-near-collision approximation (`twoFreqKernel_basic_and_near_collision`):** Proves $0 \le T_L(\beta) \le T_L(0)$ for all $L, \beta$, $T_L(0) \to 1$, and—using Wave 41A's Diophantine separation `distToInt_mul_log2_three_ge_pow_nine`—proves that the $2M - 1$ shifts $j\alpha \pmod{1}$ are pairwise separated by $\ge c (2M)^{-9}$, yielding uniformly in $\beta \in \mathbb{R}$ a unique near-collision index $|j_L| < M(L)$ such that
     $$\left|T_L(\beta) - \left(1 - \frac{|j_L|}{M(L)}\right) P_L(\beta + j_L\alpha)\right| \le C \frac{M(L)^{18}}{L^2} = O(L^{-1/5}) \to 0.$$
   - **Exact two-frequency asymptotic expansion of `fejerEnergy L` (`fejerEnergy_exact_twoFreq_expansion`):** Proves unconditionally
     $$\lim_{L \to \infty} \left(\operatorname{fejerEnergy}(L) - \sum_{B \in \mathrm{DivComp}} \sum_{B' \in \mathrm{DivComp}} F_B\, F_{B'}\, T_L(\theta_B - \theta_{B'})\right) = 0,$$
     where $\theta_B = \log Q_B / \log 2$ and $F_B = \operatorname{divFlux}(B)$.
   - **Exact-collision convergence criterion & off-group converse (`compResonantEquiv_iff_exists_distToInt_zero`, `fejerEnergy_exact_collision_criterion_and_converse`):** Defines $B \sim B' \iff \exists a, b \in \mathbb{Z},\ Q_B / Q_{B'} = 2^a 3^b$ (proved equivalent to $\exists j \in \mathbb{Z},\ \operatorname{distToInt}(\theta_B - \theta_{B'} + j\alpha) = 0$) and $E_{\mathrm{exact}} = \sum_{C} (\sum_{B \in C} F_B)^2$. Proves that if every non-equivalent pair $(B, B')$ satisfies $\lim_{|j|\to\infty} |j|^{10} \operatorname{distToInt}(\theta_B - \theta_{B'} + j\alpha) = +\infty$, then $\operatorname{fejerEnergy}(L) \to E_{\mathrm{exact}}$; and proves the sharp converse mechanism for any single off-group phase $\beta$: if $|j_n|^{10} \operatorname{distToInt}(\beta + j_n\alpha) \to 0$ with $|j_n| \to \infty$, then along $L_n = \lfloor u |j_n|^{10} \rfloor$ ($u > 1$),
     $$\lim_{n \to \infty} T_{L_n}(\beta) = 1 - u^{-1/10} > 0.$$
   - **Logarithmic growth of the raw $x$-diagonal (`rawDiagonal_log_growth`):** Defines $D_L := \sum'_{x\text{ odd}} \|s_{\ell, x}\|_{L, w}^2$ and proves that on every finite set $S \subseteq \mathrm{DivComp}$ (and hence globally),
     $$\liminf_{L \to \infty} \frac{D_L}{\log L} \ge \frac{1}{5 \log(3/2)} \sum_{B \in S} F_B^2$$
     (and globally $\ge \frac{1}{5\log(3/2)} \sum'_{B} F_B^2$ in `EReal`), by isolating the ray band $L^a \le r_t \le L^b$ ($9/10 < a < b < 1$) where $\|\lambda_\ell(x)\|_{L, w}^2 \to 2$ and $r_{t+1} + 1 \le \frac{3}{2}(r_t + 1)$ forces $\ge \frac{(b - a)\log L}{\log(3/2)} - O(1)$ ray points.

2. **Pillar 2 — Exact Remaining-Phase Edge-Integral Localization ($d(x) = -\log R_\infty(x) \in [\varepsilon/L, B/L]$):**
   - For any divergent odd $x$, defines $d(x) := -\log R_\infty(x)$ and $s_\ell := 1 - i\tau_\ell$.
   - **Exact series and edge-integral identity (`remainingPhase_series_and_edge_integral`):** Proves $d(x) = \sum_{k=0}^\infty \log\left(1 + \frac{1}{3 U^k x}\right) > 0$, $d(x) - d(U x) = \log\left(1 + \frac{1}{3x}\right)$, and the exact edge-integral identity
     $$\lambda_\ell(x) = s_\ell \int_{d(U x)}^{d(x)} e^{s_\ell (v - d(x))}\, dv.$$
   - **Exact ray telescoping & tail overshoot (`divergent_ray_telescoping_and_tail_overshoot`):** Proves exact ray telescoping $s_{\ell, r_t} = Q(r)^{i\tau_\ell}\, c_t(\ell)\, (e^{s_\ell d_t} - e^{s_\ell d_{t+1}})$, and shows that along simultaneous aligning resonances with $d_T \le \pi / \tau_\ell$ (using $d_t \ge 1/(r_t + 1)$ and $d_{t+1}/d_t \ge 2/3 - o(1)$), the tail $\sum_{t \ge T} s_{\ell, r_t}$ achieves real part
     $$\operatorname{Re}\!\left(\sum_{t \ge T} s_{\ell, r_t}\right) \le -\left(\frac{3}{2} - \eta\right) F_B$$
     for arbitrarily small $\eta > 0$—directly demonstrating how ray-tail phase alignment overshoots $-F_B$ despite $\operatorname{Re}(\lambda_\ell(x)) > 0$ pointwise everywhere.
   - **Exact source-propagated closed form & remaining-phase localization (`remainingPhase_closed_form_and_localization`):** Defines the remaining-phase cut multiplier $\lambda_{\ell, B, L}(x) = s_\ell \int_{d(U x)}^{d(x)} e^{s_\ell(v - d(x))} \max(0, 1 - L v / B)\, dv$ (and its two-sided $[\varepsilon/L, B/L]$ band cut $\lambda_{\ell, \varepsilon, B, L}(x)$), proves the exact source-propagated closed form
     $$J_{B, L}(\ell) = -1 + \frac{e^{s_\ell B / L} - 1}{s_\ell B / L},$$
     and proves the unconditional Fejér-$L^2$ remaining-phase localization theorem
     $$\forall \eta > 0,\ \exists \varepsilon_0 > 0,\ \exists B_0 \ge 1,\ \forall \varepsilon \in [0, \varepsilon_0],\ \forall B \ge B_0,\ \forall^\infty L,\quad \|S_{\ell, \varepsilon, B, L} - S_\ell\|_{L, w} < \eta,$$
     isolating the entire Fejér-weighted defect strictly to the remaining-phase window $v \in [\varepsilon/L, B/L]$.

3. **Pillar 3 — Test 28: Genuine Bounded Positive-Integer Perturbed Transfer Countermodel ($U_*(x) = (3x + d(x))/2^{a(x)}$):**
   - Constructs a concrete positive odd-integer dynamical map `test28Map` ($U_*$) with explicit parameters $N = 128$, $p = 32$, $B = 1024 \cdot N^{10}$, $H = 12 B + 1 = 14{,}507{,}109{,}835{,}375{,}550{,}096{,}474{,}113$, $P_j = \lfloor j\log_2 3 - 32\log_2(1 + j/N) \rfloor$, $w_j = 3^j / 2^{P_j}$, $a_j = P_{j+1} - P_j \in \{1, 2\}$, ray $r_0 = H$ with $r_{j+1} = \min\{r > 3r_j / 2^{a_j} \mid r \equiv 5 \text{ (if } a_j = 1\text{) or } 7 \text{ (if } a_j = 2\text{)} \pmod{12}\}$, and off-ray $U_*(x) = \min\{y \in Y \mid y > 3x/4\}$ where $Y = \{H + 12 k \mid k \ge 0\}$.
   - **Ray structure & strict non-repetition (`test28_ray_properties_and_non_repetition`):** Proves $a_j \in \{1, 2\}$, $2^{a_j} r_{j+1} = 3 r_j + d_j$ with $1 \le d_j \le 47$ and $d_j \equiv 1 \pmod{6}$, $H < Q^* < H + 128$, polynomial envelope $H(1 + j/N)^{32} \le r_j < 2 Q^*(1 + j/N)^{32}$, and **strict non-repetition** $\forall i < j,\ r_i \neq r_j$ via `two_log_power_bound_nine` from `Collatz/Theory/EffectiveLinearFormsAndPade.lean`.
   - **Global odd-integer map & universal ray entry (`test28_map_structure_and_global_ray_entry`):** Proves every positive odd $x$ satisfies $2^{a(x)} U_*(x) = 3x + d(x)$ with $a(x) \in \{1, 2\}$, $1 \le d(x) \le 4H$ ($1 \le d(x) \le 47$ on the ray and whenever $3x \ge 4H$), $d(x) \equiv 1 \pmod{6}$, $U_*(x)$ odd, $3 \nmid U_*(x)$, and every positive odd orbit enters the single divergent ray $\{r_j\}$.
   - **All Collatz transfer identities hold (`test28_transfer_convergence_pinning_and_conservation`):** Proves that the canonical transfer iterates $\rho_0^*(y) = 1$, $\rho_{n+1}^*(y) = \sum_{U_*(x) = y} (3 / 2^{a(x)}) \rho_n^*(x)$ converge exponentially at rate $((3/4)^{31/32})^n$ to $\rho_\infty^*(y)$ with $h^* = \rho_\infty^*(H) > 0$, $\rho_\infty^*(r_j) = w_j h^*$, and $0 \le \rho_\infty^*(y_m) \le 24$, and simultaneously satisfy:
     - exact multiple-of-3 pinning $1 + H_\ell^*(3m) = 0$,
     - unconditional positive real attenuation $\operatorname{Re}(\lambda_\ell^*(x)) \ge 1/(3x + 1) > 0$,
     - exact twisted transfer equation and doubling phase locking,
     - exact zero-frequency conservation $S_0^* + h^* / Q^* = \frac{1}{2}\log(4/3)$, and
     - exact twisted decomposition $S_\ell^* + (A^*(\ell)/Q^*)(Q^*)^{i\tau_\ell} = C_3^*(\ell)$ with $A^*(0) = h^*$, $\|A^*(\ell) - h^*\| \le C_A\|1 - \omega_\ell\|$, and $\|C_3^*(\ell)\| \le C_3 \|1 - \omega_\ell\|\log(2 + |\ell|)$ ($\ell \neq 0$).
   - **Test 28 barrier (`test28_barrier_liminf_energy_and_band_projection`):** Proves simultaneously that:
     1. $\liminf_{\ell \in R} \operatorname{Re}(S_\ell^*) = -h^* / Q^* < 0$,
     2. $E_L^* \to (h^* / Q^*)^2 > 0$, AND
     3. for every physical band $0 < a < b$, the Fejér inner-product projection onto $[aL, bL]$ **vanishes**:
        $$\lim_{L \to \infty} \left\langle S^*_{\ell, [aL, bL]},\, S^*_\ell \right\rangle_{L, w} = 0,$$
        because the critical remaining-phase shell $d(r_j) \asymp 1/L$ sits at $r_j \asymp j^{32} \asymp L^{32/31} \gg L$, outside every linear scale $[aL, bL]$.
   - **Master package (`wave43a_master_package`):** Unites all three unconditional global pillars into a single top-level theorem.

---

## Verification & Honest Scope

- **Lean kernel build:** `systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 /usr/bin/time -v lake env lean Collatz/Wave43/FejerAutocorrelationAndPerturbedTransferBarrier.lean` exited with code `0` in `9m07.74s` (`543.30s` user, `4.60s` sys), `9.98 GiB` peak RSS (`10,459,736 KB`), zero errors, zero warnings.
- **Axiom audit (`#print axioms`):** All 13 public theorems (`twoFreqKernel_basic_and_near_collision`, `fejerEnergy_exact_twoFreq_expansion`, `compResonantEquiv_iff_exists_distToInt_zero`, `fejerEnergy_exact_collision_criterion_and_converse`, `rawDiagonal_log_growth`, `remainingPhase_series_and_edge_integral`, `divergent_ray_telescoping_and_tail_overshoot`, `remainingPhase_closed_form_and_localization`, `test28_ray_properties_and_non_repetition`, `test28_map_structure_and_global_ray_entry`, `test28_transfer_convergence_pinning_and_conservation`, `test28_barrier_liminf_energy_and_band_projection`, `wave43a_master_package`) depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Python verification (`scripts/wave43_43a.py`):** Exited `0`, independently verifying:
  - **Pillar 1:** Fejér duality error `5.35e-15`, near-collision max ratio `2.25e-12`, off-group converse $T_{L_n}(\beta) = 0.090909$ vs limit $1 - u^{-1/10} = 0.104042$, band $\|\lambda_\ell(x)\|_{L,w}^2 = 1.96782 \approx 2$, and diagonal constant $1/(5\log(3/2)) = 0.493261$.
  - **Pillar 2:** Edge-integral quadrature error `3.99e-06`, $J_{B, L}$ closed-form error `3.11e-05`, and $\|1 + J_{B, L}\|_{L,w} = [0.3584, 0.1849, 0.0946]$ for $B = 5, 20, 80$.
  - **Pillar 3 (Test 28):** Exact $H = 14507109835375550096474113$, ray defects $d_j \in \{1, 7, 13, 19, 25, 31, 37, 43\} \subseteq [1, 47]$ with $d_j \equiv 1 \pmod 6$, non-repetition certificate ratio `1.13e-18 < 0.25`, $Q^* - H \approx 14.1581$, $h^*/Q^* \approx 0.1250 < \frac{1}{2}\log(4/3) \approx 0.143841$, and critical-shell separation exponent $31/32 = 0.96875 > 9/10$.
- **Scope note:** Test 28 proves a formal **barrier**: any proof ruling out divergent Collatz orbits via the transfer operator, multiple-of-3 pinning, positive attenuation $\operatorname{Re}(\lambda_\ell(x)) > 0$, zero-frequency conservation, or linear-band $[aL, bL]$ estimates MUST use arithmetic rigidity of exact $d(x) \equiv 1$ that fails for bounded positive-integer perturbations $1 \le d(x) \le 4H$ ($d(x) \equiv 1 \pmod 6$, $d(x) \le 47$ on the ray and above $4H/3$). `Collatz.Conjecture` itself remains open.
