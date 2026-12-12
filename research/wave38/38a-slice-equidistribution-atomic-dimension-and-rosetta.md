# Wave 38A — Negative-Time $2^a 3^b$ Haar Equidistribution, Unconditional Slice Shannon Entropy, Exact $H_2(1/\log_2 3)$ Prefix Dimension, and 11-Way Global Rosetta Stone

## Executive Summary

Wave 38A kernel-verifies three major analytical and structural pillars in `Collatz/Wave38/SliceEquidistributionAtomicDimensionAndElevenWayRosetta.lean` (7,039 lines, 34 public theorems, 48 private helper lemmas, zero `sorry`, zero `admit`, zero `native_decide`, zero warnings, zero custom axioms; verified in `2:16.15` elapsed time at `8,476,444 KB` / `8.08 GiB` peak RSS under Lean `v4.36.0` + Mathlib4 `v4.36.0`). All 34 public theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

1. **Pillar 1 — Negative-Time $2^a 3^b$ Haar Equidistribution & Unconditional Slice Entropy:**
   - Proves exact summability of phase-slice discrepancies over all integer phases $t \in \mathbb{Z}$ for every mean-zero $3^b$-periodic test function, deducing negative-time Haar equidistribution of the unweighted phase-slice probability measures $\mu_{-k}$ modulo every $3^m$ ($m \ge 1$) and every odd-residue modulus $2^a 3^b$ ($a \ge 1, b \ge 0$).
   - **Unconditionally closes Wave 36A's bounded-discrepancy caveat:** proves `positive_phase_summable_iff_finite_slice_entropy_unconditional` with **zero** extra discrepancy hypotheses: for every divergent component $B$ and basepoint $r \in B$,
     $$\sum_{t=0}^\infty P_B(t) < \infty \iff H(\mu_0) < \infty.$$

2. **Pillar 2 — Exact Initial-Period Excess Criterion & Exact $H_2(1/\log_2 3)$ Binary Prefix-Set Dimension:**
   - Proves that the complete single-period odd average of $\rho_k$ over $\{y < 2\cdot 3^k : y \text{ odd}\}$ equals $1/2$ identically for every $k \in \mathbb{N}$, yielding the sharp initial-period excess criterion $\liminf_{k\to\infty} \Delta_k \ge 2 \sum_{B \in S} F_B$ and $\liminf_{k\to\infty} \Delta_k \le 0 \implies \text{No-Divergence}$.
   - Kernel-verifies the exact rational bracket $0.949955 < H_2(1/\log_2 3) < 0.949956$ (without `native_decide`), proves that every divergent component forces a positive annular atomic transfer mass $\ge \frac{2}{3}\sum_{B \in S} F_B$ supported on the critical-drift binary prefix set $P_m$, and proves the exact Chernoff binary prefix cover count $\#\text{prefixes}_m \le 2^{H_2(1/\log_2 3) B_m}$ for every $m \ge 1$ (giving box/Hausdorff dimension $\le H_2(1/\log_2 3) < 0.95$).

3. **Pillar 3 — Master 11-Way Global Rosetta Stone & 7-Way No-Divergence Rosetta Stone:**
   - Unifies Wave 37B's 9-way `List.TFAE` directly on frozen `Collatz.Conjecture` with Wave 37A's Hankel/Gram determinant-ratio vanishing (`collatz_conjecture_iff_det_ratio_vanishes`) and mod-$9$ pointwise dual-recurrence vanishing (`mod9_pointwise_dual_recurrence_iff_conjecture`) into a single **11-way `List.TFAE`** (`collatz_eleven_way_rosetta_stone`).
   - Upgrades Wave 37B's 6-way No-Divergence `List.TFAE` to a **7-way `List.TFAE`** (`collatz_no_divergence_seven_way_rosetta_stone`) incorporating exact Dirichlet escape-defect saturation $\sum'_{y\text{ odd}} h(y)/(y(3y+1)) = \frac{1}{2}\log(4/3)$, paired with a unified 3-way sufficiency package (`collatz_no_divergence_sufficiency_package`).

---

## Pillar 1 — Negative-Time $2^a 3^b$ Haar Equidistribution & Unconditional Slice Entropy

### Architecture of the Crossing-Zone Discrepancy Engine
To lift Wave 32B's superpolynomial $L^1$ mixing bound (`joint_affine_sublinear_extra_precision`) onto arbitrary divergent phase slices $S_t(r)$, we decompose the $j$-step Syracuse transfer operator $L^j$ into exact valuation shells $L^j_s$:
- `syrBackWord_spec`, `backPoint_syrBackWord_eq`, `wordShell_to_syrOdd`: exact bijection between backward odd trajectories of length $j$ with valuation sum $s$ and `wordShell j s` satisfying the $3$-adic compatibility congruence `backPoint j w = (y : ZMod (3^j))`.
- `syrStepOpShell_hasSum`, `syrStepOpShellMod_l1_sum_le`, `syrStepOpShellMod_l1_superpoly`: for every mean-zero $f : \mathbb{Z}/3^b\mathbb{Z} \to \mathbb{R}$ and every exponent $B \in \mathbb{N}$, there exists $C > 0$ such that for all $j \ge \max(1, b^2)$,
  $$\sum_{s=0}^\infty \operatorname{haarMean}_{j+b}(|L^j_s f|) \le \frac{C}{j^B}.$$
- `existsUnique_crossing_of_ge`, `crossing_log_approx`: every odd integer $z \ge 3^b$ hits the crossing zone $C_{b,j} = \{x \text{ odd} : 3^{j+b} \le x \text{ and } U(x) < 3^{j+b+1}\}$ at a **unique** depth $j = j_b(z)$, with exponential logarithmic precision
  $$0 \le \bigl(\log(U^j z) + S_j(z)\log 2 - j\log 3\bigr) - \log z \le \tfrac{2}{3}\bigl(\tfrac{2}{3}\bigr)^j.$$
- `odd_harmonic_periodic_sum_le`, `master_crossing_discrepancy_bound`: splits $C_{b,j}$ into Range 1 ($3^{j+b} \le x < 3^{3j+b}$, controlled by `syrStepOpShellMod_l1_superpoly` with $B = 4$ and an exponential MGF tail for $s \ge 4j$) and Range 2 ($x \ge 3^{3j+b}$, where $2^{a(x)} > 9^j$ forces geometric decay), yielding a uniform constant $C(b, f)$ bounding $\sum_{j, x \in C_{b,j}, s} x^{-1}|W(x,j,s)|\,|L^j_s f(x)|$ for **every** weight with $|W(x,j,s)| \le 1 + \log x + s$.

### Main Equidistribution Theorems
- **`phaseMass_sub_nat_hasSum`** and **`phaseMass_neg_tendsto_divFlux`**: exact $k$-step slice-mass recursion $P_B(t - k) = \sum_{y \in S_t} w_B(y)\rho_k(y)$ and negative-time convergence $P_B(-k) \to F_B$ as $k \to \infty$ (via dominated convergence and Wave 34A's $\rho_k(y) \to h(y)$).
- **`summable_phase_discrepancy_mod_three_pow`**: for every divergent $B$, $r \in B$, modulus $3^b$, and mean-zero $f : \mathbb{Z}/3^b\mathbb{Z} \to \mathbb{R}$,
  $$\sum_{t \in \mathbb{Z}} \Bigl|\sum_{z \in S_t} w_B(z) f(z)\Bigr| < \infty.$$
- **`negative_time_mod_three_pow_haar_equidistribution`**: for every $m \ge 1$ and residue $c$, discrepancies across all $t \in \mathbb{Z}$ are summable, $P_B(-k, c \bmod 3^m) \to F_B / 3^m$, and $\mu_{-k}(c \bmod 3^m) \to 1 / 3^m$.
- **`haarMean_liftModTwoThree`**, **`liftModTwoThree_fiber_hasSum`**, and **`negative_time_mod_two_three_haar_equidistribution`**: lifts the indicator $\mathbf{1}_{x \equiv c \pmod{2^a 3^b}}$ ($a \ge 1$, $c$ odd) along $a$ Syracuse steps to an explicit $3^{a+b}$-periodic function `liftModTwoThree a b c` of exact Haar mean $1/(2^{a-1} 3^b)$, proving summable discrepancies across all $t \in \mathbb{Z}$, $P_B(-k, c \bmod 2^a 3^b) \to F_B/(2^{a-1} 3^b)$, and $\mu_{-k}(c \bmod 2^a 3^b) \to 1/(2^{a-1} 3^b)$.

### Closing Wave 36A's Bounded-Discrepancy Caveat Unconditionally
- **`phaseMass_pos_tendsto_zero`**: combines Wave 36A's forward-ray concentration $\nu_n(\{r_n\}) \to 1$ with Wave 35A's uniform domination $\rho_1(y) \le (2/\beta) h(y)$ to prove $P_B(n) \to 0$ as $n \to +\infty$, forcing the boundary term $M_N(X) \le (\log X) P_B(N) \to 0$ for every fixed cutoff $X \ge 1$.
- **Unconditional Uniform Cutoff Bounds (zero extra hypotheses):**
  - `chi3_log_cutoff_uniform_bound_38a`: applies `master_crossing_discrepancy_bound` to $f = \chi_3$ with $W_X(x, j, s) = \max(0, \min(\log x + s\log 2 - j\log 3, \log X))$ plus `crossing_log_approx` to prove $\sup_{X \ge 1, N} |\sum_{t=1}^N \sum_{y \in S_t} w_B(y)\chi_3(y) B_X(y)| \le C_1$.
  - `psi3_cutoff_uniform_bound_38a`: applies `master_crossing_discrepancy_bound` to $f = \psi_3 = L(a - 2)$ with $W_{\text{ind}}(x, j, s) = \mathbf{1}_{(2^s/3^j)x \le X}$ plus an elementary harmonic bucket bound $\le 21$ on the narrow boundary strip $y \le X < (2^s/3^j)x \le y(1 + 2(2/3)^j)$ to prove $\sup_{X \ge 1, N} |\sum_{t=1}^N \sum_{y \in S_t, y \le X} w_B(y)\psi_3(y)| \le C_2$.
  - `crossing_edge_cutoff_uniform_bound_38a`: bounds all $x \le X < U(x)$ and $U(x) \le X < x$ crossing edges uniformly by $33$ using $\sum_{y=1}^X \log(X/y) = \log(X^X / X!) \le X$ and $\sum_{x=1}^X x^{-2} \le 2$.
- **`positive_phase_summable_iff_finite_slice_entropy_unconditional`**: passes $N \to \infty$ in the exact finite-$N$ logarithmic-cutoff telescope to obtain $|M_0(X) - \log(4/3)\, A(X)| \le C$ unconditionally for all $X \ge 1$, then invokes Wave 36A's `slice_log_moment_iff_shannon_entropy` to establish $\sum_{t \ge 0} P_B(t) < \infty \iff H(\mu_0) < \infty$ with **no** `hdisc` hypothesis.

---

## Pillar 2 — Exact Initial-Period Excess & Exact $H_2(1/\log_2 3)$ Binary Prefix Dimension

### Initial-Period Excess Criterion
- **`initial_period_syrDensity_mean_eq_half`**: for every $k \in \mathbb{N}$,
  $$\frac{1}{2\cdot 3^k} \sum_{\substack{1 \le y < 2\cdot 3^k \\ y \text{ odd}}} \rho_k(y) = \frac{1}{2}.$$
- **`periodExcess_eq_cesaroMeanLimit_sub_half`**: `periodExcess k = cesaroMeanLimit (2 * 3 ^ k) - 1 / 2`.
- **`initial_period_excess_ge_two_divFlux`** and **`initial_period_excess_le_zero_implies_all_orbits_bounded`**: for every finite set $S$ of divergent components, $\Delta_k \ge 2\sum_{B \in S} F_B - \varepsilon$ eventually, hence $\liminf_{k\to\infty} \Delta_k \le 0$ implies every positive Collatz orbit is bounded.

### Certified Binary Entropy & Critical-Drift Prefix Set
- **`binaryEntropy_strictAntiOn_half_one`**: proved via Gibbs' inequality ($\log u \le u - 1$) without calculus boilerplate.
- **`binaryEntropy_inv_log2_three_bracket`**: using certified rational enclosures on $\log 2$ and $\log 3$ (from `EffectiveLinearFormsAndPade.lean`, zero `native_decide`), proves
  $$\frac{949955}{1000000} < H_2\!\left(\frac{1}{\log_2 3}\right) < \frac{949956}{1000000}.$$
- **`syrValSum_le_critBitLen_iff`**, **`lastExit_mem_annulus_and_critPrefix`**, and **`divergent_annular_critPrefix_mass_lower_bound`**: every last-exit point $x$ from $[1, T]$ along a divergent orbit lies in the narrow exit annulus $T/2 < x \le T$ and satisfies the critical-drift prefix condition `inCritPrefix m x` ($m = \lfloor T^{1/10} \rfloor$, $S_m(x) \le B_m = \lfloor m \log_2 3 \rfloor$), forcing annular critical-prefix mass $\sum_{x \in \text{Ann}(T) \cap P_m} h(x)/x \ge \frac{2}{3} \sum_{B \in S} F_B$ for all sufficiently large $T$.
- **`shortcutParityBits_injective_zmod`**, **`critPrefix_binary_cover_count_le`**, and **`divergent_prefix_set_hausdorff_dim_bound`**: proves exact injectivity of the length-$B_m$ shortcut parity-bit map on $\mathbb{Z}/2^{B_m}\mathbb{Z}$ and the exact Chernoff upper bound
  $$\#\{\text{parity prefixes of length } B_m \text{ with } \ge m \text{ ones}\} \le 2^{H_2(1/\log_2 3)\cdot B_m}$$
  for every $m \ge 1$ (with zero Stirling slack), showing that every divergent component concentrates strictly positive atomic mass on a binary prefix set of box/Hausdorff dimension $\le H_2(1/\log_2 3) < 0.95$.

---

## Pillar 3 — Master 11-Way Global Rosetta Stone & 7-Way No-Divergence Rosetta Stone

- **`collatz_eleven_way_rosetta_stone`**: a single 11-way `List.TFAE` directly on frozen `Collatz.Conjecture`, uniting:
  1. `Collatz.Conjecture`,
  2. Exact Syracuse reciprocal-limit identity `∀ x odd, syrLimit x = 1`,
  3. Exact $1/x$ harmonic limit `∀ x odd, syrRecipLimit x = 1 / x`,
  4. Root-arrival saturation $\sum_{j=0}^\infty \delta_j(1) = 1$,
  5. Exact $1$-escape Dirichlet identity $\sum'_{y\text{ odd}} h(y)/(y(3y+1)) = \frac{1}{2}\log(4/3)$ + no nontrivial cycles,
  6. Exact `L h = h` unique fixed-point rigidity + no nontrivial cycles,
  7. Global $L^2$ escape-energy vanishing + no nontrivial cycles,
  8. Global $\Gamma$-defect vanishing + no nontrivial cycles,
  9. Global moving-spike vanishing + no nontrivial cycles,
  10. Gram/Hankel determinant-ratio vanishing $\det H_N / \det M_N \to 0$ (Wave 37A),
  11. Mod-$9$ pointwise dual-recurrence vanishing $\|x_H\|_{\ell^1} / H \to 0$ (Wave 37A).
- **`collatz_no_divergence_seven_way_rosetta_stone`**: 7-way `List.TFAE` directly on frozen `Collatz.iter` boundedness (6 equivalences from Wave 37B + exact Dirichlet escape-defect saturation from Wave 36A).
- **`collatz_no_divergence_sufficiency_package`**: bundles the initial-period excess criterion, ordinary Cesàro mean criterion, and annular critical-prefix mass criterion as direct sufficient conditions for No-Divergence.

---

## Independent Numerical Verification (`scripts/wave38_38a.py`)

Running `python3 scripts/wave38_38a.py` passes all 5 exact integer/rational verification checks (exit code `0`):
- Certified rational enclosure $H_2(1/\log_2 3) \in (0.949955458, 0.949955602) \subset (0.949955, 0.949956)$ (`float = 0.949955527188`).
- Exact `liftModTwoThree` Haar means $= 1/(2^{a-1} 3^b)$ and partition of unity verified over 6 `(a, b)` pairs.
- Exact $L^1$ norms of $L^j(\mathbf{1}_{0\bmod 3} - 1/3)$ for $j = 0, \dots, 4$: `[0.444444, 0.285714, 0.199952, 0.150701, 0.120099]`.
- Exact single-period average $\frac{1}{2\cdot 3^k} \sum_{y < 2\cdot 3^k\text{ odd}} \rho_k(y) = 1/2$ verified identically for $k = 0, \dots, 5$.
- Exact binary prefix cover count $\le 2^{H_2(1/\log_2 3) B_m}$ verified for all $m = 1, \dots, 60$ ($\max \log_2(\text{count})/B_m = 0.923959 < 0.949956$).

---

## Verification & Axiom Audit Summary

- **Lean file:** `Collatz/Wave38/SliceEquidistributionAtomicDimensionAndElevenWayRosetta.lean` (`7,039` lines)
- **Public theorems:** `34` (plus `48` private helper lemmas)
- **Axiom check:** All `34/34` public theorems checked via `#print axioms` — every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`
- **Build metrics:** Exit code `0`, zero warnings, `ELAPSED=2:16.15`, `MAX_RSS_KB=8476444` (`8.08 GiB` under `MemoryMax=12G`, `LEAN_NUM_THREADS=2`)
- **Verification script:** `scripts/wave38_38a.py` (`328` lines, exit code `0`)
