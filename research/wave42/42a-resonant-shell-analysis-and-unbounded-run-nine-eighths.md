# Wave 42A: Master 14-Way No-Divergence Rosetta Stone, Resonant Shell Analysis of $S_\ell$, and Unbounded-Run / Entropy-$1$ $\{12, 21\}^{\mathbb{N}}$ Exclusions

**Module:** `Collatz/Wave42/ResonantShellAnalysisAndUnboundedRunNineEighths.lean` (2,453 lines, 21 public declarations: 11 public theorems/lemmas and 10 public definitions)  
**Verification script:** `scripts/wave42_42a.py` (264 lines, exact and high-precision verification, exit code `0`)  
**Kernel verification:** `lake env lean Collatz/Wave42/ResonantShellAnalysisAndUnboundedRunNineEighths.lean` — `0m34.07s` (`31.31s` user, `2.85s` sys), `7.02 GiB` peak RSS (`7,358,884 KB`), zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`, zero custom axioms, all 11 public theorems/lemmas strictly within `[propext, Classical.choice, Quot.sound]`.

`Collatz.Conjecture` remains **open**. Every equivalence, shell localization theorem, and $\{12, 21\}^{\mathbb{N}}$ exclusion below is kernel-verified directly against frozen `Collatz.iter` (`Collatz/Statement.lean`).

---

## Executive Summary

Building directly on Waves 41A, 40A, 40B, 39B, 38B, 33A, and 31B, Wave 42A establishes three global pillars:

1. **Pillar 1 — Master 14-Way No-Divergence Rosetta Stone Directly on Frozen `Collatz.iter`:**
   - Proves `collatz_no_divergence_fourteen_way_rosetta_stone` as a single 14-way `List.TFAE` anchored directly to frozen `Collatz.iter` orbit boundedness ($\forall n > 0,\ \operatorname{BddAbove}(\operatorname{range}(k \mapsto \operatorname{Collatz.iter}\, k\, n))$), uniting Wave 40B's 10 No-Divergence characterizations (escape energy, harmonic defect, moving spike, $\ker B_{\mathrm{arith}} = \{0\}$, aperiodic sublinear $\liminf$, escape-defect fraction, negative rational periodic approximant escape, and Wave 39A's two finite-depth signed-restriction criteria) with:
     - **(11)** full Mellin atomic spectrum vanishing $\forall \ell \in \mathbb{Z},\ \widehat{\mu}(\ell) = 0$ (Wave 40A),
     - **(12)** two-sided `cofinite` spectral decay $\|\widehat{\mu}(\ell)\| \to 0$ as $\ell \to \infty$ in `cofinite` (Wave 40A),
     - **(13)** purely one-sided resonant defect positivity $0 \le \liminf_{\ell \in R} \operatorname{Re}(S_\ell)$ (Wave 41A), and
     - **(14)** phase-free Fejér-weighted mean-square energy vanishing $E_L \to 0$ (Wave 41A).

2. **Pillar 2 — Unconditional Positivity of $\operatorname{Re}(\lambda_\ell(x))$, Zero-Support on $3 \mid x$, Exact Ray Telescoping, and Multi-Scale Shell Localization of $S_\ell$:**
   - **Unconditional positivity (`twistedLoss_re_eq_and_pos`):** For every $\ell \in \mathbb{Z}$ and every $x \in \mathbb{N}$,
     $$\operatorname{Re}(\lambda_\ell(x)) = 1 - \frac{3x}{3x+1}\cos\!\left(\tau_\ell \log\!\left(1 + \frac{1}{3x}\right)\right) = \frac{1}{3x+1} + \frac{6x}{3x+1}\sin^2\!\left(\frac{\tau_\ell}{2}\log\!\left(1 + \frac{1}{3x}\right)\right),$$
     yielding the sharp unconditional two-sided sandwich
     $$0 < \frac{1}{3x+1} \le \operatorname{Re}(\lambda_\ell(x)) \le 2 - \frac{1}{3x+1},$$
     with equality $\operatorname{Re}(\lambda_\ell(x)) = \frac{1}{3x+1}$ for $x \ge 1$ if and only if $\tau_\ell \log(1 + \frac{1}{3x}) \in 2\pi\mathbb{Z}$.
   - **Exact zero-support on $3 \mid x$ & phase-alignment necessity (`one_add_twistedTrace_of_dvd_three`, `twistedTotalDefectLim_support_coprime_three`):** For every $\ell \in \mathbb{Z}$ and every $3 \mid x$, $1 + H_\ell(x) = 0$, so the entire twisted defect sum $S_\ell = \operatorname{twistedTotalDefectLim}(\ell)$ is supported strictly on $\{x \mid x \equiv 1, 5 \pmod{6}\}$. Combined with $\operatorname{Re}(\lambda_\ell(x)) > 0$, any negative real part $\operatorname{Re}(S_\ell) < 0$ (and hence any hypothetical $-F < 0$ resonant limit in Wave 41A) must arise purely from phase alignment of $(1 + H_\ell(x)) x^{i\tau_\ell}$ on $x \equiv 1, 5 \pmod{6}$ rather than from the attenuation factor $\lambda_\ell(x)$.
   - **Exact multi-scale shell/tail bound (`twistedDefect_shell_tail_bound`):** Decomposes $S_\ell = \operatorname{twistedDefectShell}(\ell, X) + \operatorname{twistedDefectTail}(\ell, X)$ with absolute tail bound
     $$\|\operatorname{twistedDefectTail}(\ell, X)\| \le \frac{1 + |\tau_\ell|}{3} \sum_{\substack{x > X \\ x \equiv 1, 5 \pmod{6}}} \frac{1 + \sum_{n=0}^{\infty} |\rho_{n+1}(x) - \rho_n(x)|}{x^2},$$
     and proves that the $1/x$ background tail beyond any $X \ge A(1 + |\tau_\ell|)$ ($X \ge 1, A > 0$) has norm $\le 1/(3A)$ uniformly in $\ell$.
   - **Exact ray telescoping & Wave-31B divergent-ray shell localization (`divergent_ray_telescoping_and_shell_localization`):** Along any hypothetical divergent ray $r_t = U^t r$ ($r \in B \in \mathrm{DivComp}$), defining the demodulated ray phase $u_t(\ell) := \omega_\ell^t\, r_t^{i\tau_\ell} / R_\infty(r_t)$ yields:
     1. Exact factorization $u_t(\ell) = Q(r)^{i\tau_\ell} R_\infty(r_t)^{i\tau_\ell - 1}$ and exact one-step telescoping $u_t(\ell)\,\lambda_\ell(r_t) = u_t(\ell) - u_{t+1}(\ell)$, summing the leading resonant ray tail identically to
        $$\sum_{k=0}^{\infty} A_B(r, \omega_\ell)\, u_{T+k}(\ell)\, \lambda_\ell(r_{T+k}) = \widehat{\mu}_B(\ell)\,\bigl(R_\infty(r_T)^{i\tau_\ell - 1} - 1\bigr).$$
     2. A frequency- and time-uniform trace bound $\|(H_\ell(r_t) + 1)/r_t\| \le C_r$ for all $t \in \mathbb{N}$ and $\ell \in \mathbb{Z}$ (from Wave 41A's uniform twisted resonance).
     3. Unconditional Wave-31B dyadic ray reciprocal and defect tail bounds ($\le \frac{4 C_r}{3(1 - \rho_{\mathrm{sc}})}(1 + |\tau_\ell|)\rho_{\mathrm{sc}}^{L+1}$ with $\rho_{\mathrm{sc}} = \frac{1+\sqrt{3}}{2\sqrt{2}} < \frac{97}{100}$), yielding:
        - **Unconditional uniform-in-$\ell$ $O(1/A)$ polynomial-shell localization:** since $(97/100)^{23} < 1/2$, for every $A > 0$, $\ell \in \mathbb{Z}$, and $k \in \mathbb{N}$ with $A(1 + |\tau_\ell|) \le 2^k$,
          $$\left\|\sum_{2^{23 k} \le r_t} \operatorname{twistedDefectTerm}(\ell, r_t)\right\| \le \frac{4 C_r}{3(1 - \rho_{\mathrm{sc}})} \cdot \frac{1}{A}.$$
        - **Exact linear-threshold $r_t > A(1 + |\tau_\ell|)$ bounds:** unconditionally pointwise $\|\operatorname{twistedDefectTerm}(\ell, r_t)\| \le C_r/(3A)$ for all $r_t > A(1 + |\tau_\ell|)$, and for any ray whose reciprocal tail obeys $\sum_{r_t > Y} 1/r_t \le K/Y$ (e.g., any geometrically separating ray), the entire tail $r_t > A(1 + |\tau_\ell|)$ has norm $\le (C_r K / 3)/A$ uniformly in $\ell$.

3. **Pillar 3 — Breaking Bounded-Run $\{12, 21\}^{\mathbb{N}}$ Exclusions: Unbounded-Run Full-Entropy Exclusions & Closed Shift-Invariant Entropy-$1$ Limit:**
   - **Exact frozen `Collatz.iter` bridge (`realizesPairedCollatz_iff_realizesNineEighths`):** Proves `RealizesPairedCollatz b ↔ RealizesNineEighths b`, transferring Wave 39B's 18-row $R_L(b) = o(8^L)$ dichotomy directly to paired $\{12, 21\}^{\mathbb{N}}$ orbits on frozen `Collatz.iter`.
   - **Explicit uncountable, full-entropy (`dim = 1`) unbounded-run exclusion (`unbounded_run_nine_eighths_full_entropy_exclusion`):** Constructs `UnboundedRunExcludedFamily` by reserving only sparse dyadic kill bits $n_j = 18 \cdot 2^j - 1$ (forcing $R_{2^j}(b) \ge 8^{2^j - 1}$ for all $j \ge 0$) together with planted runs of length $j+1$ of BOTH `true` (`21`) and `false` (`12`) in $[18 \cdot 2^j, 18 \cdot 2^j + 2(j+1))$, leaving all remaining positions free. Proves:
     - Every $b \in \mathrm{UnboundedRunExcludedFamily}$ has arbitrarily long runs of both `true` and `false` ($\sup \mathrm{runLen} = \infty$) yet satisfies $R_{2^j}(b) \ge 8^{2^j - 1}$ for all $j$, hence is unconditionally excluded from `RealizesNineEighths` and `RealizesPairedCollatz`.
     - Admits an explicit injection $(\mathbb{N} \to \mathrm{Bool}) \hookrightarrow \mathrm{UnboundedRunExcludedFamily}$, hence is uncountable (`¬ Set.Countable`).
     - Exact prefix-count lower bound $|\mathrm{Prefixes}_N| \ge 2^{N - (\lfloor\log_2 N\rfloor + 1)(2\lfloor\log_2 N\rfloor + 3)}$, giving exact full dimension
       $$\lim_{N \to \infty} \frac{\log_2 |\mathrm{Prefixes}_N|}{N} = 1.$$
   - **Closed, shift-invariant, bounded-run entropy-$1$ limit (`closed_shift_invariant_bounded_run_entropy_one_limit`):** Intersects Wave 38B's factor-closed `FullShiftLang (5/4) L₀` with the factor-closed run-length ban `NoConstRun M`. For every $\varepsilon > 0$, selects explicit $M \ge 3$ and $L_0 \ge 1$ via a combined suffix-subtraction recurrence and proves that $X_\varepsilon = \operatorname{SubshiftOf}(\operatorname{BoundedRunFullShiftLang}\, M\, (5/4)\, L_0)$ is nonempty, closed, shift-invariant, strictly bounded-run ($\mathrm{runLen} < M$), completely free of `RealizesNineEighths` and `RealizesPairedCollatz` orbits, and possesses an exact Fekete topological entropy limit (`Subadditive.tendsto_lim`)
     $$h_{\mathrm{top}}(X_\varepsilon) = \lim_{L \to \infty} \frac{\log_2 |\mathcal{L}_L(X_\varepsilon)|}{L} \in [1 - \varepsilon, 1].$$

---

## Verification & Honest Scope

- **Lean kernel build:** `systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=2 lake env lean Collatz/Wave42/ResonantShellAnalysisAndUnboundedRunNineEighths.lean` exited with code `0` in `34.07s` (`7.02 GiB` peak RSS), zero errors, zero warnings.
- **Axiom audit:** Every public theorem and lemma (`collatz_no_divergence_fourteen_way_rosetta_stone`, `twistedLoss_re_eq_and_pos`, `one_add_twistedTrace_of_dvd_three`, `twistedTotalDefectLim_support_coprime_three`, `twistedDefect_shell_tail_bound`, `divergent_ray_telescoping_and_shell_localization`, `realizesPairedCollatz_iff_realizesNineEighths`, `unbounded_run_nine_eighths_full_entropy_exclusion`, `boundedRunFullShiftLang_factor_closed`, `closed_shift_invariant_bounded_run_entropy_one_limit`, `wave42a_master_package`) depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **Python verification (`scripts/wave42_42a.py`):** Exited `0`, certifying:
  - $\operatorname{Re}(\lambda_\ell(x)) \ge 1/(3x+1) > 0$ on 135 $(\ell, x)$ pairs including resonant convergent frequencies (`max_formula_err = 0.00e+00`, `max_excess_err = 4.44e-16`),
  - $1 + H_\ell(x) = 0$ on multiples of $3$,
  - $1/x$-background tail $\le 1/(3A)$ beyond $A(1 + |\tau_\ell|)$, ray telescoping `max_err = 3.92e-12`, and exact rational certificate $(97/100)^{23} \approx 0.496306 < 1/2$,
  - `buildUnboundedRunWord` kill inequalities $R_{2^j}(b) \ge 8^{2^j - 1}$ for $j = 0, \dots, 6$ ($L \le 64$) with planted runs of lengths $1, \dots, 6$ of both symbols, prefix rate $0.999999765$ at $N = 10^{10}$, and concrete closed bounded-run certificates $(M, L_0) = (8, 7), (10, 8), (13, 11)$ for $\varepsilon = 0.05, 0.01, 0.001$.
- **Honest distinction on Pillar 2's ray tail:** Because unconditional sub-exponential orbit growth bounds are open, Wave 31B's unconditional dyadic reciprocal bound $\sum_{2^L \le r_t} 1/r_t \le 4\rho_{\mathrm{sc}}^{L+1}/(1 - \rho_{\mathrm{sc}})$ yields uniform-in-$\ell$ $O(1/A)$ ray-tail decay unconditionally at the polynomial threshold $r_t \ge 2^{23 k} \asymp (A(1 + |\tau_\ell|))^{23}$, while the sharp linear threshold $r_t > A(1 + |\tau_\ell|)$ holds unconditionally pointwise and globally for both the $1/x$ background and any ray satisfying $\sum_{r_t > Y} 1/r_t = O(1/Y)$.
