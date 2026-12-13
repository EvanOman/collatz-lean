# Wave 56 Autopsy — BHV `K ≥ K_0` Resurrection Audit, Black-Density Rate Barrier, & Continents 16–17

> **Epistemic Status:** **`KILLED` (`0` mechanisms resurrect under `K ≥ K_0`; Continent 16 rate barrier sealed; all 4 Continent 17 engines `KILLED`)** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 48** in [`docs/STATUS.md`](../../docs/STATUS.md).
> **Companion Executable Gauntlet (`3/3 PASS` through `L = 4096`):** [`scripts/gauntlet_wave56_rate_trap_mpt.py`](../../scripts/gauntlet_wave56_rate_trap_mpt.py) & [`research/experiments/wave56-rate-trap-mpt.md`](../experiments/wave56-rate-trap-mpt.md) (`12.51s`).

---

## 1. Unified `K ≥ K_0` Constraints (`C1–C5`) & Filter Refinement

For any primitive parity word $A = (a_0, \dots, a_{K-1})$ with $S = \sum a_j$, $D = 2^S - 3^K$, $Q(A) = \sum_j 3^{K-1-j} 2^{s_j}$, and $b(A) = |D|/\gcd(|D|, Q)$, "no nontrivial cycles of $3n \pm 1$ with $K \ge K_0$" is the single statement $b(A) > 1$ for all primitive $A$ with $K \ge K_0$ (either sign of $D$).

- **Demotion of `5n + 1` as a pure cycle-finiteness kill switch:** Because $\delta_5 = 1 - H_2(1/\log_2 5) = 0.01391 > 0$ (vs. $\delta_3 = 0.05004$), $5n + 1$ also has heuristically finitely many cycles (Poisson expectation `3.26` for `K = 2..18`, `0.434` for `19..100`, `9×10^{-13}` for `1001..200000`). Thus $5n + 1$ kills only engines that use negative drift.
- **Exact Design Constraints (`C1–C5`) for any `K ≥ K_0` cycle-finiteness engine:**
  - **`C1`:** Must carry a $K$-graded margin (non-positive at $K \le 17$).
  - **`C2`:** Must use $|D| \to \infty$ (breaking $\mathbb{F}_2[t]$ $5n + 1$, where $D = t^{2K} + (t^2 + 1)^K = 1$ at $K = 2^m$).
  - **`C3`:** Must use exact unit coefficients $d_j \equiv 1$ (breaking bounded-offset $3x + d(x)$ with $d_j \in [1, 47]$).
  - **`C4`:** Must not be a restatement of $D \mid Q$ (Test 35).
  - **`C5`:** Must not claim uniform $b \ge D^c$ (unless off-critical; Test 26 already gives primitive ceiling-corridor families with $b(A) = D^{o(1)}$).

---

## 2. Part 1 — Retroactive Resurrection Audit Under `K ≥ K_0`: **ZERO Resurrections**

Three universal large-$K$ kill lemmas close every previously sign-killed route:
1. **`Lemma K-blind` (`[P]`):** Any sign-blind obstruction independent of $K$ claims $K_0 = 1$, still killed by `{5}` and `{17}`.
2. **`Lemma LG` (Local–Global Triviality, `[P]`):** Every word gives a genuine periodic point $x_A = Q/D \in \mathbb{Z}_p$ for every $p \nmid D$ (including $p = 2, 3$); at $p \mid D$ the sole condition is $v_p(Q) \ge v_p(D)$ ($D \mid Q$ restated). Since $\gcd(D, 6) = 1$ has no fixed prime, no fixed modulus obstructs any word at any $K$.
3. **`Lemma SvE` (Statistical vs. Exact, `[P]`):** Equidistribution with relative error $\rho$ excludes fixed points $y_0(w) = x_0(w)$ only if $\rho < 2^{-0.95 L}$ (beyond square-root cancellation), and every cycle sits at height $x_{\min} \le C K^{14.3}$ ($\log x_0 = O(\log L)$), whereas $2^{-c L}$ reaches only $x_0 \ge 2^{(1 - c') L}$.

Consequently, **all 9 audited mechanisms stay dead**: `L1` / `G_m` spectra (`Lemma LG`), `L5b` `βℕ` (passes `Lemma B` + `L4`), `L7b` Steinberg (`e^{-c K}` local biases), `L8` carry-vertex (`Lemma B`: bounded offset alters only a 6-column boundary strip, `0` local charges), `CSR` (`Lemma SvE`), Tao / transfer (Test 28b + `Lemma SvE`), shifted convolutions (`p < 1` + Chowla), and Catalan/BHV (`|D| = 1` irrelevant once $|D| \ge 3^K K^{-13.3}$).

---

## 3. Part 2 — Continent 16: The Black-Density Rate Barrier

Although Wave 56 Track 2 corroborated the empirical black-stay tail all the way to `L = 4096` (`p_blk = 0.03129`, `ρ_MLE = 0.0909 < 1/9`, `max_stay = 5`; `73,435` CF partial quotients matching Gauss–Kuzmin at `0.161×` expected max), **no known theorem proves even a stretched-exponential rate $\exp(-c L^\alpha)$ ($\alpha > 0$) for `CSR` at every $L$**:
- **Reformulation (`[P]`):** A stay of $s$ skeleton steps is a constant `0`- or `2`-run of length $\ge 2s$ in the $3$-adic digits of $c \cdot 2^{-n}$ along the critical line (equivalently a constant run in the $2$-adic digits of $-c \cdot 3^{-D}$ near $n$) — Erdős–Lagarias territory.
- **Machinery Kills (`[P]`):**
  1. *Bourgain–Gamburd / BGK / Varjú:* `z ↦ 2^{G_m} z` is abelian with zero translation and deterministic start (`r = 1` is black to its wall); BGK needs $|H| \ge q^\delta$ vs. $\sqrt{L} = (\log q)^{1/2}$.
  2. *Korobov / Shparlinski / Bourgain short sums:* Uniform bounds fail for $N < \log_2 q$ (`a = 1` stays black); known ranges need $N \ge \exp(c(\log q)^{2/3})$ vs. $\sqrt{L} \ll J$.
  3. *Effective $p$-adic Baker–Yu:* Gives $D \le C J \log L$, weaker than trivial $D \le 4 J$.
  4. *Multi-step `D1` & moments:* Governed by $R = N/(\ell + 1)$; $\mathbb{E}[U^k] \le \mathbb{E}[U]$; $c$-averaging hits Test 46.
- **Exact Rate Hierarchy:** `exp(-c L^α)` requires $\|c \cdot 2^{-n}/3^D\| \ge \exp(-L^{1 - \alpha})$, i.e., **a Lang-type refinement of Ridout with exponent $\delta(H) = (\log H)^{-\alpha} \to 0$** (open even ineffectively!).
- **Two Modest New `CSR` Corollaries Identified (Pending Stage-2 Referee):**
  - **`Q1` (Effective Rate Off Density-Zero Dyadic Scales):** Via Evertse–Schlickewei's $C_1 \delta^{-A}$ bound on $\delta$-exceptional triangles (each affecting $[L_1, 2 L_1 + O(1)]$), $U_K = O((\log L)^{-1/(2A)})$ off at most $O(\sqrt{k})$ of the first $k$ dyadic scales.
  - **`Q2` (Metric Exponential Rate):** By `Theorem A`, for uniform $\eta \bmod 3^{J^*}$ ($J^* \ge K/2 + 2$), $\mathbb{E}_\eta[U_K(\eta)] \le C(1 - 2\gamma/9)^N$ (all but $e^{-cK}$ of $\eta$ decay exponentially, though silent on fixed $c = 2t + 1$).

---

## 4. Part 3 — Continent 17: Four Sign-Symmetric `K ≥ K_0` Engines Killed

| Engine | Verdict | Exact Kill Reason |
|---|---|---|
| **17A** Rotation/height coupling via prime growth of `D = 2^S - 3^K` | **`KILLED`** | Stewart `P^+ ≥ n^{1+c/\log\log n}` is for $a^n - b^n$, not 2-parameter $2^S - 3^K$; `2^{a_j} Q(\mathrm{rot}^{j+1} A) = 3 Q(\mathrm{rot}^j A) + D` collapses all $K$ rotations to **one** mod-$D$ condition; $\sum \ln(1 + 1/(3x_j)) = \Lambda$ gives only upper bound $x_{\min} \le C K^{14.3}$; fails `C3` and `C4`. |
| **17B** Dynamical zeta on anisotropic Banach spaces | **`KILLED`** | On $\mathbb{Z}_2$, $\zeta = 1/(1 - 2z)$ identically (`L3`); on $\Sigma_2 \times \mathbb{R}$, flat trace $\sum_A 2^S/|D|$ never sees $D \mid Q$; isolating integers is $\mathbf{1}_{D \mid Q}$ (Test 35). *(Modest by-product mod Rhin: $N_K \le C K^{14.3}$, giving integer zeta radius $\ge 1$ vs. $\mathbb{F}_2[t]$.)* |
| **17C-i** Number-field norm lift `ℤ[3^{K/S}]` (`(2 - θ) ∣ Q_A(θ, 3)`) | **`KILLED`** | Coefficientwise division by $(2 - X)$ mod $X^S - 3^K$ is literally the Collatz recursion $b_{i-1} = 2 b_i - q_i$, so integrality is $D \mid Q$ (Test 35); passes `Lemma B` (`C3` fails); norm margin $(3^K K)^S / D$ is hopeless. |
| **17C-ii** Baker ceiling (`x_min ≤ C K^{14.3}`) vs. glide floor | **`KILLED`** | Globally implies finite stopping time for all large $x$ (stronger than Collatz); restricted to cycles is $D \mid Q$ (`C4`). Pinpoints exact regime: every cycle word of length $L$ is determined by its first $14.3 \log_2 K + O(1)$ letters (`MPT` at $\varepsilon = 1 - O(\log L / L)$). |
