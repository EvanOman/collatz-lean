# Wave 193B Autopsy & Candidate Dossier #186 — 440 CONTINENTS MILESTONE — Continents C439 & C440 (Elimination Filter Tests 466 & 467)

- **Status:** Both continents **KILLED (`[R]`, 0 LOC Lean)** under `docs/METHODOLOGY.md` Gate-0 fast-kill control falsification; independent strict-C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`) replay verified (`C439`: `6.78 s`, `0` discrepancies; `C440`: `10.44 s`, `0` discrepancies).
- **Part I — Continent C439 (Test 466):** Iwahori–Hecke Algebras $H_n(q)$, Hoefsmit / Young Seminormal Irreps Beyond Temperley–Lieb, Ocneanu Universal Markov Trace & Two-Variable HOMFLY-PT / Alexander–Conway Polynomials.
- **Part II — Continent C440 (Test 467 — 440 Continents Milestone):** Fusion & Unitary Modular Tensor Categories (`Fib`, `Ising`, `SU(2)_3`, `SU(2)_4`), Pentagon/Hexagon Coherence, Verlinde Fusion, Ng–Schauenburg Congruence Kernels & Anyon Braiding.

---

## Part I — Continent C439 (Test 466)

# Wave 193B-A (`C439`, Test `466`): Iwahori–Hecke Algebras $H_n(q)$, Young Seminormal Representations $S^\lambda(q)$ (Beyond Temperley–Lieb), Ocneanu Universal Markov Trace $\tau_{q,z}$ & Two-Variable HOMFLY-PT / Alexander–Conway Link Polynomials

**Continent:** `C439` — Iwahori–Hecke Algebras $H_n(q)$, Full Hoefsmit / Young Seminormal Irreducible Representations $S^\lambda(q)$ (Strictly Beyond the Temperley–Lieb Quotient $\mathrm{TL}_n(q)$), Ocneanu Universal Markov Trace $\tau_{q, \zeta}$, Hecke Duality Involution $\iota(T_i) = -q T_i^{-1}$, Two-Variable HOMFLY-PT Polynomials $P_L(v, z)$, Alexander–Conway Polynomials $\nabla_L(z)$, and Exact Integer Knot Determinants $\Delta_L(-1)$  
**Elimination Filter Entry:** **Test `466` — `KILLED` (`0` LOC Lean, Negative Barrier `[P][C][R]`)**  
**Epistemic Legend:** `[P]` Proved mathematical theorem with complete self-contained proof; `[C]` Exact / high-precision computation reproduced by `replay.sh` (`0` discrepancies across all three C11 instruments compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, run under `ulimit -v 240000` and `timeout 12s` per binary, total wall time `6.705 s`, exit `0`); `[R]` Refuted / killed obstruction mechanism; `[H]` Open structural note.

---

## Executive Summary

1. **Verdict (`[R]`, Test `466` KILLED, `0` LOC Lean):** Passing strictly beyond the Temperley–Lieb / Jones quotient $\mathrm{TL}_4(q)$ ($\dim = 14$) into the full $24$-dimensional Iwahori–Hecke algebra $H_4(q)$ — activating the strictly non-TL dual-hook irrep $S^{(2,1,1)}(q)$ ($\dim = 3$) and sign irrep $S^{(1^4)}(q)$ ($\dim = 1$), the full $5$-sector Ocneanu universal Markov trace $\tau_{q,\zeta}$, two-variable chiral HOMFLY-PT polynomials $P_L(v, z)$, Alexander–Conway polynomials $\nabla_L(z)$, and exact integer knot determinants $|\Delta_L(-1)|$ — yields **no obstruction** to nontrivial `3x+1` cycles or divergent orbits without failing mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+13`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `Geom(1/2)` RW) and exact cyclic null ensembles ($\mathcal{P}(\mathbf{v})$, $\mathcal{G}(L, S)$):
   - **Exact $H_4(q)$ Artin–Wedderburn Decomposition, Ocneanu Trace & HOMFLY-PT / Conway Benchmarks (`[P1a]`, `[C]`):** All 5 Hoefsmit / Young seminormal irreps $S^\lambda(q)$ ($\lambda \vdash 4$) satisfy the quadratic and braid relations (`max_irrep_err = 4.441e-16`), with the $3$-strand $q$-antisymmetrizer $a_{1^3}(q)$ vanishing identically on the three TL irreps `(4), (3,1), (2,2)` ($\le 2.60 \times 10^{-16}$) and remaining strictly active on the two non-TL irreps `(2,1,1), (1^4)` ($\|\rho_\lambda(a_{1^3})\|_F = 3.5185 = q^{-3}[2]_q[3]_q$). Closed-form Ocneanu weights $w_\lambda(q, \zeta)$ sum to $\sum_\lambda f^\lambda w_\lambda = 1$ (`err = 1.110e-16`), match the direct $24$-dimensional recursive Markov trace across all $24$ basis elements (`max_err = 1.332e-15`), satisfy traciality $\tau(T_u T_v) = \tau(T_v T_u)$ on all $576$ basis pairs (`max_err = 3.553e-15`), satisfy the HOMFLY-PT skein relation (`err = 2.776e-16`), and reproduce exact $P_L(v_0, z_0)$, $\nabla_L(z)$, Burau determinant, and integer knot determinant $|\Delta_L(-1)|$ across all 6 benchmark links (`0_1, H_+, 3_1, 3_1*, 4_1, 5_1`, `0` discrepancies, separating chiral `3_1` vs `3_1*` by `|P diff| = 1.359033` at identical `nabla`).
   - **$q \to 1$ Cycle-Count Limit, Prime-Affine $H_p(q)$ Rigidity & $2$-Adic Sylow-$2$ Rigidity (`[P1b]`, `[C]`):** At $q \to 1$, $\tau_{1,\zeta}(T_w) = \zeta^{4 - c(w)}$ across all $24/24$ elements of $S_4$ (`max_err = 1.665e-16`). On prime-affine Syracuse permutations $\alpha_{q,d,v,p} \in S_p$ across all `14` primes $p \in [5, 53]$ ($v = 1..4$), multiplicative scaling $x \mapsto dx \pmod p$ locks cycle type, reflection length $p - c$, Geck–Pfeiffer Ocneanu trace $\zeta^{p-c}$, and Ram Murnaghan–Nakayama $H_p(q)$ Burau/dual-hook characters identically across `3x+1 == 3x-1 == 3x+5 == 3x+13` whenever $p \nmid d$ (`0` failures), with exact identity degeneration at $(p=5, v=3, d=5)$ and $(p=13, v=4, d=13)$ where $p \mid d$ and $q \equiv 2^v \pmod p$. On $2$-adic $\Phi_k^{(q,d)}$ ($k = 2..10$, `5` maps = `45` permutations), strict binary-tree prefix preservation forces $\Phi_k^{(q,d)} \in \mathrm{Aut}(T_k) = \mathrm{Syl}_2(S_{2^k})$ (`0` non-power-of-$2$ cycles, `0` prefix failures) and conjugates all `5` maps identically onto the universal $2$-adic shift (`0` conjugacy failures).
   - **Hecke Duality Involution & Bulk $d$-Blindness (`[P2]`, `[C]`):** Across `400,000` high-altitude $512$-bit steps/ensemble (`4,400,000` steps total across `11` ensembles), the exact Hecke duality involution $\iota(T_i) = -q T_i^{-1}$ locks $\gamma_{(2,1,1)}(\beta; q) = \bar{e}\ln q + \gamma_{(3,1)}(\overline{\beta}; q)$ to `<= 6.58e-15` on every single ensemble. All six `3x+d` maps are **100% bulk $d$-blind** on both valuation-driven (max–min spread `0.00089..0.00160`) and Sturmian MSB-carry-driven (`0.00007..0.00023`) $H_4(q)$ cocycles across `S^{(3,1)}`, `S^{(2,2)}`, and non-TL `S^{(2,1,1)}`, while cleanly separating `SyncVM3(0.25)` (`5.2x–6.2x` spread), `Geom(1/2)` i.i.d. carry RW (`51.0x`), `5x+1` (`287.5x`), `7x+1` (`325.9x`), and carry-free $\mathbb{F}_2[t]$ (`1076.0x`).
   - **Real Primitive Cycles ($L \ge 5, |d| \le 199$, `413` Cycles) (`[P3]`, `[C]`, `[R]`):** Across all `413` primitive cycles (`6,017` nontrivial cyclic shifts verified with `0` ULP canonical failures and `raw_fails = 0`; `8/8` arrangement sensitivity verified) and `8` cyclic HOMFLY-PT / Conway / exact BigInt knot-determinant / non-TL dual-hook / Ocneanu-sector observables, **every single stratum is statistically indistinguishable from both exact nulls $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$**: **pooled `3x+d` Stratum B ($N = 120$) yields `max |Stouffer Z_P| = 1.54` and `max |Stouffer Z_G| = 1.04`**, with **`0 / 80`** Bonferroni-significant Stratum B cells (`0 / 128` across all strata including Stratum A).
2. **Four Unconditional Proved Structural Theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`):**
   - Exact $H_4(q)$ Artin–Wedderburn Ocneanu trace weights, $v \to 1$ non-hook vanishing, exact Burau-determinant factorization of $\nabla_{\widehat{\beta}}(z)$, and exact $3 \times 3$ adjugate 1-jet integer knot determinant formula at $t = -1$ (`[P1a]`).
   - Exact $q \to 1$ reflection-length polynomial $\tau_{1,\zeta}(T_w) = \zeta^{n-c(w)}$, closed-form Ram Murnaghan–Nakayama $H_n(q)$ Burau/dual-hook characters, exact prime-affine $d$-invariance & $p\mid d$ degeneration, and exact $2$-adic Sylow-$2$ containment $\Phi_k^{(q,d)} \in \mathrm{Aut}(T_k) = \mathrm{Syl}_2(S_{2^k})$ (`[P1b]`).
   - Exact algebraic Hecke duality involution $\rho_{\lambda'}(\beta; q) = (-q)^{e(\beta)} P \rho_\lambda(\overline{\beta}; q) P^T$ pairing Burau $S^{(3,1)}(q)$ with non-TL dual-hook $S^{(2,1,1)}(q)$, plus complete high-altitude bulk $d$-blindness (`[P2]`).
   - Exact algebraic conjugacy and cyclic-rotation invariance of all 8 cyclic link/Hecke/non-TL observables on closed $4$-strand cycle braids $\widehat{\beta_4(\mathbf{v})}$ (`[P3]`).

---

## 1. Exact $H_4(q)$ Algebra, Young Seminormal Irreps, Ocneanu Trace & Finite-Modulus Rigidity (`Instrument 1`)

### 1.1 Theorem `[P1a]` — Exact Artin–Wedderburn Ocneanu Weights, HOMFLY-PT Skein Relation & Alexander–Conway / Knot-Determinant Reductions

Let $H_n(q)$ be the Iwahori–Hecke algebra over $\mathbb{C}$ (generic $q \neq 0$) generated by $T_1, \dots, T_{n-1}$ subject to $(T_i - q)(T_i + 1) = 0$, $T_i T_{i+1} T_i = T_{i+1} T_i T_{i+1}$, and $T_i T_j = T_j T_i$ ($|i - j| \ge 2$). Let $\tau_{q, \zeta}: \bigcup_{n \ge 1} H_n(q) \to \mathbb{C}$ be Ocneanu's unique normalized Markov trace ($\tau(1) = 1$, $\tau(ab) = \tau(ba)$, $\tau(x T_n) = \zeta\,\tau(x)$ for $x \in H_n(q)$).

**Theorem `[P1a]` (Artin–Wedderburn Ocneanu Decomposition, HOMFLY-PT Skein Law & Exact Conway / Determinant Reductions):**
1. **Hoefsmit / Young Orthogonal Irreps & Exact Non-TL Complement:** For $q > 0$, the five irreducible representations $\rho_\lambda: H_4(q) \to M_{f^\lambda}(\mathbb{R})$ indexed by $\lambda \vdash 4$ (`(4)` dim $1$, `(3,1)` dim $3$, `(2,2)` dim $2$, `(2,1,1)` dim $3$, `(1^4)` dim $1$; $\sum (f^\lambda)^2 = 24$) are realized by real symmetric matrices in the $\mathrm{SYT}(\lambda)$ basis with axial distance $d = c_t(i+1) - c_t(i)$:
   $$(\rho_\lambda(T_i))_{t,t} = \frac{q - 1}{1 - q^{-d}}, \qquad (\rho_\lambda(T_i))_{t, s_i t} = \sqrt{q\,\frac{(q^{d+1}-1)(q^{d-1}-1)}{(q^d - 1)^2}} \quad (|d| \ge 2),$$
   and diagonal entries $q$ ($d = +1$) or $-1$ ($d = -1$). The $3$-strand $q$-antisymmetrizer $a_{1^3}(q) := \sum_{w \in S_3} (-q)^{-\ell(w)} T_w$ satisfies $\rho_\lambda(a_{1^3}(q)) = 0$ identically on the three Temperley–Lieb irreps $\lambda \in \{(4), (3,1), (2,2)\}$ ($1^2 + 3^2 + 2^2 = 14 = C_4 = \dim \mathrm{TL}_4(q)$), and $\|\rho_\lambda(a_{1^3}(q))\|_F = q^{-3}[2]_q[3]_q > 0$ on the two strictly non-TL irreps $\lambda \in \{(2,1,1), (1^4)\}$ ($3^2 + 1^2 = 10$).
2. **Closed-Form Ocneanu Weights & HOMFLY-PT Skein Relation:** With $[k]_q = (q^k-1)/(q-1)$, $n(\lambda) = \sum_{r \ge 1} (r-1)\lambda_r$, and $f_c(q) := (q^c - 1)/(q - 1)$, the Artin–Wedderburn decomposition $\tau_{q, \zeta}(h) = \sum_{\lambda \vdash n} w_\lambda(q, \zeta)\,\mathrm{tr}(\rho_\lambda(h))$ has exact closed-form weights
   $$w_\lambda(q, \zeta) = \frac{q^{n(\lambda)}}{\prod_{\square \in \lambda} [h(\square)]_q} \prod_{\square \in \lambda \setminus \{(1,1)\}} \bigl(1 + f_{c(\square)}(q)\,\zeta\bigr), \qquad \sum_{\lambda \vdash n} f^\lambda w_\lambda(q, \zeta) = 1.$$
   Explicitly for $n = 4$:
   $$\begin{aligned}
   w_{(4)} &= \frac{(1+\zeta)(1+[2]_q\zeta)(1+[3]_q\zeta)}{[2]_q[3]_q[4]_q}, &
   w_{(3,1)} &= \frac{q(1+\zeta)(1+[2]_q\zeta)(1 - q^{-1}\zeta)}{[2]_q[4]_q}, \\
   w_{(2,2)} &= \frac{q^2(1+\zeta)(1 - q^{-1}\zeta)}{[2]_q^2[3]_q}, &
   w_{(2,1,1)} &= \frac{q^3(1+\zeta)(1 - q^{-1}\zeta)(1 - q^{-2}[2]_q\zeta)}{[2]_q[4]_q}, \\
   w_{(1^4)} &= \frac{q^6(1 - q^{-1}\zeta)(1 - q^{-2}[2]_q\zeta)(1 - q^{-3}[3]_q\zeta)}{[2]_q[3]_q[4]_q}.
   \end{aligned}$$
   Setting $z = q^{1/2} - q^{-1/2}$, $\zeta = \frac{q - 1}{1 - v^2}$, $A = v q^{-1/2}$, $B = \frac{v^{-1} - v}{z}$, the closed-braid functional $P_{\widehat{\beta}}(v, z) := A^{e(\beta)} B^{n-1} \tau_{q,\zeta}(\pi(\beta))$ is invariant under both Markov moves and satisfies the exact two-variable HOMFLY-PT skein relation $v^{-1} P_{L_+} - v P_{L_-} = z P_{L_0}$ with $P_{\text{unknot}} = 1$.
3. **Alexander–Conway Hook Collapse, Burau Factorization & Exact Integer Knot Determinant:** In the $v \to 1$ specialization, the $(1 - v^2)^{n-1}$ denominator of $w_\lambda(q, v)$ cancels $B^{n-1}$ cleanly, while every non-hook partition contains the box $(2,2)$ of content $0$ (contributing a factor $q^0 - v^2 = 1 - v^2 = 0$), forcing $B^{n-1} w_{(2,2)}(q, 1) = 0$. The remaining $n$ hook weights collapse identically to $\lim_{v\to 1} B^{n-1} w_{(n-k, 1^k)}(q, v) = (-1)^k q^{(n-1)/2}/[n]_q$, yielding the exact exterior-power Burau factorization
   $$\nabla_{\widehat{\beta}}(z) = P_{\widehat{\beta}}(1, z) = \frac{q^{(n-1 + e(\beta))/2}}{[n]_q} \det\!\bigl(I_{n-1} - q^{-e(\beta)} \rho_{(n-1, 1)}(\beta)\bigr).$$
   For $n = 4$ at $z = 2i$ ($t = q^{-1} = -1$), $[4]_t = (1+t)(1+t^2)$ has a simple root with derivative $[4]'_{-1} = 2$. Propagating the integral reduced Burau $1$-jet $(M(-1), M'(-1)) \in M_3(\mathbb{Z})^2$ along $\beta \in B_4$ yields the exact integer knot determinant via Jacobi's adjugate formula:
   $$|\Delta_{\widehat{\beta}}(-1)| = |\nabla_{\widehat{\beta}}(2i)| = \left|\frac{1}{2}\,\mathrm{tr}\!\Bigl(\mathrm{adj}\bigl(I_3 - M(-1)\bigr)\bigl(-M'(-1)\bigr)\Bigr)\right| \in \mathbb{Z}_{\ge 0}.$$

*Proof.* (1) For any $2 \times 2$ block on $\{t, s_i t\}$, $a(d) + a(-d) = (q-1)(\frac{q^d}{q^d-1} - \frac{1}{q^d-1}) = q - 1$ and $a(d)a(-d) - b(d)^2 = -\frac{q^d(q-1)^2 + q(q^{d+1}-1)(q^{d-1}-1)}{(q^d-1)^2} = -q$, establishing the quadratic relation; Yang–Baxter verification on adjacent SYT triples follows Hoefsmit's orthogonal seminormal construction. Since $a_{1^3}(q) T_i = -a_{1^3}(q)$ ($i = 1, 2$), $a_{1^3}(q)$ projects onto the $H_3(q)$-sign isotypic component, whose multiplicity in $\mathrm{Res}_{H_3}^{H_4} S^\lambda(q)$ is $1$ for $\ell(\lambda) \ge 3$ (`(2,1,1)`, `(1^4)`) and $0$ for $\ell(\lambda) \le 2$ (`(4)`, `(3,1)`, `(2,2)`), with Frobenius norm equal to its sole nonzero eigenvalue $\sum_{w\in S_3} q^{-\ell(w)} = q^{-3}[2]_q[3]_q$. (2) Because $T_i^{-1} = q^{-1}T_i - (1 - q^{-1})$, Markov II stabilization requires $A B \zeta = 1$ and $A^{-1} B (\zeta - q + 1)/q = 1$, solved uniquely by $A = v q^{-1/2}$, $B = (1 - v^2)/(vz)$, $\zeta = (q-1)/(1-v^2)$. Substituting $T_i - q T_i^{-1} = q - 1$ inside $\tau$ and dividing by $q^{1/2}$ produces $(q^{1/2}A)^{-1}P_{L_+} - (q^{1/2}A)P_{L_-} = (q^{1/2}-q^{-1/2})P_{L_0}$, i.e., $v^{-1}P_{L_+} - v P_{L_-} = z P_{L_0}$. The Jones–Ocneanu weights $w_\lambda$ satisfy the branching identity $w_\mu = \sum_{\lambda \supset \mu} w_\lambda$ and $\tau(1) = 1$, uniquely characterizing $\tau_{q,\zeta}$. (3) Substituting $1 + f_c(q)\zeta = (q^c - v^2)/(1 - v^2)$ gives $B^{n-1} w_\lambda(q, v) = \frac{q^{n(\lambda)}}{v^{n-1}z^{n-1}}\frac{\prod_{\square\neq(1,1)}(q^{c(\square)}-v^2)}{\prod_{\square}[h(\square)]_q}$. At $v = 1$, box $(2,2)$ contributes $1 - 1 = 0$, annihilating all non-hooks; on hooks $(n-k, 1^k)$, all arm/leg $[j]_q$ factors and $q^{\pm k(k+1)/2}$ cancel identically, leaving $(-1)^k q^{(n-1)/2}/[n]_q$. Since $\rho_{(n-k, 1^k)}(\beta) \cong q^{e(\beta)} \bigwedge^k(q^{-e(\beta)}\rho_{(n-1,1)}(\beta))$, the alternating trace sum equals $q^{e(\beta)}\det(I_{n-1} - q^{-e(\beta)}\rho_{(n-1,1)}(\beta))$. Finally, for $n = 4$, $\det(I_3 - M(t)) = (1+t)(1+t^2)\Delta_{\widehat{\beta}}(t)\,t^{m}$ vanishes at $t = -1$; applying $\det(A + \epsilon B) = \det(A) + \epsilon\,\mathrm{tr}(\mathrm{adj}(A) B) + O(\epsilon^2)$ and dividing by $[4]'_{-1} = 2$ proves the exact integer formula. $\square$

**Table 1A — Exact $H_4(q)$ Self-Tests & HOMFLY-PT / Alexander–Conway / Knot-Determinant Benchmarks (`[C]`, `inst1_hecke_ocneanu.c`, `0` Discrepancies):**

- **24D Algebra & 5-Irrep Verification ($q = 1.50, \zeta = 0.73$):** `max_alg_err = 0.000e+00`, `max_irrep_err = 4.441e-16`, `wsum_err = 1.110e-16`, Artin–Wedderburn vs 24D recursive Markov trace (`24/24` basis elements) `1.332e-15`, traciality (`576/576` basis pairs) `3.553e-15`, Ram MN check `1.110e-16`, TL antisymmetrizer `(4)=0.00e+00, (3,1)=2.60e-16, (2,2)=2.60e-16` vs non-TL `(2,1,1)=3.5185, (1^4)=3.5185`.

| Benchmark Link ($4$-Strand Closure) | $P_L(e^{0.4}, 1.2)$ | Exact $P$ Err | 24D Rec Err | $\nabla_L(1)$ | Burau Err | Exact $\|\Delta_L(-1)\|$ |
|---|---:|---:|---:|---:|---:|---:|
| Unknot $0_1 = \widehat{\sigma_1\sigma_2\sigma_3}$ | `1.000000` | `4.44e-16` | `3.33e-16` | `1.000000` | `2.22e-16` | **`1`** |
| Hopf Link $H_+ = \widehat{\sigma_1^2\sigma_2\sigma_3}$ | `0.266613` | `2.22e-16` | `0.00e+00` | `1.000000` | `1.11e-16` | **`2`** |
| Right Trefoil $3_1 = \widehat{\sigma_1^3\sigma_2\sigma_3}$ | `2.702828` | `3.55e-15` | `8.88e-16` | `2.000000` | `1.11e-15` | **`3`** |
| Mirror Trefoil $\overline{3_1} = \widehat{\sigma_1^{-3}\sigma_2\sigma_3}$ | `1.343795` | `4.44e-16` | `2.22e-16` | `2.000000` | `1.11e-15` | **`3`** |
| Figure-Eight $4_1 = \widehat{\sigma_1\sigma_2^{-1}\sigma_1\sigma_2^{-1}\sigma_3}$ | `0.234870` | `5.55e-17` | `1.11e-16` | `0.000000` | `1.31e-16` | **`5`** |
| Torus Knot $5_1 = \widehat{\sigma_1^5\sigma_2\sigma_3}$ | `15.739445` | `1.42e-14` | `8.88e-15` | `5.000000` | `1.78e-15` | **`5`** |

- **Additional `[P1a]` Witnesses (`[C]`):** Direct HOMFLY-PT skein residual $|v_0^{-1}P_{3_1} - v_0 P_{0_1} - z_0 P_{H_+}| = 2.776 \times 10^{-16}$; generic Conway at $z = 1.5$: $\nabla_{4_1}(1.5) = -1.250000$ (`err = 6.66e-16`), $\nabla_{5_1}(1.5) = 12.812500$ (`err = 1.78e-15`); chiral separation $3_1$ vs $\overline{3_1}$: $|\nabla\text{ diff}| = 1.55 \times 10^{-15}$ while $|P(v_0, z_0)\text{ diff}| = 1.359033$.

### 1.2 Theorem `[P1b]` — $q \to 1$ Cycle-Count Limit, Prime-Affine $H_p(q)$ Rigidity & $2$-Adic Sylow-$2$ Rigidity

**Theorem `[P1b]` ($q \to 1$ Reflection-Length Polynomial, Prime-Affine $d$-Invariance & $2$-Adic Sylow-$2$ Containment):**
1. **$q \to 1$ Cycle-Count Limit & Ram Hook Characters:** At $q = 1$, $H_n(1) = \mathbb{C}[S_n]$ and the Ocneanu Markov trace reduces to the exact reflection-length / cycle-count polynomial $\tau_{1, \zeta}(T_w) = \zeta^{n - c(w)}$ for all $w \in S_n$. For generic $q$, on any Geck–Pfeiffer minimal-length conjugacy-class representative $w_\mu \in S_n$ with cycle partition $\mu = (\mu_1, \dots, \mu_c) \vdash n$ ($f_1$ fixed points, $c - f_1$ nontrivial cycles), $\tau_{q, \zeta}(T_{w_\mu}) = \zeta^{n - c}$ identically for all $q$, and the Burau and dual-hook $H_n(q)$ characters satisfy the exact closed forms
   $$\chi^{(n-1, 1)}_q(T_{w_\mu}) = (c - 1) q^{n-c} - (c - f_1) q^{n-c-1}, \qquad \chi^{(2, 1^{n-2})}_q(T_{w_\mu}) = (-1)^{n-c}\bigl((c - 1) - (c - f_1) q\bigr).$$
2. **Prime-Affine $H_p(q)$ $d$-Invariance & Exact Degeneration:** For any prime $p \nmid 2q$ and $v \ge 1$, let $\alpha_{q,d,v,p}(x) = (qx + d)2^{-v} \bmod p \in S_p$. Whenever $p \nmid d$, multiplicative scaling $\mu_d(x) = dx \pmod p$ conjugates $\alpha_{q,d,v,p} = \mu_d \alpha_{q,1,v,p} \mu_d^{-1}$ in $S_p$, locking its cycle type $\mu$, reflection length $p - c$, Ocneanu trace $\tau_{q,\zeta}(T_{w_\mu}) = \zeta^{p-c}$, and all Geck–Pfeiffer $H_p(q)$ characters identically across all $d$ with $p \nmid d$. Moreover, if $q \not\equiv 2^v \pmod p$, translation by the unique fixed point locks $\mu$ even for $p \mid d$; degeneration occurs **if and only if** both $p \mid d$ and $q \equiv 2^v \pmod p$, where $\alpha_{q,d,v,p}$ collapses from a $p$-cycle ($p - c = p - 1$) to the identity ($p - c = 0$).
3. **$2$-Adic Sylow-$2$ Containment & Conjugacy Lock:** For every $k \ge 2$ and every odd $(q, d)$, the Lagarias–Bernstein parity-vector bijection $\Phi_k^{(q,d)}: \mathbb{Z}/2^k\mathbb{Z} \to \mathbb{Z}/2^k\mathbb{Z}$ preserves every congruence class modulo $2^j$ ($1 \le j \le k$) and fixes parity modulo $2$. Hence $\Phi_k^{(q,d)}$ lies strictly inside the binary-tree automorphism group $\mathrm{Aut}(T_k) = \mathrm{Syl}_2(S_{2^k})$ (of order $2^{2^k-1}$), every cycle length of $\Phi_k^{(q,d)}$ is a pure power of $2$ dividing $2^{k-1}$, and $\Phi_k^{(q,d)}$ conjugates the $2$-adic dynamics $T_{q,d}$ onto one universal $(q, d)$-independent bit-shift.

*Proof.* (1) Induct on $n$: if $n+1$ is fixed by $w$, $(n+1) - c_{n+1}(w) = n - c_n(w)$; otherwise $w$ is conjugate in $S_{n+1}$ to $u s_n$ ($u \in S_n$) with $c_{n+1}(u s_n) = c_n(u)$, so traciality and the Markov axiom yield $\tau_{1,\zeta}(w) = \zeta\,\tau_{1,\zeta}(u) = \zeta^{(n+1)-c_{n+1}(w)}$. On a disjoint Coxeter-cycle representative $w_\mu = \prod_{j=1}^c c_{\mu_j}$, each cycle $c_r = T_1\cdots T_{r-1}$ multiplies fixed-point basis vectors of the $H_n(q)$-permutation module $V = S^{(n)} \oplus S^{(n-1,1)}$ by $q^{r-1}$ and has trace $q^{r-1} - q^{r-2}$ on its own $r$ coordinates; summing and subtracting $\mathrm{tr}_{(n)}(T_{w_\mu}) = q^{n-c}$ yields $\chi^{(n-1,1)}_q(T_{w_\mu})$, and applying `[P2]` duality $\chi^{\lambda'}_q(T_w) = (-q)^{\ell(w)}\chi^\lambda_{q^{-1}}(T_w)$ yields $\chi^{(2, 1^{n-2})}_q(T_{w_\mu})$. (2) Immediate from $(q(dx)+d)2^{-v} = d((qx+1)2^{-v}) \pmod p$; when $q 2^{-v} \equiv 1 \pmod p$, $\alpha(x) = x + d 2^{-v}$ is a $p$-cycle for $p \nmid d$ and $\mathrm{id}$ for $p \mid d$. (3) Since the first $j$ parity bits of the orbit of $x$ depend solely on $x \bmod 2^j$ and the $j$-th bit is affine with odd slope in bit $j$ of $x$, $\Phi_k^{(q,d)}$ acts as a rooted binary-tree automorphism fixing the root child cosets; $|\mathrm{Aut}(T_k)| = 2^{2^k - 1} = 2^{v_2((2^k)!)}$ makes $\mathrm{Aut}(T_k)$ a Sylow $2$-subgroup of $S_{2^k}$, forcing every cycle length to divide $2^{k-1}$, and $\Phi_k(T_{q,d}(x)) \equiv \Phi_k(x) \gg 1 \pmod{2^{k-1}}$. $\square$

**Table 1B — Exact Verification of `[P1b]` (`[C]`, `inst1_hecke_ocneanu.c`, `0` Discrepancies):**

- **$q \to 1$ Cycle-Count Theorem ($24/24$ elements of $S_4$):** `max_exact_err(q=1) = 1.665e-16`, `max_limit_err(q=1+1e-7) = 2.526e-07`.
- **Prime-Affine $H_p(q=1.5)$ Rigidity (`14` primes $p \in [5, 53]$, $v = 1..4$):** **`0` $d$-invariance failures** across all pairs with $p \nmid d$ (`3x+1 == 3x-1 == 3x+5 == 3x+13`); **exact `2` identity degenerations** at `(p=5, v=3, 3x+5 == 3x+0: p-c drops 4 -> 0)` and `(p=13, v=4, 3x+13 == 3x+0: p-c drops 12 -> 0)`.

| $k$ | $2^k$ | `3x+1` $(2^k-c, \mathrm{ord})$ | `3x-1` $(2^k-c, \mathrm{ord})$ | `3x+5` $(2^k-c, \mathrm{ord})$ | `5x+1` $(2^k-c, \mathrm{ord})$ | `7x+1` $(2^k-c, \mathrm{ord})$ | $\mathrm{Syl}_2$ / $2$-Adic Conj |
|---:|---:|:---:|:---:|:---:|:---:|:---:|:---:|
| 2 | 4 | `(0, 2^0)` | `(1, 2^1)` | `(0, 2^0)` | `(1, 2^1)` | `(0, 2^0)` | **EXACT** |
| 3 | 8 | `(1, 2^1)` | `(4, 2^2)` | `(1, 2^1)` | `(3, 2^1)` | `(1, 2^1)` | **EXACT** |
| 4 | 16 | `(3, 2^1)` | `(10, 2^2)` | `(5, 2^2)` | `(7, 2^1)` | `(5, 2^2)` | **EXACT** |
| 5 | 32 | `(9, 2^2)` | `(22, 2^2)` | `(15, 2^2)` | `(17, 2^2)` | `(13, 2^2)` | **EXACT** |
| 6 | 64 | `(25, 2^2)` | `(48, 2^3)` | `(39, 2^3)` | `(41, 2^3)` | `(31, 2^2)` | **EXACT** |
| 7 | 128 | `(65, 2^3)` | `(100, 2^3)` | `(89, 2^3)` | `(93, 2^4)` | `(73, 2^3)` | **EXACT** |
| 8 | 256 | `(151, 2^4)` | `(208, 2^4)` | `(195, 2^4)` | `(205, 2^5)` | `(165, 2^3)` | **EXACT** |
| 9 | 512 | `(347, 2^5)` | `(430, 2^4)` | `(417, 2^4)` | `(441, 2^6)` | `(363, 2^4)` | **EXACT** |
| 10 | 1024 | `(771, 2^6)` | `(888, 2^5)` | `(875, 2^5)` | `(929, 2^7)` | `(787, 2^5)` | **EXACT** |

- **Summary (`k = 2..10`, `5` maps = `45` permutations):** `non-Syl2 = 0`, `prefix_fails = 0`, `2-adic_conj_fails = 0`.

---

## 2. Non-TL Dual-Hook $S^{(2,1,1)}(q)$ vs Burau $S^{(3,1)}(q)$ Walks & Hecke Duality (`Instrument 2`)

### 2.1 Theorem `[P2]` — Exact Hecke Duality Involution & Complete High-Altitude Bulk $d$-Blindness

Define the $4$-strand braid cocycle alphabet $W(v) \in B_4$ on valuations $v \ge 1$ by $W(1) = \sigma_1\sigma_2$ (writhe $+2$), $W(2) = \sigma_3\sigma_2^{-1}$ ($0$), $W(3) = \sigma_1^{-1}\sigma_3^{-1}$ ($-2$), $W(4) = \sigma_2\sigma_3^{-1}$ ($0$), $W(\ge 5) = \sigma_1^{-1}\sigma_2^{-1}\sigma_3$ ($-1$), and the binary MSB-carry cocycle $W_c(b_t)$ ($b_t = c_t - \lfloor \log_2 q \rfloor \in \{0, 1\}$) by $W_c(0) = \sigma_1\sigma_2$, $W_c(1) = \sigma_3\sigma_2^{-1}$.

**Theorem `[P2]` (Exact Hecke Duality Involution Pairing & Bulk $d$-Blindness):**
1. **Exact Hecke Duality Involution:** The map $\iota(T_i) := -q T_i^{-1} = (q - 1) - T_i$ extends uniquely to an involutive algebra automorphism $\iota \in \mathrm{Aut}(H_n(q))$. On every Hoefsmit / Young orthogonal irrep ($q > 0$), $\rho_\lambda(T_i^{-1}; q) = \rho_\lambda(T_i; q^{-1})$ holds entrywise, and transposing SYTs with the signed-permutation orthogonal matrix $P_\lambda$ ($P_{(3,1)} = \mathrm{anti\text{-}diag}(1, -1, 1)$, $P_{(2,2)} = \bigl(\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\bigr)$, $P_{(4)} = [1]$) satisfies the exact similarity
   $$\rho_{\lambda'}(T_i; q) = -q\,P_\lambda\,\rho_\lambda(T_i^{-1}; q)\,P_\lambda^T = P_\lambda\bigl((q-1)I - \rho_\lambda(T_i; q)\bigr)P_\lambda^T \qquad (\forall i = 1, \dots, n-1).$$
   Consequently, for **every** braid word $\beta \in B_n$ of writhe $e(\beta)$ and its mirror $\overline{\beta}$ (every crossing $\sigma_i \leftrightarrow \sigma_i^{-1}$ flipped),
   $$\rho_{\lambda'}(\beta; q) = (-q)^{e(\beta)} P_\lambda\,\rho_\lambda(\overline{\beta}; q)\,P_\lambda^T,$$
   locking the Burau irrep $S^{(3,1)}(q)$ and the strictly non-TL dual-hook irrep $S^{(2,1,1)}(q)$ via the exact finite- and asymptotic-horizon Lyapunov identity
   $$\gamma_{(2,1,1)}(\beta; q) = \bar{e}\,\ln q + \gamma_{(3,1)}(\overline{\beta}; q).$$
2. **Complete High-Altitude Bulk $d$-Blindness:** On high-altitude odd $q x + d$ orbits ($X_t \gg |d|$), the $2$-adic valuation stream converges to i.i.d. $\mathrm{Geom}(1/2)$ and the MSB carry bit $b_t = \mathbf{1}[\{\log_2 X_t\} \in [1 - \{\log_2 q\}, 1)]$ obeys the Sturmian irrational rotation $m_{t+1} = (m_t + \{\log_2 q\}) \bmod 1 + O(|d|/X_t)$. Therefore all valuation-driven and carry-driven $H_4(q)$ Furstenberg–Kesten Lyapunov exponents across $S^{(3,1)}(q)$, $S^{(2,2)}(q)$, and non-TL $S^{(2,1,1)}(q)$ are **100% independent of $d$** across all odd $d$.

*Proof.* (1) $(\iota(T_i) - q)(\iota(T_i) + 1) = (-T_i - 1)(q - T_i) = (T_i - q)(T_i + 1) = 0$, and $\iota(T_i)\iota(T_{i+1})\iota(T_i) = (-q)^3(T_i T_{i+1} T_i)^{-1} = (-q)^3(T_{i+1}T_i T_{i+1})^{-1} = \iota(T_{i+1})\iota(T_i)\iota(T_{i+1})$, so $\iota \in \mathrm{Aut}(H_n(q))$ with $\iota^2 = \mathrm{id}$. Entrywise $T_i^{-1}$ has diagonal $q^{-1}\frac{q-1}{1-q^{-d}} - (1-q^{-1}) = \frac{q^{-1}-1}{1-q^d} = a(d; q^{-1})$ and off-diagonal $q^{-1}b(d; q) = b(d; q^{-1})$. Transposing $t \mapsto t'$ negates axial distance $d \mapsto -d$, matching $(q-1) - a(d) = a(-d)$, while the sign alternation of $P_\lambda$ across every adjacent SYT pair flips $-b(d) \mapsto +b(d)$. Since $P_\lambda$ is orthogonal, $\|\rho_{(2,1,1)}(\beta_N) u\|_2 = q^{e(\beta_N)} \|\rho_{(3,1)}(\overline{\beta}_N) (P_{(3,1)}^T u)\|_2$ identically for every $N \ge 1$. (2) Immediate from $|d|/X_t \to 0$ and the unique ergodicity of irrational rotation by $\{\log_2 q\}$. $\square$

### 2.2 Exact Self-Tests & High-Altitude Bulk Verification (`[C]`, `inst2_hecke_walks.c`)

- **Exact Duality Self-Test (`q = 1.50`):** $\max|\rho_\lambda(T_i^{-1}; q) - \rho_\lambda(T_i; q^{-1})| = 2.220 \times 10^{-16}$; $\max|\rho_{\lambda'}(T_i; q) + q P_\lambda \rho_\lambda(T_i^{-1}; q) P_\lambda^T| = 2.776 \times 10^{-16}$; $200$-step chiral Lyapunov pairing residual $|\gamma_{(2,1,1)}(\beta) - (\bar{e}\ln q + \gamma_{(3,1)}(\overline{\beta}))| = 4.857 \times 10^{-17}$.

**Table 2 — Bulk $H_4(q = 1.5)$ Valuation- and Carry-Driven Lyapunov Exponents (`[C]`, `400,000` Steps/Ensemble = `1,000` Orbits $\times$ `400` Steps, $512$-Bit Starts in Exact $1024$-Bit Register):**

| Ensemble | $\gamma_{(3,1)}^{\mathrm{val}}$ | $\gamma_{(2,2)}^{\mathrm{val}}$ | $\gamma_{(2,1,1)}^{\mathrm{val}}$ | $\gamma_{(3,1)}^{\mathrm{car}}$ | $\gamma_{(2,2)}^{\mathrm{car}}$ | $\gamma_{(2,1,1)}^{\mathrm{car}}$ | $\mathbb{E}[b_c]$ | Exact `DualErr` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | `0.23389` | `0.17620` | `0.13536` | `0.24620` | `0.17396` | `0.15340` | `0.5850` | `3.22e-15` |
| `3x-1` | `0.23326` | `0.17627` | `0.13481` | `0.24626` | `0.17401` | `0.15354` | `0.5850` | `2.97e-15` |
| `3x+5` | `0.23330` | `0.17612` | `0.13511` | `0.24622` | `0.17411` | `0.15351` | `0.5850` | `1.17e-15` |
| `3x-5` | `0.23280` | `0.17596` | `0.13505` | `0.24619` | `0.17415` | `0.15351` | `0.5850` | `2.30e-15` |
| `3x+7` | `0.23273` | `0.17544` | `0.13428` | `0.24622` | `0.17398` | `0.15345` | `0.5850` | `6.11e-16` |
| `3x+13` | `0.23229` | `0.17538` | `0.13452` | `0.24620` | `0.17399` | `0.15363` | `0.5850` | `2.53e-15` |
| `5x+1` | `0.23241` | `0.17531` | `0.13456` | **`0.38635`** | **`0.38665`** | **`0.22074`** | `0.3221` | `3.47e-15` |
| `7x+1` | `0.23311` | `0.17552` | `0.13513` | **`0.11968`** | **`0.08641`** | **`0.07705`** | `0.8074` | `6.58e-15` |
| $\mathbb{F}_2[t]$ | `0.23291` | `0.17598` | `0.13510` | **`0.81093`** | **`0.40546`** | **`0.40546`** | `0.0000` | `2.80e-15` |
| `SyncVM3(0.25)` | **`0.24383`** | `0.17490` | **`0.14097`** | `0.24620` | `0.17410` | `0.15352` | `0.5850` | `6.94e-16` |
| `Geom(1/2)` RW | `0.23345` | `0.17660` | `0.13557` | **`0.25845`** | **`0.18922`** | **`0.14145`** | `0.5855` | `5.02e-15` |

- **Bulk $d$-Blindness vs Positive-Control Separation (`[C]`, `[R]`):** Across all six `3x+d` maps, max–min spreads are `0.00160 / 0.00089 / 0.00108` (valuation) and `0.00007 / 0.00019 / 0.00023` (carry) — complete $d$-blindness — while every positive control is cleanly separated: `SyncVM3(0.25)` by `+0.00994` (`6.2x` spread) on `(3,1)` and `+0.00561` (`5.2x`) on non-TL `(2,1,1)`; `Geom(1/2)` i.i.d. carry RW by `-0.01195` (`51.0x`, cleanly separating Sturmian from i.i.d. carries); `5x+1` by `+0.06734` (`287.5x`); `7x+1` by `-0.07635` (`325.9x`); and $\mathbb{F}_2[t]$ by `+0.25206` (`1076.0x`, hitting the exact analytical eigenvalues $2\ln 1.5 = 0.81093$ and $\ln 1.5 = 0.40547$).

---

## 3. Cyclic HOMFLY-PT, Alexander–Conway & Non-TL Hook Atlas on Real Primitive Cycles (`Instrument 3`)

### 3.1 Theorem `[P3]` — Exact Cyclic-Rotation Invariance & Arrangement Sensitivity on Closed Cycle Braids

For any primitive parity vector $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$, form the non-commuting $4$-strand cycle braid $\beta_4(\mathbf{v}) := W(v_0) W(v_1) \cdots W(v_{L-1}) \in B_4$ and its closed link $\widehat{\beta_4(\mathbf{v})}$. Define the `8` normalized cyclic observables:
1. `conway_log`: $\frac{1}{L}\ln(|\nabla_{\widehat{\beta_4}}(1)| + 10^{-12})$ (exact $v=1, z=1$ specialization);
2. `knot_det_log`: $\frac{1}{L}\ln(|\Delta_{\widehat{\beta_4}}(-1)| + 10^{-12})$ (exact $1024$-bit integer knot determinant via `[P1a](3)`);
3. `homfly_log`: $\frac{1}{L}\ln(|P_{\widehat{\beta_4}}(v_0, z_0)| + 10^{-12})$ at $(v_0, z_0) = (e^{0.4}, 1.2)$;
4. `homfly_chiral`: $\frac{1}{L}\ln\frac{|P_{\widehat{\beta_4}}(v_0, z_0)| + 10^{-12}}{|P_{\widehat{\beta_4}}(v_0^{-1}, z_0)| + 10^{-12}}$;
5. `hook211_lyap`: $\frac{1}{L}\ln\rho(\rho_{(2,1,1)}(\beta_4))$ at $q = 1.5$ (strictly non-TL dual-hook spectral Lyapunov exponent);
6. `burau_dual_rat`: $\frac{1}{L}\ln\bigl(\rho(\rho_{(3,1)}(\beta_4)) / \rho(\rho_{(2,1,1)}(\beta_4))\bigr)$ at $q = 1.5$;
7. `ocneanu_ent`: normalized $5$-sector Ocneanu Wedderburn trace entropy $-\frac{1}{\ln 5}\sum_{\lambda\vdash 4} p_\lambda \ln p_\lambda$ with $p_\lambda \propto |w_\lambda \mathrm{tr}(\rho_\lambda(\beta_4))|$ at $(q = 1.5, v_0 = e^{0.4})$;
8. `nontl_frac`: strictly non-TL sector trace-weight fraction $p_{(2,1,1)} + p_{(1^4)}$ at $(q = 1.5, v_0 = e^{0.4})$.

**Theorem `[P3]` (Exact Algebraic Cyclic-Rotation Invariance & Arrangement Sensitivity):**
Under any cyclic rotation $\mathbf{v} \mapsto \sigma^j \mathbf{v}$, the braid $\beta_4(\sigma^j \mathbf{v}) = h_j^{-1}\beta_4(\mathbf{v})h_j$ ($h_j = \prod_{t=0}^{j-1} W(v_t) \in B_4$) is conjugate in $B_4$ to $\beta_4(\mathbf{v})$. Consequently:
1. Its closure $\widehat{\beta_4(\sigma^j \mathbf{v})}$ is ambient-isotopic to $\widehat{\beta_4(\mathbf{v})}$ (Markov I), and every irrep matrix $\rho_\lambda(\beta_4(\sigma^j\mathbf{v}))$ is similar to $\rho_\lambda(\beta_4(\mathbf{v}))$, rendering all `8` observables **exact cyclic-rotation invariants** even prior to canonical lexicographic rooting (and **bit-exact `0` ULP** after canonical rooting on primitive $\mathbf{v}$).
2. Because $W(1), W(2), W(3), W(4), W(\ge 5)$ generate a non-Abelian subgroup of $B_4$ acting non-commutatively on all three non-1D irreps `(3,1), (2,2), (2,1,1)`, all `8` observables remain **genuinely arrangement-sensitive** across non-cyclic permutations of $\mathbf{v}$.

*Proof.* Matrix similarity preserves $\mathrm{tr}(\rho_\lambda(\cdot))$, characteristic polynomials (hence spectral radii $\rho(\rho_\lambda(\cdot))$), and the $1$-jet determinant identity $\det(I_3 - M(t))$ identically. Since $\mathbf{v}$ is primitive, its $L$ cyclic shifts are pairwise distinct, making the lexicographically minimal rotation unique and strictly rotation-invariant. Non-commutativity of $W(1) = \sigma_1\sigma_2$ and $W(2) = \sigma_3\sigma_2^{-1}$ (e.g., $\mathrm{tr}\,\rho_{(2,1,1)}(W(1)^2 W(2)^2) \neq \mathrm{tr}\,\rho_{(2,1,1)}((W(1)W(2))^2)$) establishes genuine arrangement sensitivity, explicitly witnessed below. $\square$

### 3.2 Complete Real-Cycle Atlas & Stouffer $Z$-Score Battery (`[C]`, `[R]`, `inst3_cycle_hecke.c`)

Enumerating all primitive positive odd cycles ($L \ge 5$, $|d| \le 199$, $\gcd(q, |d|) = \gcd(x_{\min}, |d|) = 1$, `max_xmin = 16,099`) yields **`413` primitive cycles**: `3x+d (d>0)` (`92` Str.A, `41` Str.B), `3x+d (d<0)` (`0` Str.A [proved empty], `79` Str.B; pooled `3x+d` Str.B $N = 120$), `5x+d` (`44` Str.A, `95` Str.B), and `7x+d` (`14` Str.A, `48` Str.B).

**Self-Test Verification (`[C]`, `0` Discrepancies):**
- Full $24$D recursive Ocneanu vs $5$-sector Artin–Wedderburn (`5` cycles, $L \le 7$): **`max_err = 4.996e-16`**.
- Burau determinant vs $4$-hook Artin–Wedderburn Alexander–Conway $\nabla_{\widehat{\beta}}(1)$ (`276` cycles, $L \le 14$, `43` exact integer zeros): **`max_rel = 6.840e-15`**.
- Exact $1024$-bit BigInt integer knot determinant $|\Delta_{\widehat{\beta}}(-1)| \in \mathbb{Z}_{\ge 0}$ vs Richardson complex limit near $t = -1$ (`276` cycles): **`max_rel = 4.675e-09`**.
- Canonical bit-exact cyclic-rotation invariance across all **`6,017` nontrivial shifts** on all `413` cycles: **`0` ULP failures**.
- Raw (un-canonicalized) algebraic conjugacy max error across all `8` observables: `conway_log = 2.27e-14`, `knot_det_log = 0.00e+00`, `homfly_log = 6.95e-14`, `homfly_chiral = 6.93e-14`, `hook211_lyap = 1.64e-09`, `burau_dual_rat = 2.99e-09`, `ocneanu_ent = 1.72e-14`, `nontl_frac = 1.20e-14` (**`0` failures**).
- Arrangement-sensitivity witness (`3x+5`, $x_{\min}=187, L=17, S=27$ vs sorted multiset $\mathbf{v}$): **`8/8` observables shifted** (`conway_log`: `0.4246 -> 0.5492`, `knot_det_log`: `0.1223 -> 0.2872`, `homfly_log`: `0.8256 -> 1.1074`, `homfly_chiral`: `0.6707 -> 0.8276`, `hook211_lyap`: `0.1908 -> 0.2464`, `burau_dual_rat`: `0.1670 -> 0.2434`, `ocneanu_ent`: `0.9222 -> 0.5890`, `nontl_frac`: `0.3412 -> 0.1347`).

**Table 3A — Stouffer $Z$-Scores (`Mean` / $Z_{\mathcal{P}(\mathbf{v})}$ / $Z_{\mathcal{G}(L,S)}$, `MC = 120` Null Draws Each) Across All Strata (`[C]`, `[R]`):**

| Observable | `3x+d` ($d>0$) Str A ($N=92$) | `3x+d` ($d>0$) Str B ($N=41$) | `3x+d` ($d<0$) Str B ($N=79$) | **`3x+d` Pooled Str B ($N=120$)** | `5x+d` Str A ($N=44$) | `5x+d` Str B ($N=95$) | `7x+d` Str A ($N=14$) | `7x+d` Str B ($N=48$) |
|---|---|---|---|---|---|---|---|---|
| `conway_log` | `0.224` / `+0.19` / `+1.07` | `0.185` / `-0.33` / `+0.76` | `0.210` / `-0.05` / `-0.35` | **`0.202` / `-0.24` / `+0.16`** | `-0.556` / `-1.98` / `-2.74` | `-0.310` / `+0.91` / `+0.54` | `-0.864` / `-0.72` / `-1.16` | `-1.755` / `-2.38` / `-2.40` |
| `knot_det_log` | `0.226` / `+0.44` / `+0.97` | `0.104` / `+0.70` / `+1.05` | `-0.068` / `-1.50` / `-1.89` | **`-0.009` / `-0.81` / `-0.91`** | `-0.263` / `-1.08` / `-1.64` | `-0.082` / `+0.47` / `-0.04` | `-0.743` / `-1.24` / `-1.43` | `-1.198` / `-1.22` / `-1.74` |
| `homfly_log` | `0.411` / `+0.06` / `+0.01` | `0.630` / `+1.19` / `+1.24` | `0.626` / `+0.37` / `-0.00` | **`0.627` / `+1.00` / `+0.73`** | `0.241` / `-1.07` / `+0.07` | `0.252` / `+0.64` / `-0.11` | `0.190` / `+0.37` / `+0.83` | `-0.045` / `-0.15` / `-1.12` |
| `homfly_chiral` | `0.318` / `+0.06` / `-0.29` | `0.525` / `+0.87` / `+1.30` | `0.516` / `-0.11` / `-0.19` | **`0.519` / `+0.42` / `+0.61`** | `0.209` / `+0.73` / `+1.37` | `0.175` / `+0.53` / `-0.69` | `0.227` / `+1.54` / `+2.39` | `0.038` / `+0.42` / `+0.75` |
| `hook211_lyap` | `0.134` / `+0.41` / `+0.39` | `0.179` / `-1.83` / `-0.64` | `0.201` / `+0.38` / `+0.12` | **`0.193` / `-0.77` / `-0.28`** | `0.114` / `-0.54` / `+0.81` | `0.106` / `-0.02` / `-0.76` | `0.077` / `-1.39` / `-0.13` | `0.085` / `-0.85` / `-0.73` |
| `burau_dual_rat` | `0.084` / `+0.43` / `+0.35` | `0.139` / `-0.45` / `+0.40` | `0.147` / `+0.91` / `+0.40` | **`0.144` / `+0.49` / `+0.56`** | `0.055` / `-0.62` / `+0.97` | `0.051` / `+0.57` / `-0.75` | `0.029` / `+0.41` / `+0.69` | `0.014` / `-0.29` / `-0.18` |
| `ocneanu_ent` | `0.569` / `-0.51` / `-0.68` | `0.608` / `+0.30` / `+1.01` | `0.633` / `+0.05` / `+0.55` | **`0.624` / `+0.22` / `+1.04`** | `0.559` / `-0.72` / `-0.09` | `0.563` / `+0.37` / `-0.75` | `0.572` / `+0.16` / `+0.74` | `0.535` / `-0.94` / `-1.13` |
| `nontl_frac` | `0.620` / `+0.75` / `+1.11` | `0.530` / `-1.81` / `-0.64` | `0.561` / `-0.59` / `+0.16` | **`0.550` / `-1.54` / `-0.24`** | `0.720` / `+0.66` / `+0.13` | `0.722` / `-0.02` / `+0.60` | `0.850` / `+0.96` / `+0.78` | `0.871` / `+0.19` / `+0.41` |
| **`max \|Z\|`** | `0.75` / `1.11` | **`1.83` / `1.30`** | **`1.50` / `1.89`** | **`1.54` / `1.04`** | `1.98` / `2.74` | **`0.91` / `0.76`** | `1.54` / `2.39` | **`2.38` / `2.40`** |

**Table 3B — Benchmark Landmark Primitive Cycle Hecke / HOMFLY-PT Profiles (`[C]`):**

| Map | $x_{\min}$ | $L$ | $S$ | Stratum | `conway_log` | `knot_det_log` | `homfly_log` | `homfly_chiral` | `hook211_lyap` | `burau_dual_rat` | `ocneanu_ent` | `nontl_frac` |
|---|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-1` | 17 | 7 | 11 | B | `0.3770` | `0.3550` | `0.6269` | `0.4733` | `0.2158` | `0.2158` | `0.6600` | `0.4897` |
| `3x+5` | 187 | 17 | 27 | B | `0.4246` | `0.1223` | `0.8256` | `0.6707` | `0.1908` | `0.1670` | `0.9222` | `0.3412` |
| `3x-113` | 769 | 44 | 69 | B | `0.4600` | `0.1879` | `0.9148` | `0.7512` | `0.1648` | `0.1497` | `0.2551` | `0.0091` |
| `3x+125` | 899 | 74 | 118 | B | `0.5595` | `0.1815` | `1.1196` | `0.9220` | `0.2209` | `0.1966` | `0.0938` | `0.0000` |
| `3x+143` | 7 | 80 | 140 | A | `0.4639` | `0.2357` | `0.9304` | `0.7663` | `0.1772` | `0.1681` | `0.1285` | `0.0000` |
| `5x+67` | 17 | 167 | 393 | A | `0.2466` | `0.2468` | `0.4688` | `0.2622` | `0.0580` | `0.0390` | `0.2237` | `0.0032` |
| `5x+141` | 3197 | 124 | 288 | B | `0.2968` | `0.3341` | `0.5671` | `0.3790` | `0.0982` | `0.0775` | `0.5994` | `0.0046` |
| `7x-47` | 247 | 15 | 42 | B | `0.2090` | `0.3901` | `0.3415` | `0.2114` | `0.1102` | `0.0753` | `0.5332` | `0.8595` |

- **Key Refutation (`[R]`):** Even with full non-TL sector activation (`nontl_frac` averaging `0.53..0.87`, `ocneanu_ent` averaging `0.54..0.63`), exact integer knot determinants, chiral two-variable HOMFLY-PT asymmetry, and exact arrangement sensitivity (`8/8` shift), **every single stratum collapses completely into both exact null ensembles $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$**: **`0 / 80`** Stratum B cells survive Bonferroni correction (`|Z| > 3.55`), and **pooled `3x+d` Stratum B ($N = 120$) sits dead-flat at `max |Z_P| = 1.54`, `max |Z_G| = 1.04`**.

---

## 4. Fast-Kill Synthesis & Reproducibility (`Test 466`)

- **Kill-Switch Verdict (`[R]`):** Iwahori–Hecke algebras $H_n(q)$, Hoefsmit / Young seminormal irreducible representations $S^\lambda(q)$ strictly beyond Temperley–Lieb, the Ocneanu universal Markov trace $\tau_{q,\zeta}$, the Hecke duality involution $\iota(T_i) = -q T_i^{-1}$, and two-variable HOMFLY-PT / Alexander–Conway / knot-determinant link invariants yield four crisp, exact unconditional structural theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3]`), yet every invariant is **100% $d$-locked on prime-affine permutations ($p \nmid d$)**, **100% Sylow-$2$ and $(q,d)$-conjugacy-locked on $2$-adic dynamics**, **100% bulk $d$-blind across all six `3x+d` maps**, and **null-indistinguishable across all `413` real primitive cycles (`3x+d` Pooled Stratum B: `max |Z_P| = 1.54`, `max |Z_G| = 1.04`, `0/80` Bonferroni hits)**. **Elimination Filter Test `466` (`C439`) is closed as `KILLED` (`0` LOC Lean).**
- **Reproducibility (`[C]`):** Standalone strict-C11 verification suite (`inst1_hecke_ocneanu.c`, `inst2_hecke_walks.c`, `inst3_cycle_hecke.c`, compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, executed under `ulimit -v 240000` and `timeout 12s` per binary via `replay.sh`) exits `0` in **`6.705 s`** (`0.008 s` + `0.843 s` + `4.332 s` runtimes) with **`0` discrepancies** across all self-tests and empirical tables.

---

## Part II — Continent C440 (Test 467 — 440 Continents Milestone)

# Wave 193B-B (`C440`, Test `467` — 440 Continents Milestone): Fusion Categories & Unitary Modular Tensor Categories (UMTC) — Pentagon/Hexagon Equations, Verlinde Formula, Ng–Schauenburg Congruence Kernels & Fibonacci / Ising / $\mathrm{SU}(2)_k$ Anyon Braiding

**Continent:** `C440` (440 Continents Milestone) — Fusion Categories & Unitary Modular Tensor Categories (`Fib`, `Ising`, $\mathrm{SU}(2)_3$, $\mathrm{SU}(2)_4$), Mac Lane Pentagon ($F$-Matrix) & Hexagon ($R$-Matrix) Coherence Equations, Verlinde Fusion Formula, Modular $\mathrm{SL}_2(\mathbb{Z})$ $(S, T)$-Representations, Ng–Schauenburg Congruence-Kernel Rigidity, Universal Dense Fibonacci Anyon Braiding ($\mathrm{U}(5)$ on $V_{\tau^{\otimes 5}}^\tau$) & Finite-Image Ising Clifford Braiding ($\mathrm{U}(2)$ on $V_{\sigma^{\otimes 4}}^1$)  
**Elimination Filter Entry:** **Test `467` — `KILLED` (`0` LOC Lean, Negative Barrier `[P][C][R]`)**  
**Epistemic Legend:** `[P]` Proved mathematical theorem with complete self-contained proof below; `[C]` Exact / high-precision computation reproduced by `replay.sh` (`0` discrepancies across all three strict-C11 instruments compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, executed under `ulimit -v 240000` and `timeout 12s` per binary, total wall time `10.608 s`, exit `0`); `[R]` Refuted / killed obstruction mechanism; `[H]` Open structural observation.

---

## Executive Summary

1. **Verdict (`[R]`, Test `467` KILLED, `0` LOC Lean):** No fusion-category, unitary modular tensor category (UMTC), modular $\mathrm{SL}_2(\mathbb{Z})$ $(S, T)$-representation, Ng–Schauenburg congruence-kernel, universal dense Fibonacci anyon braiding ($\mathrm{U}(5)$), or finite-image Ising Clifford braiding ($\mathrm{U}(2)$) invariant can obstruct nontrivial `3x+1` cycles or divergent orbits without failing mandatory controls (`3x-1`, `3x+5`, `3x-5`, `3x+7`, `3x+11`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$, `SyncVM3(0.25)`, `Geom(1/2)` RW) and exact cyclic null ensembles ($\mathcal{P}(\mathbf{v})$, $\mathcal{G}(L, S)$):
   - **Exact UMTC Coherence & Ng–Schauenburg Congruence-Kernel Rigidity (`[P1a]`, `[P1b]`, `[C]`):** Explicit unitary $F$-matrices, $R$-symbols, quantum dimensions, twists, and modular $(S, T)$ matrices for all four canonical UMTCs (`Fib`, `Ising`, $\mathrm{SU}(2)_3$, $\mathrm{SU}(2)_4$) satisfy all **`4,238`** admissible Pentagon equations (`<= 1.11e-15`), all **`1,000`** positive/negative Hexagon equations (`<= 8.01e-16`), exact Verlinde fusion rules (**`0` integer errors**, `<= 6.11e-16`), and projective modular $\mathrm{SL}_2(\mathbb{Z})$ relations $(ST)^3 = \Theta S^2, S^2 = I$ (`<= 1.60e-15`). Exhaustive Cayley-graph BFS over $\mathrm{PSL}_2(\mathbb{Z}/N_{\mathrm{FS}}\mathbb{Z})$ proves exact Ng–Schauenburg congruence factorization (`0` collisions, `<= 1.02e-14`) with exact projective image orders **`60`** (`Fib`, $N_{\mathrm{FS}}=5$), **`384`** (`Ising`, $N_{\mathrm{FS}}=16$), **`1,440`** ($\mathrm{SU}(2)_3 \cong \mathrm{Fib} \boxtimes \overline{\mathrm{Semion}}$, $N_{\mathrm{FS}}=20$), and **`2,304`** ($\mathrm{SU}(2)_4$, $N_{\mathrm{FS}}=24$). Consequently, every modular $(S, T)$-lift collapses valuations modulo $N_{\mathrm{FS}}$, is **100% $(q,d)$-locked** across `3x+1 == 3x-1 == 3x+5 == 5x+1 == 7x+1` on $2$-adic parity cylinders (`max_diff = 6.66e-16`), and is **100% $d$-locked** across `3x+1 == 3x-1 == 3x+5` on prime-affine twisted transfer operators $\mathcal{T}_p^{(q,d)}$ for all $p \nmid 3d$ (`max_diff = 5.56e-16`, degenerating identically to Abelian `3x+0` at $p = 5$).
   - **Dense Haar-$\mathrm{U}(5)$ 2-Design Mixing vs Finite Ising Clifford Plateau & Bulk $d$-Blindness (`[P2]`, `[C]`):** Exact unitary braid representations $\rho_{\mathrm{Fib}}: B_5 \to \mathrm{U}(5)$ and $\rho_{\mathrm{Ising}}: B_4 \to \mathrm{U}(2)$ satisfy unitarity, far commutativity, and Reidemeister III Yang–Baxter relations to `<= 3.91e-16`, with $\sigma_1 \sigma_2^{-1} \in \rho_{\mathrm{Fib}}(B_5)$ provably of infinite order via the Galois conjugate $\varphi^2 > 2$ of $2\cos\theta = \varphi^{-2}$, while $\rho_{\mathrm{Ising}}(B_4)$ has exact finite projective Clifford image $|O| = 24$ (exact 3-design, failing 4-design with $\mathbb{E}_O[|\mathrm{tr}|^8] = 15$ vs Haar $\mathrm{SU}(2)$ Catalan $C_4 = 14$). Both valuation-driven and carry-driven Fibonacci walks possess strict 1-design and 2-design contraction gaps ($\rho_{\mathrm{Fib}}^{(2)} \le 0.9694 < 1$). Across `240,000` 512-bit steps per ensemble (`11` ensembles, `2,640,000` steps total), all six `3x+d` maps (`3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) are **100% bulk $d$-blind** and indistinguishable from `Geom(1/2)` RW (`6`-map spread `0.00272` on short-window valuation `FibVal_m2`, `0.00013` on Sturmian carry `FibC_m4`; `0` Ising off-grid traces across `1,760,000` checks), while cleanly separating `SyncVM3(0.25)` (`3.1935` vs exact `3.1933` vs `Geom(1/2)` `3.1604`), `5x+1` (`1.2719` vs `1.2721`), `7x+1` (`1.8199` vs `1.8201`), and carry-free $\mathbb{F}_2[t]$ (exact collapse to the 1-generator abelian subgroup $\langle \sigma_1 \rangle$: `FibC_E2 = 13.0000` vs Haar `1.0000`, `IsgC_E2 = 2.0000` vs Clifford `1.0000`).
   - **Real Primitive Cycles ($L \ge 5, |d| \le 199$, `413` Cycles) & Exact Mod-3 $\mathrm{SL}_2(\mathbb{F}_2)$ Theorem (`[P3a]`, `[P3b]`, `[C]`, `[R]`):** Across all `413` primitive cycles (`212` `3x+d`, `139` `5x+d`, `62` `7x+d`) and `8` rotation-invariant, arrangement-sensitive observables (`6,017` nontrivial cyclic shifts audited, `max_err = 6.22e-15`, `max_eig_res = 6.55e-14`, `0` Ising off-grid violations, `8/8` arrangement-sensitive), **every `3x+d` stratum (both Stratum A and Stratum B) is completely null-indistinguishable**: `3x+d (d>0)` Stratum A (`N = 92`) gives `max |Z_P| = 1.62, max |Z_G| = 1.59`, and **pooled `3x+d` Stratum B (`N = 120`) gives `max |Z_P| = 1.85, max |Z_G| = 1.80`** (`0/32` significant cells). Moreover, the solitary significant shift anywhere in the entire 413-cycle atlas — `mod_ising_tr` (`Z_P = +5.88` StrA, `+3.57` StrB) and `mod_su2_4_tr` (`+4.27` StrA) exclusively on `5x+d` — is completely explained by an exact 4-line number-theoretic theorem (`[P3b]`): because $5 \equiv -1 \pmod 3$, reducing $T_{5,d}$ modulo $3$ realizes the exact $\mathrm{SL}_2(\mathbb{F}_2) \cong \mathrm{Sym}(\mathbb{F}_3)$ action of $\gamma(\mathbf{v}) \bmod 2$, forbidding $3$-cycles when $3 \nmid d$ (**`0/67`** 3-cycles, $Z_P = +9.52$) and forbidding transpositions when $3 \mid d$ (**`0/72`** 2-cycles, while all `8` observables collapse to null `max |Z_P| = 2.11`); for $q = 3$, $3 \equiv 0 \pmod 3$ annihilates the obstruction identically.
2. **Five Unconditional Structural Theorems Proved & Independently Verified (`[P1a]`, `[P1b]`, `[P2]`, `[P3a]`, `[P3b]`):**
   - Exact coherence, Gauss–ribbon $S$-matrix, Verlinde integrality, and modular $\mathrm{SL}_2(\mathbb{Z})$ identities across `Fib`, `Ising`, $\mathrm{SU}(2)_3$, and $\mathrm{SU}(2)_4$ (`[P1a]`).
   - Exact Ng–Schauenburg congruence-kernel factorization through $\mathrm{PSL}_2(\mathbb{Z}/N_{\mathrm{FS}}\mathbb{Z})$, exact projective image orders `(60, 384, 1440, 2304)`, and complete $2$-adic / prime-affine Collatz $(S,T)$-lift rigidity (`[P1b]`).
   - Infinite-order Galois witness for $\sigma_1 \sigma_2^{-1} \in \rho_{\mathrm{Fib}}(B_5)$, exact 1- and 2-design contraction bounds $\rho_{\mathrm{Fib}}^{(2)} < 1$, exact finite 24-element Ising Clifford moment plateau ($\mathbb{E}_O[|\mathrm{tr}|^8] = 15 \neq 14$), exact Sturmian carry 4-factor laws, exact $\mathbb{F}_2[t]$ abelian collapse (`13` / `2`), and complete bulk $d$-blindness (`[P2]`).
   - Exact cyclic-rotation invariance, arrangement sensitivity, and discrete Ising trace quantization for all `8` cyclic anyon/modular holonomy observables (`[P3a]`).
   - Exact mod-$3$ $\mathrm{SL}_2(\mathbb{F}_2) \cong \mathrm{Sym}(\mathbb{F}_3)$ fixed-point dichotomy for `5x+d` cycles (`0/67` 3-cycles for $3 \nmid d$; `0/72` 2-cycles for $3 \mid d$) and its exact vanishing for `3x+d` (`[P3b]`).

---

## 1. Exact UMTC Coherence, Verlinde Formula & Ng–Schauenburg Rigidity (`Instrument 1`)

### 1.1 Theorem `[P1a]` — Exact Mac Lane Pentagon, Hexagon, Verlinde & Modular $\mathrm{SL}_2(\mathbb{Z})$ Identities

**Theorem `[P1a]` (Coherence, Verlinde Integrality & Modular Relations for Four Canonical UMTCs):**
Let $\mathcal{C} \in \{\mathrm{Fib},\, \mathrm{Ising},\, \mathrm{SU}(2)_3,\, \mathrm{SU}(2)_4\}$ be the four canonical multiplicity-free, self-dual ($C = I$) unitary modular tensor categories of ranks $r \in \{2, 3, 4, 5\}$:
- **`Fib`** ($r = 2$, $\{1, \tau\}$, $\tau \otimes \tau = 1 \oplus \tau$, $d_\tau = \varphi = \frac{1+\sqrt{5}}{2}$, $\mathcal{D} = \sqrt{2+\varphi}$, $c = 14/5$, $N_{\mathrm{FS}} = 5$):
  $$F^{\tau\tau\tau}_\tau = \begin{pmatrix} \varphi^{-1} & \varphi^{-1/2} \\ \varphi^{-1/2} & -\varphi^{-1} \end{pmatrix}, \quad R^{\tau\tau}_1 = e^{-4\pi i/5},\; R^{\tau\tau}_\tau = e^{3\pi i/5}, \quad S = \frac{1}{\mathcal{D}}\begin{pmatrix} 1 & \varphi \\ \varphi & -1 \end{pmatrix}, \quad T = \mathrm{diag}(1, e^{4\pi i/5}).$$
- **`Ising`** ($r = 3$, $\{1, \sigma, \psi\}$, $\sigma \otimes \sigma = 1 \oplus \psi$, $\sigma \otimes \psi = \sigma$, $\psi \otimes \psi = 1$, $d_\sigma = \sqrt{2}$, $\mathcal{D} = 2$, $c = 1/2$, $N_{\mathrm{FS}} = 16$):
  $F^{\sigma\psi\sigma}_\psi = F^{\psi\sigma\psi}_\sigma = -1$, $F^{\sigma\sigma\sigma}_\sigma = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$, $R^{\psi\psi}_1 = -1$, $R^{\sigma\psi}_\sigma = R^{\psi\sigma}_\sigma = -i$, $R^{\sigma\sigma}_1 = e^{-\pi i/8}$, $R^{\sigma\sigma}_\psi = e^{3\pi i/8}$,
  $$S = \frac{1}{2}\begin{pmatrix} 1 & \sqrt{2} & 1 \\ \sqrt{2} & 0 & -\sqrt{2} \\ 1 & -\sqrt{2} & 1 \end{pmatrix}, \qquad T = \mathrm{diag}(1, e^{\pi i/8}, -1).$$
- **$\mathrm{SU}(2)_k$ for $k \in \{3, 4\}$** ($r = k+1$, doubled spins $a = 2j \in \{0,\dots,k\}$, $q = e^{i\pi/(k+2)}$, $d_a = [a+1]_q$, $\theta_a = e^{i\pi a(a+2)/(2(k+2))}$, $c = \frac{3k}{k+2} \in \{\frac{9}{5}, 2\}$, $N_{\mathrm{FS}} \in \{20, 24\}$):
  $S_{ab} = \sqrt{\frac{2}{k+2}}\sin\bigl(\frac{(a+1)(b+1)\pi}{k+2}\bigr)$, $R^{ab}_c = (-1)^{(a+b-c)/2} q^{(c(c+2)-a(a+2)-b(b+2))/4}$, and $[F^{abc}_d]_{ef} = (-1)^{(a+b+c+d)/2}\sqrt{[e+1]_q [f+1]_q}\left\{\begin{smallmatrix} a/2 & b/2 & e/2 \\ c/2 & d/2 & f/2 \end{smallmatrix}\right\}_q$ (Kirillov–Reshetikhin quantum $6j$-symbols).

Then each $\mathcal{C}$ satisfies identically:
1. **Unitary $F$-blocks & Mac Lane Pentagon:** $[F^{fcd}_e]_{gk}[F^{abk}_e]_{fl} = \sum_h [F^{abc}_g]_{fh}[F^{ahd}_e]_{gl}[F^{bcd}_l]_{hk}$ over every admissible $9$-tuple.
2. **Both Hexagon Equations ($R$ and $R^{-1}$):** $R^{ab}_e [F^{bac}_d]_{ef} R^{ac}_f = \sum_g [F^{abc}_d]_{eg} R^{ag}_d [F^{bca}_d]_{gf}$ (and identically with $R \mapsto R^*$).
3. **Ribbon Balancing, Gauss $S$-Matrix & Verlinde Formula:** $R^{ab}_c R^{ba}_c = \frac{\theta_c}{\theta_a \theta_b}$, $S_{ab} = \frac{1}{\mathcal{D}}\sum_c N_{ab}^c d_c \frac{\theta_c}{\theta_a \theta_b}$, and
   $$N_{ab}^c = \sum_{x=0}^{r-1} \frac{S_{ax} S_{bx} S_{cx}^*}{S_{0x}} \in \{0, 1\}.$$
4. **Unitary Projective Modular $\mathrm{SL}_2(\mathbb{Z})$ Relations:** $S^\dagger S = I$, $S^2 = I$, and $(ST)^3 = \Theta S^2$ with $\Theta = \frac{1}{\mathcal{D}}\sum_a d_a^2 \theta_a = e^{2\pi i c/8}$.

*Proof.* (1)–(2) For `Fib`, the single nontrivial Pentagon is $F^2 = I$ (immediate from $\varphi^{-2} + \varphi^{-1} = 1$) and the nontrivial Hexagon reduces to $e^{2\pi i/5}\varphi^{-1} = \varphi^{-2} + \varphi^{-1} e^{3\pi i/5}$, verified directly via $\cos(3\pi/5) = -\varphi^{-1}/2$ and $\sin(3\pi/5) = \sin(2\pi/5)$. For `Ising`, all signs in the Pentagon and Hexagon match the $\mathbb{Z}_2$-graded Tambara–Yamagami coherence equations for $\kappa_\sigma = +1$ and $\theta_\sigma = e^{\pi i/8}$. For $\mathrm{SU}(2)_k$, all arguments of $[n]_q!$ in the truncated level-$k$ Racah–Wigner sum satisfy $1 \le n \le k+1$ (where $[n]_q > 0$), so the $q$-Biedenharn–Elliott identity and $q$-Racah braiding relation hold identically without poles.
(3) Since $N_a$ is real symmetric and $S$ is real symmetric orthogonal with $S_{0x} = d_x / \mathcal{D} > 0$, substituting the Gauss–ribbon formula into $\sum_b S_{ab} S_{bc} / S_{0c}$ yields $\frac{S_{ab}}{S_{0b}}$ as the $b$-th simultaneous eigenvalue of $N_a$; orthogonal diagonalization $N_a = S \Lambda_a S^\dagger$ yields the Verlinde formula identically.
(4) Multiplying the Gauss–ribbon formula by $d_b \theta_b$ and summing over $b$ gives $\sum_b S_{ab} d_b \theta_b = \frac{1}{\mathcal{D}\theta_a} \sum_{b,c} N_{ab}^c d_b d_c \theta_c = \frac{1}{\mathcal{D}\theta_a}\sum_c d_a d_c^2 \theta_c = \Theta \theta_a^{-1} d_a$ (using $d_a d_c = \sum_b N_{ac}^b d_b$ and self-duality). Combining with $S^2 = I$ yields $(ST)^3_{ab} = \Theta \delta_{ab} = \Theta (S^2)_{ab}$. $\square$

### 1.2 Theorem `[P1b]` — Ng–Schauenburg Congruence-Kernel Rigidity & Collatz $(S, T)$-Lift Collapse

**Theorem `[P1b]` (Congruence-Kernel Factorization, Projective Image Orders & $2$-Adic / Prime-Affine Rigidity):**
1. **Exact Congruence Factorization:** For each $\mathcal{C} \in \{\mathrm{Fib}, \mathrm{Ising}, \mathrm{SU}(2)_3, \mathrm{SU}(2)_4\}$, because $S^2 = I$, $(ST)^3 = \Theta I$, and $\mathrm{ord}(\bar{T}) = \mathrm{ord}(T) = N_{\mathrm{FS}} \in \{5, 16, 20, 24\}$, the projective modular representation $\bar{\rho}_{\mathcal{C}}: \mathrm{PSL}_2(\mathbb{Z}) \to \mathrm{PU}(r)$ factors through $\mathrm{PSL}_2(\mathbb{Z}/N_{\mathrm{FS}}\mathbb{Z})$ with exact minimal congruence level $N_{\mathrm{FS}}$ and exact finite projective image orders:
   - $|\mathrm{im}(\bar{\rho}_{\mathrm{Fib}})| = \mathbf{60}$ ($\cong \mathrm{PSL}_2(\mathbb{Z}/5\mathbb{Z}) \cong A_5$, kernel index `1`),
   - $|\mathrm{im}(\bar{\rho}_{\mathrm{Ising}})| = \mathbf{384}$ (kernel index `4` inside $|\mathrm{PSL}_2(\mathbb{Z}/16\mathbb{Z})| = 1,536$),
   - $|\mathrm{im}(\bar{\rho}_{\mathrm{SU(2)_3}})| = \mathbf{1,440}$ ($\cong \mathrm{PSL}_2(\mathbb{Z}/4\mathbb{Z}) \times \mathrm{PSL}_2(\mathbb{Z}/5\mathbb{Z}) \cong S_4 \times A_5$ via the exact Deligne factorization $\mathrm{SU}(2)_3 \cong \mathrm{Fib} \boxtimes \overline{\mathrm{Semion}}$, kernel index `2` inside $|\mathrm{PSL}_2(\mathbb{Z}/20\mathbb{Z})| = 2,880$),
   - $|\mathrm{im}(\bar{\rho}_{\mathrm{SU(2)_4}})| = \mathbf{2,304}$ ($\cong \mathrm{PSL}_2(\mathbb{Z}/8\mathbb{Z}) \times \mathrm{PSL}_2(\mathbb{Z}/3\mathbb{Z})$, kernel index `2` inside $|\mathrm{PSL}_2(\mathbb{Z}/24\mathbb{Z})| = 4,608$).
2. **Modular Periodicity & $2$-Adic / Prime-Affine Rigidity:**
   - Every Collatz modular word $\gamma(\mathbf{v}) = \prod_{j=0}^{L-1} (T^{v_j} S)$ has projective UMTC image depending strictly on $\mathbf{v} \bmod N_{\mathrm{FS}}$ (and on $\gamma(\mathbf{v}) \bmod N_{\mathrm{FS}}$).
   - On $2$-adic depth-$k$ parity cylinders $\mathbb{Z}/2^k\mathbb{Z}$ ($k \ge 3$), the Lagarias–Bernstein parity bijection $x \mapsto (T^j(x) \bmod 2)_{j=0}^{k-1}$ maps every odd $(q, d)$ onto the exact same uniform distribution over $\{0, 1\}^k$, locking the mean modular $(S, T)$-lift trace $\frac{1}{2^k}\sum_x |\mathrm{tr}(\rho_{\mathcal{C}}(W_k(x)))|$ identically across `3x+1 == 3x-1 == 3x+5 == 5x+1 == 7x+1`.
   - On prime-affine Syracuse graphs $\mathcal{S}_p^{(q,d)}$ ($p \nmid qd$), define the $(pr)\times(pr)$ modular-twisted transfer operator $\mathcal{T}_p^{(q,d)} := \sum_{v=1}^4 2^{-v} P_v^{(q,d)} \otimes \rho_{\mathcal{C}}(T^v S)$. Multiplication $x \mapsto d x \pmod p$ defines a permutation matrix $\Pi_d$ intertwining $\mathcal{T}_p^{(q,d)} = (\Pi_d \otimes I_r)\mathcal{T}_p^{(q,1)}(\Pi_d^{-1} \otimes I_r)$, locking every spectral trace $\mathrm{Tr}((\mathcal{T}_p^{(q,d)})^m)$ identically across `3x+1 == 3x-1 == 3x+5` for all $p \nmid 3d$, while collapsing identically to Abelian `3x+0` whenever $p \mid d$.

*Proof.* (1) By Ng–Schauenburg (2010), $\ker(\bar{\rho}_{\mathcal{C}})$ is a congruence subgroup of exact level $\mathrm{ord}(\bar{T}) = N_{\mathrm{FS}}$; because $\bar{T}^m \neq \bar{I}$ for all $1 \le m < N_{\mathrm{FS}}$, no proper divisor $m \mid N_{\mathrm{FS}}$ contains $\ker(\bar{\rho}_{\mathcal{C}})$. Exhaustive Cayley-graph verification over all elements of $\mathrm{PSL}_2(\mathbb{Z}/N_{\mathrm{FS}}\mathbb{Z})$ confirms zero homomorphism collisions and fixes the exact image orders and kernel indices. For $\mathrm{SU}(2)_3$, matching objects $\{0, 1, 3/2, 1/2\} \leftrightarrow \{1\boxtimes 1,\, \tau\boxtimes 1,\, 1\boxtimes s,\, \tau\boxtimes s\}$ exhibits $\mathrm{SU}(2)_3 \cong \mathrm{Fib} \boxtimes \overline{\mathrm{Semion}}$ ($c = 14/5 - 1 = 9/5$), whose projective modular image is $\mathrm{PSL}_2(\mathbb{Z}/5\mathbb{Z}) \times \mathrm{PSL}_2(\mathbb{Z}/4\mathbb{Z})$ of order $60 \times 24 = 1,440$, giving index $2$ inside $\mathrm{PSL}_2(\mathbb{Z}/20\mathbb{Z})$ generated by $(-I \bmod 4, +I \bmod 5)$. (2) Immediate from Lagarias–Bernstein parity bijectivity and the affine conjugation $(q(dx)+d)2^{-v} = d((qx+1)2^{-v}) \pmod p$. $\square$

### 1.3 Computational Verification (`[C]`, `inst1_mtc_verlinde.c`, `0` Discrepancies)

**Table 1A — Exhaustive UMTC Coherence & Modular $\mathrm{SL}_2(\mathbb{Z})$ Verification (`[C]`, `0` Errors):**

| UMTC | $r$ | $N_{\mathrm{FS}}$ | $c$ | $\mathcal{D}$ | $F$-blocks (`F_u`) | Pentagon (`count`, err) | Hexagon $\pm$ (`count`, err) | Verlinde (`int_err`) | $(ST)^3 = \Theta S^2$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Fib` | 2 | 5 | `14/5` | `1.902113` | `12` (`1.11e-16`) | `47` (`1.11e-16`) | `15` (`3.14e-16`) | `2.22e-16` (**0**) | `2.48e-16` |
| `Ising` | 3 | 16 | `1/2` | `2.000000` | `33` (`2.22e-16`) | `132` (`2.22e-16`) | `36` (`1.24e-16`) | `2.22e-16` (**0**) | `3.72e-16` |
| `SU(2)_3` | 4 | 20 | `9/5` | `2.689994` | `96` (`6.66e-16`) | `752` (`8.88e-16`) | `120` (`4.44e-16`) | `5.55e-16` (**0**) | `5.78e-16` |
| `SU(2)_4` | 5 | 24 | `2` | `3.464102` | `225` (`8.88e-16`) | `3,307` (`1.11e-15`) | `329` (`8.01e-16`) | `6.11e-16` (**0**) | `1.60e-15` |

**Table 1B — Ng–Schauenburg Congruence-Kernel Factorization & Exact Projective Image Orders (`[C]`, `0` Collisions):**

| UMTC | $N_{\mathrm{FS}}$ | $|\mathrm{PSL}_2(\mathbb{Z}/N_{\mathrm{FS}}\mathbb{Z})|$ | $|\mathrm{im}(\bar{\rho}_{\mathcal{C}})|$ | $[\ker(\bar{\rho}_{\mathcal{C}}) : \bar{\Gamma}(N_{\mathrm{FS}})]$ | Max Hom Err (`coll`) | Min Projective Sep |
|---|---:|---:|---:|---:|---:|---:|
| `Fib` | 5 | 60 | **60** | 1 | `9.88e-16` (**0**) | `0.5257` |
| `Ising` | 16 | 1,536 | **384** | 4 | `1.30e-15` (**0**) | `0.3902` |
| `SU(2)_3` | 20 | 2,880 | **1,440** | 2 | `3.15e-15` (**0**) | `0.3717` |
| `SU(2)_4` | 24 | 4,608 | **2,304** | 2 | `1.02e-14` (**0**) | `0.5000` |

**Table 1C — $2$-Adic Parity Cylinder & Prime-Affine Twisted Transfer Rigidity (`[C]`, `0` Discrepancies):**

| Domain | Scope | `Fib` | `Ising` | `SU(2)_3` | `SU(2)_4` | Exact Invariance Error |
|---|---|---:|---:|---:|---:|---:|
| $2$-Adic $k = 3$ ($N=8$) | `3x+1 == 3x-1 == 3x+5 == 5x+1 == 7x+1` | `0.665780` | `1.000000` | `0.941555` | `1.799038` | **`2.22e-16`** |
| $2$-Adic $k = 4$ ($N=16$) | 5-map parity lift | `1.097644` | `1.026737` | `0.856763` | `1.220100` | **`4.44e-16`** |
| $2$-Adic $k = 5$ ($N=32$) | 5-map parity lift | `0.761271` | `1.000000` | `0.855629` | `1.603156` | **`6.66e-16`** |
| $2$-Adic $k = 6$ ($N=64$) | 5-map parity lift | `0.919801` | `0.897894` | `0.758453` | `1.112036` | **`2.22e-16`** |
| Prime $p = 5$ ($|\mathrm{Tr}(\mathcal{T}_p^4)|$) | `3x+1 == 3x-1`; `3x+5 == 3x+0` (`0.42026`) | `0.41548` | `0.71783` | `0.45890` | `0.33730` | **`5.12e-16`** |
| Prime $p = 17$ ($17 \mid 3^4-2^6$) | `3x+1 == 3x-1 == 3x+5` (`3x+0`: `0.33775`) | `1.04408` | `2.05977` | `2.32719` | `2.88095` | **`4.44e-16`** |
| Prime $p = 23$ ($23 \mid 2^{10}-3^4$) | `3x+1 == 3x-1 == 3x+5` (`3x+0`: `0.30891`) | `0.18401` | `0.52682` | `0.25420` | `0.39498` | **`3.38e-16`** |
| Primes $p \in \{29, 31, 37, 43\}$ | Generic ($p \nmid 2^S - 3^4$, $S \in [4,16]$) | `0.18903` | `0.56034` | `0.25281` | `0.38092` | **`<= 3.72e-16`** |

*(All 11 primes $p \in \{5, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$ verified with `max d-inv err = 5.56e-16`.)*

---

## 2. Universal Dense Fibonacci Braiding ($\mathrm{U}(5)$) vs Finite Ising Clifford Braiding ($\mathrm{U}(2)$) on Bulk Collatz Orbits (`Instrument 2`)

### 2.1 Theorem `[P2]` — Infinite-Order Dense Haar-$\mathrm{U}(5)$ 2-Design Mixing vs Finite Clifford Plateau & Bulk $d$-Blindness

Construct $\rho_{\mathrm{Fib}}: B_5 \to \mathrm{U}(5)$ on the $5$-dimensional fusion space $V_{\tau^{\otimes 5}}^\tau$ with left-associated basis $\{(1,\tau,1),\, (1,\tau,\tau),\, (\tau,1,\tau),\, (\tau,\tau,1),\, (\tau,\tau,\tau)\}$ via local $R = \mathrm{diag}(e^{-4\pi i/5}, e^{3\pi i/5})$ and $B = F^{\tau\tau\tau}_\tau R F^{\tau\tau\tau}_\tau$ moves, and construct $\rho_{\mathrm{Ising}}: B_4 \to \mathrm{U}(2)$ on the $2$-dimensional fusion space $V_{\sigma^{\otimes 4}}^1$ with basis $\{(1,\sigma), (\psi,\sigma)\}$ via $\sigma_1 = \sigma_3 = e^{-\pi i/8}\mathrm{diag}(1, i)$ and $\sigma_2 = F^{\sigma\sigma\sigma}_\sigma \sigma_1 F^{\sigma\sigma\sigma}_\sigma$.

**Theorem `[P2]` (Dense Haar-$\mathrm{U}(5)$ 2-Design Gap, Finite Ising Clifford Moment Plateau, Sturmian Carry Collapse & Bulk $d$-Blindness):**
1. **Unitary Braid Axioms & Provably Infinite-Order Fibonacci Element:** Both $\rho_{\mathrm{Fib}}$ and $\rho_{\mathrm{Ising}}$ are exact unitary braid group representations satisfying far commutativity and Reidemeister III Yang–Baxter relations. In $\rho_{\mathrm{Fib}}(B_5)$, the pseudo-Anosov braid $\sigma_1 \sigma_2^{-1}$ has eigenvalues $\{1,\, e^{\pm i\theta},\, e^{\pm i\theta}\}$ with $2\cos\theta = \varphi^{-2} = \frac{3-\sqrt{5}}{2}$ (total trace $1 + 2\varphi^{-2} = 4 - \sqrt{5}$); because its Galois conjugate is $\varphi^2 = \frac{3+\sqrt{5}}{2} > 2$, $e^{i\theta}$ is not a root of unity, proving **$\sigma_1 \sigma_2^{-1}$ has infinite order in $\mathrm{PU}(5)$**. By Freedman–Larsen–Wang (2002), $\overline{\rho_{\mathrm{Fib}}(B_5)} \supseteq \mathrm{SU}(5)$ projectively.
2. **Exact 2-Design Spectral Gap on $\mathrm{U}(5)$ vs Finite 24-Element Ising Clifford Plateau:**
   - Under the valuation-driven Fibonacci walk $g_{\mathrm{Fib}}(v) = \sigma_{1 + (v-1)\bmod 4}$ with $2$-adic Haar law $v \sim \mathrm{Geom}(1/2)$ ($p = (\frac{8}{15}, \frac{4}{15}, \frac{2}{15}, \frac{1}{15})$), the 1-design and 2-design superoperators $\mathcal{E}^{(k)}(X) = \sum_a p_a U_a^{\otimes k} X (U_a^\dagger)^{\otimes k}$ satisfy strict operator contraction bounds on the orthogonal complements of the Haar commutants $\mathbb{C}I_5$ and $\mathrm{span}\{I_{25}, \mathrm{SWAP}_{25}\}$:
     $$\rho_{\mathrm{Fib}}^{(1)} \le \|\mathcal{E}^{(1),2}|_\perp\|_{\mathrm{op}}^{1/2} = \mathbf{0.949702} < 1, \qquad \rho_{\mathrm{Fib}}^{(2)} \le \|\mathcal{E}^{(2),2}|_\perp\|_{\mathrm{op}}^{1/2} = \mathbf{0.969393} < 1,$$
     forcing exponential mixing to exact Haar-$\mathrm{U}(5)$ moments $\mathbb{E}[|\mathrm{tr}(U_t)|^2] \to 1! = \mathbf{1}$ and $\mathbb{E}[|\mathrm{tr}(U_t)|^4] \to 2! = \mathbf{2}$.
   - In sharp contrast, $\rho_{\mathrm{Ising}}(B_4)$ maps into the finite $24$-element projective octahedral/Clifford group $O \cong S_4 \subset \mathrm{PU}(2)$, strictly quantizing $|\mathrm{tr}(V)| \in \{0, 1, \sqrt{2}, 2\}$ with stationary weights $(\frac{3}{8}, \frac{1}{3}, \frac{1}{4}, \frac{1}{24})$. While $O$ is an exact unitary $3$-design ($\mathbb{E}_O[|\mathrm{tr}|^{2k}] = C_k$ for $k = 1, 2, 3$: $1, 2, 5$), it **fails the 4-design condition** and departs from continuous Haar $\mathrm{SU}(2)$ on both the first and eighth moments:
     $$\mathbb{E}_O[|\mathrm{tr}(V)|] = \frac{5 + 3\sqrt{2}}{12} \approx \mathbf{0.770220} \neq \frac{8}{3\pi} \approx 0.848826, \qquad \mathbb{E}_O[|\mathrm{tr}(V)|^8] = \mathbf{15} \neq C_4 = 14.$$
3. **Carry-Driven Sturmian Separation, $\mathbb{F}_2[t]$ Abelian Collapse & Complete Bulk $d$-Blindness:**
   Driving the braids by the MSB carry $\tilde{c}_t = \lfloor \log_2(q X_t + d) \rfloor - \lfloor \log_2 X_t \rfloor - \lfloor \log_2 q \rfloor \in \{0, 1\}$ via $A_0 = \sigma_1, A_1 = \sigma_2\sigma_3\sigma_4 \in \mathrm{U}(5)$ (and $\sigma_1, \sigma_2 \in \mathrm{U}(2)$):
   - On high-altitude integer orbits ($X_t \gg |d|$), $\tilde{c}_t$ follows the irrational circle rotation of slope $\alpha = \{\log_2 q\}$, yielding exact closed-form $4$-factor carry braid moments $\mathbb{E}[|\mathrm{tr}(W_4^{(c)})|^2]$ (`0.639586` for $q=3$, `1.272070` for $q=5$, `1.820119` for $q=7$) while every valuation and carry observable is **100% independent of $d$** across all odd $d$.
   - On carry-free $\mathbb{F}_2[t]$ ($\tilde{c}_t \equiv 0$), the carry-driven walk collapses identically to the $1$-generator abelian cyclic subgroup $\langle \sigma_1 \rangle$: $\sigma_1 \in \mathrm{U}(5)$ has eigenvalues $R_1$ (multiplicity $2$) and $R_\tau$ (multiplicity $3$) of order $10$, locking $\mathbb{E}[|\mathrm{tr}(W_4^{(c)})|^2] = 10 + 3\sqrt{5} = \mathbf{16.708204}$ and stationary $\mathbb{E}[|\mathrm{tr}(U_t^{(c)})|^2] = 2^2 + 3^2 = \mathbf{13}$ (and $\mathbf{2}$ on Ising $\mathrm{U}(2)$).

*Proof.* (1) Direct matrix computation on the $2$-dimensional block $\{e_0, e_3\}$ gives $\mathrm{tr}(R F R^{-1} F) = 2\varphi^{-2} + 2\varphi^{-1}\cos(7\pi/5) = \varphi^{-2}$, with $\det = 1$. Any algebraic number $2\cos\theta = \zeta + \zeta^{-1}$ for a root of unity $\zeta$ has all Galois conjugates inside $[-2, 2]$; since $\varphi^2 > 2$, $\zeta$ cannot be a root of unity.
(2) By Gelfand's spectral radius formula, $\rho(\mathcal{E}^{(k)}|_\perp) \le \|\mathcal{E}^{(k), m}|_\perp\|_{\mathrm{op}}^{1/m}$ for every $m \ge 1$; Hermitian power iteration on $(\mathcal{E}^{(k), m})^\dagger \mathcal{E}^{(k), m}|_\perp$ rigorously certifies both contraction bounds $< 1$, implying exponential decay to the Haar commutants of dimensions $1$ and $2$. For Ising, $\sigma_1 \propto e^{-i\frac{\pi}{4}Z}$ and $\sigma_2 \propto e^{-i\frac{\pi}{4}X}$ generate the octahedral rotation group $O \subset \mathrm{SO}(3)$ of order $24$ with rotation-angle class sizes $(1, 6, 8, 9)$ for $\theta \in (0, \frac{\pi}{2}, \frac{2\pi}{3}, \pi)$ and $|\mathrm{tr}| = 2|\cos(\theta/2)| \in (2, \sqrt{2}, 1, 0)$, yielding all exact rational moments by direct summation.
(3) For $\mathbb{F}_2[t]$, $\deg((t+1)P + 1) = \deg(P) + 1$ gives $\tilde{c}_t \equiv 0$, so Parseval's identity on the cyclic group $\langle \sigma_1 \rangle \cong \mathbb{Z}/10\mathbb{Z}$ gives $\frac{1}{10}\sum_{m=0}^9 |\mathrm{tr}(\sigma_1^m)|^2 = 2^2 + 3^2 = 13$ (and $1^2 + 1^2 = 2$ for Ising). Complete bulk $d$-blindness follows from $|d|/X_t \to 0$ and the $2$-adic Haar measure invariance of $v_t$. $\square$

### 2.2 Exact Self-Tests & High-Altitude 512-Bit Bulk Verification (`[C]`, `inst2_anyon_walks.c`)

- **Braid Axiom Self-Tests:** `Fib B_5 -> U(5)`: `unit = 2.22e-16`, `far_comm = 0.00e+00`, `Yang-Baxter = 3.91e-16`, `tr(s1*s2^-1) = 1.763932` (`err = 8.88e-16`). `Ising B_4 -> U(2)`: `unit = 0.00e+00`, `far_comm = 0.00e+00`, `Yang-Baxter = 1.57e-16`, exact projective order `|O| = 24` with histogram `(0: 9, 1: 8, sqrt(2): 6, 2: 1)`, exact moments `(0.770220, 1, 2, 5, 15)`.
- **Certified 1-Design & 2-Design Contraction Bounds:** `Fib-Val(Geom)` ($m=2$): $\rho_1 \le 0.949702$, $\rho_2 \le 0.969393$; `Fib-Carry(q=3)` ($m=4$): $\rho_1 \le 0.924926$, $\rho_2 \le 0.960354$.

**Table 2 — High-Altitude 512-Bit Bulk Anyon Braiding Atlas (`[C]`, `1,000` Trajectories $\times$ `240` Steps = `240,000` Steps/Ensemble, Burn-in $t \ge 80$, Altitude Strictly in `[146, 460]` Bits):**

| Ensemble | `FibVal_m2` | `FibV_E2` | `FibV_E4` | `IsgV_E1` | `IsgV_E2` | `IsgV_E4` | `IsgV_E8` | `OffG` | `FibC_m4` | `FibC_E2` | `IsgC_E2` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Exact `Geom`/`q=3`** | **`3.16042`** | **`1.00000`** | **`2.00000`** | **`0.77022`** | **`1.00000`** | **`2.00000`** | **`15.0000`** | **`0`** | **`0.63959`** | *(Sturmian)* | *(Sturmian)* |
| `3x+1` | `3.15995` | `0.99080` | `1.97806` | `0.77063` | `1.00191` | `2.01069` | `15.1835` | **0** | `0.63988` | `1.0815` | `0.9776` |
| `3x-1` | `3.16188` | `1.00763` | `2.04196` | `0.77009` | `0.99989` | `1.99937` | `14.9778` | **0** | `0.63999` | `1.0826` | `0.9794` |
| `3x+5` | `3.15826` | `1.00488` | `2.03556` | `0.76969` | `1.00042` | `2.00641` | `15.1319` | **0** | `0.64001` | `1.0806` | `0.9777` |
| `3x-5` | `3.15978` | `1.00298` | `2.03934` | `0.76992` | `1.00016` | `2.00305` | `15.0627` | **0** | `0.63984` | `1.0800` | `0.9763` |
| `3x+7` | `3.16169` | `1.00023` | `2.02576` | `0.77086` | `1.00076` | `2.00052` | `14.9784` | **0** | `0.63997` | `1.0802` | `0.9749` |
| `3x+11` | `3.16268` | `0.99575` | `1.99012` | `0.76861` | `0.99727` | `1.99171` | `14.9020` | **0** | `0.63999` | `1.0835` | `0.9779` |
| `Geom(1/2)` | `3.16431` | `0.99703` | `2.00294` | `0.76991` | `1.00129` | `2.00997` | `15.1663` | **0** | `0.63979` | `1.0787` | `0.9764` |
| `SyncVM3(0.25)` | **`3.19351`** | `1.00092` | `2.05389` | `0.77190` | `1.00292` | `2.00963` | `15.1301` | **0** | `0.63963` | `1.0735` | `0.9792` |
| `5x+1` | `3.16087` | `0.99805` | `2.01746` | `0.77442` | `1.00464` | `2.00500` | `14.9708` | **0** | **`1.27194`** | `1.2703` | `1.0627` |
| `7x+1` | `3.16075` | `1.00223` | `2.02701` | `0.76940` | `0.99970` | `2.00269` | `15.0598` | **0** | **`1.81993`** | `1.4164` | `1.0236` |
| `F2[t]` | `3.16169` | `1.00184` | `2.01297` | `0.77420` | `1.00627` | `2.01809` | `15.2196` | **0** | **`16.70820`** | **`13.0000`** | **`2.0000`** |

*(Exact theory: `SyncVM3(0.25)` `FibVal_m2 = 3.19326`; `5x+1` `FibC_m4 = 1.27207`; `7x+1` `FibC_m4 = 1.82012`; `F2[t]` `FibC_m4 = 16.708204`, `FibC_E2 = 13.0000`, `IsgC_E2 = 2.0000`. Note also the slower quasiperiodic skew-product relaxation of deterministic zero-entropy Sturmian carries on `FibC_E2` — `1.081` across all six `3x+d` maps and `1.079` on `Geom(1/2)` — still 100% $d$-blind.)*

---

## 3. Cyclic Anyon Holonomies & Four-MTC Modular $(S, T)$-Trace Atlas on Real Primitive Cycles (`Instrument 3`)

### 3.1 Theorems `[P3a]` & `[P3b]` — Cyclic-Rotation Invariance, Arrangement Sensitivity & Mod-$3$ $\mathrm{SL}_2(\mathbb{F}_2)$ Dichotomy

For any primitive cyclic valuation vector $\mathbf{v} = (v_0, \dots, v_{L-1}) \in \mathbb{Z}_{\ge 1}^L$, define:
- Dense infinite-order 5-anyon Fibonacci holonomy $U_{\mathrm{Fib}}(\mathbf{v}) = \prod_{j=0}^{L-1} \bigl((\sigma_1 \sigma_2^{-1})^{v_j} \sigma_3 \sigma_4\bigr) \in \mathrm{U}(5)$,
- Finite-image 4-anyon Ising Clifford holonomy $U_{\mathrm{Ising}}(\mathbf{v}) = \prod_{j=0}^{L-1} (\sigma_1^{v_j} \sigma_2) \in \mathrm{U}(2)$,
- Four-MTC modular $\mathrm{SL}_2(\mathbb{Z})$ holonomies $\rho_{\mathrm{mod,\mathcal{C}}}(\gamma(\mathbf{v})) = \prod_{j=0}^{L-1} (T_{\mathcal{C}}^{v_j} S_{\mathcal{C}}) \in \mathrm{U}(r_{\mathcal{C}})$ for $\mathcal{C} \in \{\mathrm{Fib}, \mathrm{Ising}, \mathrm{SU}(2)_3, \mathrm{SU}(2)_4\}$.

**Theorem `[P3a]` (Exact Cyclic-Rotation Invariance, Arrangement Sensitivity & Ising Quantization):**
All `8` observables — `fib_tr1` $= |\mathrm{tr}(U_{\mathrm{Fib}})|$, `fib_tr2` $= |\mathrm{tr}(U_{\mathrm{Fib}}^2)|$, `fib_gap_var` $= \frac{1}{5}\sum_{k=0}^4 (\Delta_k - 1)^2$ (normalized circular eigenphase gap variance of the 5 unit-circle eigenphases of $U_{\mathrm{Fib}}$), `ising_tr1` $= |\mathrm{tr}(U_{\mathrm{Ising}})|$, and `mod_fib_tr`, `mod_ising_tr`, `mod_su2_3_tr`, `mod_su2_4_tr` $= |\mathrm{tr}(\rho_{\mathrm{mod,\mathcal{C}}}(\gamma(\mathbf{v})))|$ — are **exact cyclic-rotation invariants** and **genuinely arrangement-sensitive** across non-cyclic permutations of $\mathbf{v}$, with `ising_tr1` strictly quantized to $\{0, 1, \sqrt{2}, 2\}$.

*Proof.* Under cyclic rotation $\sigma(\mathbf{v}) = (v_1,\dots,v_{L-1},v_0)$, each holonomy matrix $M(\sigma(\mathbf{v})) = g_0^{-1} M(\mathbf{v}) g_0$ is unitarily conjugated in $\mathrm{U}(r)$, preserving the exact eigenvalue multiset (hence $|\mathrm{tr}(M)|$, $|\mathrm{tr}(M^2)|$, and all cyclic eigenphase spacings $\Delta_k$). Non-commutativity of the step generators for distinct $v_a \neq v_b$ ensures arrangement sensitivity across non-cyclic permutations; quantization of `ising_tr1` follows from `[P2](2)`. $\square$

**Theorem `[P3b]` (Exact Mod-$3$ $\mathrm{SL}_2(\mathbb{F}_2) \cong \mathrm{Sym}(\mathbb{F}_3)$ Fixed-Point Dichotomy for `5x+d` & Vanishing on `3x+d`):**
For any primitive odd cycle $(x_0, \dots, x_{L-1})$ of $T_{5,d}(x) = (5x+d)/2^v$ with valuation vector $\mathbf{v}$, reducing $x_{j+1} = (5x_j + d)/2^{v_j}$ modulo $3$ (using $5 \equiv -1$ and $2^{v_j} \equiv (-1)^{v_j} \pmod 3$) gives $x_{j+1} \equiv (-1)^{v_j}(-x_j + d) \pmod 3$.
1. **Case $3 \nmid d$:** Even $v_j$ acts on $\mathbb{F}_3$ as the transposition $x \mapsto -x + d$ ($S \in \mathrm{SL}_2(\mathbb{F}_2) \cong S_3$) and odd $v_j$ acts as the $3$-cycle $x \mapsto x - d$ ($TS \in S_3$). Because $x_L = x_0 \in \mathbb{F}_3$ is a fixed point of the composite permutation, **$\gamma(\mathbf{v}) \bmod 2$ can NEVER be a $3$-cycle in $\mathrm{SL}_2(\mathbb{F}_2)$** (`0` exceptions). Consequently, whenever $\#\{v_j \text{ even}\}$ is even, $\gamma(\mathbf{v}) \equiv I \pmod 2$ identically, inflating `mod_ising_tr` and `mod_su2_4_tr` relative to unrestricted null permutations.
2. **Case $3 \mid d$:** Primitivity ($\gcd(x_{\min}, |d|) = 1$) forces $x_0 \not\equiv 0 \pmod 3$, so $x_0 \equiv (-1)^{S+L} x_0 \pmod 3$ forces $S + L$ even — i.e., **$\gamma(\mathbf{v}) \bmod 2$ can NEVER be a transposition (`2-cyc`)** (`0` exceptions) — while leaving $I$ vs $3$-cycles completely unobstructed.
3. **Vanishing on `3x+d`:** For $q = 3$, $3 \equiv 0 \pmod 3$ collapses $x_{j+1} \equiv (-1)^{v_j} d \pmod 3$ to a constant map independent of $x_j$, eliminating the $\mathrm{SL}_2(\mathbb{F}_2)$ fixed-point obstruction identically for all `3x+d` cycles (including `3x+1`).

*Proof.* Direct verification of the $\mathrm{Sym}(\mathbb{F}_3)$ relations: for $3 \nmid d$, let $f_0(x) = -x + d$ and $f_1(x) = x - d$ on $\mathbb{F}_3$; then $f_0^2 = \mathrm{id}$, $f_1^3 = \mathrm{id}$, and $f_0 f_1 f_0 = f_1^{-1}$, matching $S \mapsto f_0$, $TS \mapsto f_1$ under $\mathrm{SL}_2(\mathbb{F}_2) \xrightarrow{\sim} \mathrm{Sym}(\mathbb{F}_3)$. A $3$-cycle on $\mathbb{F}_3$ has zero fixed points, contradicting $x_L = x_0$. For $3 \mid d$, $x_{j+1} \equiv (-1)^{v_j+1} x_j \pmod 3$ gives $\prod_{j=0}^{L-1}(-1)^{v_j+1} = (-1)^{S+L} = 1$, forcing $\#\{j : v_j \text{ even}\} = L - \#\{j : v_j \text{ odd}\} \equiv L + S \equiv 0 \pmod 2$, i.e., even permutation in $S_3$. $\square$

### 3.2 Complete 413-Cycle Atlas & Stouffer $Z$-Score Battery (`[C]`, `[R]`)

Enumerating all primitive positive odd cycles ($L \ge 5, |d| \le 199, \gcd(q, |d|) = \gcd(x_{\min}, |d|) = 1$) recovers **`413` primitive cycles**: `3x+d (d>0)` (`92` Str.A, `41` Str.B), `3x+d (d<0)` (`0` Str.A [proved empty], `79` Str.B; pooled `3x+d` Str.B $N = 120$), `5x+d` (`44` Str.A, `95` Str.B), and `7x+d` (`14` Str.A, `48` Str.B).

**Self-Test Verification (`[C]`, `inst3_cycle_mtc.c`, `0` Discrepancies):**
- **Cyclic-Rotation Invariance:** Across all **`6,017` nontrivial cyclic shifts** on all `413` cycles: **`max_err = 6.22e-15`**, `max_eig_res = 6.55e-14`, `0` eigensolver failures, **`0` Ising off-grid traces** across the entire real + `MC = 150` null battery (`> 129,000` evaluations).
- **Arrangement Sensitivity (`3x+5`, $x_{\min}=187, L=17, S=27$):** **`8/8`** observables sensitive across non-cyclic permutations (`5/8` already shift against sorted $\mathbf{v}$: `fib_tr1`: `1.9470 -> 0.4306`, `fib_tr2`: `1.9854 -> 0.7623`, `fib_gap_var`: `0.3509 -> 0.0361`, `mod_fib_tr`: `1.0000 -> 0.6180`, `mod_su2_3_tr`: `1.0000 -> 0.6180`).
- **Exact `[P3b]` Verification on All `139` `5x+d` Cycles:**
  - `5x+d` ($3 \nmid d$, $N = 67$): `I = 46`, `2-cyc = 21`, **`3-cyc = 0` (exact 0 proved!)**; `mod_ising_tr` $Z_P = +9.52, Z_G = +9.43$; `mod_su2_4_tr` $Z_P = +5.26, Z_G = +4.33$; `ising_tr1` $Z_P = -4.80, Z_G = -4.71$.
  - `5x+d` ($3 \mid d$, $N = 72$): `I = 26`, **`2-cyc = 0` (exact 0 proved!)**, `3-cyc = 46`; **all `8` observables collapse to null** (`mod_ising_tr` $Z_P = +0.32, Z_G = +0.33$; `max |Z_P| = 2.11, max |Z_G| = 2.12`).

**Table 3A — Stouffer $Z$-Scores (`Mean` / $Z_{\mathcal{P}(\mathbf{v})}$ / $Z_{\mathcal{G}(L,S)}$, `MC = 150` Draws Each) Across All Strata (`[C]`, `[R]`):**

| Observable | `3x+d` ($d>0$) Str A ($N=92$) | `3x+d` ($d>0$) Str B ($N=41$) | `3x+d` ($d<0$) Str B ($N=79$) | **`3x+d` Pooled Str B ($N=120$)** | `5x+d` Str A ($N=44$) | `5x+d` Str B ($N=95$) | `7x+d` Str A ($N=14$) | `7x+d` Str B ($N=48$) |
|---|---|---|---|---|---|---|---|---|
| `fib_tr1` | `0.971` / `+0.78` / `+0.10` | `1.019` / `-1.10` / `-0.46` | `1.015` / `-0.29` / `-0.23` | **`1.017` / `-0.88` / `-0.46`** | `0.928` / `-0.96` / `-0.50` | `0.864` / `-1.23` / `-1.68` | `0.936` / `+0.48` / `-0.06` | `0.745` / `-2.00` / `-2.38` |
| `fib_tr2` | `1.346` / `+0.51` / `+0.58` | `1.378` / `+0.84` / `+0.79` | `1.351` / `+0.46` / `+0.51` | **`1.360` / `+0.86` / `+0.87`** | `1.363` / `+0.59` / `+0.57` | `1.377` / `+0.69` / `+0.44` | `1.577` / `+1.25` / `+0.96` | `1.284` / `-1.53` / `-2.17` |
| `fib_gap_var` | `0.192` / `-0.22` / `-0.14` | `0.220` / `-0.85` / `-0.10` | `0.217` / `+0.49` / `+0.54` | **`0.218` / `-0.10` / `+0.38`** | `0.197` / `-0.58` / `-0.01` | `0.203` / `+1.00` / `+0.03` | `0.203` / `+0.51` / `-0.07` | `0.160` / `-2.02` / `-2.60` |
| `ising_tr1` | `0.848` / `+0.65` / `+0.70` | `0.701` / `-1.02` / `-0.88` | `0.883` / `-0.13` / `-0.17` | **`0.820` / `-0.70` / `-0.65`** | `0.579` / `-3.06` / `-2.90` | `0.692` / `-2.19` / `-2.13` | `0.946` / `+0.64` / `+0.83` | `0.773` / `+2.56` / `+1.18` |
| `mod_fib_tr` | `0.872` / `+0.91` / `+1.07` | `0.870` / `+0.52` / `+0.50` | `0.915` / `+1.23` / `+1.31` | **`0.900` / `+1.30` / `+1.35`** | `0.852` / `+0.76` / `+0.52` | `0.774` / `-0.08` / `-0.25` | `0.925` / `+0.47` / `+0.81` | `0.906` / `+1.09` / `+0.66` |
| `mod_ising_tr` | `0.605` / `-1.62` / `-1.59` | `0.961` / `+0.37` / `+0.57` | `1.039` / `+1.93` / `+1.62` | **`1.012` / `+1.85` / `+1.69`** | `1.406` / `+5.88`* / `+6.19`* | `0.926` / `+3.57`* / `+3.31`* | `0.357` / `-1.42` / `-1.62` | `0.964` / `+0.58` / `+0.48` |
| `mod_su2_3_tr` | `0.740` / `+1.03` / `+1.48` | `0.637` / `-0.26` / `+0.36` | `0.723` / `+1.54` / `+1.96` | **`0.694` / `+1.08` / `+1.80`** | `0.699` / `+0.74` / `+0.37` | `0.569` / `-0.97` / `-1.05` | `0.659` / `+0.15` / `+0.13` | `0.728` / `+1.63` / `+0.75` |
| `mod_su2_4_tr` | `1.186` / `+0.01` / `+0.12` | `1.106` / `-0.91` / `-0.95` | `1.303` / `+0.44` / `+0.49` | **`1.236` / `-0.17` / `-0.16`** | `1.573` / `+4.27`* / `+3.80`* | `1.364` / `+2.61` / `+1.93` | `0.763` / `-1.38` / `-1.60` | `1.282` / `-0.35` / `-1.15` |
| **`max \|Z\|`** | **`1.62` / `1.59`** | **`1.10` / `0.95`** | **`1.93` / `1.96`** | **`1.85` / `1.80`** | `5.88`* / `6.19`* | `3.57`* / `3.31`* | `1.42` / `1.62` | `2.56` / `2.60` |

*(*Proved `[P3b]` artifact: 100% caused by $5 \equiv -1 \pmod 3$ forbidding $\mathrm{SL}_2(\mathbb{F}_2)$ 3-cycles on `5x+d` with $3 \nmid d$; vanishes completely on `5x+d` with $3 \mid d$ and identically on all `3x+d` maps.)*

**Table 3B — Landmark Primitive Cycle Anyon & Modular Holonomy Profiles (`[C]`):**

| Map | $x_{\min}$ | $L$ | $S$ | Str | `fib_tr1` | `fib_tr2` | `fib_gap_var` | `ising_tr1` | `mod_fib` | `mod_ising` | `mod_su2_3` | `mod_su2_4` |
|---|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-1` | 17 | 7 | 11 | B | `1.8279` | `0.8430` | `0.2638` | `1.0000` | `0.0000` | `0.0000` | `0.0000` | `1.0000` |
| `3x+5` | 187 | 17 | 27 | B | `1.9470` | `1.9854` | `0.3509` | `1.0000` | `1.0000` | `0.0000` | `1.0000` | `2.0000` |
| `3x-113` | 769 | 44 | 69 | B | `1.0797` | `0.4379` | `0.0851` | `1.4142` | `0.0000` | `1.0000` | `0.0000` | `1.0000` |
| `3x+125` | 899 | 74 | 118 | B | `1.1776` | `0.9522` | `0.1190` | `1.0000` | `1.6180` | `0.0000` | `1.6180` | `1.0000` |
| `3x+143` | 7 | 80 | 140 | A | `0.3598` | `1.1031` | `0.0630` | `0.0000` | `1.6180` | `2.4142` | `0.0000` | `1.7321` |
| `5x+67` | 17 | 167 | 393 | A | `0.3254` | `1.4899` | `0.1617` | `0.0000` | `0.6180` | `2.2361` | `1.2361` | `1.0000` |
| `5x+141` | 3197 | 124 | 288 | B | `0.6347` | `1.4399` | `0.1069` | `1.0000` | `1.0000` | `0.0000` | `1.0000` | `0.0000` |
| `7x-47` | 247 | 15 | 42 | B | `0.3484` | `1.3330` | `0.1694` | `1.4142` | `1.0000` | `1.0000` | `0.0000` | `1.0000` |

---

## 4. Fast-Kill Synthesis & Reproducibility (`C440`, Test `467`)

- **Kill-Switch Verdict (`[R]`):** Fusion categories and unitary modular tensor categories (`Fib`, `Ising`, $\mathrm{SU}(2)_3$, $\mathrm{SU}(2)_4$) yield five sharp, exact unconditional structural theorems (`[P1a]`, `[P1b]`, `[P2]`, `[P3a]`, `[P3b]`) — spanning `4,238` Pentagon and `1,000` Hexagon equations, exact Ng–Schauenburg congruence projective images `(60, 384, 1440, 2304)`, infinite-order dense Haar-$\mathrm{U}(5)$ 2-design mixing ($\rho_{\mathrm{Fib}}^{(2)} \le 0.9694$) versus the finite 24-element Ising Clifford 3-design/non-4-design plateau ($\mathbb{E}_O[|\mathrm{tr}|^8] = 15 \neq 14$), exact carry-free $\mathbb{F}_2[t]$ abelian collapse (`13` / `2`), and the exact mod-$3$ $\mathrm{SL}_2(\mathbb{F}_2)$ fixed-point dichotomy for `5x+d`. Yet every modular $(S, T)$-lift is **100% congruence-periodic modulo $N_{\mathrm{FS}}$**, **100% $(q, d)$-locked on $2$-adic cylinders**, and **100% $d$-locked on prime-affine graphs ($p \nmid d$)**; every dense Fibonacci and finite Ising anyon braiding observable is **100% $d$-blind in high-altitude 512-bit bulk orbits**; and all `8` cyclic holonomy observables are **completely null-indistinguishable across every `3x+d` real primitive cycle stratum** (pooled `3x+d` Stratum B: `max |Z_P| = 1.85`, `max |Z_G| = 1.80`; `3x+d` Stratum A: `max |Z_P| = 1.62`, `max |Z_G| = 1.59`). **Elimination Filter Test `467` (`C440` — 440 Continents Milestone) is closed as `KILLED` (`0` LOC Lean).**
- **Reproducibility (`[C]`):** Standalone strict-C11 verification suite (`inst1_mtc_verlinde.c`, `inst2_anyon_walks.c`, `inst3_cycle_mtc.c`, compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, executed under `ulimit -v 240000` and `timeout 12s` per binary via `replay.sh`) exits `0` in **`10.608 s`** with **`0` discrepancies** across all self-tests and empirical tables.
