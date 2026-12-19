# Wave 190B Autopsy & Candidate Dossier #180 — Continents C427 & C428 (Elimination Filter Tests 454 & 455)

- **Status:** Both continents **KILLED (`[R]`, 0 LOC Lean)** under `docs/METHODOLOGY.md` Gate-0 fast-kill control falsification; independent strict-C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `ulimit -v 240000`, `timeout 12s`) replay verified (`C427`: `7.22 s`, `0` discrepancies; `C428`: `16.96 s`, `0` discrepancies).
- **Part I — Continent C427 (Test 454):** Translation Surfaces, Teichmüller Flow, Rauzy–Veech Induction, Origamis & Kontsevich–Zorich Exponents.
- **Part II — Continent C428 (Test 455):** Fractional Calculus — Grünwald–Letnikov / Caputo / Weyl Operators & Mittag-Leffler Subdiffusive Relaxation.

---

## Part I — Continent C427 (Test 454)

# Wave 190B-A (`C427`, Test `454`): Translation Surfaces, Teichmüller Flow, Rauzy–Veech Induction, Kontsevich–Zorich Lyapunov Exponents & Square-Tiled Surfaces (Origamis / Veech Groups) on Collatz Permutations and Cycles

**Continent:** `C427` — Translation Surfaces, Teichmüller Dynamics on Moduli Spaces of Abelian Differentials $\mathcal{H}(\kappa)$, Square-Tiled Surfaces (Origamis / Veech Groups / Eskin–Kontsevich–Zorich Formula), Interval Exchange Transformations (`IET`), Rauzy–Veech / Zorich Induction, Kontsevich–Zorich (`KZ`) Lyapunov Exponents, and the Sah–Arnoux–Fathi (`SAF`) Invariant  
**Elimination Filter Entry:** **Test `454` — `KILLED` (`0` LOC Lean)**  
**Epistemic Legend:** `[P]` Proved mathematical theorem; `[C]` Exact / reproducible computational result (`0` self-test and theorem discrepancies across all three C11 instruments); `[R]` Refuted / killed mechanism; `[H]` Structural interpretation / open note.

---

## Executive Summary

1. **Verdict (`[R]`, Test `454` KILLED, `0` LOC Lean):** No square-tiled translation surface (origami) invariant, Abelian-differential stratum $\mathcal{H}(\kappa)$, Veech group / $\mathrm{SL}_2(\mathbb{Z})$ Teichmüller orbit, Siegel–Veech constant $c_{\mathrm{area}}$, Eskin–Kontsevich–Zorich (`EKZ`) Lyapunov sum, Rauzy–Veech / Zorich symplectic cocycle spectrum, or Sah–Arnoux–Fathi (`SAF`) invariant can obstruct nontrivial `3x+1` cycles or divergent orbits without failing mandatory controls (`3x-1`, `3x+5`, `5x+1`, `7x+1`, $\mathbb{F}_2[t]$) and null ensembles ($\mathcal{P}(\mathbf{v})$, $\mathcal{G}(L, S)$):
   - **Prime-Affine Collatz Origamis (`[P1b]`, `[P1c]`, `[C]`, `[R]`):** Every single-valuation prime origami $O_p^{(q,d,v)} = O(c_p, \alpha_{q,d,v,p})$ ($A = q 2^{-v} \not\equiv 1 \pmod p$) and every non-Abelian two-valuation prime origami $O_p^{(q,d)}(1,2) = O(\alpha_{q,d,1,p}, \alpha_{q,d,2,p})$ ($p \nmid d$) collapses identically into the minimal stratum $\mathcal{H}(p-1)$ ($g = (p+1)/2$) with **exact $S_p$-isomorphism across all $d$** (`100%` $d$-blind for $p \nmid d$), exact congruence Veech group $\Gamma_1(m)$, exact Veech index $J_2(m)$, and exact closed-form EKZ Lyapunov sum $\Lambda(p, m)$ depending solely on $(p, m)$.
   - **$2$-Adic Parity Origamis (`[P1a]`, `[C]`, `[R]`):** Every $O_k^{(q,d)} = O(c_{2^k}, \Phi_k^{(q,d)})$ lies inside the Sylow $2$-subgroup $\mathrm{Aut}(T_k) \le S_{2^k}$, forcing pure power-of-$2$ commutator cycles and an even/odd parity split ($g \le 2^{k-1}$). Across $k = 2..11$, `3x+1`, `3x-1`, `3x+5`, `7x+1`, and $\mathbb{F}_2[t]$ all share $g / 2^{k-1} \to 1$ and $\kappa_{\mathrm{EKZ}}/g \to 1/6$, while `5x+1` hits the exact Sylow-$2$ ceiling $\mathcal{H}(2^{k-1}-1, 2^{k-1}-1)$ for every $k = 2..11$.
   - **Collatz-Driven Rauzy–Veech Cocycles & IETs (`[P2a]`, `[P2b]`, `[C]`, `[R]`):** Driven by the $2$-adic valuation stream $b_t = \mathbf{1}_{v_2(qx_t+d) \ge 2}$, every Collatz map and $\mathbb{F}_2[t]$ collapses identically onto the `IID(1/2)` Rauzy–Veech Lyapunov spectrum (`theta_1 = 0.2143`, `lam2 = 0.039` on $\mathcal{H}(2)$). Driven by the bulk MSB carry stream $c_t$, the forbidden `00` carry transition of `3x+d` quenches $\lambda_2$ on $\mathcal{H}(2)$ by `4.4x` relative to rate-matched `IID(log2(3)-1)` (`0.0096` vs `0.0430`), yet remains **100% bulk $d$-blind** (`3x+1 == 3x-1 == 3x+5` to 4 decimal places).
   - **Stratified Real-Cycle Atlas Bar-Graph Origamis & Symplectic Cyclic Cocycles (`[P3]`, `[C]`, `[R]`):** Across all `351` primitive real cycles ($L \ge 5$) of `3x+d` and `5x+d` ($|d| \le 199$), every one of `8` bit-exact rotation-invariant, genuinely arrangement-sensitive Teichmüller / origami / Rauzy–Veech observables (`0` integer shift diff, max float diff `8.88e-16`) is statistically indistinguishable from both cyclic permutation null $\mathcal{P}(\mathbf{v})$ and uniform composition null $\mathcal{G}(L, S)$ across all `6` strata (`|Stouffer Z| <= 1.25` for all `3x+d` strata, `<= 1.86` across all `96` stratum-metric-null cells).

2. **Four Unconditional Structural Theorems Proved & Verified to `0` Discrepancies (`[P1a]`–`[P3]`):**
   - **Theorem `[P1a]` (Sylow-$2$ Mersenne-Stratum Law & Exact $d$-Scaling Commutator Formula on $O_k^{(q,d)}$):** Because both $c_{2^k}$ and $\Phi_k^{(q,d)}$ lie in the $2$-Sylow binary-tree automorphism group $\mathrm{Aut}(T_k) \le S_{2^k}$ with $\Phi_k^{(q,d)}(x) \equiv x \pmod 2$, every cone order of $O_k^{(q,d)}$ is a Mersenne integer $k_j = 2^{e_j} - 1$, parity splitting forces $\mathrm{cyc}([c_{2^k}, \Phi_k^{(q,d)}]) \ge 2$, $k_{\max} \le 2^{k-1} - 1$, and $g(O_k^{(q,d)}) \le 2^{k-1}$ identically, and odd scaling satisfies $[c_{2^k}, \Phi_k^{(q, ud)}] = c_{2^k} \Phi_k^{(q,d)} c_{2^k}^{-u^{-1}} (\Phi_k^{(q,d)})^{-1}$ (`0` discrepancies across $k = 2..11$, all `7` maps).
   - **Theorem `[P1b]` (Minimal-Stratum Collapse & $d$-Isomorphism of Prime-Affine Collatz Origamis):** For every odd prime $p \nmid q$, $[c_p, \alpha_{q,d,v,p}](y) = y + (1 - q 2^{-v}) \pmod p$ and $[\alpha_{q,d,v_1,p}, \alpha_{q,d,v_2,p}](y) = y + d(2^{-v_1} - 2^{-v_2}) \pmod p$ (exact $q$-cancellation!). Whenever non-Abelian, every $O_p^{(q,d,v)}$ (all $d \in \mathbb{Z}$) and every $O_p^{(q,d)}(1,2)$ (all $p \nmid d$) lies in the minimal stratum $\mathcal{H}(p-1)$ ($g = (p+1)/2$) and is $S_p$-isomorphic across all such $d$ (`0` discrepancies across all `780` single-valuation and `390` two-valuation instances for $5 \le p \le 199$).
   - **Theorem `[P1c]` (Exact Congruence Veech Group $\Gamma_1(m)$, Jordan Index $J_2(m)$ & Closed-Form EKZ Lyapunov Sum $\Lambda(p, m)$):** Every non-Abelian affine origami $O_p(\alpha, \beta)$ over $\mathbb{F}_p$ with multiplicative subgroup order $m = |\langle a, c \rangle| \mid (p-1)$ ($m \ge 2$) has Veech group conjugate to $\Gamma_1(m) \le \mathrm{SL}_2(\mathbb{Z})$, exact $\mathrm{SL}_2(\mathbb{Z})$-orbit size $J_2(m) = m^2 \prod_{\ell \mid m}(1 - \ell^{-2})$, central involution $-I \in \mathrm{SL}(O_p) \iff m = 2$, and exact closed-form Siegel–Veech constant and EKZ Lyapunov sum
     $$\frac{\pi^2}{3} c_{\mathrm{area}}(p, m) = 1 + \frac{p - 1}{m} - \frac{(p^2 - 1)\varphi(m)}{p \, J_2(m)}, \qquad \Lambda(p, m) = \frac{p^2 - 1}{12p} + 1 + \frac{p - 1}{m} - \frac{(p^2 - 1)\varphi(m)}{p \, J_2(m)},$$
     which at $m = 2$ recovers the exact hyperelliptic KZ sum $\Lambda(p, 2) = \frac{(p+1)^2}{4p} = \frac{g^2}{2g-1}$ and matches exact $\mathrm{SL}_2(\mathbb{Z})$-orbit BFS with `0` rational discrepancies across all $p \in \{5, 7, 11, 13, 17\}$ and $q \in \{3, 5, 7\}$.
   - **Theorem `[P2b]` (Forbidden-`00` Carry Quench & Bulk $d$-Blindness):** In the bulk MSB carry stream $c_t$ of `3x+d`, $c_t = 0 \implies m_t \in [1, 4/3) \implies m_{t+1} = \frac{3}{2} m_t \in [3/2, 2) \implies c_{t+1} = 1$, deterministically forbidding `00` (`corr_1 = -0.677`) and quenching the $\mathcal{H}(2)$ Rauzy–Veech ratio $\lambda_2/\lambda_1$ by `4.4x` vs rate-matched `IID(log2(3)-1)`, identically for `3x+1`, `3x-1`, and `3x+5`.

---

## 1. Exact Mathematical Foundations & Self-Test Benchmarks (`[P]`, `[C]`)

### 1.1 Square-Tiled Translation Surfaces (Origamis) & the Eskin–Kontsevich–Zorich Formula

A transitive pair $(\sigma_h, \sigma_v) \in S_N \times S_N$ defines a connected $N$-square translation surface $O(\sigma_h, \sigma_v)$ obtained by gluing the right edge of square $i$ to the left edge of $\sigma_h(i)$ and the top edge of square $i$ to the bottom edge of $\sigma_v(i)$ modulo $S_N$-conjugacy (square relabeling).

- **Exact Stratum & Genus (`[P]`):** Conical singularities of total angle $2\pi(k_j + 1)$ correspond bijectively to nontrivial cycles of the commutator $[\sigma_h, \sigma_v] = \sigma_h \sigma_v \sigma_h^{-1} \sigma_v^{-1}$ of length $m_j = k_j + 1 \ge 2$, yielding exact Gauss–Bonnet genus
  $$2g(O) - 2 = \sum_{j=1}^s k_j = N - \mathrm{cyc}([\sigma_h, \sigma_v]).$$
- **Exact $\mathrm{SL}_2(\mathbb{Z})$ Action (`[P]`):** The generators $T = \begin{pmatrix}1 & 1\\0 & 1\end{pmatrix}$ and $S = \begin{pmatrix}0 & -1\\1 & 0\end{pmatrix}$ act by $T(\sigma_h, \sigma_v) = (\sigma_h, \sigma_v \sigma_h^{-1})$ and $S(\sigma_h, \sigma_v) = (\sigma_v^{-1}, \sigma_h)$, preserving the conjugacy class of $[\sigma_h, \sigma_v]$ and satisfying $S^4 = \mathrm{id}$ and $(S \circ T)^3(h, v) = (h v^{-1}) \cdot S^2(h, v) \cdot (h v^{-1})^{-1} \sim S^2(h, v)$ modulo $S_N$-conjugacy.
- **Exact Siegel–Veech Constant & EKZ Lyapunov Sum (`[P]`):** Because every maximal horizontal cylinder of width $w_C$ and height $h_C$ is a vertical stack of $h_C$ horizontal cycles of $\sigma_h$ of identical length $w_C$, $\sum_{\text{max cyl } C} \frac{h_C}{w_C} \equiv \sum_{c \in \mathrm{cyc}(\sigma_h)} \frac{1}{\mathrm{len}(c)}$ identically. Averaging over the $\mathrm{SL}_2(\mathbb{Z})$-orbit $\mathrm{Orb}(O)$ weights each cusp by its exact width, giving the exact rational Eskin–Kontsevich–Zorich (`EKZ`) Lyapunov sum:
  $$\frac{\pi^2}{3} c_{\mathrm{area}}(O) = \frac{1}{|\mathrm{Orb}(O)|} \sum_{O' \in \mathrm{Orb}(O)} \sum_{c \in \mathrm{cyc}(\sigma_h(O'))} \frac{1}{\mathrm{len}(c)}, \qquad \Lambda(O) = \sum_{i=1}^g \lambda_i(O) = \frac{1}{12} \sum_{j=1}^s \frac{k_j(k_j + 2)}{k_j + 1} + \frac{\pi^2}{3} c_{\mathrm{area}}(O).$$

### 1.2 Verified Exact Self-Test Suite (`[C]`, `0` Discrepancies Across All Three Instruments)

| Instrument | Exact Benchmark / Invariant Verified | Exact Reference | Computed | Discrepancies |
|---|---|---:|---:|---:|
| Inst 1 | $\mathrm{SL}_2(\mathbb{Z})$ relations $S^4 = \mathrm{id}$, $(ST)^3 \sim S^2$, `100` random $S_5$ conjugations | exact | exact | `0` |
| Inst 1 | 2-square torus $\mathcal{H}(0)$ ($g=1$) | `orb=3, EKZ=1/1` | `orb=3, EKZ=1/1` | `0` |
| Inst 1 | L-shaped 3-sq $L_3 \in \mathcal{H}(2)$ ($g=2$, also $= O_{\mathrm{bar}}(1,2)$ of `3x-1` $5\to 7$) | `orb=3, SV=10/9, EKZ=4/3` | `orb=3, SV=10/9, EKZ=4/3` | `0` |
| Inst 1 | L-shaped 4-sq $L_{3,2} \in \mathcal{H}(2)$ ($g=2$) | `EKZ=4/3` | `EKZ=4/3` | `0` |
| Inst 1 | 4-sq $O_2^{(3,-1)} \in \mathcal{H}(1,1)$ ($g=2$) | `orb=6, SV=5/4, EKZ=3/2` | `orb=6, SV=5/4, EKZ=3/2` | `0` |
| Inst 1 | 5-sq hyperelliptic $O(c_5, x \mapsto -x) \in \mathcal{H}^{\mathrm{hyp}}(4)$ ($g=3$) | `orb=3, SV=7/5, EKZ=9/5` | `orb=3, SV=7/5, EKZ=9/5` | `0` |
| Inst 2 | Hyperelliptic Rauzy class sizes $|\mathcal{R}(\pi_{\mathrm{rev}})| = 2^{m-1}-1$ ($m=2..6$) | `1, 3, 7, 15, 31` | `1, 3, 7, 15, 31` | `0` |
| Inst 2 | Exact integer symplectic preservation $U^T \Omega(\pi) U = \Omega(\pi')$ (`114` directed edges) | `0` int errors | `0` int errors | `0` |
| Inst 2 | Zorich-KZ $\mathcal{H}(2)$ (`250k` steps): $\lambda_2/\lambda_1$, `det_err` | `1/3 = 0.33333` | `0.33450` (`det 1.77e-14`) | `0` |
| Inst 2 | Zorich-KZ $\mathcal{H}(1,1)$ (`250k` steps): $\lambda_2/\lambda_1$, `det_err` | `1/2 = 0.50000` | `0.49867` (`det 1.72e-13`) | `0` |
| Inst 2 | Zorich-KZ $\mathcal{H}^{\mathrm{hyp}}(4)$ (`250k` steps): $\lambda_1+\lambda_2+\lambda_3$, `det_err` | `9/5 = 1.80000` | `1.79875` (`det 1.00e-14`) | `0` |
| Inst 2 | Exact $\mathrm{SAF}(\pi, \mathbf{a}+\mathbf{b}\alpha) = 2(\mathbf{a}^T \Omega(\pi) \mathbf{b})(1\wedge_{\mathbb{Q}}\alpha)$ ($m=3..8$, `120` checks) | `0` int errors | `0` int errors | `0` |
| Inst 3 | Empty Stratum A ($3x+d, d<0$), connectivity, `int64` $\mathrm{Sp}(4,\mathbb{Z})$ ($L\le 12$), all-$L$-shift rotation invariance (`351` cycles, `8` metrics) | `0` int, `<1e-12` flt | `0` int, `8.88e-16` max | `0` |

---

## 2. Instrument 1 — $2$-Adic Parity Origamis & Prime-Affine Collatz Origamis (`[P1a]`, `[P1b]`, `[P1c]`, `[C]`)

### 2.1 Proved Structural Theorems (`[P1a]`, `[P1b]`, `[P1c]`)

**Theorem `[P1a]` (Sylow-$2$ Mersenne-Stratum Law & Odd-Scaling Commutator Identity on $O_k^{(q,d)}$):**  
Let $O_k^{(q,d)} = O(c_{2^k}, \Phi_k^{(q,d)})$ where $c_{2^k}(x) = x + 1 \pmod{2^k}$ and $\Phi_k^{(q,d)} \in S_{2^k}$ is the $k$-bit Collatz parity bijection (for odd $q, d$ or carry-free $\mathbb{F}_2[t]$). Then:
1. **Exact Odd-Scaling & Sign-Reflection Commutator Law:** For every odd $u \in (\mathbb{Z}/2^k\mathbb{Z})^\times$, $\Phi_k^{(q, ud)}(ux) = \Phi_k^{(q, d)}(x)$, so $\Phi_k^{(q, ud)} = \Phi_k^{(q, d)} \circ m_u^{-1}$ and
   $$[c_{2^k},\; \Phi_k^{(q, ud)}] = c_{2^k} \, \Phi_k^{(q, d)} \, c_{2^k}^{-u^{-1}} \, (\Phi_k^{(q, d)})^{-1}.$$
   In particular, for $d \mapsto -d$ ($u = -1$), $\Phi_k^{(q,-d)} = \Phi_k^{(q,d)} \circ \tau_{\mathrm{neg}}$ ($\tau_{\mathrm{neg}}(x) = -x \bmod 2^k$) and $[c_{2^k}, \Phi_k^{(q,-d)}] = c_{2^k} \Phi_k^{(q,d)} c_{2^k} (\Phi_k^{(q,d)})^{-1}$. Because $\Phi_k^{(q,-d)}$ is right-multiplied (not conjugated) by $\tau_{\mathrm{neg}}$, $O_k^{(q,-d)}$ is **not** reflection-isomorphic to $O_k^{(q,+d)}$; moreover, $\mathrm{sgn}(\tau_{\mathrm{neg}}) = -1$ for all $k \ge 2$, flipping permutation parity.
2. **Sylow-$2$ Mersenne-Stratum & Parity-Split Ceiling:** Both $c_{2^k}$ and $\Phi_k^{(q,d)}$ preserve every congruence class $\bmod\, 2^j$ ($1 \le j \le k$), so both belong to the Sylow $2$-subgroup $\mathrm{Aut}(T_k) \le S_{2^k}$ of order $2^{2^k - 1}$. Consequently:
   - Every cycle length $m_j$ of $[c_{2^k}, \Phi_k^{(q,d)}]$ is an **exact power of $2$** ($m_j = 2^{e_j}$), so every singularity order $k_j = 2^{e_j} - 1$ is a **Mersenne integer**.
   - Since $\Phi_k^{(q,d)}(x) \equiv x \pmod 2$ and $c_{2^k}(x) \equiv x + 1 \pmod 2$, $[c_{2^k}, \Phi_k^{(q,d)}](y) \equiv y \pmod 2$ identically, partitioning $\{0, \dots, 2^k-1\}$ into invariant even and odd orbits. Hence $\mathrm{cyc}([c_{2^k}, \Phi_k^{(q,d)}]) \ge 2$, $k_{\max} \le 2^{k-1} - 1$, and $g(O_k^{(q,d)}) \le 2^{k-1}$ for all $k \ge 1$.
3. **Odd-to-Full Commutator Reduction:** On odd residues $x = 2j + 1$, $\Phi_{k,\mathrm{odd}}^{(q,d)}(j) = \Phi_{k-1}^{(q,d)}(qj + (q+d)/2)$, giving $[c_{2^{k-1}}, \Phi_{k,\mathrm{odd}}^{(q,d)}] = c_{2^{k-1}} \Phi_{k-1}^{(q,d)} c_{2^{k-1}}^{-q} (\Phi_{k-1}^{(q,d)})^{-1} = [c_{2^{k-1}}, \Phi_{k-1}^{(q,\, q^{-1}d \bmod 2^{k-1})}]$. $\square$

**Theorem `[P1b]` (Exact Minimal-Stratum Collapse & $d$-Isomorphism of Prime-Affine Collatz Origamis):**  
Let $p$ be an odd prime with $p \nmid q$, $c_p(x) = x + 1 \pmod p$, and $\alpha_{q,d,v,p}(x) = (qx + d)2^{-v} \bmod p = Ax + B \pmod p$ ($A = q 2^{-v}$, $B = d 2^{-v}$).
1. **Single-Valuation Origami $O_p^{(q,d,v)} = O(c_p, \alpha_{q,d,v,p})$:** Its exact commutator is the pure translation $[c_p, \alpha](y) = y + (1 - A) \pmod p$ (independent of $d$).
   - If $A \equiv 1 \pmod p$, $O_p^{(q,d,v)}$ is a flat torus in $\mathcal{H}(0)$ ($g = 1$).
   - If $A \not\equiv 1 \pmod p$, $[c_p, \alpha]$ is a single $p$-cycle, forcing $O_p^{(q,d,v)}$ into the **minimal stratum $\mathcal{H}(p - 1)$** with maximum genus $g = (p+1)/2$. Moreover, conjugation by the translation $\tau_u(x) = x + u$ with $u = -B(1-A)^{-1} \pmod p$ fixes $c_p$ and sends $\alpha$ to $x \mapsto Ax \pmod p$, proving that **all $d \in \mathbb{Z}$ yield literally $S_p$-isomorphic origamis** and that the horizontal shear $T$ fixes $O_p^{(q,d,v)}$ ($T \in \mathrm{SL}(O_p)$).
2. **Two-Valuation Origami $O_p^{(q,d)}(v_1, v_2) = O(\alpha_{q,d,v_1,p}, \alpha_{q,d,v_2,p})$:** Its exact commutator is the pure translation
   $$[\alpha_{q,d,v_1,p},\; \alpha_{q,d,v_2,p}](y) = y + d(2^{-v_1} - 2^{-v_2}) \pmod p$$
   (exact cancellation of $q$!). For $(v_1, v_2) = (1, 2)$, $\Delta = d \cdot 2^{-2} \pmod p$:
   - If $p \mid d$: Abelian collapse ($[\alpha_1, \alpha_2] = \mathrm{id}$, disconnected orbits with fixed point $0$, flat tori $\mathcal{H}(0)$).
   - If $p \nmid d$: $\langle \alpha_1, \alpha_2 \rangle$ contains $\mathbb{Z}/p\mathbb{Z}$ and is transitive, forcing $O_p^{(q,d)}(1, 2) \in \mathcal{H}(p - 1)$ ($g = (p+1)/2$). Conjugation by scaling $m_u(x) = ux$ ($u = d^{-1} \bmod p$) maps $O_p^{(q,d)}(1,2)$ identically onto $O_p^{(q,1)}(1,2)$, so **all $d$ with $p \nmid d$ yield literally $S_p$-isomorphic origamis**. $\square$

**Theorem `[P1c]` (Exact Congruence Veech Group $\Gamma_1(m)$, Jordan Index $J_2(m)$ & Closed-Form EKZ Lyapunov Sum $\Lambda(p, m)$):**  
Let $O_p(\alpha, \beta)$ be any non-Abelian affine origami over $\mathbb{F}_p$ with $\alpha(x) = ax + b$, $\beta(x) = cx + e \in \mathrm{AGL}_1(\mathbb{F}_p)$, and let $m = |\langle a, c \rangle| = \mathrm{lcm}(\mathrm{ord}_p(a), \mathrm{ord}_p(c)) \mid (p - 1)$ ($m \ge 2$). Then:
1. **Exact $S_p$-Isomorphism & $\mathrm{SL}_2(\mathbb{Z})$-Orbit:** Because $N_{S_p}(\mathbb{Z}/p\mathbb{Z}) = \mathrm{AGL}_1(\mathbb{F}_p)$ and any $S_p$-conjugacy preserves the commutator subgroup $\langle [\alpha, \beta] \rangle = \mathbb{Z}/p\mathbb{Z}$, two non-Abelian affine origamis are $S_p$-isomorphic iff $(a, c) = (a', c')$. Identifying $\mathbb{F}_p^\times \cong \mathbb{Z}/(p-1)\mathbb{Z}$ via a primitive root sends $(a, c) \mapsto (r, s) \in (\mathbb{Z}/m\mathbb{Z})^2$ primitive, on which $\mathrm{SL}_2(\mathbb{Z})$ acts linearly by $T(r, s) = (r, s - r)$ and $S(r, s) = (-s, r)$. Hence the Veech group $\mathrm{SL}(O_p)$ is conjugate in $\mathrm{SL}_2(\mathbb{Z})$ to the **congruence subgroup $\Gamma_1(m)$**, with exact Veech index
   $$[\mathrm{SL}_2(\mathbb{Z}) : \mathrm{SL}(O_p)] = |\mathrm{Orb}_{\mathrm{SL}_2(\mathbb{Z})}(O_p)| = J_2(m) = m^2 \prod_{\ell \mid m} \left(1 - \frac{1}{\ell^2}\right),$$
   and $-I \in \mathrm{SL}(O_p) \iff m = 2$. In particular, $O_p^{(q,d,1)}$ and $O_p^{(q,d)}(1,2)$ lie in the same $\mathrm{SL}_2(\mathbb{Z})$-orbit iff $\mathrm{ord}_p(q/2) = \mathrm{lcm}(\mathrm{ord}_p(q/2), \mathrm{ord}_p(q/4))$.
2. **Exact Closed-Form Siegel–Veech Constant & EKZ Sum:** Among the $J_2(m)$ primitive vectors $(r, s) \in (\mathbb{Z}/m\mathbb{Z})^2$, exactly $\varphi(m)$ have $r \equiv 0$ (single $p$-cycle $\sigma_h$, moduli sum $1/p$), and for each divisor $k \mid m$ ($k > 1$), exactly $k \varphi(k)\varphi(m/k)$ have multiplier order $k$ (one fixed point + $(p-1)/k$ cycles of length $k$, moduli sum $1 + (p-1)/k^2$). Using the multiplicative identity $F(m) = \sum_{k \mid m} \frac{\varphi(k)\varphi(m/k)}{k} \equiv \frac{J_2(m)}{m}$ (verified on prime powers $m = \ell^e$: $F(\ell^e) = \ell^e(1 - \ell^{-2}) = J_2(\ell^e)/\ell^e$), averaging over the orbit gives
   $$\frac{\pi^2}{3} c_{\mathrm{area}}(p, m) = 1 + \frac{p - 1}{m} - \frac{(p^2 - 1)\varphi(m)}{p \, J_2(m)}, \qquad \Lambda(p, m) = \frac{p^2 - 1}{12p} + 1 + \frac{p - 1}{m} - \frac{(p^2 - 1)\varphi(m)}{p \, J_2(m)}.$$
   At $m = 2$, $O_p(c_p, x \mapsto -x)$ lies in the hyperelliptic component $\mathcal{H}^{\mathrm{hyp}}(p-1)$ and $\Lambda(p, 2) = \frac{(p+1)^2}{4p} = \frac{g^2}{2g-1}$ exactly. As $p \to \infty$ with $m = p - 1$, $\Lambda(p, p-1) = \frac{g}{6} + 2 - \prod_{\ell \mid (p-1)}(1 + 1/\ell)^{-1} + O(1/p)$. $\square$

### 2.2 Computational Results — Part 1A: $2$-Adic Parity Origamis (`[C]`, `0` Theorem Discrepancies)

All commutator, odd-scaling, Sylow-$2$ Mersenne-stratum, and parity-split identities verified with **`0` discrepancies** across $k = 2..11$ and all `7` maps (`3x+1, 3x-1, 3x+5, 5x+1, 5x-1, 7x+1, F2[t]`).

**Table 1A-1 — Full $2$-Adic Parity Origamis $O_k^{(q,d)} = O(c_{2^k}, \Phi_k^{(q,d)})$ vs `Random(S_N)` (`200` trials):**

| $k$ | $N$ | Map | Genus $g$ | $g/(N/2)$ | $\mathrm{cyc}([c,\Phi])$ | $n_{\mathrm{sing}}$ | $k_{\max}$ | $\mathrm{cyc}(\Phi)$ | $\kappa_{\mathrm{EKZ}}/g$ |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 8 | `3x+1` | 2 | 0.5000 | 6 | 2 | 1 | 7 | 0.12500 |
| 3 | 8 | `3x-1` | 3 | 0.7500 | 4 | 4 | 1 | 4 | 0.16667 |
| 3 | 8 | `5x+1` | 4 | 1.0000 | 2 | 2 | 3 | 5 | 0.15625 |
| 3 | 8 | `F2[t]` | 4 | 1.0000 | 2 | 2 | 3 | 5 | 0.15625 |
| 3 | 8 | `RandSN` | 3.6 | 0.8925 | 2.86 | 1.7 | 4.2 | 2.69 | 0.14659 |
| 6 | 64 | `3x+1` | 23 | 0.7188 | 20 | 12 | 15 | 39 | 0.18818 |
| 6 | 64 | `3x-1` | 29 | 0.9062 | 8 | 8 | 15 | 16 | 0.17996 |
| 6 | 64 | `3x+5` | 27 | 0.8438 | 12 | 10 | 15 | 25 | 0.18345 |
| 6 | 64 | `F2[t]` | 28 | 0.8750 | 10 | 10 | 7 | 22 | 0.18527 |
| 6 | 64 | `RandSN` | 30.6 | 0.9578 | 4.70 | 3.7 | 40.0 | 4.42 | 0.16965 |
| 10 | 1024 | `3x+1` | 487 | 0.9512 | 52 | 40 | 255 | 253 | 0.17163 |
| 10 | 1024 | `3x-1` | 504 | 0.9844 | 18 | 18 | 255 | 136 | 0.16909 |
| 10 | 1024 | `3x+5` | 503 | 0.9824 | 20 | 18 | 255 | 149 | 0.16890 |
| 10 | 1024 | `5x+1` | 512 | 1.0000 | 2 | 2 | 511 | 95 | 0.16667 |
| 10 | 1024 | `5x-1` | 511 | 0.9980 | 4 | 4 | 255 | 20 | 0.16699 |
| 10 | 1024 | `7x+1` | 497 | 0.9707 | 32 | 30 | 255 | 237 | 0.17045 |
| 10 | 1024 | `F2[t]` | 480 | 0.9375 | 66 | 66 | 31 | 138 | 0.17679 |
| 10 | 1024 | `RandSN` | 509.3 | 0.9947 | 7.46 | 6.5 | 613.7 | 7.55 | 0.16729 |
| 11 | 2048 | `3x+1` | 994 | 0.9707 | 62 | 50 | 511 | 377 | 0.16981 |
| 11 | 2048 | `3x-1` | 1015 | 0.9912 | 20 | 20 | 511 | 222 | 0.16804 |
| 11 | 2048 | `3x+5` | 1014 | 0.9902 | 22 | 20 | 511 | 229 | 0.16794 |
| 11 | 2048 | `5x+1` | 1024 | 1.0000 | 2 | 2 | 1023 | 125 | 0.16667 |
| 11 | 2048 | `5x-1` | 1023 | 0.9990 | 4 | 4 | 511 | 22 | 0.16683 |
| 11 | 2048 | `7x+1` | 1007 | 0.9834 | 36 | 34 | 511 | 375 | 0.16886 |
| 11 | 2048 | `F2[t]` | 964 | 0.9414 | 122 | 122 | 31 | 214 | 0.17624 |
| 11 | 2048 | `RandSN` | 1021.0 | 0.9971 | 7.92 | 6.9 | 1289.8 | 8.52 | 0.16702 |

- **Notable `[C]` Finding (`5x+1` Exact Sylow-$2$ Ceiling):** For every $k = 2..11$ (both full $O_k^{(5,1)}$ and odd $O_{k,\mathrm{odd}}^{(5,1)}$), `5x+1` saturates the exact parity-split upper bound of Theorem `[P1a]`, landing in the exact 2-singularity maximal-genus stratum $\mathcal{H}(2^{k-1}-1, 2^{k-1}-1)$ (`0` violations across $k = 2..11$). By contrast, `3x+1`, `3x-1`, `3x+5`, and `7x+1` all share $k_{\max} = 2^{k-2} - 1$ for $k \ge 4$ and converge to $g/(N/2) \to 1$, $\kappa_{\mathrm{EKZ}}/g \to 1/6$.
- **Exact Small-$N$ $\mathrm{SL}_2(\mathbb{Z})$ Orbits ($k=2,3$ full & $k=3,4$ odd, `[C]`):** Because the entire $\mathrm{SL}_2(\mathbb{Z})$-orbit stays inside the finite $2$-group $\mathrm{Aut}(T_k)^2$, every $N = 4$ origami has Veech index `6` (`-I = 1`, `3` cusps, EKZ sum `1.0` for $\mathcal{H}(0)$ or `1.5` for $\mathcal{H}(1,1)$), and every $N = 8$ origami has tiny Veech index `6` (`5x+1` [EKZ `2.0` full / `2.5` odd], `5x-1` [EKZ `1.5` full], `F2[t]` [EKZ `2.5` full]), `12` (`5x-1` odd torus, EKZ `1.0`), or `24` (`3x+1`, `3x-1`, `3x+5`, `7x+1`, EKZ `1.5` or `2.0`).

### 2.3 Computational Results — Part 1B: Prime-Affine Origamis (`[C]`, `0` Discrepancies)

Exhaustive verification across all `44` odd primes $5 \le p \le 199$ (`q in {3,5,7}`, `d in {1,-1,5}`, `v in {1,2}`):
- **Single-valuation (`780` instances):** `comm_disc = 0`, `stratum_disc = 0`, `d_iso_disc = 0`.
- **Two-valuation (`388` non-Abelian + `2` Abelian $p \mid d$ collapses at $p=5, d=5, q \in \{3,7\}$):** `disc = 0`.

**Table 1B-1 — Exact $\mathrm{SL}_2(\mathbb{Z})$-Orbit BFS vs Exact Closed-Form Theorem `[P1c]` (`0` Discrepancies):**

| $p$ | Family | $q$ | $m$ | $g$ | BFS Orbit | $J_2(m)$ | $-I$ | BFS $\frac{\pi^2}{3}c_{\mathrm{area}}$ | Thm `[P1c]` | BFS $\Lambda$ | Thm $\Lambda(p,m)$ | $\Lambda/g$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | Single ($v=1$) | 3 | 2 | 3 | 3 | 3 | 1 | `7/5` | `7/5` | `9/5` | `9/5` | 0.60000 |
| 5 | TwoVal $(1,2)$ | 3 | 4 | 3 | 12 | 12 | 0 | `6/5` | `6/5` | `8/5` | `8/5` | 0.53333 |
| 7 | Single ($v=1$) | 3 | 6 | 4 | 24 | 24 | 0 | `10/7` | `10/7` | `2/1` | `2/1` | 0.50000 |
| 7 | TwoVal $(1,2)$ | 3 | 6 | 4 | 24 | 24 | 0 | `10/7` | `10/7` | `2/1` | `2/1` | 0.50000 |
| 7 | Single ($v=1$) | 5 | 2 | 4 | 3 | 3 | 1 | `12/7` | `12/7` | `16/7` | `16/7` | 0.57143 |
| 11 | Single ($v=1$) | 3 | 10 | 6 | 72 | 72 | 0 | `46/33` | `46/33` | `76/33` | `76/33` | 0.38384 |
| 11 | Single ($v=1$) | 7 | 5 | 6 | 24 | 24 | 0 | `13/11` | `13/11` | `23/11` | `23/11` | 0.34848 |
| 13 | Single ($v=1$) | 3 | 4 | 7 | 12 | 12 | 0 | `24/13` | `24/13` | `38/13` | `38/13` | 0.41758 |
| 13 | TwoVal $(1,2)$ | 3 | 12 | 7 | 96 | 96 | 0 | `19/13` | `19/13` | `33/13` | `33/13` | 0.36264 |
| 13 | Single ($v=1$) | 5 | 3 | 7 | 8 | 8 | 0 | `23/13` | `23/13` | `37/13` | `37/13` | 0.40659 |
| 13 | Single ($v=1$) | 7 | 6 | 7 | 24 | 24 | 0 | `25/13` | `25/13` | `3/1` | `3/1` | 0.42857 |
| 17 | Single/TwoVal | 3 | 16 | 9 | 192 | 192 | 0 | `22/17` | `22/17` | `46/17` | `46/17` | 0.30065 |

- **Anomalous Lattice Rigidity vs Generic Minimal-Stratum Origamis (`[C]`):**
  - At $p = 5$ (exhaustive `5! = 120` 1-cylinder origamis): `40/120` lie in $\mathcal{H}(4)$ with only `3` distinct `(Orb_SL2, EKZ)` pairs: `(3, 1.8)`, `(10, 1.6)`, `(12, 1.6)` (mean `orb = 9.62`, mean `EKZ = 1.625`).
  - At $p = 7$ (`30` random 1-cylinder origamis in $\mathcal{H}(6)$): mean Veech index is **`206.6`** (max `336`, mean `EKZ = 1.8857`), compared to **`24`** (`8.6x` smaller, `EKZ = 2.0000`) for $O_7^{(3,d,1)}$ and $O_7^{(3,d)}(1,2)$, and **`3`** (`69x` smaller, `EKZ = 16/7 = 2.2857`) for $O_7^{(5,d,1)}$.
  - Yet by Theorem `[P1b]`, this entire Teichmüller-curve structure is **100% $d$-blind** (all $d$ isomorphic for single-valuation; all $p \nmid d$ isomorphic for two-valuation), ruling out any `3x+1`-specific prime-origami obstruction (`[R]`).

---

## 3. Instrument 2 — Collatz-Driven Rauzy–Veech Cocycles, KZ Exponents & Collatz IETs (`[P2a]`, `[P2b]`, `[C]`)

### 3.1 Proved Structural Theorems (`[P2a]`, `[P2b]`)

**Theorem `[P2a]` (Haar-IID Collapse of Valuation-Driven Rauzy–Veech Cocycles & Rational SAF Vanishing):**  
1. Because $\Phi_k^{(q,d)}$ is a bijection on $\mathbb{Z}/2^k\mathbb{Z}$ for every odd $q, d$ and $\mathbb{F}_2[t]$, the bulk $2$-adic valuation stream $v_t = v_2(q x_t + d)$ is exact i.i.d. $\mathrm{Geom}(1/2)$, so $b_t = \mathbf{1}_{v_t \ge 2}$ is exact i.i.d. $\mathrm{Bern}(1/2)$. Hence every Rauzy–Veech Lyapunov spectrum driven by $b_t$ is identically independent of $(q, d)$ and $\mathbb{F}_2[t]$ and equals the `IID(1/2)` cocycle spectrum.
2. Any IET with rational lengths $\lambda_j \in \mathbb{Q}$ has $\mathrm{SAF}(T) \in \mathbb{Q} \wedge_{\mathbb{Q}} \mathbb{Q} = 0$, is purely periodic, and terminates under Rauzy–Veech induction at a saddle connection in finite steps $\tau_{\mathrm{RV}} < \infty$. For $\mathbb{Q}(\alpha)$-valued lengths $\boldsymbol{\lambda} = \mathbf{a} + \mathbf{b}\alpha$ ($\alpha \notin \mathbb{Q}$), $\boldsymbol{\delta} = \Omega(\pi)\boldsymbol{\lambda}$ implies the exact bilinear formula $\mathrm{SAF}(\pi, \mathbf{a} + \mathbf{b}\alpha) = 2(\mathbf{a}^T \Omega(\pi) \mathbf{b})(1 \wedge_{\mathbb{Q}} \alpha)$. $\square$

**Theorem `[P2b]` (Forbidden-`00` Carry Quench & Bulk $d$-Blindness of Carry-Driven Rauzy–Veech Cocycles):**  
Along any bulk `192`-bit trajectory of `3x+d`, let $m_t = x_t / 2^{\lfloor \log_2 x_t \rfloor} \in [1, 2)$ and $c_t = \mathbf{1}_{\lfloor \log_2(3x_t+d) \rfloor > \lfloor \log_2 x_t \rfloor + 1}$. Away from $O(|d|/x_t)$ boundary shifts, $c_t = 0 \iff m_t \in [1, 4/3)$, which forces $m_{t+1} = \frac{3}{2} m_t \in [3/2, 2) \subset [4/3, 2)$ and hence $c_{t+1} = 1$ deterministically. Thus `00` is forbidden in the bulk MSB carry stream of `3x+d` (Benford rate $\log_2 3 - 1 \approx 0.585$, strong negative lag-1 correlation `corr_1 = -0.677`), while the entire stationary carry law—and every Rauzy–Veech Lyapunov exponent it drives—is identically independent of $d$ (`3x+1 == 3x-1 == 3x+5`). $\square$

### 3.2 Computational Results — Part 2A & Part 2B (`[C]`, `25` seeds $\times$ `8,000` `192`-bit steps = `200,000` steps/map)

**Table 2A-1 — Collatz-Driven Rauzy–Veech Cocycles on $\mathcal{H}(2)$ ($m = 4$) and $\mathcal{H}^{\mathrm{hyp}}(4)$ ($m = 6$):**

| Stream | Map | $p(1)$ | $\mathrm{corr}_1$ | $\mathcal{H}(2)$ $\theta_1$ | $\mathcal{H}(2)$ $\theta_2$ | $\mathcal{H}(2)$ $\lambda_2$ | $\mathcal{H}^{\mathrm{hyp}}(4)$ $\theta_1$ | $\mathcal{H}^{\mathrm{hyp}}(4)$ $\lambda_2$ | $\mathcal{H}^{\mathrm{hyp}}(4)$ $\lambda_3$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **A** ($1_{v_2 \ge 2}$) | `3x+1` | 0.4992 | +0.0019 | 0.21446 | 0.00852 | 0.03975 | 0.17654 | 0.09879 | 0.02347 |
| **A** ($1_{v_2 \ge 2}$) | `3x-1` | 0.5003 | +0.0021 | 0.21399 | 0.00823 | 0.03847 | 0.17836 | 0.09171 | 0.02144 |
| **A** ($1_{v_2 \ge 2}$) | `3x+5` | 0.4990 | +0.0039 | 0.21423 | 0.00818 | 0.03819 | 0.17757 | 0.09427 | 0.02242 |
| **A** ($1_{v_2 \ge 2}$) | `5x+1` | 0.5002 | +0.0020 | 0.21463 | 0.00880 | 0.04101 | 0.17735 | 0.09835 | 0.02081 |
| **A** ($1_{v_2 \ge 2}$) | `7x+1` | 0.4978 | +0.0015 | 0.21436 | 0.00839 | 0.03913 | 0.17758 | 0.09757 | 0.02121 |
| **A** ($1_{v_2 \ge 2}$) | `F2[t]` | 0.5006 | +0.0004 | 0.21447 | 0.00834 | 0.03891 | 0.17767 | 0.09373 | 0.02048 |
| **A** ($1_{v_2 \ge 2}$) | `IID(.5)` | 0.5011 | -0.0005 | 0.21428 | 0.00856 | 0.03997 | 0.17875 | 0.08965 | 0.02169 |
| **B** (MSB carry) | `3x+1` | 0.5897 | **-0.6767** | **0.22597** | **0.00217** | **0.00960** | 0.17691 | 0.11686 | 0.01652 |
| **B** (MSB carry) | `3x-1` | 0.5895 | **-0.6779** | **0.22592** | **0.00227** | **0.01005** | 0.17775 | 0.11609 | 0.01576 |
| **B** (MSB carry) | `3x+5` | 0.5898 | **-0.6769** | **0.22593** | **0.00218** | **0.00965** | 0.17735 | 0.11539 | 0.01696 |
| **B** (MSB carry) | `5x+1` | 0.3789 | -0.1674 | 0.21095 | 0.00833 | 0.03949 | 0.17362 | 0.13743 | 0.02269 |
| **B** (MSB carry) | `7x+1` | 0.8539 | -0.0458 | 0.14179 | 0.01954 | 0.13778 | 0.11828 | 0.26581 | 0.03676 |
| **B** (MSB carry) | `F2[t]` | 0.0000 | 0.0000 | 0.00000 | 0.00000 | N/A | 0.00000 | N/A | N/A |
| **B** (MSB carry) | `IID(B3)` | 0.5870 | +0.0016 | 0.21025 | 0.00904 | **0.04299** | 0.17461 | 0.10165 | 0.02257 |

- **Part 2B — Rational & Irrational Baker-Sloped Collatz IETs (`L = 8`, `400` blocks/map, `[C]`):** All `7` maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1`, `F2[t]`, `IID(.5)`) collapse onto identical distributions: rational saddle-connection termination time $\overline{\tau}_{\mathrm{RV}} \in [1.77, 2.10]$ (std `2.16–2.52`), exact integer SAF coefficient $\overline{|\mathrm{SAF}|} \in [12.55, 14.19]$ for $\lambda_j = v_j - \frac{1}{2}\log_2 3$, $P(\mathrm{SAF} = 0) \in [0.015, 0.053]$, and finite-horizon Birkhoff deviation $\overline{\max_{n \le 1000} |S_n|/\sqrt{1000}} \in [1.46, 1.71]$.

---

## 4. Instrument 3 — Stratified Real-Cycle Atlas: Canonical Bar-Graph Origamis $O_{\mathrm{bar}}(\mathbf{v})$ & $\mathcal{H}(2)$ Symplectic Rauzy–Veech Cocycles (`[P3]`, `[C]`, `[R]`)

### 4.1 Canonical Bar-Graph Origami $O_{\mathrm{bar}}(\mathbf{v})$ & Exact $\mathcal{H}(2)$ Symplectic Cyclic Cocycle (`[P3]`)

For every primitive cycle valuation vector $\mathbf{v} = (v_0, \dots, v_{L-1})$ ($v_t \ge 1$, $S = \sum_{t=0}^{L-1} v_t$), define:
1. **Canonical Bar-Graph Origami $O_{\mathrm{bar}}(\mathbf{v}) = O(\sigma_h, \sigma_v)$ of area $S$:** On the $S$ cells $\{(t, y) : 0 \le t < L, 0 \le y < v_t\}$, set $\sigma_v(t, y) = (t, (y+1)\bmod v_t)$ and $\sigma_h(t, y) = (\mathrm{next}(t, y), y)$ (cyclic next column $t'$ with $v_{t'} > y$).
   - **Theorem `[P3]`:** $O_{\mathrm{bar}}(\mathbf{v})$ is always connected (row $y=0$ is a single $L$-cycle visiting every column), its $S_S$-isomorphism class is **bit-exact invariant under all $L$ cyclic rotations of $\mathbf{v}$**, its commutator $[\sigma_h, \sigma_v]$ is genuinely global and arrangement-sensitive (witness: $(1,1,2,2) \mapsto \mathcal{H}(2), g = 2$ vs $(1,2,1,2) \mapsto \mathcal{H}(2,2), g = 3$), and the famous `3x-1` $L = 2$ cycle $5 \to 7$ ($\mathbf{v} = (1, 2)$) produces literally the L-shaped 3-square origami $L_3 \in \mathcal{H}(2)$ (`Veech index = 3`, `EKZ = 4/3`). $\square$
2. **Exact $\mathcal{H}(2)$ Symplectic Rauzy–Veech Cyclic Cocycle $M(\mathbf{b})$:** Using the symmetric pair of Zariski-dense length-$4$ closed Rauzy loops $M_0 = \mathrm{T}\mathrm{T}\mathrm{B}\mathrm{T}$ and $M_1 = \mathrm{B}\mathrm{B}\mathrm{T}\mathrm{B} \in \mathrm{Sp}(\Omega_{\mathrm{rev}}, \mathbb{Z})$ at $\pi_{\mathrm{rev}} = (3,2,1,0)$ (satisfying $M_b^T \Omega_{\mathrm{rev}} M_b = \Omega_{\mathrm{rev}}$ with `0` integer error and strictly hyperbolic $M_0 M_1$ having $|\mu_1| = 4.3903, |\mu_2| = 1.8379$), the cyclic product $M(\mathbf{b}) = \prod_{t=0}^{L-1} M_{b_t}$ ($b_t = \mathbf{1}_{v_t \ge 2}$) has bit-exact rotation-invariant symplectic Lyapunov exponents $\lambda_1^{\mathrm{RV}} = \frac{1}{L}\log|\mu_1|$ and spectral gap $\lambda_2^{\mathrm{RV}} / \lambda_1^{\mathrm{RV}}$ computed overflow- and cancellation-free via the palindromic characteristic equation using $M$ and its $6\times 6$ exterior square $\Lambda^2 M$.

### 4.2 Stratified Null Comparison Across All `351` Real Cycles (`[C]`, `0` Self-Test Discrepancies)

Atlas counts ($L \ge 5$, $|d| \le 199$): `3x+d, d>0` (Stratum A: `92`, Stratum B: `41`); `3x+d, d<0` (Stratum A: **`0`** exact, Stratum B: `79`); `5x+d, d>0` (Stratum A: `34`, Stratum B: `74`); `5x+d, d<0` (Stratum A: `10`, Stratum B: `21`). Rotation invariance across all $L$ shifts of all `351` cycles: **`0` integer discrepancies, max float diff `8.88e-16`**.

**Table 3-1 — Stratified Stouffer $Z$-Scores vs Cyclic Permutation Null $\mathcal{P}(\mathbf{v})$ (`200` samples/cycle):**

| Stratum | $N$ | `g/L` | `s/L` | `k_max` | `H_kappa` | `k_EKZ/L` | `M_diag/L` | `RV_lam1` | `RV_gap` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0` StratA | 92 | -0.50 | +0.48 | -0.07 | +0.46 | -0.33 | +0.72 | +0.41 | -0.35 |
| `3x+d d>0` StratB | 41 | +0.07 | -0.97 | +1.02 | -1.07 | -0.06 | -0.90 | -1.25 | +1.10 |
| `3x+d d<0` StratB | 79 | +0.90 | +0.57 | +0.76 | +0.10 | +0.93 | +0.27 | -0.73 | +0.80 |
| `5x+d d>0` StratA | 34 | +0.31 | +1.10 | -0.96 | +1.24 | +0.49 | +0.29 | -0.80 | +0.66 |
| `5x+d d>0` StratB | 74 | -1.34 | -0.64 | -0.65 | -0.75 | -1.43 | +0.65 | +1.72 | -1.72 |
| `5x+d d<0` StratB | 21 | -0.80 | +0.04 | -1.53 | +0.70 | -0.67 | +0.61 | +1.21 | -1.21 |

**Table 3-2 — Stratified Stouffer $Z$-Scores vs Uniform Composition Null $\mathcal{G}(L, S)$ (`200` samples/cycle):**

| Stratum | $N$ | `g/L` | `s/L` | `k_max` | `H_kappa` | `k_EKZ/L` | `M_diag/L` | `RV_lam1` | `RV_gap` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d d>0` StratA | 92 | +0.24 | +0.06 | +0.95 | -0.04 | +0.27 | +0.52 | -0.40 | +0.76 |
| `3x+d d>0` StratB | 41 | -0.47 | -1.13 | +0.88 | -1.14 | -0.75 | -0.25 | +0.14 | -0.07 |
| `3x+d d<0` StratB | 79 | +1.01 | +0.29 | +0.46 | +0.06 | +0.97 | +0.77 | -0.37 | +0.48 |
| `5x+d d>0` StratA | 34 | +1.39 | -0.65 | +1.50 | -1.11 | +1.26 | -0.08 | -0.59 | +1.64 |
| `5x+d d>0` StratB | 74 | -1.20 | +0.05 | -1.06 | +0.14 | -1.19 | +0.79 | +1.86 | -1.75 |
| `5x+d d<0` StratB | 21 | -1.16 | +0.63 | -1.39 | +1.05 | -1.09 | +0.48 | +1.23 | -1.26 |

**Table 3-3 — Exact Full $\mathrm{SL}_2(\mathbb{Z})$ Teichmüller Orbits & EKZ Sums on Small Real Cycles ($S \le 12$, `[C]`):**

| Map | $x_{\min}$ | $L$ | $S$ | Strat | Stratum ($g, s, k_{\max}$) | Closed? | `Orb_SL2` | $\frac{\pi^2}{3}c_{\mathrm{area}}$ | EKZ $\Lambda$ | $\Lambda/g$ |
|---|---:|---:|---:|---|---|---|---:|---:|---:|---:|
| `3x-1` | 5 | 2 | 3 | B | $\mathcal{H}(2)$ (`2,1,2`) | YES | 3 | `10/9 = 1.1111` | `4/3 = 1.3333` | 0.6667 |
| `3x-1` | 17 | 7 | 11 | B | $\mathcal{H}(6)$ (`4,1,6`) | `>25k` | `>25001` | N/A | N/A | N/A |
| `3x+13` | 211, 283 | 5 | 8 | B | $\mathcal{H}(2)$ (`2,1,2`) | YES | 108 | `10/9 = 1.1111` | `4/3 = 1.3333` | 0.6667 |
| `3x+13` | 319 | 5 | 8 | B | $\mathcal{H}(2,2)$ (`3,2,2`) | YES | 144 | `11/9 = 1.2222` | `5/3 = 1.6667` | 0.5556 |
| `3x+13` | 227, 259 | 5 | 8 | B | $\mathcal{H}(4)$ (`3,1,4`) | YES | 1020 | `6/5 = 1.2000` | `8/5 = 1.6000` | 0.5333 |
| `3x+13` | 251, 287 | 5 | 8 | B | $\mathcal{H}(6)$ (`4,1,6`) | YES | 3864 | `9/7 = 1.2857` | `13/7 = 1.8571` | 0.4643 |
| `3x-31` | 95 | 6 | 9 | B | $\mathcal{H}(2)$ (`2,1,2`) | YES | 108 | `10/9 = 1.1111` | `4/3 = 1.3333` | 0.6667 |
| `3x+59` | 221 | 6 | 10 | B | $\mathcal{H}(2)$ (`2,1,2`) | YES | 36 | `10/9 = 1.1111` | `4/3 = 1.3333` | 0.6667 |
| `3x+59` | 133 | 6 | 10 | B | $\mathcal{H}(2)$ (`2,1,2`) | YES | 216 | `10/9 = 1.1111` | `4/3 = 1.3333` | 0.6667 |
| `3x+59` | 181 | 6 | 10 | B | $\mathcal{H}(2,2)$ (`3,2,2`) | YES | 396 | `11/9 = 1.2222` | `5/3 = 1.6667` | 0.5556 |
| `3x+59` | 149, 185 | 6 | 10 | B | $\mathcal{H}(6)$ (`4,1,6`) | YES | 16996 | `9/7 = 1.2857` | `13/7 = 1.8571` | 0.4643 |

Even at fixed $(L, S) = (5, 8)$ inside `3x+13` Stratum B alone, real cycles populate four distinct strata ($\mathcal{H}(2), \mathcal{H}(2,2), \mathcal{H}(4), \mathcal{H}(6)$) with Veech indices spanning `108` to `3,864` (and `36` to `>25,000` inside `3x+59`), confirming that no stratum, Veech index, or EKZ Lyapunov sum constrains real Collatz cycles (`[R]`).

---

## 5. Elimination Filter Summary (`Test 454 — KILLED`, `0` LOC Lean)

| Mechanism Tested | Control / Barrier That Kills It | Status |
|---|---|---|
| Prime-affine origamis $O_p^{(q,d,v)}$ & $O_p^{(q,d)}(1,2)$ | Theorem `[P1b]` & `[P1c]`: exact $S_p$-isomorphism across all $d$ ($p \nmid d$); Veech group $\Gamma_1(m)$, index $J_2(m)$, and EKZ sum $\Lambda(p, m)$ depend solely on $(p, m)$ (`100%` $d$-blind) | **KILLED `[R]`** |
| $2$-adic parity origamis $O_k^{(q,d)}$ & $O_{k,\mathrm{odd}}^{(q,d)}$ | Theorem `[P1a]`: Sylow-$2$ Mersenne-stratum law shared across all odd $(q,d)$ and $\mathbb{F}_2[t]$; `3x+1, 3x-1, 3x+5, 7x+1` share $k_{\max} = 2^{k-2}-1$ and $g/2^{k-1} \to 1$; `5x+1` saturates $\mathcal{H}(2^{k-1}-1, 2^{k-1}-1)$ | **KILLED `[R]`** |
| Valuation- & carry-driven Rauzy–Veech / KZ cocycles & Collatz IETs | Theorems `[P2a]` & `[P2b]`: valuation stream collapses identically onto `IID(1/2)` for all maps; MSB carry stream exhibits a `4.4x` $\lambda_2$-quench from forbidden `00` yet is `100%` bulk $d$-blind (`3x+1 == 3x-1 == 3x+5`); rational/Baker IETs match `IID(1/2)` | **KILLED `[R]`** |
| Real-cycle bar-graph origamis $O_{\mathrm{bar}}(\mathbf{v})$ & $\mathcal{H}(2)$ symplectic cyclic cocycles | Across `351` real cycles, all `8` bit-exact rotation-invariant observables match $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L,S)$ (`|Stouffer Z| <= 1.25` on `3x+d`, `<= 1.86` across all `96` cells); small cycles spray across strata and Veech indices `3` to `>25,000` | **KILLED `[R]`** |

**Reproducibility (`[C]`):** Complete standalone C11 suite (`gcc -O2 -Wall -Wextra -Werror -std=c11`, `ulimit -v 240000`, `timeout 12s` per binary) executes end-to-end in `7.14s` with exit code `0` and `0` self-test or theorem discrepancies across all three instruments.

---

## Part II — Continent C428 (Test 455)

# Wave 190B-B — Continent C428 (Test 455): Fractional Calculus, Discrete Grünwald–Letnikov / Caputo / Weyl Operators & Mittag-Leffler Subdiffusive Relaxation on Collatz Dynamics

> **Wave / Continent / Test:** Wave 190B-B · Continent **C428** (100% Virgin) · **Test 455**
> **Gate-0 Verdict:** **NEGATIVE — COMPLETE FRACTIONAL-CALCULUS & MITTAG-LEFFLER STRUCTURAL BARRIER (`[P][C][R]`)**
> **Lean Formalization:** `0 LOC` (no genuine positive proof/disproof breakthrough emerged; fast-kill methodology applied).
> **Epistemic Tag Key:** `[P]` Proved mathematical theorem (exact derivation + machine-precision verification), `[C]` Deterministic high-precision C11 computation, `[R]` Decisive refutation of a candidate obstruction or hypothesis, `[H]` Heuristic / structural interpretation.
> **Replay Verification:** Full strict-C11 suite (`frac_core.h`, `selftest.c`, `inst1_mittag_leffler_semigroups.c`, `inst2_gl_fractional_memory.c`, `inst3_cycle_atlas.c`, `replay.sh`) compiles cleanly under `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` and passes with `0` failures in **`16.468 s`** under `ulimit -v 240000` and `timeout 12s` per binary (`selftest: 1.312 s`, `inst1: 1.450 s`, `inst2: 3.524 s`, `inst3: 9.338 s`).

---

## Executive Summary & Verdict Ledger

Continent **C428 (Test 455)** attacks Collatz dynamics through **non-local fractional-order calculus ($0 < \alpha < 2$) and Mittag-Leffler subdiffusive memory kernels**, a completely virgin mathematical territory orthogonal to integer-order Fokker–Planck/Kramers diffusion, Haar wavelets, and classical renewal theory:

1. **Time-Fractional Subdiffusive Master Semigroups $E_\alpha(-t^\alpha \mathcal{L})$** solving ${}^C D_t^\alpha p(t) = -\mathcal{L} p(t)$ on $2$-adic Syracuse graphs $H_k^{(q,d)}$ ($k = 3..7$, extended analytically to $k = 12$) and multi-valuation prime Schreier graphs $\mathcal{S}_p^{(q,d)}(4)$ ($p \in [11, 53]$);
2. **Exact Grünwald–Letnikov ($\Delta_{\mathrm{GL}}^\alpha$), Caputo (${}^C \Delta_{\mathrm{GL}}^\alpha$), & Cyclic Weyl ($D_{\mathrm{cyc}}^\alpha$) Fractional Operators** and Whittle/ARFIMA optimal whitening orders $\alpha^*$ on $2$-adic ruler words $V_{q,d}(M)$ ($M = 6..12$), high-altitude `192`-bit trajectories (`500` orbits $\times$ `128` steps across `7` ensembles including $\mathbb{F}_2[t]$), and stopping-time sequences $\sigma(2n+1)$ ($N = 1024$); and
3. **Bit-Exact Rotation-Invariant, Arrangement-Sensitive Fractional & Mittag-Leffler Cycle Observables** across an exhaustive stratified atlas of **`288`** primitive positive odd cycles (`212` in `3x+d`, $|d| \le 199$; `76` in `5x+d`, $|d| \le 99$; $L \ge 5$, $\max L = 101$), tested against matched permutation nulls $\mathcal{P}(\mathbf{v})$ and composition nulls $\mathcal{G}(L, S)$.

Across three instruments, we prove **nine exact structural theorems (`[P1a]`–`[P3c]`)**, establish **three decisive refutations (`[R1]`–`[R3]`)**, and close C428 as a complete **Negative Barrier**: exact nilpotent-Jordan $2$-adic Mittag-Leffler relaxation and cyclic-shift ruler-word Weyl spectra are algebraically locked across all odd $(q, d)$, prime-Schreier scaling locks `3x+1 == 3x-1 == 3x+5`, high-altitude orbits exhibit pure integer-order Markov memorylessness ($\alpha^*_{\mathrm{GL}}(v) \approx 0$, $\alpha^*_{\mathrm{GL}}(\tilde{X}) \approx 1$), and all nine fractional/Mittag-Leffler real-cycle observables collapse to a complete Stratum B null.

| ID | Tag | Statement / Core Finding | Verification Evidence |
|---|---|---|---|
| **P1a** | `[P]` | **Universal $2$-Adic Mittag-Leffler Conjugacy Lock:** Via Lagarias–Bernstein conjugacy on $(\mathbb{Z}/2^k\mathbb{Z})^\times$, $E_\alpha(-t^\alpha \mathcal{L}_k^{(q,d)})$ is permutation-similar across **all** odd $(q, d)$, locking traces, worst-case TV curves, and half-lives bit-for-bit across `3x+1, 3x-1, 3x+5, 5x+1, 7x+1`. | `225` cells ($k=3..7$, $5$ maps, $3$ $\alpha$, $3$ $t$): `max_diff = 5.963e-19`. |
| **P1b** | `[P]` | **Exact Nilpotent-Jordan $2$-Adic Mittag-Leffler Law & $\Theta(k^{1/\alpha})$ Mixing Blowup:** Because $A_k = P_k - U$ is strictly nilpotent ($A_k^{k-1} = 0$), $E_\alpha(-t^\alpha \mathcal{L}_k) = U + \sum_{m=0}^{k-2} w_m(\alpha, t^\alpha) A_k^m$ with Fractional-Poisson weights $w_m(\alpha, x) = \frac{x^m}{m!} E_\alpha^{(m)}(-x) > 0$. This forces exact normalized trace $\frac{1}{N} + (1 - \frac{1}{N}) E_\alpha(-t^\alpha)$, exact worst-case maximizer $x_* \equiv -d(q-2)^{-1} \pmod{2^k}$, exact nested-coset TV formula, exact algebraic large-$t$ tail $\mathrm{TV} \sim \frac{C_{\mathrm{TV}}(k)}{\Gamma(1-\alpha)} t^{-\alpha}$ with $C_{\mathrm{TV}}(k) = k - r_k + 2 - (k+1) 2^{1-r_k}$ ($r_k = \lceil \log_2(k+1)\rceil$), and subdiffusive mixing-time blowup $t_{1/2}(\alpha; k) = \Theta(k^{1/\alpha})$ (vs. $O(k)$ at $\alpha = 1$). | `||A_k^{k-1}|| = 0.000e+00`; series cross-check `2.711e-19`; trace err `2.168e-19`; TV err `7.047e-19`; `0` $x_*$ viol; $C_{\mathrm{TV}}(3..12)$ verified at $t^\alpha = 10^6$ to `6` digits; $t_{1/2}(0.5; 12) = 67.945$ vs $8.686$ at $\alpha = 1$. |
| **P1c** | `[P]` | **Prime Schreier Mittag-Leffler Scaling Rigidity:** Scaling $x \mapsto d x \bmod p$ conjugates $\mathcal{L}_p^{(q, d)} \cong \mathcal{L}_p^{(q, 1)}$ for all $p \nmid d$, locking $\mathcal{M}_\alpha$, $t_{1/2}(\alpha)$, and the asymptotic $t^{-\alpha}$ memory prefactor $C_{\mathrm{sub}}(p) = \frac{1}{p}\mathrm{tr}(\mathcal{L}_p^+)$ identically across `3x+1, 3x-1, 3x+5`. | `12` primes $p \in [11, 53]$, $V_{\max} = 4$: `max_diff = 6.505e-19`. |
| **P1d** | `[P]` | **Abelian $p \mid d$ & Quadratic-Residue Subdiffusive Memory Freeze:** For $p \mid d$ on $\mathbb{Z}/p\mathbb{Z}$, $0$ isolates ($\lambda_2 = 0$, $C_{\mathrm{sub}} = +\infty$). Even restricted to $(\mathbb{Z}/p\mathbb{Z})^\times$, the Abelian Cayley graph $\mathrm{Ab}_q^*(p)$ disconnects whenever $\langle 2, q \rangle \subsetneq (\mathbb{Z}/p\mathbb{Z})^\times$ (guaranteed when $\left(\frac{2}{p}\right) = \left(\frac{q}{p}\right) = +1$, Dirichlet density $\ge 1/4$), forcing permanent non-ergodic memory freeze ($C_{\mathrm{sub}} = \infty$), whereas non-Abelian $\mathcal{S}_p^{(q,d)}(4)$ is universally connected with $O(1)$ expander memory $C_{\mathrm{sub}} \approx 1.15$ matching random permutation graphs `RandP` (`1.14`). | `12/12` $d=0$ degenerations; `Ab3*` disconnects at $p = 23, 47$ ($\equiv 23 \bmod 24$); `Ab5*` disconnects at $p = 31, 41$ ($\equiv 1, 31 \bmod 40$). |
| **P2a** | `[P]` | **Exact $2$-Adic Ruler-Word Shift Lock, Closed-Form DFT & Anti-Persistent Weyl Spectrum:** For every odd $(q, d)$ and $M \ge 1$, the $2$-adic valuation word $V_{q,d}(M)$ is an exact cyclic shift $\mathrm{rot}_{a_0(q,d)}(R_M)$ of $R_M(n) = 1 + v_2(n)$ ($R_M(0) = M+1$). Its exact DFT is $|\hat{R}_M(k)| = 2^{v_2(k)+1} - 1$ ($\forall 1 \le k < 2^M$), with exact variance $2 - (2M+1)2^{-M} - 2^{-2M}$, exact dyadic autocovariance $\gamma_h(R_\infty) = 2 - 3 \cdot 2^{-v_2(h)}$, exact 5-map invariance of $E_{\mathrm{cyc}}(\alpha)$ and $\alpha_{\mathrm{W}}^*$, exact limiting excess $E_{\mathrm{cyc}}(1; R_\infty) = 3$ (`+50%` over white noise `2`) and $E_{\mathrm{cyc}}(2; R_\infty) = 21/2$ (`+75%` over `6`), and strong negative fractional whitening order $\alpha_{\mathrm{W}}^*(R_{12}) = -0.5909$. | `0` shift mismatches ($5$ maps $\times M=6..12$); DFT err `0.000e+00`; var err `0.000e+00`; 5-map $E_{\mathrm{cyc}}$ & $\alpha_{\mathrm{W}}^*$ diff `0.000e+00`. |
| **P2b / R1** | `[P][R]` | **High-Altitude Markov Memorylessness Refutes Fractional Orbit Memory:** Across `500` orbits $\times$ `128` steps from `192`-bit odd seeds, all `5` integer maps and $\mathbb{F}_2[t]$ match `Geom(1/2)` white-noise increments ($\alpha^*_{\mathrm{GL}}(v) \in [-0.042, -0.029]$ vs `-0.034`) and integer-order Brownian log-altitude ($\alpha^*_{\mathrm{GL}}(\tilde{X}) \in [0.985, 0.996]$ vs `0.994`; `3x+1` Welch $t_v = +0.90, t_X = -0.10$), refuting any fractional Hurst/memory anomaly. | `3,500` high-altitude trajectories (`640`-bit exact arithmetic); Bonferroni $p = 1.000$. |
| **R2** | `[R]` | **Stopping-Time $\sigma(2n+1)$ Fractional Signal Is Pure Log-Drift + First-Step Ruler Leakage:** Raw $\sigma(2n+1)$ ($N=1024$) shows apparent positive memory (`3x+1: +0.041`, `3x-1: +0.132`, `3x+5: +0.073`) solely from monotone $\ln(2n+1)$ growth. Log-detrending flips `3x+1` to $\alpha^*_{\mathrm{GL}} = -0.0874$ ($z = -3.19$) with $\rho_1 = -0.054 < 0 < \rho_8 = +0.032$ — replicated identically by cycle-bearing `3x+5` ($\alpha^*_{\mathrm{GL}} = -0.0741, z = -3.15, \rho_1 = -0.067, \rho_8 = +0.063$) due to $2$-adic first-step ruler-word alternation. | Exact $N=1024$ stopping-time & `30`-shuffle permutation audits across `3x+1, 3x-1, 3x+5`. |
| **P3a–P3c** | `[P]` | **Real-Cycle Exact Structural Identities:** (`[P3a]`) Negative-$d$ bound $(q-2)x_{\min} \ge |d|$ forces empty Stratum A for all `3x+d` ($d<0$). (`[P3b]`) Cyclic Weyl altitude–valuation derivative bridge $\|D_{\mathrm{cyc}}^\alpha \tilde{\mathbf{H}}\|_2 = \|D_{\mathrm{cyc}}^{\alpha-1}\tilde{\mathbf{v}}\|_2$ and exact Whittle shift $\alpha_{\mathrm{opt}}(\tilde{\mathbf{H}}) = 1 + \alpha_{\mathrm{opt}}(\tilde{\mathbf{v}})$. (`[P3c]`) Integer traces $\mathrm{tr}(M_{\mathrm{cyc}}^T M_{\mathrm{cyc}})$ and $\mathrm{tr}((M_{\mathrm{cyc}}^T M_{\mathrm{cyc}})^2)$ are identically permutation-blind, whereas fractional trace $\Phi_{\mathrm{frac}}^{(1/2)}$ is arrangement-sensitive and satisfies $\sum \ln \sigma_j = \ln|2^S - q^L|$. | `288` primitive cycles: `0` `[P3a]` viol; `[P3b]` err `8.493e-16` / `1.199e-14`; `[P3c]` det err `7.836e-15`, `tr12` diff `0.000e+00`, `4,308`-shift rot err `2.767e-15` (`0` NVG viol). |
| **R3** | `[R]` | **Complete Real-Cycle Stratum B Null Across All 9 Fractional & Mittag-Leffler Observables:** Across all `288` primitive cycles (`MC = 100`), mild Stratum A $G_{\mathrm{NVG}}$ shifts (`ML_0.5 = -2.36/-2.58`, `C_sub = -2.46/-2.59`) vanish in Stratum B: `3x+d` Str.B ($n=120$) achieves $\max|Z| = \mathbf{0.99}$ vs $\mathcal{P}(\mathbf{v})$ and $\mathbf{2.27}$ vs $\mathcal{G}(L,S)$; `5x+d` Str.B ($n=58$) achieves $\max|Z| = \mathbf{1.53}$ vs $\mathcal{P}(\mathbf{v})$ and $\mathbf{1.52}$ vs $\mathcal{G}(L,S)$ (Bonferroni $p = 1.000$ across all `108` cells). | `57,600` null draws across `288` cycles (`inst3_cycle_atlas.c`). |

---

## 1. Exact Mathematical Framework & Deterministic Self-Test Verification

### 1.1 High-Precision Mittag-Leffler & Fractional Operator Core (`frac_core.h`)
All core special-function evaluations are implemented in `80`-bit `long double` ($\epsilon_{\mathrm{mach}} \approx 1.08 \times 10^{-19}$):
- **Mittag-Leffler Functions $E_{\alpha,\beta}(z)$:** For $z \ge 0$ and small $|z|$, direct power series $E_{\alpha,\beta}(z) = \sum_{k=0}^\infty z^k / \Gamma(\alpha k + \beta)$. For $z = -x < 0$ and $0 < \alpha < 1$, we use the exact non-oscillatory Pollard / Gorenflo–Loutchko–Luchko integral representation (with exact $\beta$-shift recursion $E_{\alpha,\beta}(-x) = \frac{1}{x}(\frac{1}{\Gamma(\beta-\alpha)} - E_{\alpha,\beta-\alpha}(-x))$ whenever $\beta \ge 1 + \frac{1}{2}\alpha$):
  $$E_{\alpha,\beta}(-x) = \frac{1}{\pi}\int_0^\infty e^{-s} s^{\alpha - \beta} \frac{s^\alpha \sin(\pi(1-\beta)) + x \sin(\pi(1-\beta+\alpha))}{s^{2\alpha} + 2 x s^\alpha \cos(\pi\alpha) + x^2}\, ds,$$
  evaluated via the Takahasi–Mori mixed-exponential rule $s = s_0 \exp(t - e^{-t})$ ($s_0 = \min(x^{1/\alpha}, 1)$), achieving exponential convergence to $\sim 18$ digits across $x \in (0, 10^6]$. For $E_{1/2}(-x) = e^{x^2}\mathrm{erfc}(x)$, an independent Lentz continued fraction for $\mathrm{erfcx}(x)$ ($x \ge 3$) provides an exact external cross-check.
- **Fractional-Poisson / Jordan-Taylor Derivative Weights:** For $0 < \alpha < 1$, $m \ge 0$, $x > 0$, differentiating Pollard's resolvent representation $m$ times with respect to $x$ yields the exact integral representation:
  $$w_m(\alpha, x) := \frac{x^m}{m!} E_\alpha^{(m)}(-x) = \frac{1}{\pi}\int_0^\infty e^{-s} s^{\alpha - 1} \operatorname{Im}\!\left(\frac{(x e^{-i\pi\alpha})^m}{(s^\alpha + x e^{-i\pi\alpha})^{m+1}}\right) ds > 0.$$
- **Discrete Fractional Operators:** Exact causal Grünwald–Letnikov difference $(\Delta_{\mathrm{GL}}^\alpha y)_t = \sum_{j=0}^t (-1)^j \binom{\alpha}{j} y_{t-j}$ via the overflow-free recurrence $w_0^{(\alpha)} = 1$, $w_j^{(\alpha)} = w_{j-1}^{(\alpha)} (j - 1 - \alpha)/j$; exact Caputo modification ${}^C\Delta_{\mathrm{GL}}^\alpha y = \Delta_{\mathrm{GL}}^\alpha(y - y_0 \mathbf{1})$; exact cyclic Weyl Sobolev energy $E_{\mathrm{cyc}}(\alpha; y) = \|D_{\mathrm{cyc}}^\alpha(y - \bar{y})\|_2^2 / \|y - \bar{y}\|_2^2$ via Fourier multiplier $|2\sin(\pi k/L)|^\alpha$; and exact cyclic Whittle optimal differencing order $\alpha_{\mathrm{W}}^* \in [\mathrm{lo}, \mathrm{hi}]$ minimizing the strictly convex objective $\mathcal{J}_{\mathrm{W}}(\alpha) = \ln\left(\frac{1}{L-1}\sum_{k=1}^{L-1} (4\sin^2\frac{\pi k}{L})^\alpha |\hat{y}_k|^2\right) - \frac{2\ln L}{L-1}\alpha$ (using $\prod_{k=1}^{L-1} 2\sin\frac{\pi k}{L} = L$).
- **Linear Algebra:** Exact `long double` Householder–QL eigensolver, Golub–Kahan Householder bidiagonalization with Demmel–Kahan local relative QR convergence, one-sided Jacobi SVD, and an $O(L)$ periodic-bidiagonal inverse-iteration polish for $\sigma_{\min}(M_{\mathrm{cyc}})$ using cancellation-free $1 - q^L/2^S = -\operatorname{expm1}(L\ln q - S\ln 2)$.

### 1.2 Deterministic Self-Test Audit (`selftest.c` — `0` Failures, `1.312 s`)
`[C]` Every numerical primitive is certified independently before running any Collatz experiment:

| Check | Exact Identity / Cross-Check | Measured Max Error | Threshold | Status |
|---|---|---:|---:|:---:|
| 1a | $E_1(z) = e^z$ ($z \in [-50, 5]$) | `0.000e+00` | `< 1e-14` | PASS |
| 1b | $E_2(-x^2) = \cos x$ & $E_2(x^2) = \cosh x$ (series & closed form) | `1.263e-17` / `2.524e-19` | `< 1e-14` | PASS |
| 1c | $E_{1/2}(-x) = e^{x^2}\mathrm{erfc}(x)$ on $[0, 50]$ (**general integral vs. Lentz CF**) | `4.337e-19` | `< 1e-14` | PASS |
| 1d | $E_{1,2}(z) = (e^z - 1)/z$ ($z \in [-50, 5]$) | `0.000e+00` | `< 1e-14` | PASS |
| 1e | General integral vs. Taylor series ($\alpha \in \{0.3, 0.5, 0.75, 0.9\}$, $\beta \in \{1, 1.5, 2\}$) | `2.396e-17` | `< 1e-14` | PASS |
| 2a | $w_m(\alpha, x)$ integral vs. series ($m = 0..5$, $x = 1.5$) | `1.268e-17` | `< 1e-14` | PASS |
| 2b | Fractional-Poisson normalization $\sum_{m=0}^{80} w_m(\alpha, 0.8) = 1$ | `3.795e-18` | `< 1e-12` | PASS |
| 2c | Large-$x$ tail $x w_m(\alpha, 10^5) \to 1/\Gamma(1-\alpha)$ ($m=0..4$) | `8.290e-05` (rel) | `< 1e-3` | PASS |
| 3a | Pure function-value Caputo FDE ${}^C D_t^\alpha E_\alpha(-\lambda t^\alpha) = -\lambda E_\alpha(-\lambda t^\alpha)$ | `4.844e-15` | `< 1e-10` | PASS |
| 3b | Caputo power-law ${}^C D_t^\alpha(t^\gamma) = \frac{\Gamma(\gamma+1)}{\Gamma(\gamma+1-\alpha)} t^{\gamma-\alpha}$ | `3.860e-16` | `< 1e-11` | PASS |
| 4 | Grünwald–Letnikov semigroup $\Delta_{\mathrm{GL}}^\alpha\Delta_{\mathrm{GL}}^\beta y = \Delta_{\mathrm{GL}}^{\alpha+\beta} y$ (`100` random seqs) & ${}^C\Delta(\text{const}) = 0$ | `6.040e-14` / `0.000e+00` | `< 1e-13` | PASS |
| 5 | Cyclic Weyl semigroup $\|D_{\mathrm{cyc}}^{\alpha+\beta}y\|_2 = \|D_{\mathrm{cyc}}^\alpha D_{\mathrm{cyc}}^\beta y\|_2$ & $\prod_{k=1}^{L-1} 2\sin\frac{\pi k}{L} = L$ | `2.177e-16` / `2.787e-18` | `< 1e-14` | PASS |
| 6 | Jacobi SVD vs. `sym_eigen` vs. Bidiag SVD & $\prod \sigma_j = |2^S - 3^L|$ (`1909`) | `1.438e-17` / `5.204e-18` / `1.163e-18` | `< 1e-14` | PASS |

---

## 2. Instrument 1 — Exact Mittag-Leffler Subdiffusive Semigroups on $H_k^{(q,d)}$ & $\mathcal{S}_p^{(q,d)}(4)$

### 2.1 Theorems `[P1a]` & `[P1b]` — Exact Nilpotent-Jordan $2$-Adic Mittag-Leffler Law

Let $P_k^{(q,d)}$ be the $N \times N$ ($N = 2^{k-1}$) doubly-stochastic $2$-adic Syracuse Markov transition matrix on $V_k = (\mathbb{Z}/2^k\mathbb{Z})^\times$, with uniform stationary distribution $\pi = \frac{1}{N}\mathbf{1}$, projection $U = \frac{1}{N}\mathbf{1}\mathbf{1}^T$, Markov generator $\mathcal{L}_k^{(q,d)} = I - P_k^{(q,d)}$, and transient part $A_k^{(q,d)} = P_k^{(q,d)} - U$.

**Theorem `[P1a]` (Universal $2$-Adic Mittag-Leffler Conjugacy Lock):**
*For every $k \ge 2$, every odd $(q, d)$, and every $\alpha > 0, t \ge 0$, the Lagarias–Bernstein parity bijection $\Phi_{q,d}$ on $V_k$ conjugates $P_k^{(q,d)} = \Pi_{\Phi_{q,d}}^{-1} P_k^{\mathrm{univ}} \Pi_{\Phi_{q,d}}$. Consequently, the entire time-fractional Mittag-Leffler semigroup $E_\alpha(-t^\alpha \mathcal{L}_k^{(q,d)})$, its normalized trace, its row total-variation relaxation curves, and its Mittag-Leffler half-lives $t_{1/2}(\alpha; k)$ are bit-for-bit invariant across all odd $(q, d)$.* $\square$

**Theorem `[P1b]` (Exact Nilpotent-Jordan Mittag-Leffler Semigroup, Closed-Form Tail & $\Theta(k^{1/\alpha})$ Blowup):**
*For every $k \ge 2$, every odd $(q, d)$, and every $0 < \alpha \le 1$, $t > 0$:*
1. **Exact Nilpotency & Finite Jordan-Taylor Expansion:** *Because each Syracuse step loses at least $1$ bit of $2$-adic precision, $A_k^{k-1} = 0$ and $A_k^{k-2} \neq 0$ (for $k \ge 3$). Hence $\mathcal{L}_k = (I - U) - A_k$ has eigenvalue $0$ (multiplicity $1$) and eigenvalue $1$ (algebraic multiplicity $N - 1$, maximal Jordan block size $k - 1$). Since $E_\alpha(z)$ is entire, the matrix Mittag-Leffler semigroup terminates in **exactly $k - 1$ terms**:*
   $$E_\alpha\!\big(-t^\alpha \mathcal{L}_k^{(q,d)}\big) = U + \sum_{m=0}^{k-2} w_m(\alpha, t^\alpha)\, A_k^m, \qquad w_m(\alpha, x) := \frac{x^m}{m!} E_\alpha^{(m)}(-x) > 0,$$
   *where complete monotonicity of $E_\alpha(-x)$ guarantees $w_m(\alpha, x) > 0$ and $\sum_{m=0}^\infty w_m(\alpha, x) = 1$ (exact Fractional-Poisson subordination).*
2. **Exact Trace Identity:** *Since $\operatorname{tr}(A_k^m) = 0$ for all $m \ge 1$ and $\operatorname{tr}(I - U) = N - 1$, all Jordan nilpotency vanishes from the trace:*
   $$\frac{1}{N}\operatorname{tr} E_\alpha\!\big(-t^\alpha \mathcal{L}_k^{(q,d)}\big) = \frac{1}{N} + \left(1 - \frac{1}{N}\right) E_\alpha(-t^\alpha).$$
3. **Exact Worst-Case Total Variation & Asymptotic Coefficient $C_{\mathrm{TV}}(k)$:** *The unique $v_2 = 1$ fixed-point residue $x_* \equiv -d(q-2)^{-1} \pmod{2^k}$ (and its twin $x_* + 2^{k-1}$) generates strictly nested uniform cosets $C_0 \subset C_1 \subset \dots \subset C_{k-2} \subset V_k$ of sizes $|C_m| = 2^m$, maximizing $\mathrm{TV}(\delta_x^T E_\alpha(-t^\alpha \mathcal{L}_k), \pi)$ over all $x \in V_k$ with exact closed form:*
   $$d_{\mathrm{TV}}^{\max}(\alpha, t; k) = \frac{1}{2}\sum_{j=0}^{k-2} |S_j|\left|\left(\sum_{m=j}^{k-2} \frac{w_m(\alpha, t^\alpha)}{2^m}\right) - \frac{1}{N}\sum_{m=0}^{k-2} w_m(\alpha, t^\alpha)\right| + \frac{1}{4}\sum_{m=0}^{k-2} w_m(\alpha, t^\alpha),$$
   *where $|S_0| = 1$ and $|S_j| = 2^{j-1}$ ($j \ge 1$). For $0 < \alpha < 1$, every derivative weight shares the **identical** leading large-$x$ asymptotic $w_m(\alpha, x) \sim \frac{1}{\Gamma(1-\alpha)\, x}$ ($\forall m \ge 0$), yielding the exact algebraic relaxation law:*
   $$\lim_{t \to \infty} t^\alpha \, \Gamma(1-\alpha)\, d_{\mathrm{TV}}^{\max}(\alpha, t; k) = C_{\mathrm{TV}}(k) := k - r_k + 2 - (k + 1)\, 2^{1 - r_k}, \qquad r_k := \lceil \log_2(k + 1)\rceil.$$
4. **Subdiffusive Super-Linear Mixing-Time Blowup:** *Whereas the classical Markov semigroup ($\alpha = 1$) exhibits exponential cutoff with $t_{1/2}(1; k) = k - O(1)$, for every $0 < \alpha < 1$ the exponential cutoff is completely destroyed and $C_{\mathrm{TV}}(k) = k - \log_2 k + O(1)$ forces the exact half-life to blow up super-linearly as:*
   $$t_{1/2}(\alpha; k) = \Theta\!\left(k^{1/\alpha}\right) \qquad \left(\text{specifically, } t_{1/2}(1/2; k) \sim \frac{4}{\pi} k^2\right). \quad \square$$

`[C]` **Exact Machine-Precision Verification (`inst1_mittag_leffler_semigroups.c`):**
- Nilpotency `||A_k^{k-1}||_max = 0.000e+00` across all `5` maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) and $k = 3..7$.
- Finite Jordan–Taylor matrix $E_\alpha(-t^\alpha \mathcal{L}_k)$ vs. direct matrix power series $\sum_{r=0}^{75} \frac{(-t^\alpha)^r}{\Gamma(\alpha r+1)} \mathcal{L}_k^r$ (`t = 0.5, k = 3..6`): `max_err = 2.711e-19`.
- Stochasticity (positivity & unit row sums): `max_err = 1.301e-18`.
- **5-Map Conjugacy Lock (`[P1a]`):** `max_diff = 5.963e-19` across all `225` cells.
- **Exact Trace Formula & Nested-Coset TV Formula (`[P1b]`):** `trace_err = 2.168e-19`, `tv_err = 7.047e-19`, `0` violations of $x_*$ maximality.

| $k$ | $N = 2^{k-1}$ | Exact $C_{\mathrm{TV}}(k)$ | $t^\alpha\Gamma(1-\alpha)\mathrm{TV}$ ($\alpha=0.5, x=10^6$) | $t^\alpha\Gamma(1-\alpha)\mathrm{TV}$ ($\alpha=0.75, x=10^6$) | $t_{1/2}(1.0)$ | $t_{1/2}(0.75)$ | $t_{1/2}(0.5)$ | $t_{1/2}(0.5)/k^2$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 4 | `1.0000` | `1.000000` | `1.000002` | `0.5831` | `0.4663` | `0.334` | `0.0371` |
| 4 | 8 | `1.7500` | `1.750000` | `1.750003` | `1.4184` | `1.4376` | `1.744` | `0.1090` |
| 5 | 16 | `2.5000` | `2.500000` | `2.500006` | `2.2883` | `2.6262` | `4.243` | `0.1697` |
| 6 | 32 | `3.2500` | `3.250000` | `3.250009` | `3.1770` | `3.9685` | `8.080` | `0.2244` |
| 7 | 64 | `4.0000` | `4.000000` | `4.000013` | `4.0781` | `5.4522` | `14.059` | `0.2869` |
| 8 | 128 | `4.8750` | `4.875000` | `4.875017` | `4.9881` | `7.2550` | `21.640` | `0.3381` |
| 9 | 256 | `5.7500` | `5.750000` | `5.750023` | `5.9052` | `9.1672` | `30.820` | `0.3805` |
| 10 | 512 | `6.6250` | `6.625000` | `6.625029` | `6.8277` | `11.1771` | `41.598` | `0.4160` |
| 11 | 1024 | `7.5000` | `7.500000` | `7.500037` | `7.7548` | `13.2757` | `53.973` | `0.4461` |
| 12 | 2048 | `8.3750` | `8.375000` | `8.375046` | `8.6858` | `15.4560` | `67.945` | `0.4718` |

### 2.2 Theorems `[P1c]` & `[P1d]` — Prime Schreier Scaling Rigidity & Abelian Memory Freeze

On $\mathbb{Z}/p\mathbb{Z}$ ($p \nmid 2q$), the symmetrized multi-valuation Schreier Laplacian is $\mathcal{L}_p^{(q,d)} = I - \frac{1}{2 V_{\max}} \sum_{v=1}^{V_{\max}}(\Pi_v + \Pi_v^{-1})$ with $T_v(x) = (qx + d)2^{-v} \bmod p$. For any connected $\mathcal{L}_p$ with eigenvalues $0 = \lambda_1 < \lambda_2 \le \dots \le \lambda_p$, its time-fractional trace excess satisfies:
$$\frac{1}{p}\sum_{j=2}^p E_\alpha(-\lambda_j t^\alpha) \sim \frac{C_{\mathrm{sub}}(p)}{\Gamma(1-\alpha)}\, t^{-\alpha}, \qquad C_{\mathrm{sub}}(p) := \frac{1}{p}\operatorname{tr}(\mathcal{L}_p^+) = \frac{1}{p}\sum_{j=2}^p \frac{1}{\lambda_j}.$$

- **Theorem `[P1c]` (Scaling Isomorphism):** For every prime $p \nmid d$, $\phi_d(x) = d x \bmod p$ satisfies $\phi_d \circ T_v^{(q,1)} = T_v^{(q,d)} \circ \phi_d$, locking $\mathcal{L}_p^{(q,d)} \cong \mathcal{L}_p^{(q,1)}$ and all Mittag-Leffler traces, half-lives, and $C_{\mathrm{sub}}(p)$ identically across `3x+1 == 3x-1 == 3x+5`. Verified across all `12` primes $p \in [11, 53]$ ($V_{\max} = 4$): `max_diff = 6.505e-19`.
- **Theorem `[P1d]` (Abelian $p \mid d$ & Quadratic-Residue Disconnection Freeze):** When $p \mid d$, $0$ is an isolated fixed point ($\lambda_2 = 0$, $C_{\mathrm{sub}} = +\infty$, verified `12/12`). Even after deleting $0$ to form the homogeneous Abelian Cayley graph $\mathrm{Ab}_q^*(p)$ on $(\mathbb{Z}/p\mathbb{Z})^\times$, the generator set $\{q \cdot 2^{-v} \bmod p\}$ generates a subgroup of $\langle 2, q \rangle \le (\mathbb{Z}/p\mathbb{Z})^\times$. Whenever $\left(\frac{2}{p}\right) = \left(\frac{q}{p}\right) = +1$ (Dirichlet density $\ge 1/4$: $p \equiv 1, 23 \bmod 24$ for $q=3$; $p \equiv 1, 9, 31, 39 \bmod 40$ for $q=5$), $\mathrm{Ab}_q^*(p)$ splits into $c \ge 2$ components, forcing $\lambda_2 = 0$ and **permanent non-ergodic Mittag-Leffler memory retention** ($C_{\mathrm{sub}} = \infty$). By contrast, any $d \not\equiv 0 \pmod p$ breaks multiplicative subgroup invariance and yields a universally connected affine expander matching random permutation graphs `RandP`. $\square$

`[C]` **Prime Schreier Mittag-Leffler Table ($V_{\max} = 4$, $p \in [11, 53]$):**

| $p$ | $C_{\mathrm{sub}}$ (`3x+1*`) | $C_{\mathrm{sub}}$ (`5x+1`) | $C_{\mathrm{sub}}$ (`7x+1`) | $C_{\mathrm{sub}}$ (`Ab3*`) | $C_{\mathrm{sub}}$ (`Ab5*`) | $C_{\mathrm{sub}}$ (`RandP`) | $\Delta\mathcal{M}_{1/2}(1)$ (`3x+1*`) | $t_{1/2}(0.5)$ (`3x+1*`) | $\lambda_2$ (`3x+1*`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 11 | `1.1151` | `1.0182` | `1.1151` | `0.8758` | `1.1433` | `1.0744` | `0.4115` | `0.6947` | `0.3732` |
| 13 | `1.0433` | `1.1650` | `1.0900` | `1.2449` | `0.9339` | `1.1217` | `0.4072` | `0.6407` | `0.4500` |
| 17 | `1.1005` | `1.1005` | `1.0939` | `0.9836` | `0.9836` | `1.0648` | `0.4212` | `0.6717` | `0.3705` |
| 19 | `1.2012` | `1.1300` | `1.1147` | `0.9671` | `0.9364` | `1.1012` | `0.4304` | `0.7023` | `0.2857` |
| 23 | `1.1145` | `1.1341` | `1.2059` | **`INF (c=2)`** | `0.9691` | `1.1186` | `0.4278` | `0.6703` | `0.4073` |
| 29 | `1.1340` | `1.1406` | `1.1368` | `1.2369` | `1.0459` | `1.1454` | `0.4326` | `0.6741` | `0.3586` |
| 31 | `1.1572` | `1.1482` | `1.1626` | `1.0207` | **`INF (c=2)`** | `1.1329` | `0.4340` | `0.6756` | `0.2705` |
| 37 | `1.1651` | `1.1526` | `1.1531` | `1.1860` | `1.0524` | `1.1309` | `0.4365` | `0.6762` | `0.2768` |
| 41 | `1.1600` | `1.1562` | `1.1490` | `1.1243` | **`INF (c=2)`** | `1.1363` | `0.4375` | `0.6753` | `0.2851` |
| 43 | `1.1547` | `1.1710` | `1.1521` | `1.1235` | `1.2614` | `1.1533` | `0.4379` | `0.6750` | `0.3134` |
| 47 | `1.1591` | `1.1586` | `1.1587` | **`INF (c=2)`** | `1.1172` | `1.1498` | `0.4388` | `0.6750` | `0.3178` |
| 53 | `1.1637` | `1.1621` | `1.1639` | `1.0988` | `1.0968` | `1.1479` | `0.4399` | `0.6752` | `0.2866` |

*(Here `3x+1*` $\equiv$ `3x-1` $\equiv$ `3x+5` to `6.505e-19`. Mean $C_{\mathrm{sub}}$ for $p \ge 23$: `3x+1 = 1.1510`, `5x+1 = 1.1529`, `7x+1 = 1.1603`, `RandP = 1.1394`, while `Ab3*` and `Ab5*` each fail ergodicity on `2/8` primes and average `1.1317` / `1.0905` on the remaining connected primes at $V_{\max}=4$.)*

---

## 3. Instrument 2 — Grünwald–Letnikov Fractional Whitening, Ruler-Word Weyl Spectrum & Orbit Memory

### 3.1 Theorem `[P2a]` — Exact $2$-Adic Ruler-Word Shift Lock & Anti-Persistent Weyl Spectrum

For $N = 2^M$ and odd $(q, d)$, define the truncated $2$-adic valuation word $V_{q,d}(M)[n] := \min(v_2(q(2n+1) + d), M+1)$ ($0 \le n < 2^M$), and let $R_M(0) = M + 1$, $R_M(n) = 1 + v_2(n)$ ($1 \le n < 2^M$).

**Theorem `[P2a]` (Exact Ruler-Word Shift, Closed-Form DFT & Fractional Anti-Persistence):**
1. **Exact 5-Map Cyclic Shift:** *Let $a_0(q, d) \in \{0, \dots, 2^M - 1\}$ be the unique solution to $q(2a_0 + 1) + d \equiv 0 \pmod{2^{M+1}}$. Because $v_2(q(n - a_0)) = v_2(n - a_0)$ for every odd $q$, we have $V_{q,d}(M)[n] = R_M((n - a_0) \bmod 2^M)$ identically for **all** odd $(q, d)$. Thus the cyclic DFT power spectrum $|\hat{V}_{q,d}(k)|^2$, all cyclic Weyl Sobolev energies $E_{\mathrm{cyc}}(\alpha; V_{q,d}(M))$, and the cyclic Whittle optimal whitening order $\alpha_{\mathrm{W}}^*(V_{q,d}(M))$ are strictly $(q, d)$-invariant.*
2. **Exact Closed-Form DFT, Variance & Autocovariance:** *Writing $R_M(n) = 1 + \sum_{j=1}^M \mathbf{1}_{2^j \mid n}$, the DFT of $\mathbf{1}_{2^j \mid n}$ equals $2^{M-j}\mathbf{1}_{2^{M-j} \mid k}$, yielding for every $1 \le k < 2^M$:*
   $$\hat{R}_M(k) = \sum_{s=0}^{v_2(k)} 2^s = 2^{v_2(k)+1} - 1, \qquad \operatorname{Var}(R_M) = 2 - \frac{2M + 1}{2^M} - 2^{-2M} \xrightarrow{M \to \infty} 2,$$
   *and exact limiting dyadic autocovariance $\gamma_h(R_\infty) = 2 - 3 \cdot 2^{-v_2(h)}$ ($\forall h \ge 1$; in particular $\gamma_{\text{odd}} = -1$, $\rho_1 = -1/2$).*
3. **Exact Fractional Anti-Persistent Excess:** *Because half the total variance sits at the Nyquist frequency $k = 2^{M-1}$, the limiting cyclic Weyl Sobolev energy is:*
   $$E_{\mathrm{cyc}}(\alpha; R_\infty) = 2 \sum_{s=1}^\infty 4^{-s} \sum_{j=0}^{2^{s-1}-1} \left(2\sin\frac{\pi(2j+1)}{2^s}\right)^{2\alpha},$$
   *giving exact closed forms $E_{\mathrm{cyc}}(1; R_\infty) = 3$ (**$+50\%$** above white noise $E_{\mathrm{cyc}}(1; \mathrm{WN}) = 2$) and $E_{\mathrm{cyc}}(2; R_\infty) = 21/2$ (**$+75\%$** above white noise $6$), and forcing a strongly negative optimal ARFIMA whitening order $\alpha_{\mathrm{W}}^*(R_M) < -0.59$ (vs. $0$ for i.i.d. $\mathrm{Geom}(1/2)$).* $\square$

`[C]` **Exact Verification (`inst2_gl_fractional_memory.c`, Part 2A):**
`0` cyclic-shift mismatches across `5` maps $\times$ $M \in \{6, 8, 10, 12\}$; DFT error `0.000e+00`; variance error `0.000e+00`; 5-map invariance diff `0.000e+00` on both $E_{\mathrm{cyc}}(\alpha)$ and $\alpha_{\mathrm{W}}^*$; $R_{12}$ autocovariance at $h=1..8$: `-1.000, +0.500, -1.000, +1.250, -1.000, +0.500, -1.000, +1.624` vs. exact `-1, 0.5, -1, 1.25, -1, 0.5, -1, 1.625`.

| $M$ | $N = 2^M$ | $E_{\mathrm{cyc}}(0.25)$ | $E_{\mathrm{cyc}}(0.5)$ | $E_{\mathrm{cyc}}(1.0)$ | $E_{\mathrm{cyc}}(1.5)$ | $E_{\mathrm{cyc}}(2.0)$ | $\alpha_{\mathrm{GL}}^*$ | $\alpha_{\mathrm{W}}^*$ | $\operatorname{Var}(R_M)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 64 | `1.2940` | `1.7066` | `3.0787` | `5.7286` | `10.8710` | `-0.8206` | `-0.7889` | `1.79663` |
| 8 | 256 | `1.2848` | `1.6868` | `3.0263` | `5.6117` | `10.6223` | `-0.6791` | `-0.6658` | `1.93358` |
| 10 | 1024 | `1.2815` | `1.6799` | `3.0084` | `5.5722` | `10.5387` | `-0.6182` | `-0.6137` | `1.97949` |
| 12 | 4096 | `1.2804` | `1.6776` | `3.0026` | `5.5594` | `10.5118` | — | `-0.5909` | `1.99390` |
| **$\mathrm{WN}$** | $\infty$ | `1.0787` | `1.2732` | `2.0000` | `3.3953` | `6.0000` | `0.0000` | `0.0000` | `2.00000` |

### 3.2 High-Altitude Trajectories (`[P2b]` / `[R1]`) & Stopping-Time Sequences (`[R2]`)

`[C][R]` **High-Altitude `192`-Bit Trajectories (`500` orbits $\times$ `128` steps, exact `640`-bit arithmetic):**
On `192`-bit odd seeds (well above any floor-hitting or small-integer boundary), every Collatz map (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`) and the carry-free polynomial analogue $\mathbb{F}_2[t]$ are statistically indistinguishable from matched i.i.d. $\mathrm{Geom}(1/2)$ random walks (Welch $t$-tests vs. `Geom(1/2)`):

| Ensemble | $\alpha_{\mathrm{GL}}^*(v)$ (mean $\pm$ SD) | Welch $t_v$ | $\alpha_{\mathrm{GL}}^*(\tilde{X})$ (mean $\pm$ SD) | Welch $t_X$ | $S_{1/2}(v)$ | $S_{3/2}(v)$ |
|---|---:|---:|---:|---:|---:|---:|
| `3x+1` | `-0.0294 ± 0.0745` | `+0.90` | `0.9940 ± 0.0699` | `-0.10` | `1.1307 ± 0.0316` | `1.8456 ± 0.0949` |
| `3x-1` | `-0.0317 ± 0.0739` | `+0.42` | `0.9949 ± 0.0700` | `+0.09` | `1.1306 ± 0.0315` | `1.8416 ± 0.0940` |
| `3x+5` | `-0.0331 ± 0.0773` | `+0.13` | `0.9949 ± 0.0717` | `+0.10` | `1.1304 ± 0.0323` | `1.8405 ± 0.0977` |
| `5x+1` | `-0.0347 ± 0.0774` | `-0.20` | `0.9905 ± 0.0728` | `-0.88` | `1.1329 ± 0.0321` | `1.8508 ± 0.0918` |
| `7x+1` | `-0.0424 ± 0.0744` | `-1.79` | `0.9847 ± 0.0696` | `-2.21` | `1.1356 ± 0.0309` | `1.8563 ± 0.0900` |
| $\mathbb{F}_2[t]$ | `-0.0304 ± 0.0833` | `+0.66` | `0.9962 ± 0.0782` | `+0.37` | `1.1298 ± 0.0357` | `1.8402 ± 0.1039` |
| `Geom(1/2)` | `-0.0337 ± 0.0783` | `0.00` | `0.9944 ± 0.0699` | `0.00` | `1.1331 ± 0.0327` | `1.8513 ± 0.0966` |

*(The $-0.0337$ offset on `Geom(1/2)` is the exact finite-sample $O(1/N)$ mean-centering bias of the ARFIMA CSS estimator at $N = 128$; exact white-noise Sobolev values are $\sqrt{4/\pi} = 1.1284$ and $\sqrt{3.3953} = 1.8426$.)* This decisively **refutes `[R1]`** any fractional-order memory ($\alpha^* \neq 1$ / $\alpha^* \neq 0$) on high-altitude Collatz trajectories.

`[C][R]` **Stopping-Time Sequences $\sigma(2n+1)$ ($N = 1024$, Raw vs. Log-Detrended, `[R2]`):**

| Map | Mode | $\alpha_{\mathrm{GL}}^*$ | Shuffle Null Mean | $z_{\mathrm{shuf}}$ | $S_{1/2}$ | $S_{3/2}$ | $\rho_1$ | $\rho_2$ | $\rho_4$ | $\rho_8$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+1` | raw | `+0.0407` | `-0.0028` | `+1.91` | `1.1277` | `1.8566` | `-0.006` | `+0.032` | `+0.036` | `+0.071` |
| `3x+1` | log-detr | **`-0.0874`** | `-0.0051` | **`-3.19`** | `1.1521` | `1.8984` | **`-0.054`** | `-0.014` | `-0.008` | **`+0.032`** |
| `3x-1` | raw | `+0.1322` | `+0.0001` | `+5.06` | `1.0644` | `1.7530` | `+0.105` | `+0.154` | `+0.208` | `+0.226` |
| `3x-1` | log-detr | `-0.0128` | `-0.0005` | `-0.47` | `1.1312` | `1.8643` | `-0.015` | `+0.041` | `+0.103` | `+0.125` |
| `3x+5` | raw | `+0.0725` | `-0.0045` | `+2.82` | `1.1147` | `1.8424` | `+0.009` | `+0.056` | `+0.090` | `+0.126` |
| `3x+5` | log-detr | **`-0.0741`** | `-0.0069` | **`-3.15`** | `1.1557` | `1.9129` | **`-0.067`** | `-0.017` | `+0.021` | **`+0.063`** |

**Diagnostic Mechanism (`[R2]`):** Apparent positive fractional persistence in raw $\sigma(2n+1)$ is an artifact of the monotone $\ln(2n+1)$ drift. Once log-detrended, `3x+1` exhibits weak negative anti-persistence (`-0.0874, z = -3.19`), which is **replicated identically by cycle-bearing `3x+5`** (`-0.0741, z = -3.15`). The autocorrelation pattern ($\rho_1 < 0 < \rho_8$) directly reflects the $2$-adic first-step ruler-word alternation of `[P2a]` ($2n+1$ and $2n+3$ alternate $v_2 = 1$ ascents and $v_2 \ge 2$ descents, while lag-$8$ pairs share their mod-$16$ residue and first $3$–$4$ steps). In `3x-1`, multi-basin switching between cycles `1, 5, 17` injects extra positive short-range correlation ($\rho_4 = +0.103, \rho_8 = +0.125$) that cancels the lag-$1$ ruler anti-persistence. Thus stopping-time fractional indices carry zero cycle-obstruction power.

---

## 4. Instrument 3 — Stratified Real-Cycle Fractional Calculus & Mittag-Leffler Atlas

### 4.1 Exhaustive Primitive Census & Exact Cycle Theorems (`[P3a]`–`[P3c]`)

An exhaustive coprime primitive search ($\gcd(x_{\min}, |d|) = 1$, no proper period dividing $L$, $L \ge 5$) discovers **`288`** primitive positive odd cycles ($\max L = 101$):
- **`3x+d` (`|d| <= 199, 3 \nmid d`, $x_{\min} \le 500{,}000$):** **`212`** cycles — **Stratum A** ($x_{\min} < |d|$): **`92`** (`92` with $d > 0$, **`0` with $d < 0$**); **Stratum B** ($x_{\min} \ge |d|$): **`120`** (`41` with $d > 0$, `79` with $d < 0$).
- **`5x+d` (`|d| <= 99, 5 \nmid d`, $x_{\min} \le 200{,}000$):** **`76`** cycles — Stratum A: **`18`**; Stratum B: **`58`**.

**Exact Proved Cycle Identities (`[P3a]`–`[P3c]`):**
1. **`[P3a]` Negative-$d$ Stratum Threshold:** For $d < 0$, minimality at $x_{\min}$ forces $(q x_{\min} - |d|)/2 \ge x_{\min} \implies (q - 2)x_{\min} \ge |d|$ (`0/288` violations; for $q = 3$, Stratum A is identically empty: `0` cycles).
2. **`[P3b]` Cyclic Weyl Altitude–Valuation Derivative Bridge:** Because the zero-mean cyclic altitude satisfies $\tilde{H}_{t+1} - \tilde{H}_t = \tilde{v}_t := v_t - S/L$, its DFT satisfies $|\hat{\tilde{H}}_k| = |\hat{\tilde{v}}_k| / (2\sin\frac{\pi k}{L})$, forcing exact identities $\|D_{\mathrm{cyc}}^\alpha \tilde{\mathbf{H}}\|_2 = \|D_{\mathrm{cyc}}^{\alpha - 1}\tilde{\mathbf{v}}\|_2$ (`max_rel_err = 8.493e-16`) and $\alpha_{\mathrm{opt}}(\tilde{\mathbf{H}}) = 1 + \alpha_{\mathrm{opt}}(\tilde{\mathbf{v}})$ (`max_err = 1.199e-14`) across all `288` cycles.
3. **`[P3c]` Periodic-Jacobi Gram Arrangement Dichotomy:** For $M = M_{\mathrm{cyc}}(\mathbf{v})$, $G = M^T M$ is periodic tridiagonal with diagonal $4^{v_t} + q^2$ and off-diagonal $-q 2^{v_{t+1}}$. Consequently, its integer power traces $\operatorname{tr}(G) = \sum_t (4^{v_t} + q^2)$ and $\operatorname{tr}(G^2) = \sum_t (4^{v_t}+q^2)^2 + 2q^2 \sum_t 4^{v_t}$ are **identically arrangement-blind** across $\mathcal{P}(\mathbf{v})$ (`max_diff = 0.000e+00`), whereas its **fractional** inverse square-root trace $\Phi_{\mathrm{frac}}^{(1/2)}(\mathbf{v}) = \frac{1}{L}\operatorname{tr}(G^{-1/2}) = \frac{1}{L}\sum \sigma_j^{-1}$ and condition ratio $\kappa_{1/2} = \sqrt{\sigma_{\max}/\sigma_{\min}}$ are genuinely arrangement-sensitive (`265/288` single-shuffle sensitivity) and satisfy $\sum_{j=1}^L \ln \sigma_j = \ln|2^S - q^L|$ (`max_rel_err = 7.836e-15`). $\square$

`[C]` **Bit-Exact Rotation-Invariance Audit (`4,308` nontrivial cyclic shifts across all `288` cycles):**
- Cyclic NVG isomorphism violations: **`0`**.
- Max relative floating-point error across all `9` observables and `4,308` shifts: **`2.767e-15`** (`S_{1/2}: 0.0e+00`, `S_{3/2}: 0.0e+00`, $\alpha_{\mathrm{opt}}$: `1.1e-16`, $\Phi_{1/2}$: `1.5e-16`, $\kappa_{1/2}$: `1.7e-16`, $\mathcal{M}_{1/2}$: `1.5e-16`, $\mathcal{M}_{3/4}$: `1.9e-16`, $C_{\mathrm{sub}}$: `1.2e-15`, $\mathrm{Skew}_{I^{1/2}}$: `2.8e-15`).

### 4.2 Landmark Primitive Cycles & Complete Stratified Null Tables (`[R3]`)

`[C]` **Landmark Real Primitive Cycles:**

| Map (Str) | $x_{\min}$ | $(L, S)$ | $S_{1/2}$ | $S_{3/2}$ | $\alpha_{\mathrm{opt}}$ | $\Phi_{1/2}$ | $\kappa_{1/2}$ | $\mathcal{M}_{1/2}$ | $\mathcal{M}_{3/4}$ | $C_{\mathrm{sub}}$ | $\mathrm{Skew}_{I^{1/2}}$ |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x-1 (B)` | 17 | (7, 11) | `1.253` | `2.106` | `0.462` | `8.7423` | `31.393` | `0.4902` | `0.4580` | `0.853` | `-0.684` |
| `3x+5 (B)` | 187 | (17, 27) | `1.187` | `1.919` | `0.813` | `23.9238` | `113.708` | `0.4612` | `0.4285` | `1.014` | `+0.180` |
| `3x+11 (B)` | 13 | (8, 14) | `1.151` | `1.597` | `1.438` | `0.7653` | `6.539` | `0.4877` | `0.4555` | `0.954` | `-0.604` |
| `3x+85 (A)` | 7 | (56, 100) | `1.163` | `1.922` | `0.930` | `1.0391` | `59.041` | `0.4564` | `0.4239` | `1.261` | `+0.222` |
| `3x+107 (A)` | 1 | (53, 106) | `1.159` | `1.991` | `1.010` | `1.5473` | `345.481` | `0.4509` | `0.4180` | `1.166` | `-0.252` |
| `3x+125 (B)` | 899 | (74, 118) | `1.102` | `1.689` | `1.014` | `8.9631` | `138.828` | `0.4580` | `0.4256` | `1.399` | `+0.510` |
| `3x+139 (A)` | 11 | (74, 136) | `1.095` | `1.734` | `1.097` | `0.7059` | `19.894` | `0.4529` | `0.4201` | `1.294` | `-0.863` |
| `3x+143 (A)` | 7 | (80, 140) | `1.145` | `1.905` | `0.984` | `2.6670` | `137.740` | `0.4552` | `0.4226` | `1.360` | `-0.100` |
| `3x+197 (A)` | 5 | (69, 141) | `1.125` | `1.799` | `0.984` | `0.7471` | `59.685` | `0.4570` | `0.4244` | `1.429` | `-0.455` |

`[C][R]` **Stratified Stouffer $Z$-Scores vs. Permutation Null $\mathcal{P}(\mathbf{v})$ (`MC = 100` draws/cycle):**

| Stratum | $n$ | $S_{1/2}$ | $S_{3/2}$ | $\alpha_{\mathrm{opt}}$ | $\Phi_{1/2}$ | $\kappa_{1/2}$ | $\mathcal{M}_{1/2}$ | $\mathcal{M}_{3/4}$ | $C_{\mathrm{sub}}$ | $\mathrm{Skew}_{I^{1/2}}$ | $\max|Z|$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d` Str.A ($d>0$) | 92 | `-0.67` | `-0.22` | `+1.12` | `+0.61` | `+0.95` | `-2.36` | `-2.35` | `-2.46` | `+1.04` | `2.46` |
| `3x+d` Str.B ($d>0$) | 41 | `+0.87` | `+0.57` | `-0.88` | `-1.34` | `-1.29` | `+1.06` | `+1.08` | `+0.72` | `-0.54` | `1.34` |
| `3x+d` Str.B ($d<0$) | 79 | `+0.35` | `+0.47` | `+0.30` | `-0.26` | `-0.06` | `-1.26` | `-1.24` | `-1.34` | `+1.50` | `1.50` |
| **`3x+d` Str.B (ALL)** | **120** | `+0.80` | `+0.71` | `-0.27` | `-0.99` | `-0.80` | `-0.40` | `-0.38` | `-0.67` | `+0.90` | **`0.99`** |
| `5x+d` Str.A | 18 | `+0.57` | `+0.47` | `-0.24` | `-0.90` | `-0.92` | `-0.14` | `-0.14` | `-0.37` | `+0.28` | `0.92` |
| **`5x+d` Str.B** | **58** | `-0.51` | `+0.00` | `+1.37` | `+0.94` | `+1.36` | `-1.28` | `-1.25` | `-1.53` | `-0.48` | **`1.53`** |

`[C][R]` **Stratified Stouffer $Z$-Scores vs. Composition Null $\mathcal{G}(L, S)$ (`MC = 100` draws/cycle):**

| Stratum | $n$ | $S_{1/2}$ | $S_{3/2}$ | $\alpha_{\mathrm{opt}}$ | $\Phi_{1/2}$ | $\kappa_{1/2}$ | $\mathcal{M}_{1/2}$ | $\mathcal{M}_{3/4}$ | $C_{\mathrm{sub}}$ | $\mathrm{Skew}_{I^{1/2}}$ | $\max|Z|$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d` Str.A ($d>0$) | 92 | `-0.66` | `-0.26` | `+1.12` | `+0.39` | `+1.00` | `-2.58` | `-2.56` | `-2.59` | `+1.12` | `2.59` |
| `3x+d` Str.B ($d>0$) | 41 | `+1.13` | `+0.89` | `-0.83` | `+0.61` | `+2.50` | `+1.26` | `+1.27` | `+0.85` | `-1.43` | `2.50` |
| `3x+d` Str.B ($d<0$) | 79 | `+0.16` | `+0.31` | `+0.38` | `+0.81` | `+1.00` | `-1.19` | `-1.17` | `-1.29` | `+1.60` | `1.60` |
| **`3x+d` Str.B (ALL)** | **120** | `+0.79` | `+0.77` | `-0.18` | `+1.01` | `+2.27` | `-0.23` | `-0.20` | `-0.55` | `+0.46` | **`2.27`** |
| `5x+d` Str.A | 18 | `+0.61` | `+0.52` | `-0.33` | `-0.29` | `+0.31` | `-0.22` | `-0.21` | `-0.46` | `+0.46` | `0.61` |
| **`5x+d` Str.B** | **58** | `-0.49` | `+0.15` | `+1.40` | `+0.41` | `+0.24` | `-1.27` | `-1.24` | `-1.52` | `-0.00` | **`1.52`** |

**Verdict `[R3]`:** Across all `108` stratum $\times$ observable $\times$ null cells, Bonferroni-corrected significance is $p = 1.000$. In the $3x+1$-like Stratum B (`120` cycles in `3x+d`, `58` in `5x+d`), every cyclic Weyl fractional Sobolev norm, Whittle optimal differencing order, fractional cycle-operator trace/condition ratio, cyclic NVG Mittag-Leffler trace, asymptotic subdiffusive memory coefficient, and rotation-averaged Abel/Caputo fractional integral skewness sits completely inside the random permutation and composition nulls.

---

## 5. Gate-0 Synthesis & Structural Barrier Verdict

Continent **C428 (Test 455)** closes decisively as a **Complete Fractional-Calculus & Mittag-Leffler Structural Barrier (`[P][C][R]`, 0 LOC Lean)**:

1. **Exact Local Algebraic Blindness (`[P1a]`, `[P1b]`, `[P1c]`, `[P2a]`):** Replacing classical integer-order Markov semigroups and finite differences with non-local Caputo/Grünwald–Letnikov/Weyl fractional operators and Mittag-Leffler memory kernels produces rich exact structure — notably the exact finite nilpotent-Jordan $2$-adic Mittag-Leffler law with $C_{\mathrm{TV}}(k) = k - r_k + 2 - (k+1)2^{1-r_k}$ and $\Theta(k^{1/\alpha})$ subdiffusive mixing blowup, the quadratic-residue Abelian memory freeze on $(\mathbb{Z}/p\mathbb{Z})^\times$, and the exact ruler-word DFT $|\hat{R}_M(k)| = 2^{v_2(k)+1} - 1$ — **yet every single local $2$-adic and prime-Schreier fractional invariant is strictly locked by conjugacy, cyclic shift, or scaling isomorphism across cycle-free and cycle-bearing maps alike.**
2. **Global Markov Memorylessness (`[P2b]`, `[R1]`, `[R2]`):** High-altitude Collatz dynamics is strictly integer-order Markovian ($\alpha^*_{\mathrm{GL}}(v) \approx 0$, $\alpha^*_{\mathrm{GL}}(\tilde{X}) \approx 1$), and the weak negative fractional signal in log-detrended stopping times $\sigma(2n+1)$ is shared identically by `3x+1` and `3x+5` via first-step $2$-adic ruler-word alternation.
3. **Real-Cycle Stratum B Null (`[P3a]`–`[P3c]`, `[R3]`):** None of the nine bit-exact rotation-invariant, arrangement-sensitive fractional Sobolev, Whittle, fractional cycle-operator, NVG Mittag-Leffler, or Abel-skewness observables separates genuine Stratum B cycles from random parity words (`max |Z| = 0.99` vs $\mathcal{P}(\mathbf{v})$, `2.27` vs $\mathcal{G}(L,S)$).

**Recommendation:** Close C428 in the autopsy ledger with `0 LOC` Lean; do not invest formalization or further search in fractional differential/difference operators or Mittag-Leffler subdiffusion on Collatz dynamics.
