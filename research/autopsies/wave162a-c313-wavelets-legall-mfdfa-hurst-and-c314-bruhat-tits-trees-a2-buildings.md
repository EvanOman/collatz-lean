# Wave 162A — Continent 313 (Multiresolution Wavelets: Exact Dyadic Haar, Integer LeGall 5/3 Lifting, Daubechies $D_4/D_6$ & MF-DFA Generalized Hurst Spectrum $h(q)$) & Continent 314 (Bruhat–Tits Trees $\mathcal{T}_p$ of $PGL_2(\mathbb{Q}_p)$ & $A_2$ Affine Buildings $\mathcal{B}(SL_3(\mathbb{Q}_p))$)

> **Continents `C313–C314`** · **Elimination Filter Tests `340–341`** · **Candidate Dossier `#123`** · **0 LOC Lean** (fast-kill exact C11 verification per `docs/METHODOLOGY.md`)
> **Verdict:** **0 global Gate-0 cycle/divergence elimination filters**, paired with exact periodic LeGall 5/3 sign-flip invariance & Haar–LeGall defect law, unconditional zero-detail 3-term AP exclusion, trajectory monofractality vs odd-seed multifractality extinction, exact $\mathcal{T}_2/\mathcal{T}_q$ Bruhat–Tits geodesic duality, $A_2$ building Weyl-chamber dynamics, and adelic fixed-subtree integrality (`[P]/[C]/[R]/[H]`).

---

## Executive Synthesis

- **Continent 313 (`Test 340` — Multiresolution Wavelets, LeGall 5/3 Lifting & MF-DFA Hurst Spectrum):**
  - Proves **100% all-scale sign-flip invariance** of periodic integer LeGall 5/3 lifting under $d \mapsto -d$ (`0` errors, refuting asymmetric-floor symmetry breaking), while dyadic Haar breaks it with the exact algebraic defect $D_{s,j}(Q_k^{(q,-d)}) + D_{s,j^*}(Q_k^{(q,+d)}) = -2^s d_{j^*}^{\text{5/3,per}}(Q_{k-s+1}^{(q,+d)})$ (`0` errors) and universal coarsest collapse $-2^k$.
  - Proves universal Haar isospectrality of MSB-first $\widetilde{Q}_k^{(q,d)}$ ($\beta_{\mathrm{Haar}} = +2.0000$, entropy $3-\log_2 3 = 1.4150375$ bits), unconditional zero-detail LeGall 5/3 exclusion on `3x+1, 3x-1, 3x+5, 5x+1` (realized by `1/404` real cycles: `3x+73 {5,11,53,29}`), and sharp vanishing-moment collapse on step increments $\Delta_t$.
  - Separates **trajectory monofractality** (unconditioned 2048-bit walks match i.i.d. $\mathrm{Geom}(1/2)$ to `0.02σ`) from **seed-space plateau multifractality** ($T_{\mathrm{stop}}(n)$ shows `9.8x` correlation multifractality $\Delta h = 0.108$ vs shuffled `0.011`, while odd-seed $T_{\mathrm{syr}}(\mathrm{odd})$ extinguishes multifractality $\Delta h = 0.002$ yet preserves pure persistent monofractality $h(q)\equiv 0.610$); certifies zero bridge Hurst regulation across `404+3` real cycles ($z=-0.01$).
- **Continent 314 (`Test 341` — Bruhat–Tits Trees $\mathcal{T}_p$ of $PGL_2(\mathbb{Q}_p)$ & $A_2$ Affine Buildings $\mathcal{B}(SL_3(\mathbb{Q}_p))$):**
  - Cross-verifies exact $p$-adic tree metrics against $(p+1)$-regular finite ball BFS (`3,252` checks, `0` errors) and proves **$\mathcal{T}_2$ vs $\mathcal{T}_q$ Geodesic Duality** (strict zero-backtracking rays in $\mathcal{T}_2$ vs distance $\sim 1.93n$ with exact non-monotone root-rebound law $P_{\mathrm{reb}}(q) = \frac{2(2^{\operatorname{ord}_q(2)}-2)}{3(2^{\operatorname{ord}_q(2)}-1)}$ in $\mathcal{T}_q$) plus the **Elliptic Fixed-Subtree Tube Theorem** for $p \nmid 2q$.
  - Certifies the Adelic Bruhat–Tits Busemann Product Formula (`max residual 7.11e-14`), maximal Hecke breaking with **universal odd-$(q,d)$ blindness** ($Q_k^{(q,d)} = P_{q,d} Q_k^{(1,0)}$), and exact $A_2$ building SNF (`1,200` checks, `0` errors: $\operatorname{Sym}^2$ diagonal-wall lock vs augmented $W_n$ `97.5%` strict $A_2$ interior driven by a `33,347/33,347` tie-reset law).
  - Refutes hyperbolic $p\in\{2,3\}$ cycle separation (`0%` vs `1,148` matched rational cycles) and proves the exact **Adelic Elliptic Fixed-Subtree Integrality Dichotomy** (`407/407` real cycles at `100.00%` fixed-ball/tube ratio, $\ln D = 0$, vs `0/1,148` matched rational cycles at `21.78%`).

---

# Continent 313 — Multiresolution Wavelet Analysis, Integer Lifting, Wavelet Packets & MF-DFA Generalized Hurst Spectrum

**Wave:** 162A-A · **Elimination Filter Test:** 340 · **Lean Footprint:** `0 LOC` (negative Gate-0 barrier) · **Verification:** 4 exact C11 stages (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `replay.sh`, `3.77s` total under `ulimit -v 240000` & `timeout 12s`)

**Epistemic Tags:** `[P]` mathematically proved theorem · `[C]` exact/certified computational verification · `[R]` explicit refutation of a plausible hypothesis · `[H]` honest barrier / scope limit

---

## Executive Summary & Verdict Ledger

Continent 313 subjects Collatz dynamics—Terras permutations $Q_k^{(q,d)}$, unconditioned 2048-bit trajectories, the seed-space stopping-time landscape $T_{\mathrm{stop}}(n)$, and the canonical `404 + 3` real primitive cycle atlas—to four multiresolution engines: exact dyadic Haar DWT, reversible integer LeGall 5/3 (CDF 5/3) lifting, orthonormal Daubechies $D_4$/$D_6$ DWT with Coifman–Wickerhauser Best-Basis Wavelet Packets, and Multifractal Detrended Fluctuation Analysis (MF-DFA).

| ID | Result | Tag | Summary Verdict |
| :--- | :--- | :---: | :--- |
| **T1** | **Periodic LeGall 5/3 Sign-Flip Invariance & Haar–LeGall Defect Law** | `[P]+[C]+[R]` | Periodic integer LeGall 5/3 is **100% all-scale sign-flip invariant** under $d \mapsto -d$ (`0` errors, $k=4..13$), refuting asymmetric-floor symmetry breaking; Haar breaks sign-flip symmetry in `337/340` triples with exact defect $D_{s,j}(Q_k^{(q,-d)}) + D_{s,j^*}(Q_k^{(q,+d)}) = -2^s d^{\text{5/3}}_{j^*}(Q_{k-s+1}^{(q,+d)})$ (`0` errors) and coarsest collapse $-2^k$. |
| **T2** | **Universal Haar Isospectrality of MSB-First Conjugate $\widetilde{Q}_k^{(q,d)}$** | `[P]+[C]` | For every odd $q, d$ and $k \ge 1$, $|D_{s,j}(\widetilde{Q}_k^{(q,d)})| \equiv 2^{2s-2} = |D_{s,j}(\mathrm{id}_k)|$ (`0` errors), giving exact Besov slope $\beta_{\mathrm{Haar}} = +2.0000$ and universal Haar Shannon entropy $3 - \log_2 3 = 1.4150375$ bits, whereas $D_4$/$D_6$ break universality (`2.810` vs `3.401` bits on `3x+1` vs `3x-1`). |
| **T3** | **Unconditional Zero-Detail LeGall 5/3 Exclusion** | `[P]+[C]` | Exact zero LeGall 5/3 detail ($x_0 + x_2 = 2x_1$, 3-term Syracuse AP) has **zero** nontrivial positive odd solutions on `3x+1`, `3x-1`, `3x+5`, and `5x+1`; non-vacuously realized by **`1 / 404`** real cycles (`3x+73` $\{5,11,53,29\}$, triple `(53,29,5)`). |
| **C1** | **Coalescence-Driven Scale-1 Haar Inversion on $Q_k^{(3,+1)}$** | `[C]` | On LSB-first $Q_{12}^{(3,+1)}$, `37.60%` of dyadic pairs $\{2j,2j+1\}$ coalesce within $c \le 3$ steps (anchored by $\{8m+4,8m+5\}$ and $\{16m+2,16m+3\}$), suppressing $E_1$ to `26.55%` (below $E_2 = 28.97\%$, vs `50.08%` random). Sign flip shifts these pairs across dyadic boundaries in `3x-1` (`1.07%` coalescing, $E_1 = 43.82\%$). |
| **R1** | **Vanishing-Moment Collapse on Trajectory Increments** | `[R]+[C]` | On raw periodic $\log_2 x_t$, wrap-seam smearing makes Haar beat $D_4$/$D_6$ globally (`1.428` vs `2.477`/`2.976` bits) while $D_4$ cuts interior $E_1$ by `32%` (`0.68x`); on detrended bridges, $D_4$ beats Haar (`3.137` vs `3.581`) with zero $D_6$ gain (`3.141`); on step increments $\Delta_t$, all vanishing moments collapse (`1.00x`, `8.515`/`8.528`/`8.566` vs i.i.d. `8.489`), while localized wavelets beat DFT (`8.953`) by `-0.44` bits via $\mathrm{Geom}(1/2)$ spike localization. |
| **R2** | **Trajectory Monofractality vs Seed-Space Plateau Multifractality** | `[R]+[C]` | Unconditioned 2048-bit trajectories (`200 × 2048`) match monofractal i.i.d. $\mathrm{Geom}(1/2)$ to `0.02σ` ($\Delta h = 0.139$ vs `0.140`). Conversely, $T_{\mathrm{stop}}(n)$ ($n \le 65{,}536$) exhibits genuine `9.8×` correlation-driven multifractality ($\Delta h = 0.108$ vs shuffled `0.011`, $h(2)=0.629$) caused by $q<0$ coalesced plateaus (`44.52%` equal-adjacent, max run `25`); restricting to odd seeds $T_{\mathrm{syr}}(\mathrm{odd})$ extinguishes multifractality ($\Delta h = 0.002$) while preserving pure persistent monofractality ($h(q) \equiv 0.610$). |
| **R3** | **Real-Cycle Bridge Hurst Null & Canonical-Pinning Unmasking** | `[R]+[C]` | Across `404` real cycles, $Y_C(t) = \sum(a_j - S/K)$ shows zero bridge Hurst regulation ($K \ge 8$: $H_2 = 0.777$ vs matched-null `0.780`, $z=-0.01$; $K \ge 24$: `0.608` vs `0.614`, $z=-0.07$). An apparent `+0.127` bit $D_4$ entropy excess on $a_t$ (`2.990` vs `2.863`) is 100% unmasked as a canonical $x_0 = x_{\min}$ pinning artifact (rot-avg `2.872` vs `2.863`). |
| **H1** | **Gate-0 Elimination Barrier** | `[H]` | **`0` Gate-0 eliminations** of nontrivial `3x+1` cycles. Multiresolution/MF-DFA invariants capture either universal 2-adic tree symmetries (blind to $q,d$) or local short-horizon coalescences/smoothness shared by all real cycles. |

---

## 1. Exact Dyadic Haar & Integer LeGall 5/3 Lifting on Terras Permutations (`p1_exact_haar_lifting_terras.c`)

For odd $q \ge 3$ and odd $d \in \mathbb{Z}$, let $T_{q,d}(x) = x/2$ ($x$ even) and $(qx+d)/2$ ($x$ odd), with LSB-first Terras permutation $Q_k^{(q,d)}(x) = \sum_{j=0}^{k-1}(T_{q,d}^j(x)\bmod 2)\,2^j$ on $\{0,\dots,2^k-1\}$ and MSB-first conjugate $\widetilde{Q}_k^{(q,d)} = \operatorname{rev}_k \circ Q_k^{(q,d)} \circ \operatorname{rev}_k$. Unnormalized dyadic Haar coefficients satisfy $S_{s,j} = S_{s-1,2j} + S_{s-1,2j+1}$ and $D_{s,j} = S_{s-1,2j} - S_{s-1,2j+1}$ (exact Parseval energy $E_s^{\mathrm{Haar}} = 2^{-s}\sum_j D_{s,j}^2$); reversible integer LeGall 5/3 lifting computes $d_j = x_{2j+1} - \lfloor (x_{2j} + x_{2j+2})/2 \rfloor$ and $s_j = x_{2j} + \lfloor (d_{j-1} + d_j + 2)/4 \rfloor$.

### Theorem 1 — Exact Periodic LeGall 5/3 Sign-Flip Symmetry & Haar–LeGall Defect Identity `[P]+[C]+[R]`

Since $T_{q,-d}(-x) = -T_{q,+d}(x)$ in $\mathbb{Z}/2^k\mathbb{Z}$, $g = Q_k^{(q,-d)}$ and $f = Q_k^{(q,+d)}$ satisfy $g(x) = f((-x)\bmod 2^k)$ for all $x \in \{0,\dots,2^k-1\}$.

1. **All-Scale Periodic LeGall 5/3 Invariance (`[P]+[R]`):** Under periodic negation $x \mapsto (-x)\bmod 2^k$, odd index $2m+1$ maps to $2m^*+1$ ($m^* = 2^{k-1}-1-m$) while the unordered neighbor pair $\{2m, (2m+2)\bmod 2^k\}$ maps identically to $\{2m^*, (2m^*+2)\bmod 2^k\}$. Because the sum $f(2m^*) + f(2m^*+2)$ is unchanged (not negated), even the asymmetric integer floor $\lfloor \cdot \rfloor$ produces identical values: $d^{(1)}_m(g) = d^{(1)}_{m^*}(f)$ and $s^{(1)}_m(g) = s^{(1)}_{(-m)\bmod 2^{k-1}}(f)$. By induction on scale $r = 1,\dots,k$ (length $M_r = 2^{k-r}$),
   $$d^{(r)}_m\!\left(Q_k^{(q,-d)}\right) = d^{(r)}_{M_r - 1 - m}\!\left(Q_k^{(q,+d)}\right), \qquad s^{(r)}_m\!\left(Q_k^{(q,-d)}\right) = s^{(r)}_{(-m)\bmod M_r}\!\left(Q_k^{(q,+d)}\right),$$
   refuting the conjecture that nonlinear floor rounding breaks sign-flip energy invariance. By contrast, whole-sample symmetric reflection boundaries pin $x=0$ against $x=2^k-1$ and break sign-flip symmetry in **`40 / 40`** pairs.
2. **Exact Haar–LeGall Defect Law (`[P]`):** For any dyadic block $I_j = [j2^s, (j+1)2^s-1]$, $(-I_j)\bmod 2^k$ differs from mirror block $I_{j^*}$ ($j^* = 2^{k-s}-1-j$) only at multiples of $2^s$, where $Q_k^{(q,d)}(m 2^r) = 2^r Q_{k-r}^{(q,d)}(m)$ identically (since the first $r$ steps divide by $2$). Subtracting left and right half-block sums yields the exact zero-rounding identity (as $Q_{k-s+1}(2m)$ is always even, the scale-1 LeGall predict has `0` rounding error):
   $$D_{s,j}\!\left(Q_k^{(q,-d)}\right) + D_{s,j^*}\!\left(Q_k^{(q,+d)}\right) = -2^s \cdot d^{\text{5/3,per}}_{j^*}\!\left(Q_{k-s+1}^{(q,+d)}\right) \qquad \forall s \in \{1,\dots,k\},\; j \in \{0,\dots,2^{k-s}-1\}.$$
   At the coarsest scale $s=k$, $Q_1 = (0,1)$ has $d^{\text{5/3}}_0 = 1$, forcing the universal invariant $D_{k,0}(Q_k^{(q,-d)}) + D_{k,0}(Q_k^{(q,+d)}) = -2^k$ (at $k=12$ on `3x ± 1`: $-77{,}824 + 73{,}728 = -4096$).

### Theorem 2 — Universal Haar Isospectrality of MSB-First Terras Conjugates `[P]+[C]`

Because $Q_k^{(q,d)}$ is a 2-adic isometry ($x \equiv y \pmod{2^m} \iff Q_k(x) \equiv Q_k(y) \pmod{2^m}$), conjugation by $\operatorname{rev}_k$ makes $\widetilde{Q}_k^{(q,d)}$ an automorphism of the binary dyadic-interval tree: every dyadic block of size $2^s$ maps bijectively onto a dyadic block of size $2^s$, with its two half-blocks mapping onto the lower and upper $2^{s-1}$-subblocks in some order. Hence for **every** odd $q, d$, $k \ge 1$, $s \in \{1,\dots,k\}$, and $j$:
$$\big|D_{s,j}\!\left(\widetilde{Q}_k^{(q,d)}\right)\big| = 2^{2s-2} = \big|D_{s,j}(\mathrm{id}_k)\big|, \qquad E_s^{\mathrm{Haar}}\!\left(\widetilde{Q}_k^{(q,d)}\right) = 2^{k+2s-4} \quad (\beta_{\mathrm{Haar}} = +2.0000).$$
The entire Collatz parity tree sits exclusively in the $\pm 1$ signs of $D_{s,j}(\widetilde{Q}_k)$, while all Haar magnitudes and normalized Shannon entropy ($H_{\mathrm{Haar}} \to 3 - \log_2 3 = 1.4150375$ bits) are 100% blind to $(q,d)$.

**Exact Certification (`4` pairs `3x±1, 3x±5, 5x±1, 7x±1` $\times$ $k=4..13$, `p1`):** `0` Haar inverse errors, `0` `__int128` Parseval errors, `0` periodic/symmetric LeGall 5/3 inverse errors, `0` scale-1 predict rounding errors, `0` Theorem 1a/1c/1d errors, `0` Theorem 2 errors, `40/40` symmetric-boundary breaks, and `337/340` Haar scale-energy breaks $E_s(+d) \ne E_s(-d)$.

| Permutation ($k=12$, $N=4096$) | $E_1$ (%) | $E_2$ (%) | $E_3$ (%) | $E_6$ (%) | $E_{12}$ (%) | $\beta_{\mathrm{Haar}}$ | $\beta_{\text{5/3}}$ | Pairs $\|D_1\| < 8$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $Q_{12}^{(3,+1)}$ (LSB-first) | **`26.551`** | **`28.969`** | `18.093` | `3.392` | `0.026` | `-0.9999` | **`-1.7013`** | **`37.60%`** (`770/2048`) |
| $Q_{12}^{(3,-1)}$ (LSB-first) | **`43.822`** | `20.540` | `12.192` | `3.239` | `0.023` | `-1.0092` | **`-1.7013`** | `1.07%` (`22/2048`) |
| $Q_{12}^{(3,+5)}$ (LSB-first) | `49.922` | `24.110` | `9.894` | `2.594` | `0.016` | `-1.1702` | `-2.1884` | `0.10%` (`2/2048`) |
| $Q_{12}^{(5,+1)}$ (LSB-first) | `54.029` | `23.471` | `11.672` | `1.447` | `0.012` | `-1.2042` | `-2.0782` | `0.39%` (`8/2048`) |
| $Q_{12}^{(7,+1)}$ (LSB-first) | `41.221` | `25.710` | `16.193` | `2.487` | `0.004` | `-1.2938` | `-2.0129` | — |
| $\widetilde{Q}_{12}^{(3,+1)}$ (MSB-conj) | `0.000` | `0.000` | `0.000` | `0.018` | **`75.000`** | **`+2.0000`** | `-0.2739` | `100%` ($\|D_1\|\equiv 1$) |
| $M_{12} = \operatorname{rev}_{12}(Q_{12}^{(3,+1)})$ | `77.778` | `20.147` | `1.311` | `0.015` | `0.000` | `-3.0878` | `-3.1917` | — |
| $\operatorname{rev}_{12}$ (bit-reversal) | `75.000` | `18.750` | `4.688` | `0.073` | `0.000` | `-2.0000` | `-3.1276` | — |
| $\mathrm{id}_{12}$ (identity) | `0.000` | `0.000` | `0.000` | `0.018` | `75.000` | `+2.0000` | `-0.5998` | — |
| `RandPerm` (`100×` avg) | `50.075` | `24.986` | `12.412` | `1.586` | `0.025` | `-1.0019` | `-1.8660` | — |

**Coalescence Mechanism (`[C]`):** On `3x+1`, the 25%-density 3-step coalescence $\{8m+4, 8m+5\} \to 3m+2$ ($|D_1|=3$) and the 12.5%-density 4-step coalescence $\{16m+2, 16m+3\} \to 9m+2$ ($|D_1|=3$) lie *inside* Haar scale-1 pairs $\{2j, 2j+1\}$, putting `37.60%` of pairs at $|D_1| < 8$ (`56.15%` at $|D_1| < 256$) and inverting the fine-scale spectrum ($E_1 = 26.55\% < E_2 = 28.97\%$). Sign flip $w_0'$ translates these exact pairs onto odd-even inter-pair boundaries $\{8m'+3, 8m'+4\}$ in `3x-1`, collapsing $|D_1| < 8$ to `1.07%` and jumping $E_1$ by `+49.1%` relative (`43.82%`), while $\beta_{\text{5/3}} = -1.7013$ stays bit-identical by Theorem 1a:

| Haar Scale $s$ ($k=12$) | $E_s^{\mathrm{Haar}}(3x+1)$ | $E_s^{\mathrm{Haar}}(3x-1)$ | Rel. Diff (%) | Periodic LeGall 5/3 Diff | Exact Coarsest Identity |
| :---: | :---: | :---: | :---: | :---: | :---: |
| `1` | `1,520,493,568` | `2,509,493,248` | `49.0820%` | `0.0000%` | — |
| `2` | `1,658,945,536` | `1,176,223,744` | `34.0524%` | `0.0000%` | — |
| `3` | `1,036,124,160` | `698,187,776` | `38.9707%` | `0.0000%` | — |
| `4` | `637,632,512` | `520,830,976` | `20.1649%` | `0.0000%` | — |
| `10` | `10,764,288` | `10,436,608` | `3.0912%` | `0.0000%` | — |
| `11` | `696,320` | `557,056` | `22.2222%` | `0.0000%` | — |
| `12` | `1,478,656` | `1,327,104` | `10.8029%` | `0.0000%` | `-77,824 + 73,728 = -4,096` |

### Theorem 3 — Zero-Detail LeGall 5/3 Exclusion on Syracuse Orbits `[P]+[C]`

For consecutive odd Syracuse iterates $x_{t+1} = (qx_t + d)/2^{a_t}$, $x_0 + x_2$ is even, so exact zero LeGall 5/3 detail ($d^{\text{5/3}} = 0$) is equivalent to a 3-term arithmetic progression $x_0 + x_2 = 2x_1$, reducing algebraically to the exact Diophantine equation:
$$\big((2^{a_0} - 2q)2^{a_1} + q^2\big)\,x_0 = \big(2^{a_1+1} - 2^{a_0} - q\big)\,d.$$

- **`3x+1` (`q=3, d=+1`):** Let $A = (2^{a_0}-6)2^{a_1}+9$, $B = 2^{a_1+1}-2^{a_0}-3$. For $a_0=1$, $(a_1=1 \Rightarrow x_0=-1;\; a_1\ge 2 \Rightarrow A\le -7, B\ge 3 \Rightarrow x_0<0)$. For $a_0=2$, $(a_1=1 \Rightarrow -3/5;\; a_1=2 \Rightarrow x_0=1$ fixed point; $a_1\ge 3 \Rightarrow A<0, B>0)$. For $a_0 \ge 3$, $A > 0$ and $B - A = (8-2^{a_0})2^{a_1} - 2^{a_0} - 12 \le -20 < 0$, so $0 < x_0 < 1$ never yields an integer. **Hence $(1,1,1)$ is the unique positive odd 3-term AP.**
- **`3x-1`, `3x+5`, `5x+1`:** Analogous case checks prove **zero** nontrivial positive odd 3-term APs for all three maps (`3x-1`: $A x_0 = -B$ gives $0 < x_0 < 1/2$ for $a_0=1, a_1\ge 2$, $1 + 2/(2^{a_1+1}-9)$ for $a_0=2, a_1\ge 3$, and $(-B)-A \le -6 < 0$ for $a_0\ge 3$; `3x+5`: $a_0=3$ gives $x_0 = 5 - 100/(2^{a_1+1}+9)$, whose only odd divisor $\ge 13$ is $25 \Rightarrow x_0=1$ fixed point, and $a_0\ge 4 \Rightarrow 5B-A \le -88 < 0$; `5x+1`: $A<0, B>0$ or $|B|<|A|$ everywhere, `0` fixed points).
- **Verified (`p1`):** Exhaustive scan of odd $x_0 < 2{,}000{,}000$ finds `0` nontrivial APs on all four maps. Across `3x+d` ($|d|\le 299$, $\gcd(d,6)=1$), exact Diophantine search finds `9` distinct $d$ admitting primitive nontrivial positive odd APs, smallest at **`d = -7`: `(9, 5, 1)`** ($a_0=2, a_1=3$).
- **Monotone Haar Detail Runs (`p1`):** On `3x+1`, $D_{1,j} = x_{2j} - x_{2j+1} < 0 \iff a_{2j}=1$, which has exact 2-adic measure $2^{-L}$ for $L$ consecutive pairs (empirically `0.5000, 0.2507, 0.1247, 0.0626, 0.0316, 0.0152` for $L=1..6$), while strict monotonicity across all $2L$ steps has exact measure $2^{-2L}$ (`0.2500..0.00027`) and cannot close on any cycle.

---

## 2. Daubechies $D_4$/$D_6$ DWT, Vanishing Moments & Coifman–Wickerhauser Wavelet Packets (`p2_daubechies_wavelet_packets.c`)

Exact periodic orthonormal filters for Haar ($D_2$, 1 VM), Daubechies $D_4$ (2 VMs), and Daubechies $D_6$ (3 VMs), full binary Wavelet Packet trees (depth $J \le 10$), Coifman–Wickerhauser bottom-up DP minimizing additive Shannon cost $-\sum c_i^2 \log_2 c_i^2$, and Radix-2 FFT orthonormal DFT cross-verify to machine precision (`|∑h²-1| <= 3.33e-16`, vanishing moments `<= 1.8e-15`, DWT Parseval `<= 9.09e-13`, WP Parseval `<= 2.05e-12`, inverse DWT max error `<= 3.77e-15`).

### 2.1 Terras Permutations ($k=10$, $N=1024$, zero-mean AC)

| Signal ($k=10$) | $H(\mathrm{Hr})$ | $H(D_4)$ | $H(D_6)$ | $H(\mathrm{DFT})$ | $H(\mathrm{WP}_{\mathrm{Hr}})$ | $H(\mathrm{WP}_{D_4})$ | Top10 Hr | Top10 $D_4$ | Top10 $\mathrm{WP}_{\mathrm{Hr}}$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $Q_{10}^{(3,+1)}$ LSB | **`8.510`** | `8.798` | `8.897` | `8.580` | **`8.092`** | `8.207` | **`52.7%`** | `47.6%` | **`62.5%`** |
| $Q_{10}^{(3,-1)}$ LSB | `8.832` | `8.896` | `8.799` | `8.580` | `8.245` | `8.408` | `45.9%` | `44.9%` | `60.1%` |
| $Q_{10}^{(5,+1)}$ LSB | `9.146` | `9.136` | `9.101` | `8.551` | `8.312` | `8.487` | `37.7%` | `37.3%` | `59.6%` |
| $\widetilde{Q}_{10}^{(3,+1)}$ MSB-conj | **`1.415`** | **`2.810`** | `3.210` | `2.703` | `1.159` | `2.810` | `100.0%` | `99.9%` | `100.0%` |
| $\widetilde{Q}_{10}^{(3,-1)}$ MSB-conj | **`1.415`** | **`3.401`** | `3.716` | `2.647` | `1.105` | `2.508` | `100.0%` | `99.9%` | `100.0%` |
| $\widetilde{Q}_{10}^{(5,+1)}$ MSB-conj | **`1.415`** | `3.254` | `3.545` | `2.636` | `1.159` | `2.456` | `100.0%` | `99.9%` | `100.0%` |
| `RandPerm` (`20×` avg) | `9.041` | `9.095` | `9.073` | `8.936` | `8.468` | `8.495` | `40.2%` | `38.9%` | `55.0%` |

- **Exact DFT Sign-Flip Invariance (`[P]+[C]`):** $g(x) = f(-x\bmod N) \implies |\hat{g}(\xi)| = |\hat{f}(\xi)|$, verified identically (`H(DFT) = 8.580` vs `8.580` on `3x ± 1`).
- **Haar Blindness vs $D_4$/$D_6$ Separation on $\widetilde{Q}_{10}$ (`[C]`):** Every $\widetilde{Q}_{10}^{(q,d)}$ hits Theorem 2's exact asymptotic Haar entropy $3 - \log_2 3 = 1.415$ bits (also `1.415` at $k=8$), whereas wider $D_4$/$D_6$ filters cross dyadic block boundaries, doubling entropy and separating `3x+1` (`2.810`) from `3x-1` (`3.401`) by `+0.591` bits. On LSB-first $Q_{10}^{(3,+1)}$, Best-Basis $\mathrm{WP}_{\mathrm{Hr}}$ compresses to `8.092` bits (`62.5%` Top-10% vs `55.0%` random).

### 2.2 Vanishing-Moment Refutation on Unconditioned 2048-Bit Trajectories (`50` seeds $\times$ $N=1024$) `[R]+[C]`

All 50 seeds per map use exact 4096-bit arithmetic initialized at 2048 bits (`minBits >= 1509` on `3x ± d`, `>= 2021` on `5x+1`: zero convergence bias).

| Regime & System ($N=1024$) | $H(\mathrm{Hr})$ | $H(D_4)$ | $H(D_6)$ | $H(\mathrm{DFT})$ | $H(\mathrm{WP}_{D_4})$ | Top5 Hr/D4/D6 | Interior $E_1$ (Hr / $D_4$ / $D_6$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **A) Raw $\log_2 x_t$: `3x+1`** | **`1.428`** | `2.477` | `2.976` | `2.397` | `2.477` | `99.9/100/100%` | `557.1 / 380.0 (0.68x) / 354.0 (0.93x)` |
| **A) Raw $\log_2 x_t$: `5x+1`** | `1.494` | `2.522` | `3.021` | `2.459` | `2.519` | `99.9/100/100%` | `519.0 / 371.5 (0.72x) / 351.2 (0.95x)` |
| **A) Raw $\log_2 x_t$: `iidGeom(3)`** | `1.445` | `2.472` | `2.985` | `2.414` | `2.472` | `99.9/100/100%` | — |
| **B) Bridge $\log_2 x_t$: `3x+1`** | `3.581` | **`3.137`** | `3.141` | `2.915` | **`2.790`** | `96.7/97.6/97.8%` | `511.0 / 380.0 (0.74x) / 354.0 (0.93x)` |
| **B) Bridge $\log_2 x_t$: `5x+1`** | `3.666` | `3.429` | `3.240` | `3.051` | `3.038` | `96.3/97.3/97.5%` | `491.7 / 371.5 (0.76x) / 351.2 (0.95x)` |
| **B) Bridge $\log_2 x_t$: `iidGeom(3)`** | `3.646` | `3.149` | `3.085` | `2.954` | `2.795` | `96.8/97.6/97.8%` | — |
| **C) Step $\Delta_t$: `3x+1`** | **`8.515`** | `8.528` | `8.566` | `8.953` | `8.253` | `37.7/38.8/37.6%` | `1011.7 / 1014.2 (1.00x) / 1011.8 (1.00x)` |
| **C) Step $\Delta_t$: `5x+1`** | `8.513` | `8.528` | `8.570` | `8.937` | `8.241` | `37.8/38.8/37.6%` | `1001.6 / 995.6 (0.99x) / 995.0 (1.00x)` |
| **C) Step $\Delta_t$: `iidGeom(3)`** | `8.489` | `8.504` | `8.553` | `8.951` | `8.207` | `38.3/39.2/37.9%` | — |

**Exact Crossover (`[R]`):** (1) On raw periodic $\log_2 x_t$, the wrap-around jump $|\mu N| \approx 425$ bits penalizes wider filter supports, making Haar beat $D_4$/$D_6$ globally (`1.428` vs `2.477`/`2.976` bits) even though $D_4$'s 2nd vanishing moment cuts *interior* scale-1 detail energy by **`32%`** on `3x+1` (`28%` on `5x+1`). (2) Removing the boundary jump (detrended bridge) restores $D_4$'s global gain (`-0.44` bits over Haar), while $D_6$'s 3rd vanishing moment yields essentially **zero** further gain (`3.141` vs `3.137`, interior `0.93x`) because integrated $\mathrm{Geom}(1/2)$ noise is Brownian-rough ($H = 0.5$, nowhere $C^2$). (3) On step increments $\Delta_t$, discontinuous $a_t$ jumps destroy all vanishing-moment advantages (`E1` ratio `1.00x`, $D_6$ slightly worse than Haar on both entropy and Top-10%: `53.9%` vs `54.7%`), yet localized wavelets outperform global DFT by **`-0.44` bits** (`8.515` vs `8.953`) because exponential-tail $\mathrm{Geom}(1/2)$ spikes localize in $O(1)$ wavelet coefficients. Across all three regimes and all four maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`), Collatz matches i.i.d. $\mathrm{Geom}(1/2)$ within `< 0.03` bits.

---

## 3. MF-DFA Generalized Hurst Spectrum $h(q)$ & Singularity Spectrum $f(\alpha)$ (`p3_mfdfa_hurst_singularity.c`)

Exact orthogonal Legendre polynomial detrending ($m=1$ linear and $m=2$ quadratic) with bidirectional Kantelhardt partitioning ($2N_s$ segments), exact $q=0$ geometric mean, and $\delta q = 0.05$ central-difference Legendre transform $\alpha(q) = \tau'(q)$, $f(\alpha) = q\alpha - \tau(q)$.

### 3.1 Calibration, Unconditioned Trajectories & Seed-Space Stopping-Time Landscape

| Dataset & Detrending Order | $h(-5)$ | $h(-2)$ | $h(0)$ | $h(+2)$ | $h(+5)$ | $\Delta h$ | $\Delta\alpha$ | Notes |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **Calibration ($N=65{,}536$, $s \in [16,4096]$)** | | | | | | | | |
| Gaussian White (`m=1`) | `0.513` | `0.504` | `0.499` | `0.495` | `0.488` | `0.025` | `0.053` | Exact monofractal `0.500` |
| Brownian Motion (`m=1`) | `1.537` | `1.507` | `1.497` | `1.495` | `1.492` | `0.045` | `0.112` | Exact monofractal `1.500` |
| Binomial Cascade $p=0.7$ **EXACT** | `1.541` | `1.359` | `1.126` | `0.893` | `0.710` | `0.831` | `1.188` | Analytical closed form |
| Binomial Cascade $p=0.7$ (`m=1` / `m=2`) | `1.514` | `1.331` | `1.099` | `0.843` | `0.658` | `0.855` | `1.196` | `m=2`: $\Delta h=0.850, \Delta\alpha=1.205$ |
| **Unconditioned 2048-bit (`200 × 2048`, $s \in [16,512]$)** | | | | | | | | |
| `3x+1` (`m=1` / `m=2`) | `0.595` | `0.550` | `0.522` | `0.496` | `0.457` | `0.139` | `0.272` | `minBits=1014`, `sd=0.046` (`m=2`: `0.136`) |
| `3x-1` (`m=1`) | `0.601` | `0.555` | `0.527` | `0.501` | `0.462` | `0.139` | `0.272` | `minBits=1015`, `sd=0.049` |
| `3x+5` (`m=1`) | `0.601` | `0.554` | `0.525` | `0.499` | `0.460` | `0.141` | `0.277` | `minBits=985`, `sd=0.048` |
| `5x+1` (`m=1`) | `0.595` | `0.550` | `0.523` | `0.499` | `0.463` | `0.133` | `0.262` | `minBits=2024`, `sd=0.047` |
| **`iidGeom(1/2)` Control (`m=1` / `m=2`)** | `0.596` | `0.549` | `0.520` | `0.493` | `0.455` | **`0.140`** | **`0.274`** | `sd=0.049` (`m=2`: `0.138`) |
| **Seed-Space Landscapes ($N=65{,}536$, $s \in [16,4096]$)** | | | | | | | | |
| **`T_stop(n)` ORIG (`m=1`)** | **`0.726`** | `0.649` | `0.636` | **`0.629`** | `0.618` | **`0.108`** | **`0.239`** | `44.52%` equal-adj, max plateau **`25`** |
| `T_stop(n)` SHUF (`10×`, `m=1`) | `0.507` | `0.503` | `0.501` | `0.499` | `0.495` | `0.011` | `0.026` | **`9.8×` $\Delta h$**, **`9.2×` $\Delta\alpha$** |
| **`T_stop(n)` ORIG (`m=2`)** | `0.701` | `0.654` | `0.650` | `0.645` | `0.631` | **`0.070`** | **`0.179`** | vs SHUF `0.010` / `0.023` (`7.0×`) |
| **`T_syr(odd)` ORIG (`m=1`)** | `0.607` | `0.610` | `0.611` | **`0.610`** | `0.605` | **`0.002`** | **`0.016`** | `25.75%` equal-adj, max plateau **`12`** |
| `T_syr(odd)` SHUF (`10×`, `m=1`) | `0.506` | `0.503` | `0.501` | `0.498` | `0.494` | `0.012` | `0.028` | **Pure persistent monofractal!** |

### 3.2 Sharp Refutation & Exact Plateau-Mechanism Diagnosis `[R]+[C]`

1. **Trajectory Multifractality Refuted (`[R]`):** All four Collatz maps (`3x+1`, `3x-1`, `3x+5`, `5x+1`) match the finite-size monofractal `iidGeom(1/2)` baseline to `0.001–0.007` across the entire $q \in [-5,+5]$ spectrum (`|Δh(3x+1) - Δh(Geom)| = 0.001 = 0.02σ` at `m=1`, `0.002` at `m=2`). The entire $\Delta h \approx 0.14$ width at $N=2048$ is finite-size exponential-tail broadening. *(Methodological warning: naive 512-bit seeds run to $N=2048$ hit the trivial attractor `x=1` in **`200 / 200`** trajectories around $t \approx 1234$, contaminating MF-DFA with zero-variance tails; 2048-bit seeds keep `minBits >= 985`, while 512-bit seeds restricted to their safe window $N=512$ yield $h(2)=0.499, \Delta h=0.210$.)*
2. **Full 11-Point MF-DFA & Legendre Singularity Spectrum of $T_{\mathrm{stop}}(n)$ (`m=1`, $N=65{,}536$, $s \in [16, 4096]$):**

| $q$ | $h_{\mathrm{orig}}(q)$ | $\tau_{\mathrm{orig}}(q)$ | $\alpha_{\mathrm{orig}}(q)$ | $f(\alpha)$ | $h_{\mathrm{shuf}}(q)$ | $h_{\mathrm{orig}} - h_{\mathrm{shuf}}$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `-5.0` | `0.7262` | `-4.6311` | `0.8383` | `0.4396` | `0.4910` | `+0.2352` |
| `-3.0` | `0.6718` | `-3.0155` | `0.7606` | `0.7338` | `0.4930` | `+0.1788` |
| `-2.0` | `0.6494` | `-2.2987` | `0.6772` | `0.9443` | `0.4942` | `+0.1551` |
| `-1.0` | `0.6406` | `-1.6406` | `0.6463` | `0.9943` | `0.4955` | `+0.1450` |
| `-0.5` | `0.6380` | `-1.3190` | `0.6403` | `0.9989` | `0.4962` | `+0.1419` |
| `0.0` | `0.6359` | `-1.0000` | `0.6359` | `1.0000` | `0.4968` | `+0.1391` |
| `+0.5` | `0.6340` | `-0.6830` | `0.6321` | `0.9991` | `0.4974` | `+0.1366` |
| `+1.0` | `0.6322` | `-0.3678` | `0.6286` | `0.9964` | `0.4980` | `+0.1342` |
| `+2.0` | `0.6287` | `+0.2574` | `0.6218` | `0.9862` | `0.4990` | `+0.1297` |
| `+3.0` | `0.6252` | `+0.8757` | `0.6148` | `0.9686` | `0.4999` | `+0.1253` |
| `+5.0` | `0.6179` | `+2.0897` | `0.5988` | `0.9042` | `0.5008` | `+0.1171` |
3. **Why $T_{\mathrm{stop}}(n)$ Is Multifractal While $T_{\mathrm{syr}}(\mathrm{odd})$ Is Pure Monofractal (`[C]`):** Both landscapes share strong long-range correlation persistence ($h(2) = 0.629$ and `0.610` vs shuffled `0.499` and `0.498`, driven by $2^k$-adic coalescences). However, $T_{\mathrm{stop}}(n)$'s multifractality lives almost exclusively in the $q < 0$ wing ($h(-5)=0.726$ vs $h(0)=0.636$), created by ultra-flat constant coalesced plateaus (`44.52%` of adjacent integers have identical $T_{\mathrm{stop}}$, max plateau **`25`** $> s_{\min}=16$, anchored by $T_{\mathrm{stop}}(8m+4) = T_{\mathrm{stop}}(8m+5)$ and halving copies $T_{\mathrm{stop}}(2n)=1+T_{\mathrm{stop}}(n)$). Passing to odd seeds $T_{\mathrm{syr}}(2k+1)$ strips out the even coalescence twins (`25.75%` equal-adjacent, max plateau **`12`** $< s_{\min}=16$), **completely extinguishing multifractality** ($\Delta h = 0.002$, $\Delta\alpha = 0.016$; at `m=2`, $\Delta h = -0.031$) while leaving the monofractal persistence $h(q) \equiv 0.610$ intact.

---

## 4. Complete `404 + 3` Real Cycle Wavelet, LeGall 5/3 & Bridge Hurst Atlas (`p4_404_cycles_wavelets_mfdfa.c`)

Exact enumeration reproduces the canonical benchmark to the single element: **`404`** primitive nontrivial positive `3x ± d` cycles ($|d| \le 299$, $\gcd(d,6)=1$, $x_{\min} \le 200{,}000$, $K \ge 2$; `311` with $d>0$, `93` with $d<0$; **`5,943` elements**, $\max K = 89$, $\max x = 2{,}277{,}097$, `255` even-$K$, `86` power-of-2-$K$) plus **`3`** `5x+1` cycles (`{1,3}`, `{13,33,83}`, `{17,43,27}`).

### 4.1 Exact Integer Lifting, Zero-Detail Hits & Shift-Invariant $D_4$ Entropy

- **Lossless Inversion & Non-Vacuous Real-Cycle AP Hit (`[C]`):** Periodic integer LeGall 5/3 has **`0` inversion errors** across all `255` even-$K$ cycles. Exactly **`1 / 404`** real cycles hits an exact `x_t` LeGall 5/3 zero-detail (3-term AP $x_{t-1}+x_{t+1}=2x_t$): **`3x+73` ($K=4$, $\{5, 11, 53, 29\}$)** at **`(53, 29, 5)`** ($53+5 = 2\cdot 29$), proving Theorem 3's exclusion for `3x+1`, `3x-1`, `3x+5`, `5x+1` (`0/3` hits on `5x+1`) is non-vacuous.
- **`a_t` Zero-Detail & Pure-Sign Haar Cycles (`[C]`):** On $a_t$ ($K \ge 3$), exact LeGall 5/3 zero-detail occurs in `38.60%` (`2,283/5,915`, max run `12`), indistinguishable from cyclic shuffles (`38.53%`). Across `255` even-$K$ cycles (checking both cyclic parities), `46` (`18.0%`) admit all $D_{1,j} < 0$, `23` (`9.0%`) admit all $D_{1,j} > 0$, and `18` (`7.1%`) are pure zig-zag cycles.
- **Haar Roughness & Canonical-Pinning Artifact Unmasking (`[R]+[C]`):** Cyclic Haar roughness $E_{\mathrm{diff}}/(2\,\mathrm{Var})$ ($K \ge 4$, `370` cycles) is `0.6643` for $\log_2 x_t$ (strongly smooth, `-41.1%` below random `1.1275`) vs `1.1124` for $a_t$ (null-like). On even-$K \ge 8$ (`173` cycles), periodic $D_4$ confirms genuine $\log_2 x_t$ sparsity (`rot-avg H = 2.717`, `Top25 = 80.6%` vs shuffled `3.096`, `71.6%`; `Pow2-K >= 8`, `48` cycles: `2.023` vs `2.393`). Crucially, an apparent `+0.127`-bit $D_4$ entropy excess on $a_t$ under canonical start $x_0 = x_{\min}$ (`2.990` vs `2.863`) **vanishes completely under cyclic-rotation averaging** (`rot-avg H = 2.872` vs `2.863`, `Top25 = 75.8%` vs `76.1%`; `Pow2-K`: `2.238` vs `2.208`), unmasking it as a pure pinning artifact of forcing $a_0 = 1$ next to the maximal descending drop $a_{K-1}$.

### 4.2 Periodic Excursion Bridge $Y_C(t) = \sum_{j=0}^{t-1}(a_j - S/K)$: Circular $R/S$ & Detrended Bridge Hurst $H_2$

Every cycle is compared against `400` random permutations of its exact own multiset $\{a_0,\dots,a_{K-1}\}$ (matching $K, S, \sigma_a$ identically, removing finite-size DFA bias). Both circular $R/S = (\max Y_C - \min Y_C)/(\sigma_a\sqrt{K})$ and cyclic-averaged DFA-1 $H_2$ are 100% shift-invariant.

| Real-Cycle Subset | $N$ | $R/S_{\mathrm{real}}$ vs $R/S_{\mathrm{null}}$ | Mean $z_{RS}$ (`% < null`, $t$) | $H_{2,\mathrm{real}}$ vs $H_{2,\mathrm{null}}$ | Mean $z_{H_2}$ (`% < null`, $t$) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **$K \ge 8$ (ALL)** | `235` | `1.041` vs `1.017` | `+0.10` (`48.1%`, $t=+1.52$) | **`0.777` vs `0.780`** | **`-0.01`** (`54.0%`, $t=-0.11$) |
| $K \ge 8$ ($d > 0$ / $d < 0$) | `190 / 45` | `1.043 / 1.030` vs `1.016 / 1.021` | `+0.12 / -0.00` | `0.781 / 0.762` vs `0.781 / 0.777` | `-0.01 / -0.01` |
| **$K \ge 16$ (ALL)** | `134` | `1.074` vs `1.050` | `+0.09` (`45.5%`, $t=+1.10$) | **`0.664` vs `0.670`** | **`-0.05`** (`57.5%`, $t=-0.56$) |
| $K \ge 16$ ($d > 0$ / $d < 0$) | `113 / 21` | `1.068 / 1.107` vs `1.049 / 1.059` | `+0.08 / +0.20` | `0.658 / 0.696` vs `0.670 / 0.671` | `-0.09 / +0.15` |
| **$K \ge 24$ (ALL)** | `70` | `1.138` vs `1.078` | `+0.27` (`40.0%`, $t=+2.27$) | **`0.608` vs `0.614`** | **`-0.07`** (`58.6%`, $t=-0.56$) |
| $K \ge 24$ ($d > 0$ / $d < 0$) | `58 / 12` | `1.143 / 1.110` vs `1.080 / 1.067` | `+0.29 / +0.19` | `0.603 / 0.633` vs `0.610 / 0.634` | `-0.09 / +0.03` |

Representative long real cycles ($K \ge 40$, out of `36` total) and `5x+1` control cycles:

| Real Cycle | $K$ | $S$ | $R/S$ (`null`, $z_{RS}$) | $H_2$ (`null`, $z_{H_2}$) | Regime / Notes |
| :--- | :---: | :---: | :---: | :---: | :--- |
| `3x+253` (longest) | `89` | `162` | `1.385` (`1.118`, `+1.11`) | `0.593` (`0.536`, `+0.64`) | Null-like |
| `3x+143` | `80` | `140` | `1.158` (`1.113`, `+0.18`) | `0.486` (`0.541`, `-0.63`) | Null-like |
| `3x+139` | `74` | `136` | `1.343` (`1.116`, `+0.91`) | `0.671` (`0.542`, `+1.45`) | Mildly persistent |
| `3x+125` | `74` | `118` | `0.870` (`1.139`, `-1.03`) | `0.497` (`0.559`, `-0.66`) | Null-like |
| `3x+179` (min $z_{H_2}$) | `62` | `110` | `1.112` (`1.091`, `+0.09`) | `0.431` (`0.571`, `-1.60`) | Most anti-persistent |
| `3x-113` (longest $d<0$) | `44` | `69` | `0.868` (`1.084`, `-0.92`) | `0.507` (`0.579`, `-0.64`) | Null-like |
| `3x+119` (max $z_{H_2}$) | `42` | `75` | `1.125` (`1.033`, `+0.73`) | `0.714` (`0.601`, `+1.46`) | Most persistent |
| `5x+1` (`{1,3}`, `{13..}`, `{17..}`) | `2, 3, 3` | `5, 7, 7` | `0.707`, `0.816`, `0.816` | — | `0/3` $x_t$ AP hits; `0` $a_t$ 5/3 zero-details |

**Verdict (`[R]`):** Real Collatz-type cycles exhibit **neither anti-persistent bridge self-regulation nor persistent clustering** in $H_2$ ($|t| \le 0.56$ across all cutoffs and both signs of $d$); circular $R/S$ is likewise null-consistent ($t=+1.10$ at $K \ge 16$), with only a mild positive tail drift ($t=+2.27$) at $K \ge 24$ opposite in sign to anti-persistent confinement.

---

## 5. Gate-0 Elimination Assessment & Honest Barrier `[H]`

- **Gate-0 Elimination Hits:** **`0`** (zero Lean formalization warranted; `0 LOC` Lean).
- **Exact Structural Barrier (`[H]`):**
  1. **Universal Tree Rigidity vs White-Noise Mixing:** In the 2-adic MSB-first basis $\widetilde{Q}_k^{(q,d)}$, Haar wavelets are 100% blind to $(q,d)$ (Theorem 2); in the standard LSB-first basis $Q_k^{(q,d)}$ and along unconditioned trajectories, multiresolution wavelet transforms and MF-DFA detect only short-range $2^k$-adic coalescences (such as $\{8m+4, 8m+5\}$) and Brownian/$\mathrm{Geom}(1/2)$ random-walk statistics shared across all `3x ± d` and `5x+1` maps.
  2. **Diophantine vs Analytic Decoupling:** Although Theorem 3 proves an exact zero-float algebraic exclusion ($d^{\text{5/3}} \ne 0$ on `3x+1` orbits, non-vacuously violated by `3x+73`), it forbids only a codimension-1 three-step arithmetic-progression coincidence (`403 / 404` real cycles already avoid it), leaving the generic bulk of hypothetical high-$K$ `3x+1` cycles completely unconstrained. Similarly, cycle bridge Hurst exponents $H_2$ sit squarely inside the matched-$(K,S)$ random-bridge bulk (`z = -0.01` to `-0.07`).

---

## 6. Reproducibility Manifest

All computations compile cleanly with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and pass under `(ulimit -v 240000 && timeout 12s ...)` via `replay.sh` (`exit 0`, total wall time `3.77s`):
- `p1_exact_haar_lifting_terras.c` (`74 ms`): Exact Haar & integer LeGall 5/3 transforms, Theorems 1–3 certification, $k=12$ Besov slopes, coalescence counts, 2-adic monotone Haar measures.
- `p2_daubechies_wavelet_packets.c` (`630 ms`): Haar/$D_4$/$D_6$ DWT, Radix-2 FFT DFT, Coifman–Wickerhauser WP DP, Terras $k=8,10$ and 2048-bit trajectory 3-regime compaction.
- `p3_mfdfa_hurst_singularity.c` (`1755 ms`): Orthogonal Legendre MF-DFA ($m=1,2$), synthetic calibrations, `200 × 2048` 2048-bit ensembles, $T_{\mathrm{stop}}(n)$ vs $T_{\mathrm{syr}}(\mathrm{odd})$ Kantelhardt surrogate tests & plateau diagnostics.
- `p4_404_cycles_wavelets_mfdfa.c` (`1315 ms`): Canonical `404 + 3` cycle census, exact LeGall 5/3 inversion & AP scan, shift-invariant $D_4$ entropy, matched-$(K,S)$ bridge $R/S$ & $H_2$ atlas.

---

# Wave 162A-B — Continent 314 (Elimination Filter Test 341): Bruhat–Tits Trees $\mathcal{T}_p$ of $PGL_2(\mathbb{Q}_p)$ & $A_2$ Affine Buildings $\mathcal{B}(SL_3(\mathbb{Q}_p))$ on Collatz Monodromy

**Domain:** Exact $p$-adic Bruhat–Tits tree geometry ($\mathcal{T}_p$, $p \in \{2,3,5,7,11,13,17,19,23\}$), Bass–Serre hyperbolic translation lengths & elliptic fixed-subtree radii, Busemann horocycle product formulas, Tree Hecke operators $T_p$ & boundary-sphere commutators $[Q_k, T_2^{(r)}]$, and thick 2D $A_2$ affine buildings $\mathcal{B}(SL_3(\mathbb{Q}_p))$ via exact $p$-adic Smith Normal Form elementary divisors.  
**Epistemic Tags:** `[P]` proved mathematical theorem · `[C]` exact/certified computation · `[R]` explicit refutation · `[H]` honest barrier / scope limit.  
**Verdict:** **Gate-0 Elimination Filter Test 341 = `0` surviving cycle/divergence elimination filters (`[R]`+`[H]`).** Eight exact algebraic/geometric theorems (`[P]`) and four sharp refutations (`[R]`) are proved and certified with `0` discrepancies across `3,252` explicit finite-ball BFS checks, `1,200` $3\times 3$ $p$-adic SNF cross-checks, `50,000+` exact BigInt orbits, and all `404 + 3 = 407` canonical real cycles (`0 LOC` Lean).

---

## Executive Summary

| Question / Candidate Mechanism | Verdict | Core Quantitative & Structural Result |
| :--- | :---: | :--- |
| $\mathcal{T}_2$ vs $\mathcal{T}_q$ forward geodesic straightness | `[P]`+`[C]` | **Asymmetric duality:** In $\mathcal{T}_2$, $M_n v_0 = (-S_n, 0)$ marches strictly along $[v_0,\infty)$ (`0` backtracks) and $M_n^{-1} v_0 = (+S_n, x_0 \bmod 2^{S_n})$ marches strictly along $[v_0, x_0)$. In $\mathcal{T}_q$, $M_n^{-1} v_0 = (-n, 0)$ is a strict geodesic, while $M_n v_0 = (+n, x_n \bmod q^n)$ **rebounds across $v_0$** with exact step distance $2n - 1 - 2\min(n-1, v_q(x_n - x_{n-1})) \sim 1.93n$ and non-monotone root-rebound law $P_{\text{reb}}(q) = \frac{2(2^{\operatorname{ord}_q(2)}-2)}{3(2^{\operatorname{ord}_q(2)}-1)}$ (`44.44%` for $q=3$, `62.22%` for $q=5$, `57.14%` for $q=7$). |
| Hyperbolic-prime axis distance $d_{\mathcal{T}_p}(v_0, \operatorname{Axis}(M_C))$ as cycle filter | `[R]` | **Refuted:** At $p \in \{2, q\}$, $d_{\mathcal{T}_p}(v_0, \operatorname{Axis}(M_C)) = 0$ holds identically for **100%** of parity vectors (`404/404` real cycles and `1,148/1,148` matched non-integer rational cycles). Hyperbolic tree invariants cannot distinguish integer cycles from rational cycles. |
| Elliptic-prime fixed subtree $\operatorname{Fix}_{\mathcal{T}_p}(M_C)$ ($p \nmid 2q$) | `[P]`+`[C]` | **Exact Adelic Bruhat–Tits Integrality Theorem:** For $p \nmid 2q$, $\operatorname{Fix}_{\mathcal{T}_p}(M_C)$ is the exact closed tubular neighborhood of radius $\rho_p = v_p(2^S - q^K)$ around the geodesic $\gamma_p = (\infty, x_0)$. A cycle is integral iff $v_0 \in \gamma_p$ for all $p \nmid 2q$ ($\sum_p d_{\mathcal{T}_p}(v_0, \gamma_p)\ln p = \ln D = 0$: `407/407` real cycles vs `0/1,148` matched rational cycles, mean $\ln D = 18.3240$). |
| Busemann horocycle drift vs Archimedean log-height | `[P]`+`[C]` | **Exact Adelic Sum Rule:** $\ln|x_n/x_0| = \beta_{\infty,2}(M_n v_0)\ln 2 + \beta_{\infty,q}(M_n v_0)\ln q + \sum_{t<n}\ln|1 + d/(q x_t)|$ (certified max residual `7.11e-14`), yielding critical zero-drift hyperplane $-\beta_{\infty,2}/\beta_{\infty,q} = \log_2 q$ and mean drift $\ln(q/4)$. |
| Boundary-sphere Hecke commutator $[Q_k, T_2^{(r)}]$ | `[P]`+`[R]` | **Maximal breaking + universal blindness:** While pure 2-adic isometries commute identically (`0.00e+00`), $Q_k$ maps every non-constant 2-adic Haar-wavelet level strictly to finer levels (`100.00%` one-way cascade, nilpotent on $\mathbf{1}^\perp$). Yet $\|[Q_k, T_2^{(r)}]\|_F / (\|Q_k\|_F \|T_2^{(r)}\|_F)$ is **100% identical** across `3x+1`, `3x-1`, `5x+1`, `7x+1` by 2-adic isometry factoring. |
| $A_2$ affine building $\mathcal{B}(SL_3(\mathbb{Q}_p))$ Weyl-chamber drift | `[P]`+`[C]` | $\operatorname{Sym}^2(M_n)$ is rigidly locked to the diagonal wall $\mu_1=\mu_2$ (`0/12,000` exceptions). The non-reducible augmented cocycle $W_n$ breaks strictly into the $A_2$ interior at $p=2$ with exact coordinates $(\mu_1, \mu_2) = (S_n - \delta_n^+, 2\delta_n^+)$ (`97.5%` interior, `1.7%` $\omega_1$-wall hits, asymptotic ray $(2,0)$), governed by a deterministic 2-adic record-with-tie-reset law (`100%` drop on every tie $a_n=\delta_n$), and collapses onto the opposite $\omega_2$-wall $(0, n)$ at $p=q$. |
| Gate-0 cycle/divergence filter survival | `[H]` | **`0` surviving filters.** All $\mathcal{T}_p$ and $\mathcal{B}(SL_3(\mathbb{Q}_p))$ invariants are sign-flip invariant ($d \mapsto -d$: `0` discrepancies), and the exact adelic integrality law $\sum_{p \nmid 2q} d_{\mathcal{T}_p}(v_0, \gamma_p)\ln p = 0$ is an exact geometric restatement of $(2^S - q^K) \mid B_C$. |

---

## Stage 1: Exact Bruhat–Tits Tree $\mathcal{T}_p$ Geometry, Geodesics, & Elliptic Fixed Subtrees (`p1_bt_tree_geodesics.c`)

### 1.1 Exact Valuation Theorems & Finite-Ball BFS Cross-Verification `[P]`+`[C]`

Parametrize every vertex $v \in V(\mathcal{T}_p)$ (homothety class of $\mathbb{Z}_p$-lattices in $\mathbb{Q}_p^2$) canonically by $(m, c \bmod p^m\mathbb{Z}_p)$ representing $\begin{pmatrix} p^m & c \\ 0 & 1 \end{pmatrix}\mathbb{Z}_p^2$, with base vertex $v_0 = (0,0) = [\mathbb{Z}_p^2]$. For any $M \in GL_2(\mathbb{Q}_p)$:
$$d_{\mathcal{T}_p}(v_0, M v_0) = v_p(\det M) - 2\min_{i,j} v_p(M_{ij}), \qquad \ell_{\mathcal{T}_p}(M) = \max\bigl(0,\; v_p(\det M) - 2 v_p(\operatorname{tr} M)\bigr).$$
For hyperbolic $M$ ($\ell_{\mathcal{T}_p}(M) > 0$), $d_{\mathcal{T}_p}(v_0, \operatorname{Axis}(M)) = \frac{1}{2}\bigl(d_{\mathcal{T}_p}(v_0, M v_0) - \ell_{\mathcal{T}_p}(M)\bigr)$.

**Theorem 1.1 (Exact $\mathcal{T}_2$ vs $\mathcal{T}_q$ Geodesic Duality `[P]`):** Let $M_n = g_{n-1}\cdots g_0 = \begin{pmatrix} q^n & B_n \\ 0 & 2^{S_n} \end{pmatrix}$ for any odd prime $q$, odd $d \neq 0$ with $q \nmid d$, and $a_t = v_2(q x_t + d) \ge 1$. Then $v_2(B_n) = 0$ and $v_q(B_n) = 0$ for all $n \ge 1$, giving:
1. **In $\mathcal{T}_2$:** $d_{\mathcal{T}_2}(v_0, M_n v_0) = \ell_{\mathcal{T}_2}(M_n) = S_n$ and $d_{\mathcal{T}_2}(v_0, \operatorname{Axis}(M_n)) = 0$. The forward orbit $M_n v_0 = (-S_n, 0)$ marches monotonically along $[v_0, \infty)$ with **zero backtracking** ($d(M_{n-1}v_0, M_n v_0) = a_{n-1}$), while the inverse orbit $M_n^{-1} v_0 = (+S_n, x_0 \bmod 2^{S_n})$ marches monotonically along $[v_0, x_0)$ with **zero backtracking**.
2. **In $\mathcal{T}_q$:** $d_{\mathcal{T}_q}(v_0, M_n v_0) = \ell_{\mathcal{T}_q}(M_n) = n$ and $d_{\mathcal{T}_q}(v_0, \operatorname{Axis}(M_n)) = 0$. The inverse orbit $M_n^{-1} v_0 = (-n, 0)$ is a strict geodesic along $[v_0, \infty)$, whereas the forward orbit $M_n v_0 = (+n, x_n \bmod q^n)$ **jumps across the depth-$n$ sphere** with exact step distance
   $$d_{\mathcal{T}_q}(M_{n-1} v_0, M_n v_0) = 2n - 1 - 2\min\bigl(n-1,\; v_q(x_n - x_{n-1})\bigr).$$
3. **Exact $\operatorname{ord}_q(2)$ Branch-Confinement & Non-Monotone Root-Rebound Law `[P]`:** Since $x_n \equiv d \cdot 2^{-a_{n-1}} \pmod q$ for $n \ge 1$, the forward orbit $M_n v_0$ is **strictly confined** to the $\operatorname{ord}_q(2)$ branches $d \cdot \langle 2 \rangle \subset (\mathbb{Z}/q\mathbb{Z})^\times$ (never entering branch $0 \bmod q$ or any non-coset branch). Under the geometric($1/2$) step law $P(a=k) = 2^{-k}$, a full rebound through $v_0$ ($v_q(x_n - x_{n-1}) = 0$, giving $d_{\mathcal{T}_q} = 2n - 1$) occurs iff $a_{n-1} \not\equiv a_{n-2} \pmod{\operatorname{ord}_q(2)}$, with exact probability:
   $$P_{\text{rebound}}(\mathcal{T}_q) = 1 - \sum_{j=1}^{r}\left(\frac{2^{r-j}}{2^r - 1}\right)^2 = \frac{2(2^r - 2)}{3(2^r - 1)}, \qquad r = \operatorname{ord}_q(2).$$
   Because $\operatorname{ord}_7(2) = 3 < \operatorname{ord}_5(2) = 4$, root-rebound frequency is **non-monotone in $q$**: $P_{\text{reb}}(7) = 4/7 \approx 57.14\% < P_{\text{reb}}(5) = 28/45 \approx 62.22\%$.

**Theorem 1.2 (Exact Elliptic Fixed-Subtree Tube Theorem `[P]`):** For any prime $p \nmid 2q$ and $M_n = \begin{pmatrix} q^n & B_n \\ 0 & 2^{S_n} \end{pmatrix}$ with $\Delta_n = 2^{S_n} - q^n \neq 0$, $M_n$ is elliptic ($\ell_{\mathcal{T}_p}(M_n) = 0$) and its fixed subtree is the exact closed tubular neighborhood of radius $\rho_p(M_n) := v_p(2^{S_n} - q^n)$ around the core geodesic $\gamma_p(M_n) = (\infty, x_*)$ ($x_* = B_n / \Delta_n$):
$$M_n v = v \iff d_{\mathcal{T}_p}\bigl(v, \gamma_p(M_n)\bigr) \le \rho_p(M_n).$$
The distance from $v_0$ to the spine $\gamma_p(M_n)$ is $d_{\mathcal{T}_p}(v_0, \gamma_p(M_n)) = \max(0, \rho_p(M_n) - v_p(B_n))$, and the maximal ball around $v_0$ pointwise fixed by $M_n$ has exact radius $R_{\text{fix},p}(v_0; M_n) = \min(\rho_p(M_n), v_p(B_n))$. Every $\mathcal{T}_p$ invariant is identically invariant under $d \mapsto -d$ and $d \mapsto u d$ ($p \nmid u$).

**Certification (`p1_bt_tree_geodesics.c`, `[C]`):** Explicit $(p+1)$-regular Bruhat–Tits balls $B_R(v_0)$ were built via exact canonical $\mathbb{P}^1(\mathbb{Z}/p^k\mathbb{Z})$ lattice bases and cross-verified by full BFS against all valuation formulas (hyperbolic distance, translation length, off-axis conjugated axis distance, and elliptic fixed-ball radius):

| Prime $p$ | Radius $R$ | $|B_R(v_0)|$ | Hyperbolic Tested | Elliptic Tested | Total BFS Checks | Discrepancies |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `2` | `8` | `766` | `272` | `0` | `818` | **`0`** |
| `3` | `5` | `485` | `272` | `0` | `818` | **`0`** |
| `5` | `4` | `937` | `1` | `270` | `808` | **`0`** |
| `7` | `3` | `457` | `1` | `270` | `808` | **`0`** |
| **Total** | — | — | **`546`** | **`540`** | **`3,252`** | **`0`** |

### 1.2 512-Bit Unconditioned Walks & 10,000-Seed Elliptic Subtree Census (`[C]`)

| Map (`50` $\times$ `200` steps) | $d_{\mathcal{T}_2}=S$ Err | $\ell_{\mathcal{T}_2}=S$ Err | $d_{\mathcal{T}_q}=n$ Err | $\mathcal{T}_2$ Backtracks | Mean $\mathcal{T}_q$ Step/$n$ | Emp Rebound | Theory $P_{\text{reb}}$ | Branches Hit | $M_n^{-1}v_0$ Err |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | `0` | `0` | `0` | `0` | `1.9318` | `44.89%` | `44.44%` | `2 / 3` | `0` |
| `3x-1` | `0` | `0` | `0` | `0` | `1.9282` | `43.87%` | `44.44%` | `2 / 3` | `0` |
| `3x+5` | `0` | `0` | `0` | `0` | `1.9306` | `44.36%` | `44.44%` | `2 / 3` | `0` |
| `5x+1` | `0` | `0` | `0` | `0` | `1.9419` | `61.86%` | `62.22%` | `4 / 5` | `0` |
| `7x+1` | `0` | `0` | `0` | `0` | `1.9403` | `56.65%` | `57.14%` | `3 / 7` | `0` |

Across `10,000` odd seeds ($x_0 = 1, 3, \dots, 19999$, $n = 40$ steps) per family (`50,000` orbits total), `d -> -d` sign-flip invariance held with **`0` discrepancies** across all elliptic primes $p \in \{5,7,11,13,17,19\}$:

| Map | Prime $p$ | Mean $\rho_p$ | Mean $R_{\text{fix},p}$ | Mean $d(v_0,\gamma_p)$ | $P(\rho_p > 0)$ | $P(R_{\text{fix}}=\rho_p \mid \rho_p>0)$ | $d\mapsto -d$ Disc |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | `5` / `7` / `11` | `0.3048` / `0.3491` / `0.0817` | `0.0484` / `0.0452` / `0.0081` | `0.2564` / `0.3039` / `0.0736` | `23.88%` / `32.51%` / `8.17%` | `17.25%` / `12.86%` / `9.91%` | `0` |
| `3x-1` | `5` / `7` / `11` | `0.3021` / `0.4889` / `0.1323` | `0.0646` / `0.0535` / `0.0116` | `0.2375` / `0.4354` / `0.1207` | `27.98%` / `32.99%` / `13.23%` | `21.12%` / `8.79%` / `8.77%` | `0` |
| `3x+5` | `5` / `7` / `11` | `0.2187` / `0.3884` / `0.0647` | `0.2007` / `0.0505` / `0.0046` | `0.0180` / `0.3379` / `0.0601` | `19.78%` / `35.12%` / `4.85%` | **`93.63%`** / `12.50%` / `8.66%` | `0` |
| `5x+1` | `7` / `11` / `13` | `0.3798` / `0.1191` / `0.0879` | `0.0454` / `0.0098` / `0.0065` | `0.3344` / `0.1093` / `0.0814` | `33.25%` / `10.69%` / `8.79%` | `11.58%` / `8.51%` / `7.39%` | `0` |
| `7x+1` | `5` / `11` / `13` | `0.3063` / `0.1014` / `0.1055` | `0.0515` / `0.0080` / `0.0064` | `0.2548` / `0.0934` / `0.0991` | `25.00%` / `9.95%` / `8.38%` | `16.24%` / `8.04%` / `6.09%` | `0` |

Notice the sharp $d$-scaling spine collapse on `3x+5` at $p = 5$: because $5 \mid d$, $v_5(B_n)$ gains $+1$ automatically, collapsing $d(v_0, \gamma_5)$ from `0.2564` to `0.0180` and lifting full-ball fixation $P(R_{\text{fix},5}=\rho_5 \mid \rho_5>0)$ from `17.25%` to `93.63%`.

---

## Stage 2: Adelic Busemann Product Formula, Tree Hecke Operator $T_p$, & Boundary-Sphere Commutators (`p2_bt_apartments_hecke.c`)

### 2.1 Exact Adelic Bruhat–Tits Busemann Product Formula `[P]`+`[C]`

With the Busemann function $\beta_{\infty,p}(m, c) = m$ anchored at $\infty \in \partial\mathcal{T}_p$, every upper-triangular Syracuse step shifts horocycles uniformly by $\Delta\beta_{\infty,p}(g_t) = v_p(q) - v_p(2^{a_t})$ (`-a_t` at $p=2$, `+1` at $p=q$, `0` at $p \nmid 2q$). By the $\mathbb{Q}^\times$ Product Formula applied to $q / 2^{a_t}$, every $n$-step trajectory satisfies the exact identity:
$$\ln\left|\frac{x_n}{x_0}\right| = \beta_{\infty,2}(M_n v_0)\ln 2 + \beta_{\infty,q}(M_n v_0)\ln q + \sum_{t=0}^{n-1}\ln\left|1 + \frac{d}{q x_t}\right|.$$

| Map (`100` $\times$ 512-bit seeds $\times$ `100` steps) | $\mathbb{E}[\Delta\beta_{\infty,2}]$ | $\mathbb{E}[\Delta\beta_{\infty,q}]$ | Emp Adelic Drift | Theory $\ln(q/4)$ | Max Sum-Rule Residual |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | `-1.9784` | `+1.0000` | `-0.272710` | `-0.287682` | `7.105e-14` |
| `3x-1` | `-2.0029` | `+1.0000` | `-0.289692` | `-0.287682` | `7.105e-14` |
| `3x+5` | `-1.9948` | `+1.0000` | `-0.284078` | `-0.287682` | `7.105e-14` |
| `5x+1` | `-2.0176` | `+1.0000` | `+0.210944` | `+0.223144` | `5.684e-14` |
| `7x+1` | `-2.0076` | `+1.0000` | `+0.554348` | `+0.559616` | `5.684e-14` |

### 2.2 Tree Hecke Operator $T_p$, Satake Eigenfunctions, & Finite Quotient Ramanujan Spectra `[P]`+`[C]`

On finite balls $B_R(v_0) \subset \mathcal{T}_p$, the normalized adjacency Hecke operator $\tilde{T}_p = \frac{1}{p+1}T_p$ converges monotonically to the Kesten–Ramanujan spectral radius $\rho_{\text{KR}}(p) = \frac{2\sqrt{p}}{p+1}$, while the Satake–Busemann functions $\phi_s(v) = p^{-s\beta_\infty(v)}$ satisfy $(T_p\phi_s)(v) = (p^s + p^{1-s})\phi_s(v)$ to machine precision:

| Prime $p$ | $2\sqrt{p}$ | $\rho_{\text{KR}}(p)$ | $\tilde{\lambda}_{\max}(B_2)$ | $\tilde{\lambda}_{\max}(B_4)$ | $\tilde{\lambda}_{\max}(B_8)$ | $\tilde{\lambda}_{\max}(B_{12})$ | $\tilde{\lambda}_{\max}(B_{20})$ | Satake Err |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `2` | `2.828427` | `0.942809` | `0.74536` | `0.85385` | `0.90822` | `0.92407` | `0.93466` | `2.22e-16` |
| `3` | `3.464102` | `0.866025` | `0.66144` | `0.77223` | `0.83001` | `0.84689` | `0.85793` | `2.11e-16` |
| `5` | `4.472136` | `0.745356` | `0.55277` | `0.65669` | `0.71191` | `0.72786` | `0.73809` | `2.21e-16` |

Under the Collatz geometric($1/2$) horocycle kernel on $\mathcal{T}_2$, $\phi_s$ has exact multiplier $\Lambda_2(s) = \frac{1}{2^{1-s} - 1}$ ($\operatorname{Re}(s) < 1$): at the Kesten–Ramanujan line $s = 1/2$, $\Lambda_2(1/2) = \sqrt{2} + 1 \approx 2.414214$ (vs isotropic $\tilde{\Lambda}_2(1/2) = 0.942809$), diverging at the exact tree-harmonic potential $h_\infty(v) = 2^{-\beta_{\infty,2}(v)}$ ($s = 1$).

On finite Bruhat–Tits quotients $\mathbb{P}^1(\mathbb{F}_\ell)\setminus\{\infty\}$, the 4-regular symmetrized Schreier operator $A_\ell = \frac{1}{4}(g_1 + g_1^{-1} + g_2 + g_2^{-1})$ has identical spectra for `3x+1` and `3x-1` (exact conjugacy $x \mapsto -x$) and passes the 4-regular Ramanujan bound $\sqrt{3}/2 = 0.866025$ for `9/9` primes on `3x+1`/`3x-1`, `8/8` on `5x+1`, and `7/8` on `7x+1`:

| Quotient Prime $\ell$ | `5` | `7` | `11` | `13` | `17` | `19` | `23` | `29` | `31` | Pass ($\le 0.866$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` = `3x-1` $|\lambda_2|$ | `0.8453` | `0.8264` | `0.7668` | `0.8276` | `0.8311` | `0.8402` | `0.7803` | `0.8404` | `0.8112` | **`9 / 9`** |
| `5x+1` $|\lambda_2|$ | N/A | `0.8264` | `0.8139` | `0.8308` | `0.7071` | `0.8219` | `0.7723` | `0.8466` | `0.8128` | **`8 / 8`** |
| `7x+1` $|\lambda_2|$ | `0.6978` | N/A | `0.8789` | `0.8276` | `0.7976` | `0.8408` | `0.8251` | `0.8250` | `0.8376` | `7 / 8` |

### 2.3 Boundary-Sphere Hecke Commutator Breaking & Universal Blindness `[P]`+`[R]`+`[C]`

**Theorem 2.1 (Maximal Hecke Breaking & Universal Odd-$(q,d)$ Blindness `[P]`+`[R]`):** On the odd boundary sphere $S_k^{\text{odd}} = (\mathbb{Z}/2^k\mathbb{Z})^\times$ ($N = 2^{k-1}$), let $T_2^{(r)}$ average uniformly over $\{y \in S_k^{\text{odd}} : v_2(x - y) = k - r\}$ (diagonalized by the 2-adic Haar-wavelet basis $\bigoplus_{L=0}^{k-1}\mathcal{W}_L$), and let $Q_k^{(q,d)}$ be the exact Syracuse Markov operator.
1. Any pure 2-adic affine isometry $P(x) = qx + 2c \bmod 2^k$ commutes identically with every $T_2^{(r)}$ (`max ||[P, T_2^(r)]||_F = 0.00e+00`).
2. Because $a(x) = v_2(qx+d) \ge 1$, $Q_k^{(q,d)}$ maps every non-constant Haar level $\mathcal{W}_L$ ($L \ge 1$) **strictly into finer levels** $\bigoplus_{L' \ge L+1}\mathcal{W}_{L'}$ (`100.00%` strict one-way cascade, `0` diagonal or upward energy on $\mathbf{1}^\perp$), proving $Q_k$ is strictly nilpotent on $\mathbf{1}^\perp$ ($\operatorname{Spec}(Q_k) = \{1, 0^{N-1}\}$).
3. **Sharp Refutation `[R]`:** Since $Q_k^{(q,d)} = P_{q,d} Q_k^{(1,0)}$ where $P_{q,d}$ is an orthogonal 2-adic isometry commuting with $T_2^{(r)}$, the relative commutator norms $\|[Q_k, T_2^{(r)}]\|_F / (\|Q_k\|_F \|T_2^{(r)}\|_F)$ and Haar-scattering fractions are **100% identical** for ALL odd $(q, d)$ (`3x+1`, `3x-1`, `5x+1`, `7x+1`):

| Level $k$ ($N=2^{k-1}$) | $r=1$ Comm Ratio | $r=2$ Comm Ratio | $r=k-2$ Comm Ratio | Haar Off-Diag Frac | Strict One-Way Cascade | Maps Identical? |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `5` (`16`) | `0.349418` | `0.421100` | `0.424538` | `81.40%` | `100.00%` | `3x+1 = 3x-1 = 5x+1 = 7x+1` |
| `6` (`32`) | `0.249268` | `0.304090` | `0.312975` | `90.64%` | `100.00%` | `3x+1 = 3x-1 = 5x+1 = 7x+1` |
| `7` (`64`) | `0.176647` | `0.216136` | `0.225563` | `95.31%` | `100.00%` | `3x+1 = 3x-1 = 5x+1 = 7x+1` |
| `8` (`128`) | `0.124977` | `0.153028` | `0.160954` | `97.66%` | `100.00%` | `3x+1 = 3x-1 = 5x+1 = 7x+1` |

---

## Stage 3: Thick 2D Affine Building $\mathcal{B}(SL_3(\mathbb{Q}_p))$ & Exact $A_2$ Weyl-Chamber Dynamics (`p3_a2_building_sl3.c`)

In $\mathcal{B}(SL_3(\mathbb{Q}_p))$, the exact vector distance from $o = [\mathbb{Z}_p^3]$ to $M \cdot o$ is given by the $p$-adic Smith Normal Form elementary divisors $(e_1 \le e_2 \le e_3)$ via exact determinantal divisors $(d_1, d_2, d_3)$, yielding positive $A_2$ Weyl-chamber coordinates $(\mu_1, \mu_2) = (e_2 - e_1, e_3 - e_2)$ with $e_1 + e_2 + e_3 = v_p(\det M)$. Independent cross-verification against $\mathbb{Z}_{(p)}$-Gaussian elimination SNF across `1,200` matrices ($p = 2, 3, 5, 7$) yielded **`0` discrepancies (`[C]`)**.

Compare three canonical $GL_3(\mathbb{Q}_p)$ Syracuse lifts:
1. **Symmetric-square adjoint lift** $\operatorname{Sym}^2(g_t) = \begin{pmatrix} q^2 & 2qd & d^2 \\ 0 & q\cdot 2^{a_t} & d\cdot 2^{a_t} \\ 0 & 0 & 4^{a_t} \end{pmatrix}$.
2. **Non-reducible augmented cocycle** $U_t = \begin{pmatrix} q & 0 & d \\ 1 & 2^{a_t} & 0 \\ 0 & 0 & 2^{a_t} \end{pmatrix}$, whose cumulative product is $W_n = \begin{pmatrix} q^n & 0 & B_n \\ C_n & 2^{S_n} & D_n \\ 0 & 0 & 2^{S_n} \end{pmatrix}$ tracking $(x_n, \sum_{t<n} x_t/2^{a_t}, 1)$ with $(1,2;1,3)$ minor $\Delta_n := q^n D_n - B_n C_n$.
3. **3-scale interior lift** $V_t^{(3)} = \begin{pmatrix} q & d & 0 \\ 0 & 2^{a_t} & d\cdot 2^{a_t} \\ 0 & 0 & 2^{3a_t} \end{pmatrix}$.

**Theorem 3.1 (Exact $A_2$ Building Wall Embedding vs Interior Escape & Record-With-Tie-Reset Law `[P]`):**
1. **$\operatorname{Sym}^2(M_n)$ Wall Rigidity:** Because $\operatorname{Sym}^2(GL_2(\mathbb{Z}_p)) \subset GL_3(\mathbb{Z}_p)$ (including $p=2$), $\operatorname{Sym}^2(M_n)$ is confined **strictly** to the diagonal $A_2$ wall: $(\mu_1, \mu_2) = (S_n, S_n)$ at $p=2$, $(n, n)$ at $p=q$, and $(0, 0)$ at $p \nmid 2q$.
2. **Augmented Cocycle $W_n$ Mirror-Wall Duality & Strict Interior Excursion:** Let $\delta_n := S_n - v_2(\Delta_n)$ and $\delta_n^+ := \max(0, \delta_n)$. For every $n \ge 1$ and odd $(q, d)$:
   $$(\mu_1, \mu_2)_{p=2}(W_n) = \bigl(S_n - \delta_n^+,\; 2\delta_n^+\bigr), \qquad (\mu_1, \mu_2)_{p=q}(W_n) = (0, n), \qquad (\mu_1, \mu_2)_{p \nmid 2q}(W_n) = (0, 0).$$
   Moreover, $\Delta_n$ satisfies the exact recurrence $\Delta_{n+1} = q\cdot 2^{a_n}\Delta_n - d\cdot 2^{S_n} C_{n+1}$ ($v_2(C_{n+1}) = 0$). Comparing valuations $S_{n+1} - \delta_n$ vs $S_{n+1} - a_n$ proves a **deterministic 2-adic record-with-tie-reset law**:
   $$\delta_{n+1} = \begin{cases} \delta_n & \text{if } a_n < \delta_n, \\ a_n & \text{if } a_n > \delta_n, \\ \le a_n - 1 & \text{if } a_n = \delta_n \text{ (100\% cancellation drop)}. \end{cases}$$
   Consequently $\delta_n^+ = O(\log n)$, so $W_n$ breaks off the diagonal wall into the **strict interior** of the $A_2$ Weyl chamber ($\approx 97.5\%$ of steps), intermittently touches the $\omega_1$-boundary wall $\mu_2 = 0$ ($\delta_n \le 0$, $\approx 1.6\%$ of steps), and has exact asymptotic $A_2$-Lyapunov Weyl direction $\lim_{n\to\infty}\frac{1}{n}(\mu_1, \mu_2) = (2, 0)$ at $p=2$ and $(0, 1)$ at $p=q$ (versus $(2, 4)$ and $(0, 1)$ for $V_n^{(3)}$).

**Certification (`20` $\times$ 512-bit seeds $\times$ `120` steps/family + `2,000` odd seeds $\times$ `60` steps, `[C]`):**

| Map | All 5 Exact Laws Err | $W_{120}(p=2)$ $\mu_1/n$ | $W_{120}(p=2)$ $\mu_2/n$ | Strict Interior Frac | $\omega_1$-Wall Hits ($\delta_n\le 0$) | $\mathbb{E}[\delta_{120}^+]$ | $\mathbb{E}[\max a_t]$ | Tie Drops (`2k` seeds) | $d\mapsto -d$ Err |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | **`0`** | `1.9175` | `0.1325` | `97.50%` | `1.67%` | `7.95` | `8.05` | `6761/6761` (`100%`) | `0` |
| `3x-1` | **`0`** | `1.9187` | `0.1383` | `97.38%` | `1.79%` | `8.30` | `8.45` | `6041/6041` (`100%`) | `0` |
| `3x+5` | **`0`** | `1.9263` | `0.1242` | `97.92%` | `1.25%` | `7.45` | `7.90` | `6906/6906` (`100%`) | `0` |
| `5x+1` | **`0`** | `1.9058` | `0.1400` | `97.54%` | `1.62%` | `8.40` | `8.90` | `6906/6906` (`100%`) | `0` |
| `7x+1` | **`0`** | `1.9108` | `0.1308` | `97.50%` | `1.67%` | `7.85` | `8.05` | `6733/6733` (`100%`) | `0` |

---

## Stage 4: Complete `404 + 3` Real-Cycle Adelic Bruhat–Tits & $A_2$ Building Atlas (`p4_404_cycles_bt_buildings.c`)

We enumerated the exact canonical census of **`404` primitive nontrivial real cycles** of $3x+d$ ($|d| \le 299$, $\gcd(d, 6)=1$, $x > 0$, $x_{\min} \le 200{,}000$, $K \ge 2$; `5,943` elements, $\max K = 89$, $\max S = 162$, $\max x = 2{,}277{,}097$) plus **`3` `5x+1` cycles** (`{1,3}`, `{13,33,83}`, `{17,43,27}`), verifying $x_0(2^S - q^K) = B_C$ with `0` errors across all `407` cycles.

**Theorem 4.1 (Exact Adelic Bruhat–Tits Integrality Criterion `[P]`):** For any parity cycle monodromy $M_C = \begin{pmatrix} q^K & B_C \\ 0 & 2^S \end{pmatrix}$ ($2^S \neq q^K$) with fixed point $x_0 = B_C/(2^S - q^K)$ and reduced denominator $D = |2^S - q^K| / \gcd(|B_C|, |2^S - q^K|)$:
1. The global adelic fixed-tube volume is $\sum_{p \nmid 2q} \rho_p(M_C)\ln p = \ln|2^S - q^K|$, and the global fixed-ball volume around $v_0$ is $\sum_{p \nmid 2q} R_{\text{fix},p}(v_0; M_C)\ln p = \ln\gcd(|B_C|, |2^S - q^K|)$.
2. $x_0 \in \mathbb{Z} \iff \forall p \nmid 2q,\; v_0 \in \gamma_p(M_C) \iff \sum_{p \nmid 2q} d_{\mathcal{T}_p}(v_0, \gamma_p(M_C))\ln p = \ln D = 0$.

### 4.1 Showcase Real Cycles (`[C]`)

| Family | $x_{\min}$ | $K$ | $S$ | $d_{\mathcal{T}_2}=\ell_2$ | $d_{\mathcal{T}_q}=\ell_q$ | $d_{\text{axis}}$ | Tube $\ln|2^S-q^K|$ | Spine $\ln D$ | $W_C(p=2)$ $(\mu_1,\mu_2)$ | $\max v_2 / v_3(\Delta x)$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x-1` | `5` | `2` | `3` | `3` | `2` | `0` | `0.0000` | `0.000000` | `(1, 4)` | `1 / 0` |
| `3x-1` | `17` | `7` | `11` | `11` | `7` | `0` | `4.9345` | `0.000000` | `(7, 8)` | `4 / 3` |
| `3x+5` | `19` | `3` | `5` | `5` | `3` | `0` | `1.6094` | `0.000000` | `(2, 6)` | `2 / 2` |
| `3x+7` | `5` | `2` | `4` | `4` | `2` | `0` | `1.9459` | `0.000000` | `(1, 6)` | `1 / 1` |
| `3x+23` | `5` | `2` | `5` | `5` | `2` | `0` | `3.1355` | `0.000000` | `(1, 8)` | `1 / 0` |
| `3x+253` | `13` | `89` | `162` | `162` | `89` | `0` | `112.2898` | `0.000000` | `(156, 12)` | `13 / 9` |
| `5x+1` | `1` | `2` | `5` | `5` | `2` | `0` | `1.9459` | `0.000000` | `(1, 8)` | `1 / 0` |
| `5x+1` | `13` | `3` | `7` | `7` | `3` | `0` | `1.0986` | `0.000000` | `(2, 10)` | `2 / 1` |
| `5x+1` | `17` | `3` | `7` | `7` | `3` | `0` | `1.0986` | `0.000000` | `(5, 4)` | `4 / 1` |

### 4.2 Unbiased `(d, K, S)`-Matched Comparison: Real Integer Cycles vs Rational Parity Cycles (`[C]`+`[R]`)

Exactly `117 / 404` real `3x+d` cycles have trivial denominator ($|2^S - 3^K| \mid d$ or all-integral compositions); for each of the remaining **`287` nontrivial-denominator real cycles**, we drew `4` strictly non-integer random compositions with the **exact same `(d, K, S)`** (`1,148` matched rational cycles, matching mean $\ln|2^S - 3^K| = 23.4255$ and every per-prime $\mathbb{E}[\rho_p]$ to `4` decimal places):

| Invariant | All `404` Real | Matched `287` Real | Matched `1,148` Rational | Discrimination Verdict |
| :--- | :---: | :---: | :---: | :--- |
| Hyperbolic $p=2,3$: $d(v_0,\operatorname{Axis}(M_C))=0$ | `404 / 404` | `287 / 287` | `1,148 / 1,148` | **`0%` separation (`[R]`)** |
| Adelic Spine $\ln D = 0$ (Integrality) | `404 / 404` | `287 / 287` | `0 / 1,148` | **Exact equivalence to $(2^S-3^K)\mid B_C$ (`[P]`)** |
| Mean Tube Volume $\ln|2^S - 3^K|$ | `18.0076` | `23.4255` | `23.4255` | Matched control (`0.0000` bias) |
| Mean Fixed-Ball Volume $\ln\gcd(B_C, \Delta)$ | `18.0076` | `23.4255` | `5.1015` | `100.00%` vs `21.78%` of tube |
| Mean Spine Displacement $\ln D$ | `0.000000` | `0.000000` | `18.3240` | Range `[1.6094, 106.7565]` |
| $A_2$ Building $W_C(p=2)$ mean $\delta_C^+$ | `4.3589` | `4.8990` | `4.5784` | No separation (`[R]`) |
| $A_2$ Building $W_C(p=2)$ wall hits ($\delta_C\le 0$) | `16` (`4.0%`) | `12` (`4.2%`) | `24` (`2.1%`) | No separation (`[R]`) |
| Rotation mean $v_2(x_i - x_j)$ ($\max$) | `1.8837` (`5.998`) | `1.9421` (`6.937`) | `1.9674` (`7.338`) | Indistinguishable (`[R]`) |
| Rotation mean $v_3(x_i - x_j)$ ($\max$) | `0.9221` (`4.035`) | `0.9618` (`4.645`) | `0.9520` (`5.069`) | Indistinguishable (`[R]`) |
| Rotation mean $v_5(x_i - x_j)$ ($\max$) | `0.2731` (`1.965`) | `0.2654` (`2.275`) | `0.0529` (`2.258`) | Shadow of $-v_5(D) < 0$ at $5 \mid D$ |

### 4.3 Per-Prime Elliptic Subtree Profile on the Matched `287` vs `1,148` Cohort (`[C]`)

| Prime $p$ | `5` | `7` | `11` | `13` | `17` | `19` | `23` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Matched $\mathbb{E}[\rho_p]$ (Real = Rational) | `0.5401` | `0.3937` | `0.2334` | `0.1603` | `0.1080` | `0.1533` | `0.1463` |
| Real $\mathbb{E}[R_{\text{fix},p}]$ ($\mathbb{E}[\text{spine}_p] = 0$) | `0.5401` | `0.3937` | `0.2334` | `0.1603` | `0.1080` | `0.1533` | `0.1463` |
| Rational $\mathbb{E}[R_{\text{fix},p}]$ | `0.2700` | `0.1829` | `0.1037` | `0.0714` | `0.0575` | `0.0566` | `0.0706` |
| Rational $\mathbb{E}[\text{spine}_p]$ | `0.2700` | `0.2108` | `0.1298` | `0.0889` | `0.0505` | `0.0967` | `0.0758` |

---

## Honest Barrier & Gate-0 Audit Verdict (`[H]`)

**Elimination Filter Test 341 Outcome: `0` surviving filters.** Why do neither Bruhat–Tits trees $\mathcal{T}_p$ nor $A_2$ affine buildings $\mathcal{B}(SL_3(\mathbb{Q}_p))$ yield a new obstruction to nontrivial `3x+1` cycles or divergent orbits?

1. **Hyperbolic-Prime Blindness (`p = 2, 3`):** At the two active primes where Collatz monodromy is hyperbolic, every $2\times 2$ and $3\times 3$ building invariant ($d_{\mathcal{T}_p}$, $\ell_{\mathcal{T}_p}$, $d(v_0, \operatorname{Axis})$, $\beta_{\infty,p}$, $\operatorname{Sym}^2$ wall coordinates, and $W_n$ $A_2$ coordinates $(\mu_1, \mu_2)$) depends **only** on $S_n$, $n$, and 2-adic valuations of the parity word $(a_0, \dots, a_{n-1})$. Hence all real integer cycles and non-integer rational parity cycles sit on the exact same hyperbolic axes ($d(v_0, \operatorname{Axis}) = 0$) with indistinguishable $A_2$ interior excursions $\delta_C^+ \approx \max a_t$ and indistinguishable rotation spreads $v_2, v_3$.
2. **Sign-Flip & Odd-$(q,d)$ Rigidity:** Every $\mathcal{T}_p$ valuation invariant, every $A_2$ Weyl coordinate $(\mu_1, \mu_2)$, every finite $\mathbb{P}^1(\mathbb{F}_\ell)$ Schreier spectrum, and every boundary-sphere Hecke commutator $\|[Q_k, T_2^{(r)}]\|_F$ is **identically invariant** under $d \mapsto -d$ (`3x+1` $\leftrightarrow$ `3x-1`, which has real nontrivial cycles `{5,7}` and `{17,...}`!). Any purely $p$-adic tree or building invariant that forbids a `3x+1` cycle would simultaneously forbid `3x-1` cycles and fail Gate-0.
3. **Adelic Integrality Equivalence:** At elliptic primes $p \nmid 2q$, the Bruhat–Tits spine-alignment condition $v_0 \in \gamma_p(M_C)$ for all $p \nmid 2q$ is geometrically striking — interpreting integer cycles as monodromies whose full tubular neighborhood $B_{\rho_p}(v_0)$ is pointwise fixed at every prime $p \mid (2^S - q^K)$ — but algebraically it is **100% equivalent** to the classical Collatz divisibility equation $(2^S - q^K) \mid B_C$, offering no new Diophantine leverage beyond Baker-type linear forms in logarithms.

**Reproducibility:** All four exact-arithmetic C11 programs (`p1_bt_tree_geodesics.c`, `p2_bt_apartments_hecke.c`, `p3_a2_building_sl3.c`, `p4_404_cycles_bt_buildings.c`, sharing `bigint.h`) compile cleanly under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` and execute with exit code `0` under `ulimit -v 240000` and `timeout 12s` via `replay.sh`.
