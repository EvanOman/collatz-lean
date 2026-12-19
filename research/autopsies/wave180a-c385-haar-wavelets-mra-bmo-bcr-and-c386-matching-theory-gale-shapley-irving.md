# Wave 180A — Continent 385 (Haar Wavelets, Multiresolution Analysis [MRA] & Dyadic Harmonic Analysis: Besov, Littlewood–Paley, Dyadic BMO & BCR Wavelet Packets) & Continent 386 (Two-Sided Matching Theory, Gale–Shapley Deferred Acceptance, Conway–Knuth Rotation Lattices, TTC Core & Irving Stable Roommates)

- **Scope:** Elimination Filter Tests **412–413** (Published Continents **385–386**; Candidate Dossier **#159**; fast-kill C11 verification, `0` LOC Lean per `docs/METHODOLOGY.md`).
- **Independent Replay Verification:** Both C11 suites compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings) and independently replayed under `ulimit -v 240000` and `timeout 12s` per binary (`EXIT 0`):
  - **Continent 385 (Test 412 — Haar Wavelets, MRA & Dyadic Harmonic Analysis):** 4 pillars, `0.58 s` (`580 ms`) total, `6` proved theorem blocks (`Thm 1.1–4.2`, including exact `1`-sparse Monna Haar spectrum of $v_2(qx+d)$ vs integer residue cancellation $s_{B_{2,2}} = +1/2$ vs $-1$, universal $2$-adic isometry Haar law, Littlewood–Paley & $\mathrm{BMO}_d$ filtration dichotomy $\|v_2\|_{\mathrm{BMO}_d}^{\mathrm{Monna}} = \sqrt{2}$ vs $\|v_2\|_{\mathrm{BMO}_d}^{\mathrm{Int}} \to \infty$, exact strictly lower-triangular Monna-Haar BCR collapse with $\mathrm{nnz} = n - (k-1) = 1.42\%$ at $k=7$ & exact nilpotency `4.46e-17`, Coifman–Wickerhauser global optimality $E_{\mathrm{Best}} = 2\ln 2$, and exact exchangeable SWT energy), rotation invariance `8.88e-16`, and pure Stratum B SWT null across `128` cycles (`|Z| < 0.9` vs both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L,S)$).
  - **Continent 386 (Test 413 — Two-Sided Matching Theory, Deferred Acceptance, TTC Core & Stable Roommates):** 4 experiments, `8.35 s` total, `5` proved theorem blocks (`Thm 1–5`, including exact `2`-adic & prime-modular $d$-scaling isomorphism `0.000e+00`, universal Markov reversal alignment forcing Conway–Knuth lattice collapse $|\mathcal{S}| = 1, |\Pi| = 0$, affine bijection/involution dichotomy with `78x` Pittel blowup $|\mathcal{S}| = 586$ at $p = 23$ & `1`-round affine-TTC spectrum $\{1\} \cup \{m^{(p-1)/m}\}$, all-$k$ Collatz `{1,3,5}` carry-roommates odd-rotation non-existence exposed as a trivial-basin artifact, and real-cycle triple-collapse + universal realizability barrier), `500/500` Birkhoff, `5,000/5,000` Irving, `30/30` Rural Hospitals, `1,127/1,127` exact `0`-diff rotation-invariance checks, and Stratum B null (`|t| <= 1.78`).
- **Gate-0 Verdict:** **BOTH CONTINENTS CLOSED — STRUCTURALLY COMPLETE, GATE-0 NEGATIVE.** Neither Haar wavelets, Besov/Littlewood–Paley/dyadic-BMO norms, BCR non-standard operators, and Coifman–Wickerhauser wavelet packets nor Gale–Shapley stability lattices, Irving–Leather rotation posets, TTC cores, Rural Hospitals invariants, and Irving odd-rotation obstructions separate `3x+1` from cycling `q = 3` maps or obstruct nontrivial `3x+1` cycles.

---

# Part I — Continent 385 (Elimination Filter Test 412): Haar Wavelets, Multiresolution Analysis (MRA) & Dyadic Harmonic Analysis

# Wave 180A-A — Continent C385 (Test 412): Haar Wavelets, Multiresolution Analysis & Dyadic Harmonic Analysis

**Scope.** We test whether dyadic multiresolution analysis—exact Fast Haar Wavelet Transforms (FHT), Besov regularity spaces $B_{p,q}^s$, dyadic Littlewood–Paley square functions $S(f)$, dyadic $\mathrm{BMO}_d$, John–Nirenberg exponential tails, Haar paraproducts $\Pi_b(f)$, Beylkin–Coifman–Rokhlin (BCR) 2D operator compression, Coifman–Wickerhauser wavelet-packet Best-Basis search, and rotation-invariant Stationary Periodic Haar Transforms (SWT)—yields any genuine global obstruction to nontrivial `3x+1` cycles or divergent trajectories across `3x+1`, `3x-1`, `3x+5`, `5x+1`, `7x+1`, and the primitive odd real-cycle atlas of `3x+d` ($|d| \le 199$).

**Epistemic tags:** `[P]` proved theorem, `[C]` exact computed invariant, `[R]` refuted hypothesis, `[H]` heuristic.

---

## 1. Pillar 1 — Exact Fast Haar Transform, Scale-by-Scale Energy & Besov Smoothness

For $N = 2^m$ samples $f = (f_0, \dots, f_{N-1})$ viewed as a piecewise-constant function on $[0,1)$, the continuous $L^2([0,1))$ Haar detail coefficients are $d_{j,k} = 2^{-j/2 - 1}(\bar{f}_{j+1,2k} - \bar{f}_{j+1,2k+1})$ ($0 \le j < m$, $0 \le k < 2^j$), with scale-$j$ energy $E_j = \sum_k d_{j,k}^2$ and homogeneous Besov seminorms $\|f\|_{\dot{B}_{p,q}^s} = \left(\sum_j 2^{jq(s + 1/2 - 1/p)} \|d_j\|_{\ell^p}^q\right)^{1/q}$. We compare **Integer (Archimedean) order** $i \in \{0,\dots,2^m-1\}$ against **Monna (bit-reversed) order** $r \mapsto \mathrm{rev}_m(r)$, in which dyadic intervals $I_{j,k} \subset [0,1)$ are exact $2$-adic cylinders $i \equiv \mathrm{rev}_j(k) \pmod{2^j}$.

### Proved Closed-Form Haar Theorems `[P]`

- **Theorem 1.1 (Exact Haar Spectrum of $v_2(q(2i+1)+d)$ in Both Orderings) `[P]`.** Let $q, d$ be odd, $N = 2^m$, $v(i) = v_2(q(2i+1)+d) = 1 + v_2(qi + (q+d)/2)$, and let $i^* \in \{0,\dots,2^m-1\}$ be the unique index with $v^* = v(i^*) \ge m+1$; set $\delta = v^* - m - 2$.
  1. *Monna (bit-reversed) order:* At every scale $j \in \{0,\dots,m-1\}$, $d_{j,k}^{\mathrm{Monna}} = 0$ for all $k$ except the unique active $2$-adic cylinder $k^*(j)$ solving $q\,\mathrm{rev}_j(k^*) + \frac{q+d}{2} \equiv 0 \pmod{2^j}$, where
     $$|d_{j, k^*(j)}^{\mathrm{Monna}}| = 2^{-j/2} + \delta \cdot 2^{j/2 - m}, \qquad E_j^{\mathrm{Monna}} = \left(2^{-j/2} + \delta \cdot 2^{j/2 - m}\right)^2 \xrightarrow{m\to\infty} 2^{-j}.$$
     Hence $v_2$ is **1-sparse at every scale** ($\mathrm{nnz} = m$), Parseval gives $\sum_{j=0}^\infty E_j^{\mathrm{Monna}} = 2 = \mathrm{Var}(\mathrm{Geom}(1/2))$, and the exact $2$-adic Besov smoothness exponents are $(s_{B_{2,2}}, s_{B_{1,1}}, s_{B_{\infty,\infty}}) = (1/2, 1, 0)$—**completely invariant across all odd $(q, d)$**.
  2. *Integer (Archimedean) order:* Every dyadic half-interval of length $2^L$ ($L = m - j - 1$) is a complete residue system mod $2^L$, so all $2^L - 1$ residues with $v_2 < L$ cancel identically across adjacent halves, leaving only the single pair $i_R = i_L + 2^L$ with $q i_L + \frac{q+d}{2} \equiv 0 \pmod{2^L}$. Summing over $k = 0,\dots,2^j-1$ yields the exact finite-$m$ identity
     $$E_j^{\mathrm{Int}} = 2^{j - 2m}\left(6\cdot 2^j - 2 + 2(j+2)\delta + \delta^2\right) \approx 6 \cdot 4^{j-m}.$$
     Thus $75\%$ of the total variance sits in the single finest scale $j = m-1$ ($E_{m-1}^{\mathrm{Int}} \approx 3/2$), yielding super-blue-noise apparent slope $s_{B_{2,2}} = -1$ (rougher than white noise $s = -1/2$), again **completely invariant across all odd $(q, d)$**.

- **Theorem 1.2 (Universal $2$-Adic Isometry Haar Law for $\Phi_k^{(q,d)}$ and Affine Maps) `[P]`.** Both the $k$-bit parity bijection $\Phi_k^{(q,d)}(x)$ and the affine map $A_k^{(q,d)}(x) = (qx+d) \bmod 2^k$ are $2$-adic isometries of $\mathbb{Z}/2^k\mathbb{Z}$ for every odd $(q,d)$. Consequently:
  1. In Monna input order ($r \mapsto F(\mathrm{rev}_k(r))/2^k$), $|d_{j,k}| = 2^{j/2 - k - 1}$ and $E_j = \frac{1}{4} \cdot 4^{j-k}$ identically for all $(j,k)$ ($s_{B_{p,q}} = -1$).
  2. In Monna-conjugated order ($r \mapsto \mathrm{rev}_k(F(\mathrm{rev}_k(r)))/2^k$), $|d_{j,k}| = 2^{-3j/2 - 2}$ and $E_j = \frac{1}{16} \cdot 4^{-j}$ identically for all $(j,k)$ ($s_{B_{p,q}} = +1$, exact ultrametric Lipschitz-$1$).
  3. In Integer order, $A_k^{(q,d)}(x)/2^k$ is a $q$-ramp sawtooth with $q$ unit jumps, giving $E_j = \Theta(q \cdot 2^{-j})$ ($s_{B_{2,2}} = 1/2, s_{B_{1,1}} = 1, s_{B_{\infty,\infty}} = 0$) and finest-scale energy $E_{k-1} = \frac{q+1}{4} \cdot 2^{-k} + O(q^2 4^{-k})$ (for $q \in \{3,5,7\}$).

### Computed Verification & Comparison `[C]`

Exact FHT/IFHT verification across all signals ($m \in \{8,10,12,14\}$): **Max Parseval error $= 0.00 \times 10^0$**, **Max IFHT reconstruction error $= 1.78 \times 10^{-15}$**.

*Finite-scale convergence check on `3x+1` $v_2(3(2i+1)+1)$ across $m = 8, 10, 12, 14$:*

| $m$ ($N=2^m$) | Order | Max Thm Err | $E_{\mathrm{tot}}$ | $s_{B_{2,2}}$ | $s_{B_{1,1}}$ | $s_{B_{\infty,\infty}}$ | $E_0$ | $E_{m-1}$ | NNZ |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $8$ ($256$) | Monna / Int | $0.00\text{e}0 / 8.67\text{e-}19$ | $1.992188$ | $+0.5000 / -1.0069$ | $+1.0000 / -1.0000$ | $0.0000 / -1.2111$ | $1.000 / 6.10\text{e-}5$ | $0.007813 / 1.496094$ | $8 / 255$ |
| $10$ ($1024$) | Monna / Int | $0.00\text{e}0 / 5.42\text{e-}20$ | $1.998047$ | $+0.5000 / -1.0045$ | $+1.0000 / -1.0000$ | $0.0000 / -1.1875$ | $1.000 / 3.81\text{e-}6$ | $0.001953 / 1.499023$ | $10 / 1023$ |
| $12$ ($4096$) | Monna / Int | $0.00\text{e}0 / 3.39\text{e-}21$ | $1.999512$ | $+0.5000 / -1.0031$ | $+1.0000 / -1.0000$ | $0.0000 / -1.1690$ | $1.000 / 2.38\text{e-}7$ | $0.000488 / 1.499756$ | $12 / 4095$ |
| $14$ ($16384$) | Monna / Int | $0.00\text{e}0 / 2.12\text{e-}22$ | $1.999878$ | $+0.5000 / -1.0022$ | $+1.0000 / -1.0000$ | $0.0000 / -1.1541$ | $1.000 / 1.49\text{e-}8$ | $0.000122 / 1.499939$ | $14 / 16383$ |

*Cross-family comparison at $m = 14$ ($N = 16384$):*

| Signal ($m=14$, $N=16384$) | Map | Order | Max Thm Err | $E_{\mathrm{tot}}$ | $s_{B_{2,2}}$ | $s_{B_{1,1}}$ | $s_{B_{\infty,\infty}}$ | $E_0$ | $E_{m-1}$ | NNZ |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $v_2(q(2i+1)+d)$ | `3x+1`, `5x+1` | Monna | $0.00\text{e}0$ | $1.999878$ | $+0.5000$ | $+1.0000$ | $+0.0000$ | $1.000000$ | $0.000122$ | $14$ |
| $v_2(q(2i+1)+d)$ | `3x-1`, `3x+5`, `7x+1` | Monna | $0.00\text{e}0$ | $1.998230$ | $+0.5067$ | $+1.0067$ | $+0.0067$ | $0.999878$ | $0.000031$ | $14$ |
| $v_2(q(2i+1)+d)$ | `3x+1`, `5x+1` | Int | $1.39\text{e-}17$ | $1.999878$ | $-1.0022$ | $-1.0000$ | $-1.1541$ | $1.49\text{e-}8$ | $1.499939$ | $16383$ |
| i.i.d. $\mathrm{Geom}(1/2)$ | Control | Geom | N/A | $2.043629$ | $-0.5091$ | $-0.4848$ | $-0.6762$ | $6.29\text{e-}4$ | $1.016205$ | $12513$ |
| $\Phi_{14}/2^{14}$ | `3x+1` / `3x-1` | Int | N/A | $0.083333$ | $-0.414 / -0.411$ | $-0.382 / -0.395$ | $-0.511 / -0.501$ | $1.2\text{e-}5$ | $0.021 / 0.035$ | — |
| $\Phi_{14}/2^{14}$ | `3x+5` / `5x+1` / `7x+1` | Int | N/A | $0.083333$ | $-0.467 / -0.632 / -0.513$ | $-0.465 / -0.641 / -0.505$ | $-0.544 / -0.674 / -0.595$ | $\le 3.6\text{e-}6$ | $0.034$–$0.044$ | — |
| $\Phi_{14}/2^{14}$ & $\{qx+d\}/2^{14}$ | All 5 maps | MonnaIn | $1.39\text{e-}17$ | $0.083333$ | $-1.0000$ | $-1.0000$ | $-1.0000$ | $9.31\text{e-}10$ | $0.062500$ | — |
| $M \Phi_{14} M^{-1}$ | All 5 maps | MonnaCnj | $3.47\text{e-}18$ | $0.083333$ | $+1.0000$ | $+1.0000$ | $+1.0000$ | $0.062500$ | $9.31\text{e-}10$ | — |
| $\{(qx+d)/2^{14}\}$ | `3x+1` / `5x+1` / `7x+1` | Int | N/A | $0.083333$ | $+0.512 / +0.481 / +0.476$ | $+0.989 / +0.959 / +0.939$ | $-0.000 / -0.052 / -0.069$ | $7.0 / 2.5 / 1.3\text{e-}3$ | $6.1 / 9.2 / 12.2\text{e-}5$ | — |

Integer-order $\Phi_{14}^{(q,d)}/2^{14}$ destroys piecewise smoothness completely and sits near white noise ($s_{B_{2,2}} \in [-0.63, -0.41]$) with `3x+1` ($-0.4136$) virtually identical to `3x-1` ($-0.4110$).

---

## 2. Pillar 2 — Littlewood–Paley Square Function, Dyadic BMO, John–Nirenberg & Haar Paraproduct

We compute the exact dyadic square function $S(f)(i) = \left(\sum_{j=0}^{m-1} 2^j d_{j, \lfloor i/2^{m-j}\rfloor}^2\right)^{1/2}$, exact dyadic BMO norm $\|f\|_{\mathrm{BMO}_d} = \max_I \left(|I|^{-1}\sum_{J \subseteq I} d_J^2\right)^{1/2}$, empirical John–Nirenberg exponential decay rate $c_{\mathrm{JN}}$ in $\mathbb{P}(|f - \bar{f}| > t\|f\|_{\mathrm{BMO}_d}) \sim C e^{-c_{\mathrm{JN}} t}$, and the exact Haar Bony paraproduct decomposition $b \cdot f = \bar{b}\bar{f} + \Pi_b(f) + \Pi_f(b) + \Pi_{\mathrm{diag}}(b, f)$ (where $\Pi_b(f) = \sum_I \bar{f}_I d_I(b) \psi_I$ and $\Pi_{\mathrm{diag}}(b,f)(t) = \sum_{I \ni t} |I|^{-1} d_I(b) d_I(f)$ since $\psi_I^2 = |I|^{-1}\mathbf{1}_I$).

### Proved Filtration Dichotomy Theorem `[P]`

- **Theorem 2.1 (Exact Littlewood–Paley & $\mathrm{BMO}_d$ Dichotomy for $v_2$) `[P]`.** For every odd $(q, d)$ in the $2$-adic limit $m \to \infty$:
  1. *Monna filtration:* Because $d_{j,k}^{\mathrm{Monna}}(v_2) = 2^{-j/2}\mathbf{1}_{k = k^*(j)}$, every point $t$ lies in exactly $v_2(qx(t)+d)$ active dyadic intervals, each contributing $d_I^2/|I| = 1$. Hence
     $$S^{\mathrm{Monna}}(v_2)(t) = \sqrt{v_2(qx(t)+d)}, \qquad \|S(v_2)\|_{L^1} = \sum_{n=1}^\infty \sqrt{n}\,2^{-n} \approx 1.347254, \qquad \|S(v_2)\|_{L^2} = \sqrt{2}, \qquad \|S(v_2)\|_{L^4} = 6^{1/4} \approx 1.565085.$$
     Every active dyadic cylinder $I_{j_0, k^*(j_0)}$ has exact variance $|I|^{-1}\sum_{j \ge j_0} 2^{-j} = 2$, so **$v_2 \in \mathrm{BMO}_d(\mathbb{Z}_2)$ with universal norm $\|v_2\|_{\mathrm{BMO}_d}^{\mathrm{Monna}} = \sqrt{2}$** and John–Nirenberg decay rate $c_{\mathrm{JN}} = \sqrt{2}\ln 2 \approx 0.9803$.
  2. *Integer filtration:* The spike $v^* \ge m+1$ sits adjacent to $v = 1$ inside a finest dyadic pair of size $2$, forcing $\|v_2\|_{\mathrm{BMO}_d}^{\mathrm{Int}} \ge (v^* - 1)/2 \ge m/2 \to +\infty$. Thus **$v_2 \notin \mathrm{BMO}_d$ in the Euclidean dyadic filtration**—matching the $\Theta(m)$ blowup of i.i.d. $\mathrm{Geom}(1/2)$.

### Computed Invariants & Paraproduct Coupling ($N = 2^{14} = 16384$) `[C]`

Verification across all signals: **Max $|\|S\|_{L^2} - \mathrm{std}| = 0.00\text{e}0$**, **Max BMO tree-variance error $= 4.44\text{e-}16$**, **Max Bony identity relative error $= 5.68\text{e-}16$**. Here $S_{16}(x) = \sum_{r=0}^{15} v_2(q T^r(x)+d)$ is the exact uncapped 16-step cumulative valuation, $\sigma_{\mathrm{drop}}(x)$ is the drop stopping time (capped at $200$), and $\sigma_1(x)$ is the total Syracuse stopping time to $1$.

| Map | Signal | Order | $\|S\|_1$ | $\|S\|_2$ | $\|S\|_4$ | $\|S\|_\infty$ | $\mathrm{BMO}_{\mathrm{all}}$ | $\mathrm{BMO}_{\ge 64}$ | $c_{\mathrm{JN}}$ | $\|\Pi_{v_2}(f)\|_2$ | Carleson Ratio | $\mathrm{Corr}(v_2, f)$ |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x+1` | $v_2$ | Int / Monna | $1.217 / 1.347$ | $1.414 / 1.414$ | $1.946 / 1.565$ | $8.48 / 3.74$ | $7.500 / 1.414$ | $2.110 / 1.414$ | $1.386 / 1.124$ | — | — | — |
| `3x+1` | $S_{16}$ | Int / Monna | $5.201 / 5.452$ | $5.593 / 5.593$ | $6.298 / 5.884$ | $13.38 / 11.60$ | $12.50 / 10.00$ | $7.082 / 5.593$ | $2.563 / 3.407$ | $47.30 / 46.75$ | $0.194 / 1.015$ | $+0.2422$ |
| `3x+1` | $\sigma_1$ | Int / Monna | $17.96 / 18.31$ | $19.05 / 19.05$ | $21.28 / 20.57$ | $50.92 / 46.47$ | $44.50 / 42.50$ | $22.94 / 23.38$ | $2.667 / 2.744$ | $47.75 / 45.41$ | $0.163 / 0.821$ | $-0.1643$ |
| `3x-1` | $S_{16}$ | Int / Monna | $3.994 / 4.141$ | $4.292 / 4.292$ | $4.857 / 4.596$ | $10.75 / 10.14$ | $9.50 / 9.50$ | $5.831 / 4.777$ | $3.815 / 2.934$ | $44.98 / 44.83$ | $0.205 / 1.011$ | $+0.2108$ |
| `3x+5` | $S_{16}$ | Int / Monna | $5.194 / 5.464$ | $5.769 / 5.769$ | $7.086 / 6.521$ | $19.15 / 14.26$ | $18.50 / 12.50$ | $8.516 / 7.444$ | $2.290 / 1.992$ | $45.98 / 46.45$ | $0.203 / 1.014$ | $+0.2330$ |
| `5x+1` | $S_{16}$ | Int / Monna | $5.173 / 5.402$ | $5.574 / 5.574$ | $6.381 / 5.971$ | $15.88 / 14.03$ | $15.50 / 13.00$ | $6.752 / 6.100$ | $2.506 / 2.096$ | $47.03 / 46.59$ | $0.193 / 1.016$ | $+0.2471$ |
| `7x+1` | $S_{16}$ | Int / Monna | $5.251 / 5.493$ | $5.693 / 5.693$ | $6.661 / 6.180$ | $19.84 / 15.74$ | $18.50 / 14.50$ | $7.245 / 7.165$ | $2.053 / 2.049$ | $47.14 / 46.57$ | $0.208 / 1.016$ | $+0.2444$ |
| i.i.d. | $S_{16}$ | Int / Monna | $5.275 / 5.276$ | $5.713 / 5.713$ | $6.653 / 6.635$ | $20.89 / 19.32$ | $20.00 / 18.00$ | $7.464 / 7.832$ | $2.495 / 2.590$ | $47.39 / 47.51$ | $0.264 / 0.265$ | $+0.2502$ |

All five arithmetic maps saturate the Monna Carleson paraproduct ratio at $1.011$–$1.016$ (vs $0.265$ for i.i.d.) purely because $\|v_2\|_{\mathrm{BMO}_d}^{\mathrm{Monna}} = \sqrt{2}$ is bounded. On $S_{16}$, `3x+1`, `3x+5`, `5x+1`, and `7x+1` are virtually indistinguishable from one another and from i.i.d. $\mathrm{Geom}(1/2)$ (only `3x-1` shows lower $S_{16}$ variance because low-$x$ orbits lock into its short attractors within 16 steps).

---

## 3. Pillar 3 — BCR 2D Haar Operator Collapse & Coifman–Wickerhauser Best Basis

Let $P_k^{(q,d)}$ ($n = 2^{k-1}$ states, $m = k-1$) be the exact $2$-adic Syracuse Markov transition matrix on odd residues mod $2^k$. We compute both the **Standard Haar Form** $M_k = W_n P_k^{(q,d)} W_n^T$ and the **BCR Non-Standard Form** $\{(\alpha_j, \beta_j, \gamma_j)_{j=0}^{m-1}, T_0\}$ in Integer and Monna order, plus exact **Coifman–Wickerhauser Dynamic-Programming Best-Basis** search over all $A_{12} > 2^{2048}$ Haar wavelet-packet bases minimizing Shannon entropy $E_{\mathrm{Sh}}(c) = -\sum c_i^2 \ln c_i^2$.

### Proved BCR Collapse & Best-Basis Theorems `[P]`

- **Theorem 3.1 (Exact Monna-Haar BCR Collapse & Nilpotency of $P_k^{(q,d)}$) `[P]`.** For **every** odd $(q, d)$ and **every** $k \ge 2$ ($m = k-1$, $n = 2^m$):
  1. $P_k^{(q,d)}$ is **exact doubly stochastic** ($\sum_y P_k(x,y) = \sum_x P_k(x,y) = 1$, since for each odd $y \bmod 2^k$ and $1 \le v \le m$ there is a unique odd $x \bmod 2^k$ solving $qx+d \equiv 2^v y \pmod{2^k}$, giving $\sum_{v=1}^m 2^{-v} + 2^{-m} = 1$).
  2. In **Monna order**, row $\phi_0$ of $M_k = W_n P_k^{(q,d)} W_n^T$ equals $e_0^T$; each of the $m$ singular wavelet rows $(j, k^*(j))$ is **identically zero**; and each of the $2^j - 1$ non-singular rows $(j,k)$ (constant valuation $v \in \{1,\dots,j\}$) has **exactly one nonzero entry**, equal to $\pm 2^{-v/2}$, at strictly coarser scale $j' = j - v < j$. Consequently:
     - **Exact sparsity:** $\mathrm{nnz}(M_k) = n - (k-1)$ ($O(n)$ out of $n^2$ entries; $1.42\%$ at $k=7$ vs $55.7$–$57.0\%$ in Integer order).
     - **Strictly lower-triangular nilpotency:** $M_k - e_0 e_0^T$ maps scale $j \mapsto j' < j$, so **$(P_k^{(q,d)} - \frac{1}{n}J)^{k-1} = 0$** (spectrum $\{1, 0, \dots, 0\}$) and $100\%$ of non-trivial Frobenius energy $\|M_k\|_F^2 - 1 = \frac{n + 2^{-(m-1)}}{3} - 1$ is strictly downward cross-scale ($E_{\mathrm{diag}} = E_{\mathrm{up}} = 0$).
     - **BCR Non-Standard Form collapse:** Same-scale blocks $\alpha_j \equiv 0$ and upward blocks $\gamma_j \equiv 0$ vanish **identically** at every scale $j$, while $\mathrm{nnz}(\beta) = (k-3)n + 2$ ($10, 34, 98, 258$ for $k = 4, 5, 6, 7$).
     - Every single invariant ($\mathrm{nnz}$, $\|M_k\|_F$, $\|M_k\|_{\ell_1}$, $\ell_1/\ell_2$, nilpotency index) is **100% invariant across all odd $(q, d)$**.

- **Theorem 3.2 (Exact Coifman–Wickerhauser Optimality for $v_2$) `[P]`.** In Monna order, the standard Haar basis is the **exact global Coifman–Wickerhauser Best Basis** for $v_2(q(2i+1)+d)$ (since splitting any $1$-sparse detail node strictly increases Shannon entropy by $p\ln 2$), attaining $E_{\mathrm{Best}} = E_{\mathrm{Haar}} \to 2\ln 2 \approx 1.3863$ ($N_{\mathrm{eff}} = 4.00$). The Walsh–Hadamard leaf basis attains $E_{\mathrm{WHT}} \to 3\ln 2 \approx 2.0794$ ($N_{\mathrm{eff}} = 8.00$), independent of $(q, d)$.

*Proof sketch (Theorem 3.1):* In Monna order, row $x$ of $P_k^{(q,d)}$ with $v = v_2(qx+d) \le m$ is uniform on the single dyadic interval $I_{m-v, s(x)}$. On any non-singular row-cylinder $I_{j,k}$ ($v \le j$ constant), the two halves $x \equiv a \pmod{2^{j+2}}$ and $x \equiv a + 2^{j+1} \pmod{2^{j+2}}$ map onto the exact two halves of a single target interval $I_{j-v, \tilde{s}}$, so $P_k \psi_{j',k'}$ is constant on $I_{j,k}$ for $j' < j-v$ (annihilated by $\psi_{j,k}$), averages to $0$ on each half for $j' > j-v$, and equals $\pm 2^{-(m-j+v)/2}$ on the two halves for $(j',k') = (j-v, \tilde{s})$, giving $\langle \psi_{j,k}, P_k \psi_{j-v, \tilde{s}}\rangle = \pm 2^{-v/2}$. On the unique singular cylinder $I_{j, k^*(j)}$, both halves map uniformly over all $n$ odd residues, annihilating every $\psi_{j',k'}$. Counting $2^{j-v}$ rows of valuation $v$ at scale $j$ gives $\mathrm{nnz}(M_k) = 1 + \sum_{j=0}^{m-1}(2^j - 1) = n - m$ and $\|M_k\|_F^2 = 1 + \sum_{j=1}^{m-1}\sum_{v=1}^j 2^{j-v} 2^{-v} = (n + 2^{-(m-1)})/3$. Because $M_k$ maps scale $j$ strictly downward to $j' \le j-1$, $\alpha_j = G_j A_{j+1} G_j^T \equiv 0$, $\gamma_j = H_j A_{j+1} G_j^T \equiv 0$, and $(M_k - e_0 e_0^T)^m = 0$. $\square$

### Computed BCR & Wavelet-Packet Tables `[C]`

Verification: **Max double-stochastic err $= 0.00\text{e}0$**, **Max Frobenius thm err $= 4.44\text{e-}16$**, **Max nilpotency $\|(M_k - e_0 e_0^T)^m\|_F = 4.46\text{e-}17$**, **Max BCR NS action err $= 4.44\text{e-}16$**, **Max WP Parseval err $= 7.57\text{e-}14$**.

| Map ($k$, $n$) | Order | Std NNZ (Spars%) | $\ell_1/\ell_2$ | $E_{\mathrm{diag}} / E_{\mathrm{down}} / E_{\mathrm{up}}$ | NS NNZ $(\alpha, \beta, \gamma)$ | $\|\alpha\|_F / \|\gamma\|_F$ |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| `3x+1` ($k=4, n=8$) | Int / Monna | $37\,(57.8\%) / 5\,(7.81\%)$ | $5.02 / 2.18$ | $0.88,0.25,0.63 \;/\; 0,1.75,0$ | $(16,16,12) / (0,10,0)$ | $0.94,0.79 / 0,0$ |
| `3x+1` ($k=5, n=16$) | Int / Monna | $167\,(65.2\%) / 12\,(4.69\%)$ | $10.52 / 3.37$ | $1.81,1.00,1.56 \;/\; 0,4.38,0$ | $(60,60,60) / (0,34,0)$ | $1.3,1.2 / 0,0$ |
| `3x+1` ($k=6, n=32$) | Int / Monna | $655\,(64.0\%) / 27\,(2.64\%)$ | $20.59 / 5.02$ | $3.83,2.66,3.20 \;/\; 0,9.69,0$ | $(186,224,192) / (0,98,0)$ | $2.0,1.8 / 0,0$ |
| `3x+1`, `3x-1` ($k=7, n=64$) | Int / Monna | $2283\,(55.7\%) / 58\,(1.42\%)$ | $36.12 / 7.32$ | $7.82,5.99,6.54 \;/\; 0,20.34,0$ | $(562,628,554) / (0,258,0)$ | $2.8,2.6 / 0,0$ |
| `3x+5`, `5x+1`, `7x+1` ($k=7, n=64$) | Int / Monna | $2325$–$2335\,(57\%) / 58\,(1.42\%)$ | $37.5 / 7.32$ | $\sim 7.1,6.4,6.9 \;/\; 0,20.34,0$ | $(\sim 566,652,568) / (0,258,0)$ | $2.7,2.6 / 0,0$ |

**Coifman–Wickerhauser Best Basis ($N = 2^{12} = 4096$, mean-centered unit $\ell^2$):**
- $v_2$ (all 5 maps, Monna): $E_{\mathrm{Dirac}} \approx 7.07 \to E_{\mathrm{Haar}} = E_{\mathrm{Best}} = 1.375$–$1.394$ (**Haar $=$ Best**, $N_{\mathrm{eff}} = 3.96$–$4.03$ vs i.i.d. $N_{\mathrm{eff}} = 1153.72$). In Int order, $E_{\mathrm{Best}} \approx E_{\mathrm{WHT}} = 2.058$–$2.094$ ($N_{\mathrm{eff}} = 7.83$–$8.12$).
- $\sigma_{\mathrm{drop}}$ (`3x+1`): Monna Best Basis compresses $N_{\mathrm{eff}}$ to $46.45$ (Int: $146.74$; i.i.d.: $1132.37$).
- $S_{16}$ (Monna / Int): `3x+1` $N_{\mathrm{eff}} = 941.6 / 962.0$, `3x-1` $987.6 / 981.8$, `3x+5` $1098.2 / 1115.3$, `5x+1` $905.4 / 932.6$, `7x+1` $913.0 / 934.1$, `3x+1` $\sigma_1$ $1131.6 / 1113.0$, i.i.d. $S_{16}$ $1391.3 / 1411.2$. Multi-step orbit signals rapidly approach i.i.d. wavelet-packet incompressibility with **zero separation** between `3x+1` and cycle-bearing/divergent maps.

---

## 4. Pillar 4 — Real-Cycle Stationary Periodic Haar Transform (SWT) Atlas

We enumerate all primitive ($\gcd(x_{\min}, |d|) = 1$) nontrivial ($L \ge 2$) positive odd cycles with $x_{\min} \le 200{,}001$ of `3x+d` for all odd $|d| \le 199$ (plus `5x+1` and `7x+1`), yielding **$254$ cycles of `3x+d`** ($231$ with $L \ge 4$: **$103$ Stratum A** [$x_{\min} < |d|$], **$128$ Stratum B** [$x_{\min} \ge |d|$]), $3$ cycles of `5x+1` ($L = 2, 3$, all Stratum B), and $0$ for `7x+1`.

- **Theorem 4.1 (Algebraic Emptiness of Stratum A for $d < 0$) `[P]`.** Any positive odd cycle of $3x - |d|$ ($d < 0$) satisfies $x_{\min} > |d|$ (if $x_{\min} < |d|$, then $T(x_{\min}) \le (3x_{\min} - |d|)/2 < x_{\min}$, contradiction; $x_{\min} = |d|$ is a trivial $1$-cycle). Hence Stratum A ($d < 0$) is algebraically empty.
- **Theorem 4.2 (Exact Exchangeable Bridge SWT Energy) `[P]`.** On the centered cyclic bridge $\tilde{B}_t$ of any valuation vector $\mathbf{v}$ with increment variance $\sigma_w^2$, the undecimated periodic Haar detail $d_{j,t}(\tilde{B}) = 2^{-(j+1)/2}(\sum_{r=0}^{2^j-1}\tilde{B}_{t+r} - \sum_{r=2^j}^{2^{j+1}-1}\tilde{B}_{t+r})$ ($2^{j+1} \le L$) has exact mean energy under uniform multiset permutations $\mathcal{P}(\mathbf{v})$:
  $$\mathbb{E}_{\mathcal{P}(\mathbf{v})}\!\left[E_j^{\mathrm{SWT}}(\tilde{B})\right] = \frac{L}{L-1}\sigma_w^2\left(\frac{2\cdot 4^j + 1}{6} - \frac{8^j}{2L}\right).$$

**Verification `[C]`:** Across all cyclic shifts of 15 cycles, **Max rotation-invariance error $= 8.88 \times 10^{-16}$**; Theorem 4.2 matches $20{,}000$ permutations on the $L=74$ Stratum B cycle (`3x+125`, $x_{\min}=899$) to relative error $0.0032$. Each of the $231$ cycles ($L \ge 4$) is scored against $400$ matched draws of both multiset permutations $\mathcal{P}(\mathbf{v})$ and exact conditional $\mathrm{Geom}(1/2)$ bridges $\mathcal{G}(L, S)$ (uniform compositions of $S$ into $L$ positive integers).

| Stratum (`3x+d`, $L \ge 4$) | $N$ | $\hat{\alpha}_{\mathrm{Haar}}$ Mean $z$ (Stouffer $Z$) | $\mathrm{CV}(S_{\mathrm{SWT}})$ Mean $z$ ($Z$) | $R_0 = E_0/\sum E_j$ Mean $z$ ($Z$) | $M_{\mathrm{Haar}}$ Mean $z$ ($Z$) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **vs $\mathcal{P}(\mathbf{v})$:** Stratum A ($d>0$) | $103$ | $+0.285\,(+2.89)$ | $-0.252\,(-2.55)$ | $-0.276\,(-2.80)$ | $-0.115\,(-1.17)$ |
| **vs $\mathcal{P}(\mathbf{v})$:** Stratum B ($d>0$) | $46$ | $-0.117\,(-0.80)$ | $+0.140\,(+0.95)$ | $+0.082\,(+0.56)$ | $+0.037\,(+0.25)$ |
| **vs $\mathcal{P}(\mathbf{v})$:** Stratum B ($d<0$) | $82$ | $+0.107\,(+0.97)$ | $-0.010\,(-0.09)$ | $-0.111\,(-1.01)$ | $+0.001\,(+0.01)$ |
| **vs $\mathcal{P}(\mathbf{v})$: ALL Stratum B** | **$128$** | **$+0.026\,(+0.30)$** | **$+0.044\,(+0.49)$** | **$-0.042\,(-0.47)$** | **$+0.014\,(+0.16)$** |
| **vs $\mathcal{G}(L,S)$:** ALL Stratum A | $103$ | $+0.270\,(+2.74)$ | $-0.167\,(-1.70)$ | $-0.266\,(-2.70)$ | $+0.147\,(+1.50)$ |
| **vs $\mathcal{G}(L,S)$: ALL Stratum B** | **$128$** | **$+0.028\,(+0.32)$** | **$+0.064\,(+0.73)$** | **$-0.046\,(-0.52)$** | **$+0.077\,(+0.88)$** |

**Landmark real cycles (`[C]`):**

| Map | $L$ | $S$ | $x_{\min}$ | Strat | $\hat{\alpha}_{\mathrm{Haar}}$ ($z_P / z_G$) | $\mathrm{CV}(S_{\mathrm{SWT}})$ ($z_P / z_G$) | $R_0$ ($z_P / z_G$) | $M_{\mathrm{Haar}}$ ($z_P / z_G$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `3x-1` | $7$ | $11$ | $17$ | B | $0.301\,(-1.07 / -0.39)$ | $0.541\,(+0.85 / +1.84)$ | $0.397\,(+1.09 / +0.34)$ | $0.874\,(+0.00 / +1.43)$ |
| `3x-181` | $43$ | $68$ | $3605$ | B | $0.917\,(+1.04 / +1.09)$ | $0.218\,(-0.32 / -0.59)$ | $0.005\,(-0.82 / -0.83)$ | $0.489\,(-0.26 / -0.49)$ |
| `3x-113` | $44$ | $69$ | $769$ | B | $0.640\,(-0.35 / -0.51)$ | $0.175\,(-1.13 / -1.22)$ | $0.018\,(+0.24 / +0.44)$ | $0.453\,(-0.32 / -0.77)$ |
| `3x+29` | $41$ | $65$ | $3811$ | B | $0.882\,(+0.79 / +0.87)$ | $0.177\,(-1.21 / -1.03)$ | $0.006\,(-0.70 / -0.71)$ | $0.625\,(-0.05 / +0.75)$ |
| `3x+61` | $41$ | $66$ | $235$ | B | $0.976\,(+1.26 / +1.43)$ | $0.170\,(-0.69 / -1.12)$ | $0.004\,(-0.79 / -0.92)$ | $0.303\,(-1.45 / -2.19)$ |
| `3x+125` | $74$ | $118$ | $899$ | B | $0.603\,(-0.90 / -0.98)$ | $0.259\,(+0.51 / +0.33)$ | $0.007\,(+0.54 / +0.62)$ | $0.386\,(-0.48 / -0.84)$ |
| `3x+107` | $53$ | $106$ | $1$ | A | $0.971\,(+1.34 / +1.22)$ | $0.293\,(-0.71 / +0.04)$ | $0.004\,(-0.96 / -0.84)$ | $0.699\,(+0.00 / +2.18)$ |
| `3x+143` | $80$ | $140$ | $7$ | A | $0.890\,(+0.72 / +0.75)$ | $0.133\,(-1.54 / -1.38)$ | $0.002\,(-0.66 / -0.64)$ | $0.459\,(-0.21 / +0.13)$ |
| `3x+197` | $69$ | $141$ | $5$ | A | $0.672\,(-0.31 / -0.39)$ | $0.240\,(+0.16 / +0.18)$ | $0.005\,(-0.01 / +0.04)$ | $0.467\,(-0.22 / -0.08)$ |

*Short-cycle census (`5x+1`, `7x+1`, $L \ge 2$):* `5x+1` yields $3$ primitive Stratum B cycles—$(L=2, S=5, x_{\min}=1, \mathbf{v}=[1,4])$, $(L=3, S=7, x_{\min}=13, \mathbf{v}=[1,1,5])$, and $(L=3, S=7, x_{\min}=17, \mathbf{v}=[1,3,3])$; `7x+1` yields $0$ nontrivial cycles with $x_{\min} \le 200{,}001$.

*Proof sketch (Theorem 4.2):* Expanding $d_{j,t}(\tilde{B}) = -2^{-(j+1)/2}\sum_{s=0}^{2^{j+1}-2} c_s w_{(t+s)\bmod L}$ with triangular kernel $c_s = \min(s+1, 2^{j+1}-1-s)$ ($2^{j+1} \le L$, so all indices are distinct mod $L$), we have $\sum c_s = 4^j$ and $\sum c_s^2 = 2^j(2\cdot 4^j + 1)/3$. Under uniform permutations $\mathcal{P}(\mathbf{v})$, $\mathbb{E}[w_a^2] = \sigma_w^2$ and $\mathbb{E}[w_a w_b] = -\sigma_w^2/(L-1)$ ($a \ne b$), yielding $\mathbb{E}[E_j^{\mathrm{SWT}}] = \frac{L}{L-1}\sigma_w^2(\sum c_s^2 - (\sum c_s)^2/L)/2^{j+1} = \frac{L}{L-1}\sigma_w^2\left(\frac{2\cdot 4^j+1}{6} - \frac{8^j}{2L}\right)$. $\square$

---

## 5. Refuted Hypotheses & Unified Structural Barrier

- **`[R1]` (Monna Haar / Besov / BMO / BCR Obstruction):** *Refuted by Theorems 1.1, 1.2, 2.1, 3.1, 3.2.* Although Monna-ordered Haar wavelets achieve dramatic compression of $2$-adic Collatz operators ($1$-sparse $v_2$, bounded $\mathrm{BMO}_d = \sqrt{2}$, $N_{\mathrm{eff}} = 4$, strictly lower-triangular nilpotent BCR form with $\mathrm{nnz} = n - (k-1)$ and $\alpha_j \equiv \gamma_j \equiv 0$), **every single one of these invariants is algebraically identical across all odd $(q, d)$**. They cannot distinguish cycle-free `3x+1` from cycle-bearing `3x-1`/`3x+5` or divergent `5x+1`/`7x+1`.
- **`[R2]` (Euclidean Littlewood–Paley / Haar Paraproduct / Wavelet-Packet Obstruction on Multi-Step Dynamics):** *Refuted by Pillars 2–3 `[C]`.* Archimedean carry propagation mixes dyadic scales into near-white-noise dynamics ($S_{16}, \sigma_1$): Littlewood–Paley $L^p$ norms, $\mathrm{BMO}_d$, John–Nirenberg tails, Haar paraproducts, and Coifman–Wickerhauser effective dimensions ($N_{\mathrm{eff}} \approx 905$–$1132$ on $N=4096$) show no structural anomaly isolating `3x+1` from `3x+5`, `5x+1`, `7x+1`, or i.i.d. $\mathrm{Geom}(1/2)$.
- **`[R3]` (Multiscale Stationary Haar Cycle Obstruction):** *Refuted by Pillar 4 `[C]`.* The mild low-frequency smoothness signal ($|Z| \approx 2.8$) resides exclusively in Stratum A ($x_{\min} < d$, where the additive term $+d$ dominates at small $x$). In **Stratum B** ($x_{\min} \ge |d|$, the sole stratum containing any hypothetical nontrivial `3x+1` cycle), all four rotation-invariant SWT statistics collapse to pure null ($|Z| \le 0.49$ vs $\mathcal{P}(\mathbf{v})$, $|Z| \le 0.88$ vs $\mathcal{G}(L, S)$).

---

## Verdict

**CLOSED — NEGATIVE BARRIER (Elimination Filter Test 412: KILLED).**
Continent `C385` (Haar wavelets, Besov spaces, dyadic Littlewood–Paley / BMO / paraproducts, BCR 2D operator compression, Coifman–Wickerhauser wavelet packets, and Stationary Periodic Haar Transforms) yields crisp exact closed-form $2$-adic harmonic-analysis theorems (`[P]` Theorems 1.1, 1.2, 2.1, 3.1, 3.2, 4.1, 4.2), but **no global obstruction** to nontrivial `3x+1` cycles or divergent orbits. The barrier is structural and twofold: (i) in the $2$-adic (Monna) filtration, Haar MRA is an exact ultrametric universality machine whose norms, sparsity, and nilpotent BCR collapse are completely blind to $(q, d)$; (ii) in the Euclidean filtration and on Stratum B real cycles, multi-scale Haar invariants collapse to random-bridge / white-noise null ($|Z| < 0.9$). Do not invest Lean formalization effort in Haar/MRA obstructions.

## Reproducibility

Self-contained C11 implementation (compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, zero external dependencies) covering all four pillars (`pillar1_fht_besov.c`, `pillar2_lp_bmo_para.c`, `pillar3_bcr_bestbasis.c`, `pillar4_cycle_swt.c`) orchestrated by a single replay script (`replay.sh`) enforcing `ulimit -v 240000` and `timeout 12s` per binary. Full end-to-end compile + execution passes all machine-precision verification assertions (`Parseval = 0`, `IFHT err = 1.78e-15`, `BMO tree-var err = 4.44e-16`, `Bony err = 5.68e-16`, `BCR NS action err = 4.44e-16`, `SWT rotation err = 8.88e-16`) in **580 ms** with exit code `0`.

---

# Part II — Continent 386 (Elimination Filter Test 413): Two-Sided Matching Theory, Gale–Shapley Deferred Acceptance, Rotation Lattices & Top Trading Cycles

# Wave 180A-B — Continent C386 (Test 413): Two-Sided Matching Theory, Gale–Shapley Deferred Acceptance, Rotation Lattices & Top Trading Cycles

**Target:** Odd-accelerated Syracuse dynamics $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ across `3x+1`, generalized `qx+d` families (`3x-1`, `3x+5`, `5x+1`, `7x+1`), and the full primitive real-cycle atlas ($3x+d$ for odd $|d| \le 199$, $L \ge 6$, plus `5x+1` and `7x+1`).
**Epistemic Tags:** `[P]` proved theorem, `[C]` exact computation, `[R]` refuted hypothesis, `[H]` heuristic.
**Executive Result:** **FAST-KILL NEGATIVE BARRIER CONFIRMED (0 LOC LEAN).** Across four orthogonal matching-market and stability-lattice instruments—Gale–Shapley Deferred Acceptance with exact Irving–Leather rotation posets and Birkhoff stable-matching counts, Gale's Top Trading Cycles with Roth's Rural Hospitals invariance, Irving's Two-Phase Stable Roommates with certified self-dual odd-rotation witnesses, and a strictly rotation-invariant real-cycle matching atlas against exact matched random bridges—we prove **five exact algebraic & barrier theorems `[P]`** and establish quantitatively (`[C]`) that no bipartite or non-bipartite matching-market invariant can globally obstruct nontrivial `3x+1` cycles or divergent orbits.

---

## 1. Proved Structural & Barrier Theorems `[P]`

- **Theorem 1 (`2-Adic & Prime-Modular d-Scaling Isomorphism Barrier`) `[P]`:**
  For every odd $q \ge 1$, odd $d$, and $k \ge 2$, the exact $2$-adic Syracuse Markov kernel $P_k^{(q,d)}$ on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ ($n = 2^{k-1}$) is **doubly stochastic** (uniform stationary measure $\pi(u) = 2^{-(k-1)}$) and **strictly isomorphic across all odd $d$** via $\phi_d(u) = du \bmod 2^k$: $P_k^{(q,d)}(\phi_d(u), \phi_d(w)) = P_k^{(q,1)}(u, w)$. Likewise, for every odd prime $p \nmid d$, the geometric modular Syracuse kernel $Q_p^{(q,d)}$ on $\mathbb{Z}/p\mathbb{Z}$ ($v \sim \mathrm{Geom}(1/2)$, $w \equiv (qu+d)2^{-v} \pmod p$) satisfies $Q_p^{(q,d)}(du, dw) = Q_p^{(q,1)}(u, w)$.
  *Proof:* For $v = v_2(qu+1) < k$, $q(du)+d = d(qu+1)$ has identical valuation $v$ and residue $d(qu+1)/2^v \pmod{2^{k-v}}$. For fixed $w \in (\mathbb{Z}/2^k\mathbb{Z})^\times$ and each $1 \le v < k$, $qu+d \equiv 2^v w \pmod{2^k}$ has a unique odd solution $u$ contributing $2^{-v}$, while the unique $u^* \equiv -dq^{-1} \pmod{2^k}$ contributes $2^{-(k-1)}$ uniformly; column sums equal $(1 - 2^{-(k-1)}) + 2^{-(k-1)} = 1$. The identical $u \mapsto du$ conjugacy holds mod $p$ for $p \nmid d$. $\blacksquare$
  *Barrier Consequence:* Because `3x-1` and `3x+5` possess nontrivial positive cycles, **no matching-market invariant derived solely from $P_k^{(q,d)}$ or $Q_p^{(q,d)}$ ($p \nmid d$) can distinguish `3x+1` from cycle-bearing `3x+d` maps.**

- **Theorem 2 (`Universal Markov Reversal Alignment & Stability-Lattice Collapse`) `[P]`:**
  Let $P$ be any finite irreducible Markov chain (not necessarily reversible or doubly stochastic) with stationary distribution $\pi$, Kemeny–Snell fundamental matrix $Z = (I - P + \mathbf{1}\pi^\top)^{-1}$, and time-reversal $\tilde{P} = D_\pi^{-1} P^\top D_\pi$. Then the positive-step forward and backward mean first-passage times share the exact common cardinal potential
  $$\Phi(u, w) := \tau_P^+(u \to w) + \frac{Z_{uu}}{\pi_u} = \tau_{\tilde{P}}^+(w \to u) + \frac{Z_{ww}}{\pi_w} = \frac{Z_{uu}}{\pi_u} + \frac{Z_{ww}}{\pi_w} - \frac{Z_{uw}}{\pi_w} + \frac{\delta_{uw}}{\pi_u}.$$
  Consequently, any two-sided market where proposers rank by ascending $\tau_P^+(u \to w)$ and receivers rank by ascending $\tau_{\tilde{P}}^+(w \to u)$ is cardinally aligned under $\Phi(u,w)$; whenever $\Phi$ has distinct values (or symmetric tie-breaking), its Conway–Knuth lattice collapses unconditionally to a **unique stable matching** ($|\mathcal{S}| = 1$, $|\Pi| = 0$, $\Delta_{\mathrm{pol}} = 0$).
  *Proof:* Since $D_\pi^{-1}(\mathbf{1}\pi^\top)^\top D_\pi = \mathbf{1}\pi^\top$, inverting $I - \tilde{P} + \mathbf{1}\pi^\top = D_\pi^{-1}(I - P + \mathbf{1}\pi^\top)^\top D_\pi$ gives $\tilde{Z}_{wu} = (\pi_u/\pi_w) Z_{uw}$. Substituting into $\tau_{\tilde{P}}^+(w \to u) = (\tilde{Z}_{uu} - \tilde{Z}_{wu} + \delta_{wu})/\pi_u$ yields $\Phi(u,w) - Z_{ww}/\pi_w$, while $\tau_P^+(u \to w) = (Z_{ww} - Z_{uw} + \delta_{uw})/\pi_w = \Phi(u,w) - Z_{uu}/\pi_u$. Row/column-constant shifts preserve ordinal preferences, so the global minimizer $(u^*, w^*)$ of $\Phi$ is a mutual first choice; induction fixes all $n$ pairs uniquely. $\blacksquare$

- **Theorem 3 (`Affine Bijection/Involution Dichotomy & Affine-TTC Cycle-Spectrum Theorem`) `[P]`:**
  On $\mathbb{Z}/p\mathbb{Z}$ ($p \nmid 2q$), the $v=1$ Syracuse map $s_1(u) = (qu+d)2^{-1} \bmod p$ is a bijection with inverse $b_1(w) = (2w-d)q^{-1} \bmod p$.
  1. Under forward-vs-backward geometric Lee-distance preferences (weight $2^{-v}$ dominates the tail $\sum_{v \ge 2} 2^{-v} = 1/2$), every $(u, s_1(u))$ is a mutual first choice $\implies |\mathcal{S}| = 1$, $\overline{r}_M = \overline{r}_W = 1.00$.
  2. Under forward-vs-forward conflict preferences (both sides use $s_1$), the lattice collapses to $|\mathcal{S}| = 1$ iff $s_1$ is an involution ($p \mid (q+2)$, e.g. `5x+1` mod $7$ where $s_1(u) = -u+4$) or degenerate ($p \mid q$, `7x+1` mod $7$); otherwise $\mu_M = s_1 \neq s_1^{-1} = \mu_W$ induces maximal linear polarization $\Delta_{\mathrm{pol}} \approx (p-1)/2$ and super-Pittel lattice blowup.
  3. Under self-endowment $e(u) = u$, Gale's TTC clears in $R_{\mathrm{TTC}} = 1$ round with exact cycle-length spectrum $\{1\} \cup \{m^{(p-1)/m}\}$ where $m = \mathrm{ord}_p(q \cdot 2^{-1})$ (for $p \nmid (q-2)$), completely independent of $d$. $\blacksquare$

- **Theorem 4 (`All-k Collatz {1,3,5} Odd-Rotation Non-Existence — Local Basin Artifact`) `[P]`:**
  For **every $k \ge 4$** ($2n = 2^{k-1} \ge 8$), the `3x+1` Archimedean carry-affinity Stable Roommates market on $\{1, 3, \dots, 2^k - 1\}$ (ranking $w \neq u$ by ascending $|T_{3,1}(u) - w|$, tie-break $(w-u)\bmod 2^k$) admits **zero stable matchings**, obstructed universally by the self-dual $3$-rotation $\{1, 3, 5\}$ sealed by $\{7, 9, 11\}$.
  *Proof:* Since $T(1)=1$ and $T(5)=1$, $1$ ranks $3 \succ_1 5 \succ_1 (\ge 7)$ and $5$ ranks $1 \succ_5 3 \succ_5 (\ge 7)$. If $\mu(1) \ge 7$, $(1,5)$ blocks; if $\mu(1)=3$, $\mu(5) \ge 7$ and $(3,5)$ blocks ($T(3)=5$ makes $5$ first for $3$). Hence $\mu(1)=5$. Against $(1,3)$, $3$ requires a partner $\succ_3 1$; since $T(3)=5$ and $|5-1|=4$, only $7$ ($|5-7|=2$) and $9$ ($|5-9|=4$, tie-break $6 < 2^k-2$) qualify. If $\mu(3)=7$, $(7,9)$ blocks ($T(7)=11 \Rightarrow 9 \succ_7 3$; $T(9)=7 \Rightarrow 7$ is $9$'s #1). If $\mu(3)=9$, stability against $(7,9)$ forces $\mu(7)=11$ (the unique choice $\succ_7 9$), whereupon $(9,11)$ blocks ($11 \succ_9 3$ and $T(11)=17 \Rightarrow 9 \succ_{11} 7$). $\blacksquare$
  *Epistemic Diagnosis:* Because this proof inspects only $u \in \{1, 3, 5, 7, 9, 11\}$, it is purely a local artifact of the trivial $1 \to 1$ basin and cannot constrain orbits above $11$.

- **Theorem 5 (`Real-Cycle Triple-Collapse & Universal Realizability Barrier`) `[P]`:**
  For any cyclic valuation vector $\mathbf{v} \in \mathbb{Z}_{\ge 1}^L$ with exact integer centered bridge $Z_j = L^2 \tilde{B}_j$:
  1. *Additive-Separability Collapse:* Any utility $U_M(i,j) = a(i) + b(j)$ (including pure excursion drop $\tilde{B}_j - \tilde{B}_i$) with injective $b$ forms a master list $\implies |\mathcal{S}| = 1, |\Pi| = 0, \Delta_{\mathrm{pol}} = 0$.
  2. *Antisymmetric Zero-Diagonal Collapse:* Any utilities $U_M(i,j) = (Z_i - Z_j)\alpha(i,j)$ and $U_W(j,i) = (Z_j - Z_i)\beta(j,i)$ with $\alpha, \beta > 0$ inductively lock the diagonal $\mu(i) = i$ (starting from $\arg\min Z_j$) as the unique stable matching ($|\mathcal{S}| = 1, |\Pi| = 0$).
  3. *Universal Realizability Barrier:* Every $\mathbf{v} \in \mathbb{Z}_{\ge 1}^L$ with $2^S > 3^L$ is realized as an exact primitive positive cycle of $T_{3,d}$ for $d = (2^S - 3^L)/\gcd(2^S - 3^L, \mathcal{C}(\mathbf{v}))$. Because every rotation-invariant cycle matching invariant depends solely on $\mathbf{v}$, **no cycle-level matching lattice, TTC, or Irving odd-rotation obstruction can forbid `3x+1` cycles without simultaneously forbidding realized primitive `3x+d` cycles with identical $\mathbf{v}$.** $\blacksquare$

---

## 2. Instrument 1: Gale–Shapley DA, Polarization & Conway–Knuth Rotation Lattices `[C]`

**Verification:** Our exact Irving–Leather rotation poset extractor, Picard min-cut Egalitarian solver, component-wise Sex-Equal DP, and Birkhoff downset counter matched exact brute-force backtracking on **500 / 500** random markets ($n \in \{4, 6, 8\}$; 0 blocking pairs on every output). Both $2$-adic ($k = 3\dots 6$, $d \in \{-1,5,-5,7\}$) and odd-prime ($p \in \{7\dots 23\}$, $d \in \{-1,5,-5\}$) $d$-scaling isomorphisms verified to **exact `0.000e+00`** error.

**Exact Collapse Confirmations (`[C]`):**
- **1(a-i) Pure $2$-Adic Hitting-Time ($M$: $\tau_k^+$, $W$: $\tau_k^{\leftarrow,+}$):** **20 / 20** instances ($k=3..6 \times 5$ maps) give exact $|\mathcal{S}| = 1, |\Pi| = 0, \Delta_{\mathrm{pol}} = 0$ (Theorem 2). `3x+1`, `3x-1`, `3x+5` are strictly identical at every $k$: at $k=3$ all five maps coincide ($\overline{r}_M = \overline{r}_W = 1.50$, $\mathrm{Egal}=12$); at $k=4, 5, 6$, `3x+d` gives $(\overline{r}_M, \overline{r}_W, \mathrm{Egal}, \mathrm{SexEq}) = (2.75, 2.00, 38, 6)$, $(3.88, 3.25, 114, 10)$, and $(5.66, 4.06, 311, 51)$, separating from `5x+1` $(5.69, 3.69, 300, 64)$ and `7x+1` $(5.56, 3.84, 301, 55)$ for $k \ge 4$.
- **1(b-i) Pure $Q_p$ Hitting-Time & 1(b-ii) Forward/Backward Lee-Distance on $\mathbb{Z}/p\mathbb{Z}$:** **30 / 30** instances each collapse to exact $|\mathcal{S}| = 1, |\Pi| = 0, \Delta_{\mathrm{pol}} = 0$ (Theorems 2 & 3; in 1(b-ii), $\overline{r}_M = \overline{r}_W = 1.00$ for all $p \nmid q$, and $4.00/1.00$ at $p=7, q=7$).

**Non-Collapsed Collatz Markets vs Pittel's Uniform Random Market ($M=400$ trials per $n$):**

| Market / Size | Map | $\overline{r}_M(\mu_M)$ | $\overline{r}_W(\mu_M)$ | $\Delta_{\mathrm{pol}}$ | $|\Pi|$ | $|\mathcal{S}|$ | $\ln|\mathcal{S}|$ | Egal | SexEq |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2-Adic Carry $k=4$ ($n=8$) | `3x+1` / `3x-1` / `5x+1` | 2.62 / 3.25 / 2.62 | 2.88 / 2.75 / 3.50 | 0.00 / 0.00 / 0.38 | 0 / 0 / 1 | 1 / 1 / 2 | 0.00 / 0.00 / 0.69 | 44 / 48 / 46 | 2 / 4 / 2 |
| 2-Adic Carry $k=5$ ($n=16$) | `3x+1` / `3x-1` / `3x+5` | 3.56 / 2.50 / 5.06 | 4.62 / 5.44 / 3.56 | 1.00 / 0.31 / 0.00 | 1 / 2 / 0 | 2 / 4 / 1 | 0.69 / 1.39 / 0.00 | 131 / 108 / 138 | 15 / 18 / 24 |
| 2-Adic Carry $k=6$ ($n=32$) | `3x+1` / `3x-1` / `5x+1` | 5.78 / 6.03 / 5.12 | 7.66 / 6.34 / 12.75 | 0.00 / 0.00 / 0.09 | 0 / 0 / 1 | 1 / 1 / 2 | 0.00 / 0.00 / 0.69 | 430 / 396 / 551 | 60 / 10 / 217 |
| Pittel Random ($n=8 / 16 / 32$) | Uniform ($M=400$) | 2.17 / 2.89 / 3.60 | 3.19 / 5.15 / 8.38 | 1.04 / 2.14 / 4.82 | 1.40 / 3.10 / 6.93 | 2.52 / 4.78 / 11.39 | 0.79 / 1.38 / 2.26 | — | — |
| Prime Conflict $p=7$ | `3x+1` / `5x+1` / `7x+1` | 1.00 / 1.00 / 4.00 | 3.71 / 1.00 / 4.00 | 2.71 / **0.00** / **0.00** | 2 / **0** / **0** | 3 / **1** / **1** | 1.10 / 0.00 / 0.00 | 26 / 14 / 56 | 0 / 0 / 0 |
| Prime Conflict $p=13$ | `3x+1` / `3x+5` / `5x+1` | 1.00 / 1.00 / 1.00 | 6.54 / 6.62 / 7.23 | 5.54 / 5.62 / 6.23 | 8 / 8 / 12 | 19 / 25 / 69 | 2.94 / 3.22 / 4.23 | 52 / 58 / 62 | 0 / 0 / 0 |
| Prime Conflict $p=17$ | `3x+1` / `3x-1` / `5x+1` | 1.00 / 1.00 / 1.00 | 9.12 / 9.12 / 8.29 | 8.12 / 8.12 / 7.29 | 13 / 12 / 16 | 72 / 37 / 56 | 4.28 / 3.61 / 4.03 | 99 / 108 / 108 | 13 / 0 / 0 |
| Prime Conflict $p=19$ | `3x+1` / `3x-1` / `3x+5` | 1.00 / 1.00 / 1.00 | 8.74 / 8.68 / 9.16 | 7.74 / 7.68 / 8.16 | 14 / 14 / 18 | 68 / 68 / 249 | 4.22 / 4.22 / 5.52 | 108 / 108 / 117 | 0 / 0 / 0 |
| Prime Conflict $p=23$ | `3x+1` / `3x-1` / `3x+5` | 1.00 / 1.00 / 1.00 | 11.48 / 11.52 / 12.70 | 10.48 / 10.52 / 11.70 | 22 / 22 / 28 | **586** / **586** / 347 | 6.37 / 6.37 / 5.85 | 141 / 143 / 183 | 0 / 0 / 0 |
| Prime Conflict $p=23$ | `5x+1` / `7x+1` | 1.00 / 1.00 | 12.35 / 11.83 | 11.35 / 10.83 | 20 / 24 | 241 / 301 | 5.49 / 5.71 | 162 / 166 | 0 / 0 |
| Pittel Random ($n=23$) | Uniform ($M=400$) | 3.29 ($\ln n=3.14$) | 6.55 ($n/\ln n=7.34$) | 3.29 | 4.77 | 7.51 ($e^{-1}n\ln n=26.5$) | 1.84 | — | — |

**Key Contrast `[C]`:** Breaking Markov alignment with Archimedean carry-cost (1a-ii) leaves $2$-adic Collatz markets strongly hyper-aligned ($|\mathcal{S}| \le 4$ vs random $11.39$ at $n=32$), whereas breaking affine inversion via Forward-vs-Forward conflict on $\mathbb{Z}/p\mathbb{Z}$ (1b-iii) triggers a **78$\times$ super-Pittel lattice blowup** ($|\mathcal{S}| = 586$ vs $7.51$ at $p=23$) and $3.2\times$ polarization ($\Delta_{\mathrm{pol}} = 10.48$ vs $3.29$), collapsing only at the exact involution prime $p \mid (q+2)$ (`5x+1` mod $7$) and $p \mid q$ (`7x+1` mod $7$).

---

## 3. Instrument 2: Gale's Top Trading Cycles (TTC) & Roth's Rural Hospitals Invariance `[C]`

### 3.1 2-Adic & Odd-Prime TTC Core Allocation vs Deferred Acceptance ($e(u) = u$)

| Market / Size | Map | $R_{\mathrm{TTC}}$ | Cycles | Mean Len | $\overline{r}_{\mathrm{TTC}}$ | $\Delta W_{\mathrm{core}}$ | TTC Block Pairs | DA Improv. Agents ($\Delta r$) | Cycle-Length Spectrum |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| 2-Adic $k=5$ ($n=16$) | `3x+1` / `3x-1` / `3x+5` | 5 / 5 / 5 | 7 / 7 / 7 | 2.29 | 2.88 / 3.19 / 3.06 | 5.44 / 5.12 / 5.25 | 8 / 15 / 12 | 2 (0.19) / 0 / 3 (1.38) | `[4,4,3,2,1,1,1]` (`3x+1`) |
| 2-Adic $k=6$ ($n=32$) | `3x+1` | 7 | 12 | 2.67 | 4.50 | 11.34 | 28 | 4 (1.375) | `[6,5,4,4,3,2,2,2,1,1,1,1]` |
| 2-Adic $k=6$ ($n=32$) | `3x-1` / `3x+5` | 8 / 8 | 10 / 12 | 3.20 / 2.67 | 3.88 / 4.56 | 11.97 / 11.28 | 36 / 27 | 7 (0.750) / 6 (0.531) | `[7,6,6,3,3,2,2,1,1,1]` (`3x-1`) |
| 2-Adic $k=6$ ($n=32$) | `5x+1` / `7x+1` | 8 / 7 | 12 / 12 | 2.67 / 2.67 | 4.16 / 4.31 | 11.69 / 11.53 | **61** / **61** | 2 (0.125) / 4 (0.500) | `[5,5,4,3,3,3,3,2,1,1,1,1]` |
| Random ($n=16 / 32$) | Uniform ($M=500$) | 5.30 / 7.85 | 7.49 / 11.34 | 2.23 / 2.91 | 2.61 / 3.19 | — | 12.7 / 34.6 | 3.35 (0.57) / 9.39 (1.07) | — |
| Prime Lee $p=13, 19, 23$ | `3x+1`, `3x-1`, `3x+5` | **1** | 4, 7, 3 | 3.25, 2.71, 7.67 | **1.00** | max | **0** | **0** (0.000) | `[4,4,4,1]`, `[3^6,1]`, `[11,11,1]` |
| Prime Lee $p=7, 13, 23$ | `5x+1` | **1** | 4, 5, 2 | 1.75, 2.60, 11.5 | **1.00** | max | **0** | **0** (0.000) | `[2,2,2,1]`, `[3^4,1]`, `[22,1]` |

- **Efficiency-vs-Stability Gap `[C]`:** On $2$-adic markets at $n=32$, `3x+1`, `3x-1`, and `3x+5` track random TTC round and cycle counts closely ($R_{\mathrm{TTC}} \in \{7,8\}$ vs $7.85$; $10$–$12$ cycles vs $11.34$), while `5x+1` and `7x+1` double the TTC blocking-pair count ($61$ vs $28$ for `3x+1`, random $34.6$) due to larger Archimedean carry dispersion. On all 29 non-degenerate odd-prime Lee markets, TTC matches Theorem 3 identically ($R_{\mathrm{TTC}}=1$, zero stability-efficiency conflict, $d$-invariant cycle spectra governed purely by $\mathrm{ord}_p(q \cdot 2^{-1})$).

### 3.2 Unbalanced Collatz Hospital–Residents & Roth's Rural Hospitals Theorem

For $k \in \{4, 5, 6\}$ ($N_R = 2^k$ odd residents, $N_H = 2^{k-1}$ odd hospitals, capacities $c_h = \max(1, \mathrm{deg}^-(h))$, incomplete acceptability lists $K_r = N_H/2, K_h = 5N_R/8$), we verified **30 / 30 `EXACT_PASS`** (0 blocking pairs on both $\mu_R$ and $\mu_H$):
- **Carry-aligned hospitals (15/15):** `RurH` $= 4..6$ ($k=4$), $7..11$ ($k=5$), $13..20$ ($k=6$); `UnmR` $= 4..6$, $8..12$, $16..24$; exact invariance holds identically.
- **Non-aligned cyclic-offset hospitals where $\mu_R \neq \mu_H$ (15/15):** At $k=5$, `3x+5` (`RurH=1, UnmR=1, Diff=3`), `5x+1` (`RurH=1, UnmR=1, Diff=6`), and `7x+1` (`RurH=1, UnmR=1, Diff=3`) simultaneously have under-subscribed hospitals, unmatched residents, and multiple distinct stable matchings; at $k=6$, up to `Diff = 26` residents switch hospitals between $\mu_R$ and $\mu_H$ (`3x+1: 7`, `3x-1: 22`, `3x+5: 18`, `5x+1: 16`, `7x+1: 26`). In every case, hospital fill counts, rural-hospital resident sets, and unmatched resident sets remain **100% invariant**.

---

## 4. Instrument 3: Stable Roommates (Irving 1985) & Odd-Rotation Obstructions `[C]`

**Verification:** Irving Phase 1+2 matched exact brute-force backtracking on **5,000 / 5,000** random roommate markets ($2n \in \{4,6,8\}$; 288 unsolvable; **41 / 41** Phase-2 failures certified as self-dual odd rotations; 0 blocking pairs on all solvable runs). Symmetric commute-time $2$-adic roommates verified **20 / 20 (100%) solvable** (confirming Chung 2000).

| Market Family | `3x+1` | `3x-1` | `3x+5` | `5x+1` | `7x+1` | Random Baseline ($M=1000$) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **2-Adic Pure $\tau_k^+$ ($k=4..7$)** | **0/4** (P1: 25,71,176,332) | **0/4** (identical) | **0/4** (identical) | **0/4** (all P1) | **0/4** (all P1) | $91.9\% \to 69.8\%$ |
| **2-Adic Carry ($k=4..7$)** | **0/4** (all P2, `OddL=3`, `[1,3,5]`) | **4/4** solvable | 3/4 (fail $k=4$, `OddL=3`) | 3/4 (fail $k=7$, `OddL=3`) | **4/4** solvable | $91.9\% \to 69.8\%$ |
| **Prime Lee ($\mathbb{F}_p^\times$, 11 $p$)** | **8/11** (72.7%, P1/2n=2.58) | **8/11** (72.7%, P1/2n=2.46) | 7/11 (63.6%, P1/2n=2.65) | 7/11 (63.6%, P1/2n=2.13) | 9/11 (81.8%, P1/2n=2.63) | $94.2\% (6) \to 75.4\% (42)$ |
| **Prime Pure $Q_p$ (11 $p$)** | **0/11** (P1/2n=2.39) | **0/11** (identical) | **0/11** (identical) | 1/11 ($p=7$) | 1/11 ($p=19$) | $94.2\% (6) \to 75.4\% (42)$ |

**Per-Prime Lee-Distance Solvability & Certified Self-Dual Odd-Rotation Lengths (`1` = solvable, `0(r)` = certified Phase-2 self-dual odd rotation of length $r$):**

| Prime $p$ ($2n$) | `3x+1` | `3x-1` | `3x+5` | `5x+1` | `7x+1` |
| :--- | :---: | :---: | :---: | :---: | :---: |
| 7 (6) / 11 (10) / 13 (12) | 1 / 1 / 1 | 1 / 1 / 1 | 1 / 1 / 1 | 1 / `0(3)` / 1 | 1 / `0(3)` / 1 |
| 17 (16) / 19 (18) / 23 (22) | `0(3)` / `0(3)` / 1 | `0(3)` / `0(3)` / 1 | 1 / `0(5)` / 1 | 1 / 1 / 1 | 1 / 1 / 1 |
| 29 (28) / 31 (30) / 37 (36) | 1 / 1 / 1 | 1 / 1 / 1 | 1 / 1 / `0(5)` | `0(3)` / 1 / `0(3)` | 1 / 1 / `0(3)` |
| 41 (40) / 43 (42) | `0(11)` / 1 | `0(11)` / 1 | `0(3)` / `0(3)` | `0(3)` / 1 | 1 / 1 |

- **Certified Obstructions & Refutation `[R]`:** Explicit self-dual odd rotations certify every failure: e.g. `3x+1` fails at $p=17$ (`[3,5,8]`, len 3), $p=19$ (`[3,5,8]`, len 3), and $p=41$ (len 11), and `3x-1` fails at the **exact same three primes** ($17, 19, 41$) with identical odd-rotation lengths (`3, 3, 11`) by Lee negation symmetry. Meanwhile, `3x+1`'s universal $k \ge 4$ unsolvability in $2$-adic Carry roommates (`0/4` vs `4/4` for `3x-1`) is fully explained by Theorem 4 as a finite `{1,3,5,7,9,11}` trivial-basin artifact, and Pure $\tau_k^+$ / $Q_p$ fail nearly everywhere (`73/75`) identically across `3x+1`, `3x-1`, and `3x+5`.

---

## 5. Instrument 4: Exact Real-Cycle Matching-Lattice, TTC & Roommates Atlas `[C]`

**Atlas Enumeration ($x \le 500{,}001$):** Exact discovery yields **$N = 195$** primitive positive cycles of $3x+d$ (odd $|d| \le 199$, $L \ge 6$): **Stratum A ($x_{\min} < |d|$): $86$** ($67$ even-$L$), **Stratum B ($x_{\min} \ge |d|$): $109$** ($48$ even-$L$), $\max L = 80$. For `5x+1` and `7x+1`, all primitive positive cycles discovered have $L \le 3$: `5x+1` yields $x_{\min}=1$ ($L=2$, $\mathbf{v}=[1,4]$), $x_{\min}=13$ ($L=3$, $[1,1,5]$), and $x_{\min}=17$ ($L=3$, $[1,3,3]$); `7x+1` yields only $x_{\min}=1$ ($L=1$, $[3]$).

**Exact Verification & Theorem 5 Confirmation:**
- **Pure Excursion-Drop ($\tilde{B}_j - \tilde{B}_i$):** `119/119` distinct-$Z$ cycles and `76/76` tied-$Z$ cycles collapse to exact $|\mathcal{S}| = 1, |\Pi| = 0$.
- **Antisymmetric Zero-Diagonal Slope:** `195/195` cycles collapse to exact $|\mathcal{S}| = 1, |\Pi| = 0$.
- **Symmetric Proximity Even-$L$ Roommates (`|Z_i - Z_j|` + cyclic tie-break):** `92/115` (`80.0%`) solvable; all $23$ obstructions stem from asymmetric cyclic tie-breaking on tied-$Z$ distances.
- **Non-Collapsed Strictly Rotation-Invariant Market:** Shifted Traveling-Horizon Bridge Market $U_M(i,j) = 2Z_j - L^2((j-i-1)\bmod L)$, $U_W(j,i) = 2Z_i - L^2((i-j-1)\bmod L)$ (exact `int64_t`), self-endowment TTC, and even-$L$ directed slope roommates. **Exact rotation invariance verified on `1,127 / 1,127` cyclic shift checks with exact `0` integer difference**; exact Birkhoff $|\mathcal{S}|$ computed on **195 / 195** cycles vs **$B = 200$** matched uniform $\mathrm{Geom}(1/2)$ bridges $\mathcal{G}(L, S)$ and **$B = 200$** multiset permutations $\mathcal{P}(\mathbf{v})$ per cycle (`78,195` total bipartite lattices).

| Stratum | $N$ ($N_{\mathrm{ev}}$) | $\overline{r}_M$ | $\Delta_{\mathrm{pol}}$ | $|\Pi|/L$ | $\ln|\mathcal{S}|$ | $\mathrm{TTC}/L$ | RM Solv (Real / $\mathcal{G}$ / $\mathcal{P}$) | $\Delta \overline{r}_M$ vs $\mathcal{G}$ ($t$) | $\Delta \ln|\mathcal{S}|$ vs $\mathcal{G}$ ($t$) | $\Delta \mathrm{TTC}/L$ vs $\mathcal{G}$ ($t$) | $\Delta \overline{r}_M$ vs $\mathcal{P}$ ($t$) |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| **All $L \ge 6$** | 195 (115) | 4.24 | 9.08 | 0.46 | 1.94 | 0.22 | 84.3% / 82.8% / 82.5% | $+0.02$ ($+0.17$) | $+0.02$ ($+0.61$) | $+0.00$ ($+0.14$) | $+0.01$ ($+0.10$) |
| **Stratum A** ($x_{\min} < |d|$) | 86 (67) | 5.56 | 9.52 | 0.38 | 1.89 | 0.25 | 76.1% / 75.1% / 75.4% | $+0.27$ ($+1.30$) | $-0.00$ ($-0.06$) | $+0.01$ ($+0.97$) | $+0.24$ ($+1.20$) |
| **Stratum B** ($x_{\min} \ge |d|$) | 109 (48) | 3.20 | 8.74 | 0.52 | 1.98 | 0.19 | 95.8% / 93.5% / 92.4% | $-0.18$ ($-1.78$) | $+0.04$ ($+1.15$) | $-0.00$ ($-0.80$) | $-0.17$ ($-1.85$) |
| **$d > 0$ (all)** | 120 (84) | 4.98 | 10.13 | 0.43 | 1.97 | 0.23 | 81.0% / 80.2% / 80.4% | $+0.06$ ($+0.38$) | $+0.01$ ($+0.31$) | $+0.00$ ($+0.36$) | $+0.03$ ($+0.18$) |
| **$d < 0$ (all)** | 75 (31) | 3.05 | 7.41 | 0.51 | 1.89 | 0.20 | 93.5% / 90.0% / 88.3% | $-0.05$ ($-0.41$) | $+0.03$ ($+0.72$) | $-0.00$ ($-0.25$) | $-0.02$ ($-0.18$) |
| **Strat B, $d > 0$** | 34 (17) | 3.52 | 11.68 | 0.55 | 2.18 | 0.17 | 100% / 100% / 100% | $-0.47$ ($-2.53$) | $+0.06$ ($+0.96$) | $-0.01$ ($-1.13$) | $-0.51$ ($-2.80$) |
| **Strat B, $d < 0$** | 75 (31) | 3.05 | 7.41 | 0.51 | 1.89 | 0.20 | 93.5% / 90.0% / 88.3% | $-0.05$ ($-0.41$) | $+0.03$ ($+0.72$) | $-0.00$ ($-0.25$) | $-0.02$ ($-0.18$) |

**Exemplary Real Stratum B Cycles (Confirming Both Solvable & Odd-Rotation-Obstructed Real Cycles Coexist `[C]`):**

| $d$ | $x_{\min}$ | $L$ | $S$ | $\overline{r}_M(\mu_M)$ | $\Delta_{\mathrm{pol}}$ | $|\Pi|$ | $\ln|\mathcal{S}|$ | TTC Cycles | Directed RM (`1`/`0`) | Phase-1 `P1/L` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: | ---: |
| $-185$ | 1273 | 28 | 44 | 5.21 | 17.21 | 18 | 2.944 | 3 | `1` (solvable) | 12.14 |
| $-145$ | 241 | 32 | 48 | 6.00 | 20.00 | 20 | 3.045 | 2 | **`0` (odd-rot)** | 14.69 |
| $-139$ | 1291 | 14 | 22 | 2.43 | 8.93 | 10 | 2.398 | 2 | `1` (solvable) | 5.71 |
| $-85$ | 293 | 8 | 12 | 1.00 | 6.00 | 6 | 1.946 | 1 | **`0` (odd-rot)** | 3.75 |

**Atlas Finding `[C]` & `[R]`:** Across all 195 real cycles, every matching invariant—including Phase-1 roommate proposals (`P1/L = 8.81` real vs `8.82` $\mathcal{G}$ vs `8.83` $\mathcal{P}$; Stratum B: `7.73` vs `7.74` vs `7.74`)—is **statistically indistinguishable from matched random cyclic bridges** ($|t| < 1.9$ in all primary strata; the lone modest `Strat B, d>0` shift $t = -2.53 / -2.80$ across $28$ stratum-metric cells fails Bonferroni correction and reflects slight bridge-amplitude compression when $x_{\min} \ge d > 0$).

---

## Verdict

**FAST-KILL CONFIRMED — CONTINENT `C386` (TEST `413`) CLOSED AS A STRUCTURAL BARRIER (0 LOC LEAN).**
Two-sided matching theory, Conway–Knuth rotation lattices, Gale's TTC core allocations, Roth's Rural Hospitals invariance, and Irving's odd-rotation roommate obstructions yield sharp algebraic characterizations of Syracuse preference markets (Theorems 1–5)—most notably the **Universal Markov Reversal Alignment Collapse Theorem `[P]`**, the **Affine Involution & TTC Cycle-Spectrum Dichotomy `[P]`**, and the **All-$k$ `{1,3,5}` Carry Roommates Obstruction `[P]`**. However, **none of these instruments yields a global obstruction to nontrivial `3x+1` cycles or divergent trajectories**:
1. Pure $2$-adic and odd-prime transition markets are algebraically blind to $d$ (Theorem 1), and forward-vs-backward Markov hitting-time markets collapse universally to $|\mathcal{S}| = 1$ (Theorem 2).
2. Local Archimedean odd-rotation obstructions (`{1,3,5}`) see only the trivial small-integer basin $x \le 11$ (Theorem 4).
3. Cycle-level matching invariants are purely $\mathbf{v}$-order-theoretic functionals that cannot forbid $d=1$ cycles without simultaneously forbidding realized $3x+d$ cycles of identical $\mathbf{v}$ (Theorem 5), and real Stratum B cycles are statistically indistinguishable from exact matched $\mathcal{G}(L,S)$ and $\mathcal{P}(\mathbf{v})$ random bridges across all stability, lattice, TTC, and roommate invariants.

## Reproducibility

All four instruments are implemented in strict, self-contained C11 (`matching_core.h`, `exp1_bipartite_markets.c`, `exp2_ttc_rural.c`, `exp3_roommates.c`, `exp4_cycle_atlas.c`) and executed via a single `replay.sh` harness compiled with `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm` under `ulimit -v 240000` and `timeout 12s` per binary.
- **Exact Self-Tests:** `500/500` Birkhoff/Egalitarian/Sex-Equal brute-force matches; `5,000/5,000` Irving Phase 1+2 brute-force matches; `30/30` Roth Rural Hospitals checks; `1,127/1,127` zero-error exact rotation-invariance checks; `0.000e+00` $d$-scaling isomorphism error.
- **Verified Wall-Clock Timings:** `exp1_bipartite_markets`: `0.075s` | `exp2_ttc_rural`: `0.047s` | `exp3_roommates`: `0.284s` | `exp4_cycle_atlas`: `4.965s` | **Total build + replay:** `8.291s` (exit code `0`).
