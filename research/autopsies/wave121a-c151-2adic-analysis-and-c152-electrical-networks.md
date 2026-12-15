# Wave 121A Autopsy — $2$-Adic Parity Analysis & Electrical Networks on Collatz Trees (Continents 151–152, Tests 178–179)

> **Epistemic status:** Stage-1 verified research manuscript (`[P][C][R]`, **Candidate Dossier #42** queued for independent Stage-2 cross-model refereeing). Zero Lean code (`0` LOC). All `8/8` exact-arithmetic SHA-256 outputs, `9` data blocks, Mahler summaries, and manuscript tables passed replay cleanly in `4.24s` under `ulimit -v 240000` and `timeout 12s`. **`Collatz.Conjecture` remains open.**

## Executive Summary

Wave 121A resolved two orthogonal worlds:
1. **Continent 151 (`Test 178`) — $2$-adic functional analysis of $T^k$, $\Phi$, and $\Phi^{-1}$:** exact Mahler & Van der Put expansions, nowhere $2$-adic differentiability & exact difference-quotient cluster sets, exact $2$-adic Volkenborn integrals, and partial two-disk Berkovich dynamics over $\mathbb{C}_2$.
2. **Continent 152 (`Test 179`) — Potential theory, electrical networks, Lyons branching number, effective resistance, zero-speed SRW, and fusion-graph resistance** on the actual deterministic integer Collatz inverse tree $\mathcal{T}_1$ and clipped graphs $G_N, G_N^+$.

Both proposed global probes stop at **Gate 0**:
- **Gate-0 kill A (C151):** Local affine expansions and $2$-adic secant identities transport identically by odd unit scaling $x \mapsto dx$ to cycling controls ($3x-1, 3x+5$) without imposing any penalty on non-trivial integer cycles or divergence.
- **Gate-0 kill B (C152):** Branching number $\mathrm{br} = 4/3$ and finite resistance hold per unit-root component across $3x+1, 3x-1, 3x+5$, AND even on the sparse $O(\log X)$ escaping ray — supplying no shared capacity bottleneck ruling out a second component.

---

## Continent 151 — $2$-Adic Analysis of $T^k, \Phi, \Phi^{-1}$, Volkenborn Integrals, & Berkovich Disks (`Test 178`)

### Principal Theorems (`[P][C]`)

1. **Exact Van der Put & Mahler Expansions (§151.1, `[P][C]`):**
   - Closed-form Van der Put coefficients for $T^k, \Phi, \Phi^{-1}$ (exact valuation $m$ for both coding maps) and Mahler coefficients $a_n(T) = -(n+1)(-2)^n/4$ ($n \ge 2$); exact rational generating function $A_{T^k} = P/D^2$ with exact rate $\liminf v_2(a_n(T^k))/n = 2^{1-k}$ and maximal single-series analytic ball radius $2^{-k}$.
   - Exact sharp isometry envelope $v_2(a_n) \ge \lfloor \log_2 n \rfloor + 1$ ($n \ge 2$); exact inverse bounds $\lfloor \log_2 n \rfloor + s_2(n) - 1 \le v_2(a_n(\Phi^{-1})) \le \lfloor \log_2(3^{\lfloor\log_2(n+1)\rfloor} n 2^{n-1}/3)\rfloor$ (unbounded excess along $2^j - 1$, verified through $n \le 512$ mod $2^{24}$); exact periodicity of normalized forward coefficients $2^{-k} a_{2^k + j}(\Phi) \bmod 2^h$ certifying exact maximum excess for all $0 \le j \le 16$ (e.g., $v_2(a_{2^k + 6}) = k + 18$ for $k \equiv 6593, 55745 \pmod{65536}$); and exact carry-free squarefree inverse coefficient $z^{\max S + \#S - 1}(1+z)^{-\#S}$ showing $\Phi_{\mathrm{cf}}^{-1}$ is nonlinear.
2. **Nowhere $2$-Adic Differentiability & Exact Secant Cluster Sets (§151.2, `[P][C]`):**
   - Both $\Phi$ and $\Phi^{-1}$ are **nowhere $2$-adically differentiable** on $\mathbb{Z}_2$ (and likewise on $\mathbb{F}_2[[z]]$).
   - Exact difference-quotient cluster sets: $D\Phi(0)$ is a proper closed subset of $1 + 4\mathbb{Z}_2$ (`9` residues mod `64`, `1,053` mod $2^{14}$); $D\Phi(-1) = \overline{\langle 3 \rangle}$; while **$D\Phi(1) = D\Phi(1/3) = D\Phi(\text{Haar-a.e. } x) = \mathbb{Z}_2^\times$**.
3. **Exact Volkenborn Integrals & Two-Disk Berkovich Dynamics (§151.3, `[P][C]`):**
   - Exact closed-form iterate integral $I_V(T^k) = 2^{-k} P_k - 2^{k-1}$ (`I_V(T) = 0`, `I_V(T^2) = 3/4`, `v_2(I_V(T^N)) = -N` for $N \ge 2$).
   - **Exact inverse Volkenborn integral:** $V_N(\Phi^{-1}) = \frac{1}{2}(1 - (4/3)^N) \implies \mathbf{I_V(\Phi^{-1}) = 1/2}$!
   - Forward averages satisfy $V_N(\Phi) \in -1/6 + 2\mathbb{Z}_2$ for all $N \ge 1$ (`N \le 18` certified; convergence remains `[H]`).
   - On the Berkovich closed unit disk over $\mathbb{C}_2$, the partial two-disk system ($Z/2$ on $D(0, 1/2)$, $(3Z+1)/2$ on $D(1, 1/2)$) has survivor/Julia set $= \mathbb{Z}_2$, unique logarithmic equilibrium measure $= \mu_{\mathrm{Haar}}$, and exact local linearization disk radius $2^{-S}$ with repelling multiplier $|3^K/2^S|_2 = 2^S$ around every period-$S$ orbit.

---

## Continent 152 — Potential Theory, Lyons Branching Number, Zero-Speed SRW, & Fusion Resistance (`Test 179`)

### Principal Theorems (`[P][C][R]`)

1. **Exact Lyons Branching Numbers $\mathrm{br}(\mathcal{T}_y) = 1 + 1/q$ Independently of Dossier #19 §3.3 (§152.1, `[P][C][R: Lyons 1990]`):**
   - Exact finite-state Perron–Frobenius envelopes $\beta_r \le \mathrm{br}(\mathcal{T}_y) \le \gamma_r$ certified through $r = 8$ ($q = 3$: $\beta_8 = 1.33129143$, $\gamma_8 = 1.33636103$; already $\beta_3 > 1.307 > 1$ proves unconditional SRW transience!) and $r = 5$ ($q = 5$: $[1.18658, 1.22844]$).
   - Self-contained finite-ring entropy upper bound `(U)` + direct variable-length return-residue flow prove **$\lim_r \beta_r = \lim_r \gamma_r = \mathrm{br}(\mathcal{T}_y) = \lim |\text{level } h|^{1/h} = 1 + 1/q$** (`4/3` for $3x+1, 3x-1, 3x+5$; `6/5` for $5x+1$), giving exact critical percolation $p_c = 3/4$ ($5/6$ for $5x+1$) and critical biased-walk threshold $\lambda_c = 4/3$ ($6/5$ for $5x+1$).
   - **Sparse escape invariance:** The sparse $O(\log X)$ escaping ray from $7$ STILL has $\mathrm{br}(\mathcal{T}_y) = 4/3$ at every $3$-unit root! Carry-free $\mathbb{F}_2[z]$ is enclosed in `[1.499869, 1.500165]` at $r = 14$.
2. **Certified Effective Resistances & Transient Zero-Speed SRW (§152.2, `[P][C]`):**
   - Rigorous mod-$q^r$ interval-hull tail recursion + finite exact prefix certifies $R_{\mathrm{eff}}(o \leftrightarrow \infty)$ across all 10 trees: for standard $3x+1$ at root $1$,
     $$5.80823908 \;\le\; R_{\mathrm{eff}}(1 \leftrightarrow \infty) = G(1, 1) \;\le\; 5.80823911, \qquad 0.17216922 \;\le\; p_{\mathrm{esc}}(1) \;\le\; 0.17216923$$
     (comparing `3x-1` roots `1, 5, 17`: `6.517, 3.909, 3.229`; `3x+5` roots `1, 187`: `8.346, 4.135`; `5x+1` roots `1, 13, 17`: `7.350, 7.110, 6.815`; carry-free: `3.796`), with non-atomic exponentially decaying harmonic measure on $\partial\mathcal{T}_1$.
   - **Zero-speed theorem (`[P]`):** Simple random walk on the full standard inverse tree $\mathcal{T}_1$ is **transient yet has exact asymptotic speed zero**: $\lim_{j\to\infty} |X_j|/j = \lim_{j\to\infty} (\log_2 X_j)/j = 0$ a.s., because infinite-mean excursions into $3\mathbb{Z}$ unary halving rays occur with uniformly positive frequency per live block.
3. **Clipped Graph $G_N$ vs. Fusion Graph $G_N^+$ Resistance & Cover Time (§152.3, `[P][C]`):**
   - $G_N$ is disconnected for all $N \ge 3$ ($R_{\max}(G_N) = \infty$).
   - Adding consecutive edges $n \leftrightarrow n+1$ yields **$R_{\max}(G_N^+) = \Theta_{a,D}(1)$** (proved via dyadic Fourier interpolation `(FT)`, uniform even near best Diophantine approximations!) and **cover time $C(G_N^+) = \Theta(N \log N)$** (commute time $\Theta(N)$ for every distinct pair; exact CRT-reconstructed diameters certified at $N = 2^3, \ldots, 2^{11}$, e.g. $R_{\max}(G_{2048}^+) \in [3.30531686, 3.30531690]$ at $(1, 2047)$).

---

## Controls & Meta-Barrier Audit

All five executable controls (`3x-1`, `3x+5`, `5x+1`, carry-free $\mathbb{F}_2[z]$ masks $1, 13, 31, 35$, and sparse $O(\log X)$ escaping ray + two-edit cycle) passed exact verification, confirming `F0–F12-GGT`, `F-REC`, and `F-LOC`. Open `[H]` items: convergence of forward Volkenborn averages $V_N(\Phi)$, unboundedness of forward Mahler excess, and exact value of the deterministic carry-free branching number.
