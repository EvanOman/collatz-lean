# Wave 49 Fast-Kill Autopsy — Multi-Pass Terras Tail (`MPT`) & Syracuse `ℤ / 3^n ℤ` Rényi-2 Criticality

> **Epistemic Status:** **`KILLED` as a Proof Architecture (`Test 38`)** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 38** in [`docs/STATUS.md`](../../docs/STATUS.md).
> **Companion Executable Gauntlet:** [`scripts/gauntlet_wave49_mpt_and_mixing.py`](../../scripts/gauntlet_wave49_mpt_and_mixing.py) & [`research/experiments/wave49-mpt-and-mixing-gauntlet.md`](../experiments/wave49-mpt-and-mixing-gauntlet.md) (`13.62s`, exact integer + radix-3 FFT).

---

## 1. Verdict Summary

Empirical data up to `L = 24` (`p = 1..10`) confirms that the **Multi-Pass Terras Tail (`MPT`)** statement `# {2 ≤ x < 2^L : σ(x) > p L} ≤ 2^{L(1 - δ₀ p) + o(L)}` is **numerically plausible** (`obs / pred ≤ 1.000` everywhere at `L = 18, 20`; `0.93–1.02` at `L = 24`; all 5+1 controls separate cleanly; synchronous image coalescence is minimal at `93%–100%` distinct).

However, **as a proof architecture, MPT is fast-killed as Test 38**: five exact structural theorems (**Theorems A–E**) plus an exact Rényi-2 criticality proof on `ℤ / 3^n ℤ` establish that **the depth wall sits at `p = 1` (not `p = 2`)**, exponential sup-norm and `TV`/`L²` mixing are **false**, Parseval averaged `L²` mixing is trivial, and even an ideal square-root Fourier input stalls at **`p ≤ 1.905`** (far short of the `p ≈ 18.6–20` needed for cycle finiteness, while uniformity past `p₁ > 1/δ₀ ≈ 19.98` is equivalent to `Collatz.Conjecture` itself).

---

## 2. Five Structural Theorems Sealing `MPT` (`PROVED`)

Let $T$ be the Terras map, $\mathcal{A}_S \subset \mathbb{Z}/2^S\mathbb{Z}$ the coefficient-admissible classes ($|\mathcal{A}_S| = N_{\mathrm{adm}}(S) = 2^{(1-\delta_0)S + o(S)}$, $\delta_0 \approx 0.050044$), $x_0(w) \in [0, 2^L)$ the unique residue with parity word $w \in \{0,1\}^L$, $K(w) = |w|$, and $y_0(w) = T^L(x_0(w))$.

1. **Theorem A (Exact Reformulation = Counting Form of `E0`):**
   $$E_p := \{x < 2^L : \sigma_{\mathrm{coeff}}(x) > p L\} \;=\; \mathcal{A}_{p L} \cap [0, 2^L).$$
   With $N = 2^{p L}$, `MPT` states $|\mathcal{A}_S \cap [0, N^{1/p})| \le N^{1/p - \delta_0 + o(1)}$: Archimedean equidistribution of a $2$-adic set at scale $N^{-(1 - 1/p)}$ — the counting form of killed engine `E0`, not a new object.
2. **Theorem B (`3`-Adic Saturation Occurs Already at `p = 1`):**
   Since $Q(w) \le 2^L ((3/2)^K - 1)$, we have $y_0(w) < 3^K + (3/2)^K$. Because $y_0(w) \equiv 2^{-L} Q(w) \pmod{3^K}$, the integer $y_0(w)$ **is already its own Syracuse residue mod $3^K$** (up to a negligible $+3^K$ corner). After Pass 1 there is no free variable left: $[0, 2^L)$ holds exactly one integer per branch of $T^L$, CRT is void ($2^L \cdot 3^K \approx N^2 \gg N$), and $2$-adic $\leftrightarrow$ $3$-adic ping-pong has nothing to pass back.
3. **Theorem C (Exact Fourier Duality & Dyadic Resonance):**
   From $2^L y = 3^K x + Q$, every frequency $\xi \in \mathbb{Z}$ satisfies
   $$e\!\left(\frac{\xi y}{3^K}\right) \;=\; e\!\left(\frac{\xi}{2^L}\big(x + R(x)\big)\right), \qquad R(x) := \frac{Q(x)}{3^K} = \sum_j 2^{i_j} 3^{-(j+1)} \ge 1.$$
   Thus the $3$-adic characteristic function of Pass-1 output is the Archimedean $\times$ $2$-adic characteristic function of the input, with $R(x)$ equal to `N2`'s neutrality sum. Since every admissible $x$ satisfies $x \equiv 3 \pmod 4$, at $\xi = 2^{L-2}$ we get $|\widehat{\nu}(2^{L-2})| = |\mathbb{E}[e(R/4)]| \asymp 1$ (`0.866, 0.817, 0.736` at `L = 16, 20, 24`, **`250×` the square-root level** at `L = 24`), killing exponential sup-norm mixing outright.
4. **Theorem D (Offset-Scramble Depth Wall `T_g`):**
   For any $\eta \in (0, 1]$, $j = \lfloor \eta L \rfloor$, and $i = \lceil j \log_3 2 \rceil \le \lceil \eta K \rceil$, since $3^{K-i}$ is a $2$-adic unit, any target $r(w) \in \mathbb{Z}/2^j\mathbb{Z}$ is hit by a unique $c(w) \in [0, 2^j)$ via $g(w) := y_0(w) + c(w) 3^{K-i} \equiv r(w) \pmod{2^j}$. The block control $T_g$ preserves (i) all Pass-1 statistics, (ii) every $3$-adic residue law below depth $(1 - \eta)K$ (including Tao mixing or any hypothetical exponential mixing at those scales), and (iii) Archimedean size up to a factor of `2` ($0 \le g - y_0 < 3^K$), while setting Pass-2 bits $L+1 \dots L+j$ arbitrarily (violating `MPT` by $2^{\delta_0 \eta L}$ at will). Hence any proof at $p = 1 + \eta$ must jointly couple the top $\eta K$ ternary digits and binary digits of $y$.
5. **Theorem E (Proximity to `Collatz.Conjecture` / Test 35):**
   If $\sigma$-`MPT` (trivial cycle excluded) holds uniformly up to any $p_1 > 1/\delta_0 \approx 19.98$, then $E_{p_1} = \emptyset$ for large $L$, forcing $\sigma(x) \le p_1 \log_2 x$ for all large $x$ (`Collatz.Conjecture` up to a finite check). Cycle finiteness needs $p \ge (1 - 1/A)/\delta_0 \approx 18.6$, leaving only a `7%` window before `MPT` becomes the full conjecture.

---

## 3. Exact Rényi-2 Criticality & Square-Root Fourier Ceiling (`PROVED` + `COMPUTATIONAL_EVIDENCE`)

1. **Exact Rényi-2 Criticality on `ℤ / 3^n ℤ` (Gap #1 Killed):**
   Under i.i.d. $\mathrm{Geom}(1/2)$ valuations, $\sum_{k \ge 1} (2^{-k})^2 = 1/3$, so the Rényi-2 entropy $H_2(\mathrm{Geom}(1/2)) = \log_2 3$ **on the nose**. Consequently the diagonal collision probability forces $\sum_r \mu_n(r)^2 \ge \mathbb{P}(a = a') = 3^{-(n-1)}$, hence the normalized $L^2$ excess satisfies **`E_2(n) ≥ 1` identically for every `n ≥ 2`** (verified by exact radix-3 FFT over `n = 2..11`: `E_2` climbs monotonically `1.0313 → 1.4149`, and `3^n ∑ P^2 ≈ 0.466 n + 1.2` grows linearly).
   - `TV(μ_n, U_units)` decays only polynomially (`0.4286 → 0.3000`, `n^{-0.2058}`, `R² = 0.9975`), and even `2n`-step oversampling has *increasing* `TV` (`0.071 → 0.177`).
   - `M_prim(n)` decays polynomially (`n^{-1.4695}`) pinned exclusively to dyadic resonances `ξ / 3^n ≈ a / 2^k` (powers of `2` in Theorem C).
   - RMS primitive Fourier decay `A_2(n) ≍ 3^{-n/2}` is purely Parseval (`2 · 3^{n-1} A_2(n)^2 ≈ 1.38 = Θ(1)`) and carries zero non-trivial cancellation.
2. **Ideal Square-Root Fourier Ceiling (`p ≤ 1.905`):**
   $\ell^2$–$\ell^2$ (and large sieve) gives error $\sqrt{|Y||\mathcal{A}|} = 2^{0.95 L}$, trivial against the main term $2^{0.90 L}$. Because $\mathcal{A}_L$ is Archimedean Fourier-generic ($\|\widehat{\mathbf{1}_{\mathcal{A}}}\|_1 / 2^L \approx 0.36 \sqrt{|\mathcal{A}|}$ at `L = 20, 24`), $\ell^\infty$–$\ell^1$ with even an idealized $\sup |\widehat{\nu}| = |E_p|^{-1/2}$ closes only for $j/L \le (1 - \delta_0 p)/(1 + \delta_0) < 1$, capping at **`p* ≈ 1.905`** from $p = 1$ (and failing to complete even one additional pass!).
3. **Pass-Iteration Routes `M1` & `M2` Killed:**
   - **Route `M1` (Shmerkin / Hochman / BKT / ping-pong):** $\mathcal{A}$ is fractal only $2$-adically through the Lagarias conjugacy (Archimedean-generic), $T^L(E_1)$ is fractal only in word coordinates, transversality for conjugacy-twisted $2$-adic fractals is false in general (Theorem D), and `3`-adic ping-pong saturates at `p = 1` (Theorem B). Moreover, Experiment 2 shows `MedY / 2^L ≈ 2.0–5.4×` (`0/76` images at `L = 20, p = 6` have `σ(y) > 20`, yet `31/76` stay above `x` for another `20` steps while descending), proving Pass `p + 1` is a height-coupled ballot excursion rather than an independent restart.
   - **Route `M2` (Perron–Frobenius / lifted Tao / large sieve):** $\mathbf{1}[x \bmod 2^S < 2^L]$ is one integer per depth-$S$ branch (below Perron–Frobenius scale); Tao's multi-pass scheme requires polylog TV precision vs. $2^{-\delta_0 L}$ atoms at TV distance `1`; large sieve reduces to $\ell^2$–$\ell^2$.

---

## 4. Boundary of Known Mathematics & Honest Frontier

- **Nothing non-incremental remains inside start-point counting:** the sole exponential margin $\delta_0 = 0.05004$ is spent completely on the $L$ binary bits of $x$; bit $L + 1$ already requires the joint $\{\infty, 2, 3\}$ arithmetic of a single integer, where `N2` gives zero margin.
- **Smallest honest wall-crossing open problem (beyond `p = 1`):** proving any $o(1)$ cancellation in
  $$\sum_{x \in E_1} (-1)^{T^L(x)} \;=\; o(|E_1|)$$
  (equidistribution of the single deterministic continuation parity bit `L + 1` over admissible $L$-bit starts $E_1$, breaking Theorem D's control $T_g$). On cycles alone this yields only $K \le x_{\max}^{1 - \delta_0(1+c)}$, so it is **not** promoted as a global closure engine, but it cleanly marks the exact boundary where current mathematics stops.
