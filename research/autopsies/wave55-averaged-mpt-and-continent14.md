# Wave 55 Autopsy — Averaged-`η` `MPT(1 + ε)` Kill (`Test 46`), Continent 14 Kills (`Test 47`), & BHV `K ≥ K_0` Filter Refinement

> **Epistemic Status:** **Elementary averaged-`η` `MPT(1 + ε)` `KILLED` (`Test 46`); all Continent 14 historical-breakthrough transplants `KILLED` (`Test 47`); `CSR` Theorem 3 & Joint Theorem `3'` `PROVED` as free Stage-2 corollaries** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Tests 46–47** in [`docs/STATUS.md`](../../docs/STATUS.md).
> **Companion Executable Gauntlet:** [`scripts/gauntlet_wave55_csr_weyl_and_mpt_eps.py`](../../scripts/gauntlet_wave55_csr_weyl_and_mpt_eps.py) & [`research/experiments/wave55-csr-weyl-and-mpt-eps.md`](../experiments/wave55-csr-weyl-and-mpt-eps.md) (`4.91s`).

---

## 1. Part I — Exact Kill of Averaged-`η` `MPT(1 + ε)` (**Test 46**)

Beurling–Selberg smoothing for $\#\{x \in E_1(L) : x < 2^{(1 - \varepsilon) L}\}$ ($\delta = 2^{-\varepsilon L}$, $H \asymp 1/\delta$) must beat the trivial prefix bound $|E_1(L)| \cdot \delta^{0.95}$ (`avg_{η ≤ H} |Φ(η)|/|E| ≪ H^{-0.95}`). Although empirically `MPT(1 + ε)` holds cleanly (`ratio = 1.000, 0.999, 0.996, 0.986` for `ε = 0.08..0.42` at `L' = 22`) and `U_K` clears `ε_crit = 0.1635` numerically (`|Φ_K|` clears `0.4997`), **three exact barriers seal every averaged-`η` proof route**:

1. **Low-Row Ceiling (`Theorem B`, `[P]`):** Using only rows $J \le J^* = \log_3 H$ where `Theorem A`'s Ridout-free `1/9` Markov law supplies randomness, averaging $|g|^2/w^2$ over nine equispaced phases gives $\mathbb{E}[f_m \mid \text{past}] \ge 1/w$ for $w \le 6$ and $\mathbb{E}_G[\mathbf{1}_{w \le 6}/w] = \alpha(1 - q^6) = 0.629$, forcing an unconditional floor of $0.629^{J^*/2} = H^{-0.211}$ — at most `22%` of the required `H^{-0.95}` (`δ^{0.21}` is weaker than trivial `δ^{0.95}`). Reason: $\eta \le 2^{\varepsilon L}$ carries only $\varepsilon L$ bits, exhausted by row $\varepsilon K$.
2. **Small-`η_*` Multiples Trap & Effective-Ridout Reduction (`[P]+[C]`):**
   - If $\eta_* \equiv r_* 2^n \pmod{3^D}$ has triangle height $h$, every multiple $k \eta_*$ ($k \le 3^{h - h'}$) inherits a triangle of height $\ge h'$ (verified in Wave 55 Track 2: `8/8` worst `s_slope = 9` frequencies at `K = 64` are $2^a 3^b \cdot 19$; `4/6` of `s_slope = 10` at `K = 128` are $2^a 3^b \cdot 55$).
   - Under the continued-fraction dictionary $\beta = (2^{-n} \bmod 3^D)/3^D$, the trap is a large partial quotient $a_{k+1} \gtrsim H / (\varepsilon q_k^2)$ (`1,268,558` partial quotients over `4,323` sites match Gauss–Kuzmin: `174,298 vs 174,431` at `≥ 10`, `175 vs 183` at `≥ 10,000`).
   - Proving "all but $o(H)$ of $\eta \le H$ avoid bulk triangles of height $\ge h'$" forces, at $\eta_* = 1$, $v_3(r \cdot 2^n - 1) \le \log_3 |r| + \varepsilon K + h'$ — an **effective power-saving Ridout bound** far beyond Yu's $C \log |r| \log n$. No elementary geometry-of-numbers argument can bypass this.
3. **Rate Wall Even With Uniform Ridout `S″` (`[P]`):** `CSR`'s bound $U_K \le (1 - \gamma)^{R/16} + 24/R$ with $R \approx N / (\ell + 1)$ yields only $U_K(\eta) = O_\varepsilon(1)$ when $\ell \approx \varepsilon K / 2$ (from `S″`). Achieving an exponential rate requires a **black-density hypothesis** (geometric tail for black-stay lengths along critical paths in short $n$-windows of width $\sim \sqrt{L}$, Erdős–Lagarias territory).

---

## 2. Part II — Continent 14 Historical-Breakthrough Transplants (**Test 47**)

| Transplanted Mechanism | Verdict | Exact Two-Line Kill |
|---|---|---|
| **(i) Mihăilescu (Catalan / Stickelberger)** | **`KILLED`** | Stickelberger requires a $q$-th power ideal ($y^q$), absent from $3x + 1 = 2^a y$ and $x_0 D = Q(A)$; Catalan is sign-symmetric ($9 - 8 = 1$ IS the `3n - 1` cycle `{5}`). |
| **(ii) BHV Primitive Divisors** | **`KILLED`** | $D = 2^S - 3^K$ is a 2-parameter family with no divisibility-sequence structure; "all primitive divisors" merely restates $D \mid Q(A)$ via CRT (identical primes for $3n - 1$). |
| **(iii) Hypergeometric Padé / Picard–Fuchs** | **`KILLED`** | Bounded holonomic rank covers only fixed $m \le M$ circuits (banned incrementalism); Padé `‖(3/2)^k‖` bounds cover only $q = 1$, missing $r 2^n - q 3^D = c$ trap sites. |
| **(iv) Non-Amenability / Cheeger / Martin–Poisson Boundary** | **`KILLED`** | Unbranched rays $\{3m \cdot 2^k\}$ force Cheeger constant $h = 0$; the rooted backward tree depends solely on $x \in \mathbb{Z}_3$, which $3n - 1$ shares with three components. |
| **(v) Slice Rank / Croot–Lev–Pach / Chevalley–Warning / Nullstellensatz** | **`KILLED`** | Output $c^n$ upper bounds ($c > 1$) or existence, never zero solutions for one modulus; $Q$ is identical for $3n - 1$ (`7` solutions at `(7, 11)`). |
| **(vi) `S`-Unit Counting / Shmerkin–Wu / Fractal Uncertainty / Tropical Hodge / Condensed / Persistence** | **`KILLED`** | `S`-unit bounds are doubly exponential in $K$; Shmerkin–Wu needs real-torus invariance (unavailable on $\mathbb{Z}_3$ isometry $\times 2$ in $\sqrt{L}$ windows); `MPT` is digit-reversal, not Fourier-dual; tropical/condensed/persistence never yield exact divisibility exclusion. |

---

## 3. Strategic Refinement — The BHV `K ≥ K_0` Threshold Rule

Combining **Test 45** (`3n + 1` and `3n - 1` bulk-indistinguishable across `1,048,574` starts) with the `|D| = 1` Catalan classification (`9 - 8 = 1` gives `{5}`; `D = 139` gives one Poisson accident `{17}`):
- **`A1` (`3n + 1` vs `3n - 1` sign-breaking) is a small-`K` boundary condition, NOT a required large-`K` mechanism.**
- For large $K$, "no cycles with $K \ge K_0$" is **sign-symmetric** (conjecturally true for both $3n + 1$ and $3n - 1$).
- **Refined Kill Rule:** A cycle-exclusion engine is disqualified by `3n - 1` **only** if it claims $K_0 = 1$ (no threshold) OR if its margin is already positive at the known control cycles (`K = 2, 7` for `3n - 1`, `K = 17` for `3n + 5`). An effective sign-symmetric proof with $K_0 \le 10^{11}$ would combine with Bařina's `2^{71}` floor (`K \ge 114\text{B}`) to prove `NoNontrivialCollatzCycles` completely.
