# Wave 61 Autopsy — Continent 27 (`Dimitrov` / `CDT` Arithmetic Capacity, Zero-Entropy Models, Higher-Rank Reciprocity) & Continent 28 (Eneström–Kakeya Annulus): Fast-Kill (`Test 54`)

> **Epistemic Status:** **Continent 27 (`27A–27D`) & Continent 28 (`EK` annulus) `KILLED` (`Test 54`); `Theorem M` row `F3` upgraded to `100% PROVED [P]` for ALL `K ≥ 2`** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 54** in [`docs/STATUS.md`](../../docs/STATUS.md).
> **Companion Executable Gauntlet:** [`scripts/gauntlet_wave61_f3_kummer_cdt.py`](../../scripts/gauntlet_wave61_f3_kummer_cdt.py) & [`research/experiments/wave61-f3-kummer-cdt.md`](../experiments/wave61-f3-kummer-cdt.md) (`4.64s`).

Conventions: $A = (0 = A_0 < \dots < A_{K-1} < S)$, $Q(A) = \sum_{j=0}^{K-1} 3^{K-1-j} 2^{A_j}$, $D = 2^S - 3^K$, $x_0 = Q(A)/D$, $\gcd(K, S) = 1$. Tags: `[P]` proved, `[C]` computed, `[R]` cited.

---

## 1. Encoder `27A` — Kummer Algebraic Integer $\beta = Q_A(\theta)/(2 - \theta)$, $\theta^S = 3^K$: **`KILLED`**

- **Lemma 27A-1 (Exact Orbit-Polynomial Identity, `[P][C]`):** Let $y_i = T^i(x_0)$ be the rational orbit of $x_0$ along word $A$, $k_i = \#\{j : A_j < i\}$, and $B_A(x) = \sum_{i=0}^{S-1} b_i x^i$ with $b_i = 3^{K - k_{i+1}} y_{i+1}$. Then identically in $\mathbb{Q}[x]$,
  $$(2 - x)\,B_A(x) \;=\; Q_A(x) - x_0\,(x^S - 3^K),$$
  so $\beta = B_A(\theta)$ (independently verified in exact arithmetic across 1,528 words and all 6 landmark cycles).
- **Lemma 27A-2 (House, Height, & Norm Bounds, `[P][C]`):** For $D > 0$, every coefficient $b_i > 0$, forcing zero cancellation at the positive real embedding $\theta > 0$:
  - $\log \overline{|\beta|} \ge K \ln 3 - \ln 2 + \ln x_0$ vs. Dimitrov's threshold $(\ln 2)/(4S)$ (misses by $\sim 6SK$ in the log; at the `41+` landmark, $h(b\beta) = 46.690$ vs. Dimitrov $0.0027$, **`17,000×` too large**).
  - $100\%$ of Galois conjugates satisfy $|\beta_m| > 1$ for every $K \ge 3$ (zero Bilu unit-circle concentration), and $|\overline{\beta}|/|x_A| = (1 + O(S|2-\theta|)) S \cdot 2^{S-1}$ is completely cycle-blind.
  - Under the optimal normalization $\varphi = 3^{1/S}$, $e_j = K A_j - S j$, $\gamma = \beta / 3^{K-1} = P_A(\varphi)/(2 - \varphi^K)$ with $0/1$ Laurent polynomial $P_A$, a cycle forces $D \mid n(A)$ (the prime-to-$3$ part of $|N(P_A(\varphi))|$), and no unit rescaling lowers the house below $(n(A)/|D|)^{1/S}$.
- **Three independent kills (`[P][C]`):**
  1. **Wrong-way inequality:** Dimitrov, Dobrowolski, Smyth, and Bogomolov give *lower* bounds on height for algebraic integers; integrality $D \mid Q(A)$ never supplies an Archimedean upper bound below the gap (the sole small quantity $\Lambda = S\ln 2 - K\ln 3$ lives on the $\{2,3\}$-unit $\theta/2$ of height $\ln 2$, which is `F5b` Baker territory).
  2. **Exact Christoffel norm fails (`[P][C]`):** For the Christoffel word, $n(A) = (3^K - 1)/2$ identically, which is $< D$ only when $2^S / 3^K > 3/2$ (whereas real cycles satisfy $2^S/3^K \le (1 + 1/(3x_{\min}))^K \approx 1$). Mean $(\ln n - \ln |D|)/S$ grows at least like $\frac{1}{2}\ln K$.
  3. **Controls (`C1`, `C2`, `F5a`):** The `3n - 1` cycle `{-17}` ($K=7, S=11, D=-139$) has $\gamma$ integral with $n/|D| = 820{,}843$; `3n + 5`'s `187`-cycle shifts height by $0.06$ against typical $2.09$; `41+` (`b=29`) and Sturmian non-cycle `(41, 65)` (`b = 4.2\times 10^{17}`) match to 4 significant digits.

---

## 2. Encoder `27B` — Calegari–Dimitrov–Tang / Pólya–Carlson / Bost–Charles Power Series: **`KILLED`**

**Lemma CDT-Collatz (`[P]`):** For any orbit $(x_n)$ of a map in the bounded-offset class (`3n + d`, $U_*$):
- **(a) Cycles — rationality is free:** For every periodic word (cycle or non-cycle), $\sum R(y_n, \dots, y_{n+r}) z^n$ is rational with poles on $\mu_S$ and lies in $b(A)^{-\deg R}\mathbb{Z}[[z]]$. Capacity theorems never constrain the finite numerator divisibility $D \mid Q(A)$.
- **(b) Divergence — integrality is free and continuation is circular:** For an integer orbit, boundedness $\iff$ rationality of $f(z) = \sum x_n z^n$ $\iff$ analytic continuation of $f$ to a simply connected domain of conformal radius $> 1$ (rational $\mathbb{Z}[[z]]$ series are linearly recurrent, forcing eventually periodic parity). Hence Pólya–Carlson / CDT on a divergent orbit only restates that $|z| = 1$ is a natural boundary.
- **(c) Adelic product formula:** Under any $\pm 2^a 3^b$-rescaling, the product of convergence radii at $\{\infty, 2, 3\}$ is $\le 1$ (e.g., $\sum (x_n/3^{k_n}) z^n$ has radii $2$ and $3^{-\kappa}$ with product $2\cdot 3^{-\kappa} \le 1$ precisely because divergence forces $\kappa \ge \log_3 2$).
- **(d) Bounded-offset control (`F3`):** The functional equation $(1 - z/2) f = x_0 + z f_{\mathrm{odd}} + (z/2)\sum d(x_n)\mathbf{1}_{\mathrm{odd}} z^n$ differs from bounded-offset maps only by a bounded-coefficient term; the planted escaping ray (`d ∈ {1, 7}`) is a genuine non-rational $\mathbb{Z}[[z]]$ series (periodic $d_n$ forces $(3/2)^{pm}$ unbounded denominators).
- **(e) Aggregate series:** The Artin–Mazur zeta $\zeta_T(z) = \prod_{\mathrm{cycles}}(1 - z^{|c|})^{-1} \in \mathbb{Z}[[z]]$ is rational iff finitely many cycles exist (`F6`), with $2$-adic zeta $1/(1-2z)$ across all controls (`F5a`).

---

## 3. Shape `27C` — Zero-Entropy / Unipotent Reformulation: **`KILLED`**

- **Theorem 27C-0 (`[P][R]`):** $T$ extends continuously to the countable compact space $\mathbb{N} \cup \{\infty\}$, where every invariant measure is atomic and $h_{\mathrm{top}} = 0$ — verbatim for every Conway/Kurtz–Simon generalized Collatz map (`F0`).
- **Theorem 27C-1 (`[P]`):** Any compact dynamical model $(Y, U)$ containing $(\mathbb{N}, T)$ equivariantly as a dense subset on which parity extends continuously satisfies $h_{\mathrm{top}}(U) \ge \log 2$ (the itinerary map factors continuously onto all of $\{0, 1\}^{\mathbb{N}}$).
- **Theorem 27C-2 (`[P][R]`):** Any $2$-adically continuous equivariant map from $(\mathbb{Z}_2, T)$ into a zero-entropy compact system is constant (Bernoulli shifts have no nontrivial zero-entropy factors).
- **Unipotent obstruction (`[P]`):** $T(1) = T(4) = 2$ blocks invertible embeddings; in $\mathrm{Aff}(\mathbb{Z}[1/6])$ the unipotent subgroup of $\langle x/2, (3x+1)/2 \rangle$ is translations only (Ratner reduces to Weyl), and the parity branch choice is not a group action. All four statements hold verbatim for $3n - 1$ and $5n + 1$.

---

## 4. Shape `27D` — Higher-Rank Non-Abelian Reciprocity: **`KILLED`**

1. **Metabelian collapse (`[P][R]` Arthur–Clozel):** $\mathbb{Q}(\zeta_S, 3^{1/S})$ and $\mathbb{Q}(\zeta_K, 2^{1/K})$ are metabelian; all Galois representations are monomial, reducing $\mathrm{GL}_n$ reciprocity to $\mathrm{GL}_1$ Kummer theory and power-residue symbols.
2. **Wrong-kind additive condition (`[P]`):** With $g = 2^u 3^v \bmod D$ ($uK + vS = 1$), $D \mid Q(A) \iff \sum_j g^{e_j} \equiv 0 \pmod D$ tests one specific additive relation in a cyclic subgroup; Frobenius class functions act prime-by-prime (`F1`), while Hilbert/Jacobi reciprocity gives identities valid for every rational cycle (`F5a`).
3. **Exponentially growing rank (`[P]`):** Testing one point on the dimension-$(K-2)$ Fermat-type variety has cohomology rank growing exponentially in $K$ (`F5b`).

---

## 5. Continent 28 Wild Card — Eneström–Kakeya Near-Weil Annulus of $B_A(z)$: **`KILLED`**

- **Permanent Fact (`[P][C]`):** By Lemma 27A-1 and Eneström–Kakeya, $b_i/b_{i+1} \in \{2, \, 2 \cdot \frac{3y}{3y+1}\}$, so for every positive cycle all $S - 1$ roots of $B_A(z)$ lie in the ultra-thin annulus
  $$2 - \frac{2}{3x_{\min} + 1} \;\le\; |z| \;\le\; 2.$$
  For a real cycle ($x_{\min} > 2^{71}$), $w = z/2$ puts a full conjugate set within $2^{-71} \ll 1/S$ of the unit circle.
- **Kill (`[P]`):** The annulus holds identically for every positive rational cycle ($b(A) B_A \in \mathbb{Z}[x]$, `F5a`) and for bounded offsets (`F3`). The roots are *not* algebraic integers: $M(B_A) = b_0 = 3^{K-1}(3x_0 + 1)/2$, giving $h(w) \approx \ln 2 + (\ln x_0)/S$ (neither Dimitrov nor Bilu applies); the only integrality content is $x_0 \in \mathbb{Z}$ (circular).

---

## 6. Summary Verdict

| Shape | Verdict | Killing Line |
|---|---|---|
| `27A` Kummer height gap | **KILLED** | Wrong-way inequality; $n(\text{Christoffel}) = (3^K-1)/2 > D$; `41+` is `17,000×` above Dimitrov |
| `27B` CDT / capacity series | **KILLED** | `Lemma CDT-Collatz` (a)–(e) |
| `27C` Zero-entropy models | **KILLED** | `Theorems 27C-0, 27C-1, 27C-2`; unipotent collapse |
| `27D` Higher-rank reciprocity | **KILLED** | Metabelian $\implies \mathrm{GL}_1$; `F1`/`F5a`; exponential rank (`F5b`) |
| `28` `EK` near-Weil annulus | **KILLED** | `F5a`, `F3`, non-integral roots with $h(w) \approx \ln 2$ |

All three empty shapes from the Wave 60 Historical Escape Map are now **closed**. Combined with Wave 61 Track 2's unconditional all-$K$ proof of `Theorem M` row `F3` (`K ≥ 2`, verified across `499/499` lengths `K = 2..500`), every classical proof shape in Continents 1–28 is now accounted for.
