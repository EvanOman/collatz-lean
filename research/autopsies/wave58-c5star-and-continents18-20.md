# Wave 58 Autopsy — Coprime `C5*` Rigidity (`Lemmas R & U`) & Continents 18–20 Kills

> **Epistemic Status:** **Coprime `C5*` survives red-team (`Lemmas R & U` proved) but has no positive engine (`Test 50`); Continents 18, 19, 20 `KILLED` (`Test 50`); exact `ℤ`-syzygy LLL barrier proved (`Test 51`); `CSR` Theorems `4, 5, 5'` Stage-2 refereed** (**0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Tests 50–51** in [`docs/STATUS.md`](../../docs/STATUS.md).
> **Companion Executable Gauntlet:** [`scripts/gauntlet_wave58_coprime_lll_q2.py`](../../scripts/gauntlet_wave58_coprime_lll_q2.py) & [`research/experiments/wave58-coprime-lll-q2.md`](../experiments/wave58-coprime-lll-q2.md) (`7.21s`).

---

## 1. Coprime `C5*` (`gcd(K, S) = 1`): Structurally Protected, Yet Engine-Less

### 1.1 Three Red-Team Walls Supporting `C5*` (`PROVED` + Verified)
1. **Wall 1 — No Algebraic Factorization (`[P]`):** $X^S - 3^K$ is irreducible over $\mathbb{Q}$ iff $\gcd(K, S) = 1$; no Aurifeuillean factorization exists for $\Phi_1$-shaped $2^S - 3^K$. Only a quadratic norm form in $\mathbb{Z}[\sqrt{d}]$ ($d \in \{2, 3, 6\}$) survives, forcing $(d/p) = 1$ for every $p \mid D$ (making $D$ less smooth).
2. **Wall 2 — Exact Perturbation Rigidity (`Lemma R` & `Lemma U`, `[P][C]`):**
   - **Lemma `R` (`0 / 3,909` violations):** For any words $B, C$ and $r \ge 1$, $\gcd(Q(B^r C), D(B^r C)) \mid (Q_B D_C - Q_C D_B)$, forcing $b = |D|^{1 - o(1)}$ for fixed $B, C$ and $b \ge |D|^{1 - 1/r - o(1)}$ for growing $B$.
   - **Lemma `U` (Denominator Uncertainty Principle, `0 / 19,796` violations):** Inserting a single criticality-preserving letter $v \in \{1, 2\}$ at position $t$ of any word $A$ forces
     $$b(A)\cdot b(A') \;\ge\; \frac{|D'|}{|x_t| + 1}, \qquad x_t := \frac{Q(\mathrm{rot}_t A)}{D_A}.$$
     The smaller $b(A)$, the larger $b(A')$ is provably forced to be — explaining why `195 / 195` coprime edits of Test 25/26 words in Wave 58 Track 2 snapped immediately back to $\log_{|D'|} b' \in [0.962, 1.000]$ (median `1.000`).
3. **Wall 3 — Smooth-`D` Union Bound (`[H][C]`):** Because $\tau(D) = |D|^{o(1)}$, smooth $D$, CRT, and greedy prime selection run out of words at $M \approx N \approx |D|^{1 - \delta_0}$, never dipping below $|D|^{\delta_0}$ (`12/14` coprime `K = 19..30` rows hit the smallest divisor above $|D|/N$; `14/19` coprime `K = 31..45` rows are arithmetically blocked by $p_{\min}(|D|) > |D|^{\delta_0}$).

### 1.2 Why `C5*` Yields No Positive Engine (`Test 50`)
- **`C1` binds:** Coprime control cycles exist (`{5}` `(2,3)`, `{17}` `(7,11)`, `{187}` `(17,27)`, `{13, 17}` `(3,7)`), so irreducibility of $X^S - 3^K$ is $K$-blind.
- **`C2` is empty:** In $\mathbb{F}_2[t]$, $S = K \cdot \deg$, so $\gcd(K, S) = K$ never enters the coprime hypothesis.
- **`C3` is fatal:** Bounded offsets $d_j \in \{1, 7, \dots, 43\}$ give $8^K \gg |D|$ choices per word, yielding cycles at every coprime $(K, S)$ while Walls 1 and 2 hold verbatim for fixed offset patterns.
- **`C4` / `Lemma SvE`:** The field lift $\mathbb{Q}(3^{1/S})$ reproduces `17C-i` (Test 35), and certifying an empty residue class at $M \ge |D|^{1 - c}$ requires error $< 1$ word past square-root cancellation.

---

## 2. Fast-Kill Table for Continents 18–20 (`Test 50`) & Exact LLL Syzygy Barrier (`Test 51`)

| Continent / Mechanism | Verdict | Exact Kill Reason |
|---|---|---|
| **18** Complex zero geometry, Mahler measure & `3`-adic Newton polygon of `P_A(z) = ∑ 3^{K-1-j} z^{A_j}` | **`KILLED`** | $3^{K-1} > \sum_{j \ge 1} 3^{K-1-j}$ forces zero roots in $|z| \le 1$, so $M(P_A) = 3^{K-1}$ is **identically word-blind**; geometric-mean root modulus tends to `2` at critical $S$ (evaluation point sits on the mean root circle); `Res(P_A, z^S - 3^K)` reproduces `17C-i`; Newton polygon gives only $v_3(Q) = 0$; open zero-location inequalities survive $d_j \in [1, 47]$ (`C3`) and $P_A(2)$ is identical for $3n - 1$. |
| **19** Non-equilibrium thermodynamics / Jarzynski–Crooks / entropy production on `3n + 1` | **`KILLED`** | The `×3` base-2 carry chain on `{0, 1, 2}` under fair bits is a reversible birth–death chain with **detailed balance and identically zero entropy production** (`Jarzynski/Crooks = 1 = 1`, whereas `×5` and `×7` are irreversible with $\sigma = \infty$); Archimedean Jarzynski is just $\mathbb{E}[3^K/2^L] = 1$, second law is $\lambda'(0) < 0$, action is $\delta_0$ — all sign-blind Haar/convexity facts silent on measure-zero cycles (`Lemma SvE`). |
| **20** Chip-firing / sandpile group `ℤ^K / M_A ℤ^K ≅ ℤ/D` on cycle `M`-matrix `M_A = Diag(2^{a_j}) - 3 Shift` | **`KILLED`** | $b(A)$ is the order of $\mathbf{1}$ in the sandpile group and superstable configurations biject with $\mathbb{Z}/D$ ($2^S = D + 3^K$), **but** restates $D \mid Q$ (`C4`), uses the identical group for every offset vector $d$ (`C3`), is sign-symmetric (`2 ↔ 3`), and fails at the floor (`0 / 20,000` superstable at `K = 41`; every $\{1, 2\}^K$ word admits sub-solution $f \equiv 1$). |
| **LLL Lattice Hunter (`Test 51`)** Exact integral LLL on linearized flat-word knapsack `A_j = ⌊jS/K⌋ + δ_j` | **`BARRIER PINPOINTED`** | Rediscovers `{17}` at `(7, 11-)` uniquely, but stalls for $K \ge 17$: **`K - 2` exact `ℤ`-syzygies** `2^{B_{j+1}-B_j} W_j - 3 W_{j+1} = 0` of norm $\sqrt{13} = 3.61$ and $5$ freeze $\lambda_1 = 3.61 = O(1)$ across $K = 29..53$, ternary alphabet drops CJLO threshold to $d_{\mathrm{crit}} \approx 0.41$–$0.45 < 0.631$, and real cycle deviations grow $\max|\delta_j| = 1 \to 2 \to 5$. |
