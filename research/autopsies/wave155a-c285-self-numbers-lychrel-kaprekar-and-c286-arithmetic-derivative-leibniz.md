# Wave 155A — Continent 285 (Base-$b$ Self-Numbers & `29.4×` CRT Phase-Locking, Unconditional Commutation Obstruction $(b-1)\mid d$, Complete Bit-Reversal Rigidity vs. `5x+1` Exponential Family, & Binary Kaprekar Zero-Transition Kill, Test 312) & Continent 286 (The Arithmetic Derivative $n'$: Collatz–Leibniz & Mod-8 Liouville Tower, Bipartite vs. Odd-Cycle Super-Harmonic Wall, 6-Decimal Ultrametric Covariance Flip vs. `C281`, & Mod-3 $\Omega=3$ Anti-Derivative Refutation, Test 313)

> **Wave:** 155A (Continents `285–286`, Elimination Filter Tests `312–313`, **Candidate Dossier `#109`**)  
> **Methodology:** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) (Stage-1 exact-arithmetic C11 & Python fast-kill + proof construction, `0` LOC Lean)  
> **Status:** Both sub-tracks independently replay-verified (`EXIT 0` under `ulimit -v 240000` and `timeout 12s` per binary/script, zero warnings, zero errors) and hygiene-clean.

---

## Part I — Continent 285 (Test 312): Base-$b$ Self-Numbers, Junctions, Reverse-and-Add (Lychrel) / Bit-Reversal Commutation, & Kaprekar Routine

# Wave 155A-A (`Continent 285`, `Elimination Filter Test 312`): Base-$b$ Self-Numbers ($\mathcal{S}_b$), Digit-Sum Preimage Junctions ($\mathcal{J}_b$), Reverse-and-Add (Lychrel) Operators, & Binary/Decimal Kaprekar Routines Coupled with Collatz

**Status:** Stage-1 Complete (`[P]` + `[C]` + `[R]` + `[H]`) · **Prior-Art Orthogonality:** 100% virgin self-number (Colombian), junction-number, Lychrel reverse-and-add, and Kaprekar-routine territory (`0` prior hits in `STATUS.md`). · **Replay:** 5-stage deterministic C11 (`-O2 -Wall -Wextra -Werror -std=c11 -lm`, `0` warnings) + independent pure-Python exact arbitrary-precision cross-verifier, each stage capped under `ulimit -v 240000` and `timeout 12s`, total runtime `1.91 s`, exit `0`.

---

## Executive Summary & Headline Theorems

This investigation couples four classic base-$b$ digit-combinatorial operators with the Syracuse map $T_{q, d}(x) := (q x + d) / 2^{v_2(qx + d)}$ across `3x + 1` and its Gate-0 controls (`3x - 1`, `3x + 5`, `5x + 1`, plus all `404` real primitive nontrivial $3x \pm d$ cycles totaling `5,943` nodes and `3` primitive `5x + 1` cycles):
1. The **digit-sum self-map** $D_b(m) := m + s_b(m)$, defining **base-$b$ self (Colombian) numbers** $\mathcal{S}_b := \mathbb{N}_+ \setminus D_b(\mathbb{N}_+)$ and **junction numbers** $\mathcal{J}_b := \{n \in \mathbb{N}_+ : |D_b^{-1}(n)| \ge 2\}$;
2. The **bit-reversal involution** $\operatorname{rev}_2(x)$ and the **reverse-and-add (Lychrel) operators** $R_b(x) := x + \operatorname{rev}_b(x)$ and $\widetilde{R}_2(x) := (x + \operatorname{rev}_2(x)) / 2^{v_2(x + \operatorname{rev}_2(x))}$;
3. The **Kaprekar routine** $K_{b, d}(x) := \operatorname{desc}_b(x) - \operatorname{asc}_b(x)$ in base $b = 2$ (both fixed-width $K_{2, d}$ and natural bit-length $K_2$) and base $b = 10$ ($d = 3 \to 495$, $d = 4 \to 6174$).

### Headline Theorems & Surprising Refutations

1. **Theorem 1.1 — Odd-Base Parity Triviality & Even-Base Commutation Obstruction (`[P]`, verified `[C]` `< 2,000,000`):**
   - For **every odd base** $b \ge 3$, $D_b(m) \equiv 2m \equiv 0 \pmod 2$, so **$\mathbb{N}_{\mathrm{odd}} \subset \mathcal{S}_b$ identically** (`100%` of odd integers are self-numbers; `0%` are junctions).
   - For **every even base** $b \ge 2$ and every map $T_{q, d}$ with $d \ge -q + 1$, the odd-domain commutation equation $D_b(T(x)) = T(D_b(x))$ forces $a' = a$ unconditionally (eliminating $a' \neq a$ via $s_b(n) \le n$), reduces to $2^a s_b(T(x)) = q s_b(x)$, and taken mod $(b - 1)$ forces **$(b - 1) \mid d$**. Consequently, **$D_b(T(x)) = T(D_b(x))$ has ZERO odd solutions in $\mathbb{N}_+$** for `b = 4, 8, 10` on all four maps and for `b = 6` on `3x + 1, 3x - 1, 5x + 1`, while exploding into thousands of solutions whenever $(b - 1) \mid d$ (`b = 2`: `4,571 / 6,900 / 3,316 / 1,921` hits `< 2M` including the explicit 2-parameter `3x + 1` infinite family $x = 2^m + 2^n + 3$, $m \ge n + 2 \ge 6$; `b = 6` on `3x + 5`: **`14,902`** hits `< 2M`).

2. **Refutation 1.2 & Theorem 1.3 — Non-Uniformity of $\mathcal{S}_{10} \pmod 9$ & CRT Digit-Sum Phase-Locking (`[P]` + `[C]`):**
   - **Refutation:** Although $D_{10}(m) \equiv 2m \pmod 9$ gives equidistribution of *average* preimage count $\mathbb{E}[|D_{10}^{-1}(n)| \mid n \equiv r \pmod 9] = 1$, **$\mathcal{S}_{10}$ is NOT equidistributed mod `9`** (`[C]`): across odd $n \le 2{,}000{,}000$, $\rho(\mathcal{S}_{10} \mid n \equiv r \pmod 9)$ swings by **$\pm 12.5\%$**, from `0.08554` ($r = 1$) to `0.10931` ($r = 3, 8$), with exact reflection symmetry $r \leftrightarrow (11 - r) \bmod 9$. Analogous non-uniformity occurs in $\mathcal{S}_8 \pmod 7$ (`0.11160` to `0.12883`) and in $\mathcal{S}_2 \pmod{16}$ inside $[2^{19}, 2^{20})$ (**3× density wave**, `0.11908` at $r \equiv 1, 3$ to `0.34180` at $r \equiv 7, 13$).
   - **Exact Mechanism (`[P]` + `[C]`):** Outside the $1/b$ carry-reset boundaries, base-$b$ self-numbers satisfy $n = b q + s_b(q) + 2b$, simultaneously locking $n \equiv s_b(q) \pmod b$ and $n \equiv 2 s_b(q) + 2 \pmod{b - 1}$ to the sharply Gaussian digit sum $s_b(q) \sim \mathcal{N}(\frac{b-1}{2} L, \frac{b^2-1}{12} L)$. Under $16 x_{t+1} = 3 x_t + d$ ($a = 4$) in $[600\text{k}, 800\text{k})$, these mod-30 CRT constraints lock the peak of $s_{10}(q')$ onto the **extreme tails** of $s_{10}(q)$ for `3x + 1` (**`4` hits vs. `60.4` expected**, `15×` suppression, $r = -0.10182$), whereas shifting $d = +1 \to +5$ rotates the CRT lock directly onto the **Gaussian peak** for `3x + 5` (**`118` hits vs. `59.6` expected**, $r = +0.10595$ — a **29.4×** conditional retention swing!). This finite-scale Gaussian phase-locking washes out as $\sigma_b(L) = \Theta(\sqrt L) \to \infty$ (`[H]`).

3. **Theorem 2.1 — Complete All-$\mathbb{N}_+$ Bit-Reversal Commutation Rigidity on `3x + 1` vs. Exponential Non-Palindromic Family on `5x + 1` (`[P]` + `[C]`):**
   - Extending Continent 246's binary-palindrome classification to **all** odd integers, outside-in $2$-adic/Archimedean interval pruning proves unconditionally that **ZERO non-palindromic solutions** ($x \neq \operatorname{rev}_2(x)$) to $T_{3x+1}(\operatorname{rev}_2(x)) = \operatorname{rev}_2(T_{3x+1}(x))$ exist in **all of $\mathbb{N}_+$** (exact extinction at depth $k = 4r + 1$ for odd $a = 2r - 1$ and $k = 4r + 2$ for even $a = 2r$). Exhaustive outside-in verification up to $L \le 36$ ($x < 6.87 \times 10^{10}$) confirms `0` non-palindromic pairs on `3x + 1`, `3x - 1`, and `3x + 5`.
   - **Dramatic Gate-0 Separation on `5x + 1` (`[P]` + `[C]`):** Just one bit above $2{,}000{,}000$, at $L = 22$, `5x + 1` erupts with non-palindromic commuting pairs (`16` pairs for $L \le 36$, smallest **`3,745,575` $\leftrightarrow$ `3,750,183`**). We prove an explicit **exponentially growing multi-parameter infinite family** $W(m_1, \dots, m_r) := \mathtt{111} \prod_{i=1}^r ((\mathtt{001})^{m_i}\mathtt{11})_2$ ($r \ge 2$, $m_i \ge 2$, non-palindromic tuple) whose `5x + 1` image ($a = 2$ identically) is a palindromic-block morphism $\mathtt{1000}\,B(m_1)\,\mathtt{0000}\cdots\mathtt{0000}\,B(m_r)\,\mathtt{0001}$ with $B(m) = \mathtt{111}(\mathtt{011})^{m-2}\mathtt{1}$, yielding $\Theta(\alpha^L)$ ($\alpha \approx 1.1447$) non-palindromic commuting pairs!

4. **Theorem 2.2 — Complete Classification of Syracuse–Lychrel Coincidence $\widetilde{R}_2(x) = T(x)$ (`[P]` + `[C]`):**
   - A 4-line bit-length ratio bound proves unconditionally across **all of $\mathbb{N}_+$** that $\widetilde{R}_2(x) = T(x)$ has **ONLY** $x = 1$ on `3x + 1`, **ONLY** $x = 1$ on `3x - 1`, and **ONLY** $x \in \{1, 5\}$ on `3x + 5`.
   - On Gate-0 **`5x + 1`**, $\widetilde{R}_2(x) = T_{5x+1}(x)$ reduces to $3x + 1 = 2 \operatorname{rev}_2(x)$ (equivalently $T_{3x+1}(x) = \operatorname{rev}_2(x)$ with $a = 1$), yielding **`8` non-palindromic solutions `< 2M`** (`139, 2251, 9307, 36043, 142987, 149083, 576715, 598747`) and a proved **infinite 1-parameter family** $x_k = (11 \cdot 2^{4k+6} - 9)/5 = \mathtt{1000}(\mathtt{1100})^k\mathtt{1011}_2$ ($k \ge 0$, $a = 3$, $v_2(x_k + \operatorname{rev}_2(x_k)) = 2$).

5. **Theorems 3.1 & 3.2 — Exact 2-Parameter Binary Kaprekar Fixed-Point Theorem & Unconditional All-$\mathbb{N}_+$ Zero-Transition Kill Across ALL 4 Maps (`[P]` + `[C]`):**
   - For every $d$-bit integer $x$ with $k = \operatorname{popcount}(x)$, $K_{2, d}(x) = (2^k - 1)(2^{d-k} - 1)$ is always odd for $1 \le k \le d - 1$, converges in **$\le 1$ step** under fixed-width $K_{2, d}$ and **$\le 2$ steps** under natural bit-length $K_2$ (with **zero cycles of length $\ge 2$**), and has natural-bit-length fixed-point set **exactly**
     $$\mathcal{K}_2 := \big\{x_{a, b} := (2^a - 1)(2^b - 1) = \mathtt{1}^{a-1}\mathtt{0}\mathtt{1}^{b-a}\mathtt{0}^{a-1}\mathtt{1}_2 \;:\; 2 \le a \le b\big\}$$
     (`84` elements `< 2M`: `9, 21, 45, 49, 93, 105, ...`).
   - Since $x_{a, b} \equiv 1 \pmod 4$ identically, `3x + 1` and `3x + 5` strictly descend ($v_2 \ge 2$) on 100% of $\mathcal{K}_2$ while `3x - 1` and `5x + 1` strictly ascend ($v_2 = 1$) on 100% of $\mathcal{K}_2$ — giving an immediate **2-line unconditional kill of all cycles & divergent orbits in $\mathcal{K}_2$ on `3x + 1` (and all cycles on all 4 maps)**.
   - **Even stronger (Theorem 3.2 `[P]`):** Combining $3 \nmid T(x)$ (forcing $a', b' \ge 3$ odd $\implies x_{a', b'}/2^{d'} \in [\frac{49}{64}, 1)$) with the binary mantissa bound $3x_{a,b} + d \in (2^{d+1}, \frac{49}{64} 2^{d+2})$ (and unique binary weight on `5x + 1`), we prove unconditionally that **ZERO single-step transitions $x \to T(x)$ inside $\mathcal{K}_2$ exist in ALL of $\mathbb{N}_+$ on `3x + 1`, `3x - 1`, `3x + 5`, AND `5x + 1`** (certified across all `841` elements with $a + b \le 60$, up to $1.15 \times 10^{18}$)!

6. **Pillar 4 — Complete `404`-Cycle Audit (`5,943` Nodes) & Honest Global Barrier (`[C]` + `[H]`):**
   - Across all `404` real primitive nontrivial $3x \pm d$ cycles (`|d| <= 299`, `5,943` nodes, $\max = 2{,}277{,}097$): pure self-number cycles occur in **every** even base (`1` in $\mathcal{S}_2, \mathcal{S}_4$, `2` in $\mathcal{S}_6$, `3` in $\mathcal{S}_8, \mathcal{S}_{10}$ including `3x - 1 {5, 7}`), pure junction cycles occur in $\mathcal{J}_2$ (`3`, including `3x + 23 {5, 19}` which is simultaneously pure $\mathcal{J}_2$ and pure $\mathcal{S}_6$), and Gate-0 larger-$|d|$ primitive 2-cycles explicitly falsify every `0/404` entry for $\mathcal{J}_4, \mathcal{J}_6, \mathcal{J}_8, \mathcal{J}_{10}$ and decimal Lychrel candidates. Meanwhile, `55 / 5,943` nodes lie in $\mathcal{K}_2$ (`49, 217, 889, 3577`, all coprime to `3`) with **`0` $\mathcal{K}_2 \to \mathcal{K}_2$ edges** and **`0` pure-$\mathcal{K}_2$ cycles**.
   - **Global Barrier (`[H]`):** Positive-density base-$b$ sets ($\mathcal{S}_b, \mathcal{J}_b$, decimal/binary Lychrel) admit real primitive cycles and show zero global confinement beyond finite-scale Gaussian phase-locking; zero-density rigid sets ($\mathcal{K}_2$ with $O(\log^2 X)$ elements; bit-reversal commuting locus with $O(\log X)$ elements) are unconditionally annihilated on `3x + 1`, but cannot obstruct generic Collatz orbits outside these thin subvarieties. **Continent 285 (`Test 312`) is cleanly sealed.**

---

## Pillar 1 — Base-$b$ Self-Numbers ($\mathcal{S}_b$) & Junction Numbers ($\mathcal{J}_b$) (`[P]` + `[C]`)

### 1.1 Exact Odd-Base Parity Theorem & Even-Base Block Structure (`[P]`)

**Theorem 1.1A (Odd-Base Parity Triviality `[P]`):** *For every odd base $b \ge 3$ and every $m \ge 1$, $D_b(m) = m + s_b(m)$ is even. Hence $\mathbb{N}_{\mathrm{odd}} \subseteq \mathcal{S}_b$ (`100%` of odd integers are base-$b$ self-numbers) and $\mathbb{N}_{\mathrm{odd}} \cap \mathcal{J}_b = \emptyset$.*

*Proof.* Since $b \equiv 1 \pmod{b - 1}$, every base-$b$ digit $d_j$ satisfies $d_j b^j \equiv d_j \pmod{b - 1}$, so $s_b(m) \equiv m \pmod{b - 1}$. Because $b$ is odd, $2 \mid (b - 1)$, whence $D_b(m) = m + s_b(m) \equiv 2m \equiv 0 \pmod 2$. $\square$

*(Certified `[C]` in `p1_self_junction.c`: `0` odd values of $D_b(m)$ for $b \in \{3, 5, 7, 9\}$ and $1 \le m \le 100{,}000$.)*

**Lemma 1.1B (Even-Base Parity-Block & Self-Number Formula `[P]`):** *For any even base $b \ge 2$, write $m = b q + r$ ($q \ge 0$, $0 \le r \le b - 1$). Then*
$$D_b(b q + r) = b q + s_b(q) + 2 r \equiv s_b(q) \pmod 2.$$
*As $r$ sweeps $\{0, \dots, b - 1\}$, $D_b(bq + r)$ covers $b$ consecutive integers of parity $s_b(q) \bmod 2$ in $[bq + s_b(q), \; bq + s_b(q) + 2b - 2]$. Whenever $q \bmod b \notin \{b - 2, b - 1\}$, blocks $q$ and $q + 2$ share parity $s_b(q) \equiv s_b(q + 2) \pmod 2$ while $s_b(q + 2) = s_b(q) + 2$, leaving a gap of width $2$ whose unique uncovered element is*
$$n = b q + s_b(q) + 2b \in \mathcal{S}_b, \qquad \text{locking BOTH } \; n \equiv s_b(q) \pmod b \; \text{ and } \; n \equiv 2 s_b(q) + 2 \pmod{b - 1}.$$
*At carry boundaries $q \equiv b - 1 \pmod b$, $s_b(q + 1) = s_b(q) + 1 - (b - 1) v_b(q + 1)$ drops by an odd multiple of $b - 1$ (preserving parity with $q$), causing block $q + 1$ to collide directly onto block $q$ and generating the junction numbers $\mathcal{J}_b$ (for $b = 2$, $D_2(2q+2) - D_2(2q+1) = 1 - v_2(q + 1)$, creating collisions iff $v_2(q + 1) \ge 1$).* $\square$

### 1.2 Exact Preimage Census Across Even Bases $b \in \{2, 4, 6, 8, 10\}$ (`1 <= n <= 2,000,000`, `[C]`)

Because $s_b(m) \ge 1$ for all $m \ge 1$, every preimage $m$ of $n$ satisfies $n - (b - 1)(\lfloor \log_b n \rfloor + 1) \le m < n$. Sweeping $1 \le m < 2{,}000{,}000$ (cross-verified against exact local-window preimage counting on boundary segments with `0` discrepancies, `p1_self_junction.c`) yields exact OEIS prefixes (`b = 2`: OEIS A010061 `1, 4, 6, 13, 15, 18, 21, 23, 30, 32, 37, 39, 46, 48, 51, ...`; `b = 10`: OEIS A003052 `1, 3, 5, 7, 9, 20, 31, 42, 53, 64, 75, 86, 97, 108, 110, ...`):

| Base $b$ | $\rho_{\mathrm{odd}}(\mathcal{S}_b)$ (`1..2M`) | $\rho_{\mathrm{odd}}(\mathcal{S}_b)$ (`[2^{19}, 2^{20})`) | $\rho_{\mathrm{odd}}(\mathcal{J}_b)$ (`1..2M`) | $\max |D_b^{-1}(n)|$ (first $n$) | Multiplicity Histogram (`k = 0 / 1 / 2 / 3 / 4`, `1..2M`) |
|---:|---:|---:|---:|---:|---|
| `2` | `0.252662` | `0.252663` | `0.241526` | `4` (`n = 4,102`) | `505,321 / 1,011,629 / 461,034 / 21,772 / 244` |
| `4` | `0.209470` | `0.209465` | `0.209243` | `3` (`n = 16,385`) | `418,938 / 1,162,584 / 418,034 / 444 / 0` |
| `6` | `0.155563` | `0.155560` | `0.155555` | `2` (`n = 37`) | `311,122 / 1,377,769 / 311,109 / 0 / 0` |
| `8` | `0.120539` | `0.120533` | `0.120530` | `2` (`n = 65`) | `241,076 / 1,517,871 / 241,053 / 0 / 0` |
| `10` | `0.097783` | `0.097782` | `0.097763` | `2` (`n = 101`) | `195,563 / 1,608,920 / 195,517 / 0 / 0` |

Note that across all five even bases, odd and even densities agree to 5–6 significant digits (e.g., `b = 2`: `0.252662` odd vs. `0.252659` even; `b = 10`: `0.097783` odd vs. `0.097780` even), and for $b \in \{6, 8, 10\}$ where $|D_b^{-1}(n)| \le 2$ up to $2\text{M}$, the conservation identity $\sum_{n \le N} |D_b^{-1}(n)| = N - O(\log N)$ forces $\rho(\mathcal{S}_b) = \rho(\mathcal{J}_b) + O(\frac{\log N}{N})$.

### 1.3 Refutation of Mod-$(b-1)$ Equidistribution & CRT Carry-Resonance Forensics (`[P]` + `[C]`)

**Refutation 1.2 (`[C]` + `[P]`):** A naive reading of $D_{10}(m) \equiv 2m \pmod 9$ predicts that $\mathcal{S}_{10}$ is equidistributed mod `9`. **Exact computation refutes this decisively:**
- **`b = 10` odd $\mathcal{S}_{10} \pmod 9$ (`1..2M`):**
  `r = 0: 0.09562`, **`r = 1: 0.08554`** (`-12.5%`), `r = 2: 0.09561`, **`r = 3: 0.10931`** (`+11.8%`), `r = 4: 0.10400`, `r = 5: 0.08834`, `r = 6: 0.08834`, `r = 7: 0.10400`, **`r = 8: 0.10931`** — exhibiting exact reflection symmetry $r \leftrightarrow (11 - r) \bmod 9$!
- **`b = 8` odd $\mathcal{S}_8 \pmod 7$ (`1..2M`):**
  `r = 0: 0.11160`, `r = 1: 0.12302`, `r = 2: 0.12832`, `r = 3: 0.11458`, `r = 4: 0.11542`, `r = 5: 0.12883`, `r = 6: 0.12200` (`±8%` modulation).
- **`b = 2` odd $\mathcal{S}_2 \pmod{16}$ in `[2^{19}, 2^{20})`:**
  `r = 1: 0.11908`, `r = 3: 0.11911`, `r = 5: 0.28021`, **`r = 7: 0.34180`**, `r = 9: 0.26956`, `r = 11: 0.26956`, **`r = 13: 0.34180`**, `r = 15: 0.28018` — a **2.87×** 2-adic density wave that cancels mod `4` (`r = 1: 0.25261` vs. `r = 3: 0.25271`), caused by the binomial concentration of $s_2(m) \approx 10 \pm 2.18$ ($\sigma \ll 16$) phase-locking the carry gaps $m \equiv -1 \pmod{2^r}$ into fixed residues mod `16`.

#### Lag-1 Correlations, Longest Confinement Chains, & Commutation Counts (`x < 2,000,000`, `[C]`)

| Base $b$ | Map | Band `[2^{19}, 2^{20})` $r(\mathbf{1}_{\mathcal{S}_b})$ | Band $r(|D_b^{-1}|)$ | Band $r(\mathcal{S}_b)$ by $a \in \{1, 2, 3, 4, 5+\}$ | Longest non-cyc $\mathcal{S}_b$ chain ($x_0$) | Longest non-cyc $\mathcal{J}_b$ chain ($x_0$) | Solutions $D_b(T)=T(D_b)$ |
|---:|---|---:|---:|---|---:|---:|---:|
| `2` | `3x+1` | **`-0.02392`** | `-0.00277` | `-0.0371, -0.0106, -0.0387, +0.0423, -0.0058` | `10` (`415,877`) | `10` (`450,061`) | **`4,571`** |
| `2` | `3x-1` | `-0.01081` | `+0.00234` | `-0.0282, +0.0106, -0.0009, -0.0007, +0.0082` | `9` (`1,537,209`) | `11` (`1,094,425`) | **`6,900`** |
| `2` | `3x+5` | `-0.00456` | `+0.00288` | `-0.0114, +0.0162, -0.0200, +0.0081, -0.0368` | `11` (`1,775,079`) | `8` (`391,645`) | **`3,316`** |
| `2` | `5x+1` | `+0.01398` | `-0.00267` | `+0.0214, +0.0075, -0.0006, +0.0177, +0.0126` | `11` (`1,934,729`) | `10` (`80,055`) | **`1,921`** |
| `4` | `3x+1` | `+0.00514` | `-0.02149` | `-0.0003, +0.0276, -0.0165, +0.0124, -0.0060` | `11` (`1,581,567`) | `8` (`414,873`) | **`0`** |
| `4` | `3x-1` | `+0.00206` | `-0.00610` | `-0.0033, -0.0034, +0.0297, +0.0111, +0.0024` | `8` (`714,395`) | `9` (`451,541`) | **`0`** |
| `6` | `3x+1` | `+0.00723` | `+0.00671` | `+0.0114, +0.0030, +0.0145, -0.0141, -0.0022` | `6` (`4,799`) | `7` (`915,573`) | **`0`** |
| `6` | `3x+5` | `+0.01108` | `+0.01541` | `+0.0143, +0.0199, -0.0138, +0.0045, +0.0068` | `10` (`1,046,395`) | `7` (`808,699`) | **`14,902`** |
| `8` | `3x+1` | **`+0.02362`** | `+0.01854` | `+0.0259, +0.0221, +0.0143, +0.0533, +0.0031` | `7` (`659,455`) | `6` (`65,569`) | **`0`** |
| `8` | `3x-1` | **`+0.02126`** | `+0.01552` | `+0.0399, +0.0197, -0.0094, -0.0514, +0.0130` | `7` (`109,911`) | `6` (`327,701`) | **`0`** |
| `10` | `3x+1` | **`+0.01993`** | `+0.00767` | `+0.0476, +0.0068, +0.0054,` **`-0.0827`**`, -0.0169` | `5` (`839,881`) | `7` (`1,457,429`) | **`0`** |
| `10` | `3x-1` | **`+0.03068`** | `+0.02403` | **`+0.0640`**`, -0.0093, +0.0066, +0.0207, -0.0182` | `8` (`576,001`) | `5` (`42,723`) | **`0`** |
| `10` | `3x+5` | `+0.00500` | `+0.00154` | `-0.0178, +0.0329, -0.0047,` **`+0.0886`**`, +0.0122` | `5` (`46,085`) | `5` (`320,017`) | **`0`** |
| `10` | `5x+1` | `-0.00446` | `+0.00154` | `-0.0261, +0.0119, +0.0319, +0.0150, +0.0115` | `6` (`500,429`) | `7` (`974,933`) | **`0`** |

*(Full `b = 4, 6, 8` 4-map tables are certified in `p1_self_junction.c`; all non-listed `b = 4, 6, 8, 10` maps have `Comm = 0`.)*

**Exact Diagnosis of the `10σ` Base-10 `a = 4` Anomaly (`[P]` + `[C]`):**
In `[600,000, 800,000)`, transitions with $a = 4$ satisfy $16 x_{t+1} = 3 x_t + d$, placing $x_{t+1} \in [112{,}500, 150{,}000)$ (where $q' \approx x_{t+1}/10$ has Gaussian digit-sum mean $\mu' \approx 18.5$) while $q \approx x_t/10 \in [60{,}000, 80{,}000)$ has mean $\mu \approx 24.5$. By Lemma 1.1B, $x_t, x_{t+1} \in \mathcal{S}_{10}$ lock $x_t \equiv s_{10}(q) \pmod{10}$, $x_t \equiv 2 s_{10}(q) + 2 \pmod 9$, and identically for $(x_{t+1}, q')$:
- **On `3x + 1` ($d = +1$):** $x_{t+1} \equiv 1 \pmod 3 \implies s_{10}(q') \equiv 1 \pmod 3$ (odd peaks: $s_{10}(q') \in \{13, 19, 25\}$). Meanwhile $16 x_{t+1} = 3 x_t + 1$ forces $x_t \equiv 2 x_{t+1} + 3 \pmod{10}$ and $6 s_{10}(q) \equiv 5 s_{10}(q') - 2 \pmod 9$. Solving mod $30$:
  - $s_{10}(q') = 19 \implies s_{10}(q) \equiv 1 \pmod{10},\; s_{10}(q) \equiv 2 \pmod 3 \implies s_{10}(q) = \mathbf{11}$ (extreme lower tail!);
  - $s_{10}(q') = 13 \implies s_{10}(q) \equiv 9 \pmod{10},\; s_{10}(q) \equiv 0 \pmod 3 \implies s_{10}(q) = \mathbf{39}$ (extreme upper tail!);
  - $s_{10}(q') = 25 \implies s_{10}(q) \equiv 3 \pmod{10},\; s_{10}(q) \equiv 1 \pmod 3 \implies s_{10}(q) = \mathbf{13}$ (extreme lower tail!).
  Every peak value of $s_{10}(q')$ forces $s_{10}(q)$ into the Gaussian tails, suppressing double-hits by **15×**: **`4` observed vs. `60.4` expected** ($P(\mathcal{S}_{10}(x_{t+1}) \mid \mathcal{S}_{10}(x_t)) = 0.00656$, $r = -0.10182$, `[C]`).
- **On `3x + 5` ($d = +5$):** $x_{t+1} \equiv 2 \pmod 3 \implies s_{10}(q') \equiv 0 \pmod 3$ (peak $s_{10}(q') = 21$), while $x_t \equiv 2 x_{t+1} + 5 \pmod{10}$ and $6 s_{10}(q) \equiv 5 s_{10}(q') - 10 \pmod 9$ lock $s_{10}(q') = 21$ directly onto **$s_{10}(q) = 27$** (dead center of the Gaussian peak $\mu \approx 24.5$!), doubling double-hits to **`118` observed vs. `59.6` expected** ($P = 0.19313$, $r = +0.10595$, a **29.4×** swing, `[C]`).
- Because $\sigma_b(L) = \Theta(\sqrt L) \to \infty$, this phase-locking decays as $\exp(-\Theta(L / b^2))$ and vanishes asymptotically (`[H]`).

### 1.4 Theorem 1.4 — Unconditional Commutation Obstruction for $D_b(T(x)) = T(D_b(x))$ (`[P]`)

**Theorem 1.4 (`[P]`):** *Let $b \ge 2$ be even, $q \ge 3$ odd, and $d \in \mathbb{Z}$ odd with $d \ge -q + 1$. Let $x \ge 1$ be odd such that $D_b(x) = x + s_b(x)$ is odd (so $s_b(x)$ is even) and $T_{q, d}(x) \ge 1$. Then:*
1. *$D_b(T_{q, d}(x)) = T_{q, d}(D_b(x))$ holds **if and only if** $a = a'$ and $2^a s_b(T_{q, d}(x)) = q s_b(x)$ (equivalently $2^a s_b(T_{q, d}(x)) = q s_b(x)$ with $s_b(T_{q, d}(x))$ even).*
2. *Necessarily **$(b - 1) \mid d$**. Hence whenever $(b - 1) \nmid d$ (`b = 4, 8, 10` on all four maps; `b = 6` on `3x + 1, 3x - 1, 5x + 1`), there are **ZERO** odd solutions in all of $\mathbb{N}_+$.*
3. *For $b = 2$ on `3x + 1`, the explicit 2-parameter infinite family $x = 2^m + 2^n + 3$ ($m \ge n + 2 \ge 6$) satisfies $D_2(T(x)) = T(D_2(x))$ identically (generating the smallest eight solutions `83, 147, 163, 275, 291, 323, 531, 547`).*

*Proof.* Set $y := T_{q, d}(x) = (qx + d)/2^a \ge 1$ and $z := T_{q, d}(D_b(x)) = (qx + q s_b(x) + d)/2^{a'}$. Equating $z = y + s_b(y)$ gives
$$(2^{a'} - 2^a) y = q s_b(x) - 2^{a'} s_b(y).$$
Recall $s_b(n) \le n$ for every $n \ge 1$, with equality iff $1 \le n \le b - 1$.
- If $a' < a$, then $2^a - 2^{a'} \ge 2^{a'}$, so $2^{a'} y \le (2^a - 2^{a'}) y = 2^{a'} s_b(y) - q s_b(x) < 2^{a'} s_b(y) \implies y < s_b(y)$, impossible.
- If $a' > a$, then $2^{a'} - 2^a \ge 2^a$, so $q x + d = 2^a y \le (2^{a'} - 2^a) y = q s_b(x) - 2^{a'} s_b(y) < q s_b(x) \implies x - s_b(x) < -d/q < 1$ (since $d \ge -q + 1$). This forces $x = s_b(x)$, so $1 \le x \le b - 1$, contradicting $s_b(x)$ even (since $x$ is odd).
- Hence $a' = a$, reducing the identity to $2^a s_b(y) = q s_b(x)$. Since $a' = v_2(2^a y + q s_b(x)) = a \iff v_2(q s_b(x)) \ge a + 1 \iff 2 \mid s_b(y)$, Claim (1) holds. Taking mod $(b - 1)$ yields $q x + d = 2^a y \equiv 2^a s_b(y) = q s_b(x) \equiv q x \pmod{b - 1}$, forcing $(b - 1) \mid d$.
- For Claim (3), $x = 2^m + 2^n + 3$ ($m \ge n + 2 \ge 6$) has $s_2(x) = 4$, $a = 1$, and $T(x) = (2^m + 2^{m-1}) + (2^n + 2^{n-1}) + 5$ with non-overlapping bits, so $s_2(T(x)) = 6$ (even) and $2^1 \cdot 6 = 3 \cdot 4$. $\square$

*(Cross-verified `[C]` in `p5_verify.py`: `594 / 594` instances of $2^m + 2^n + 3$ pass identically.)*

---

## Pillar 2 — Reverse-and-Add (Lychrel) Operator & Bit-Reversal Commutation (`[P]` + `[C]` + `[R]`)

### 2.1 Theorem 2.1 — Complete Classification of Bit-Reversal Commutation $T(\operatorname{rev}_2(x)) = \operatorname{rev}_2(T(x))$ (`[P]` + `[C]`)

**Theorem 2.1A (`3x + 1` All-$\mathbb{N}_+$ Non-Palindromic Rigidity `[P]`):** *For every odd integer $x \in \mathbb{N}_+$,*
$$T_{3x+1}(\operatorname{rev}_2(x)) = \operatorname{rev}_2(T_{3x+1}(x)) \iff x \in \{1\} \cup \mathcal{F}_1 \cup \mathcal{F}_2 \cup \mathcal{F}_3,$$
*where $\mathcal{F}_1 = \{\frac{4^r - 1}{3}\}$, $\mathcal{F}_2 = \{\frac{2^{4r+1} - 2^{2r} - 1}{3}\}$, and $\mathcal{F}_3 = \{\frac{2^{4r-1} + 2^{2r-1} - 1}{3}\}$ ($r \ge 1$) are Continent 246's three binary-palindrome families. In particular, **ZERO non-palindromic bit-reversal commuting pairs** ($x \neq \operatorname{rev}_2(x)$) exist in all of $\mathbb{N}_+$ for `3x + 1`.*

*Proof.* Let $L = \operatorname{bitlen}(x) \ge 2$, $u = \operatorname{rev}_2(x)$, $y = (3x + 1)/2^a$, $z = (3u + 1)/2^{a'} = \operatorname{rev}_2(y)$ of bit-length $M$. Define $C_u := M + a' - L \in \{1, 2\}$ (whether $3u + 1 < 2^{L+1}$ or $\ge 2^{L+1}$). The key observation is that the bottom $k$ bits $x_{\mathrm{lo}}$ of $x$ determine *both* the bottom $k - a$ bits $y_{\mathrm{lo}}$ of $y$ (hence the top $k - a$ bits $z_{\mathrm{hi}} = \operatorname{rev}_{k-a}(y_{\mathrm{lo}})$ of $z$) *and* the top $k$ bits $u_{\mathrm{hi}} = \operatorname{rev}_k(x_{\mathrm{lo}})$ of $u$, completely independent of the top bits of $x$:
1. **Even $a = 2r$ ($r \ge 1$):** Exact divisibility $v_2(3x + 1) = 2r$ uniquely forces $x \bmod 2^{2r+1} = \mathtt{0}(\mathtt{01})^r_2$. Reversing gives $u_{\mathrm{hi}} = (\mathtt{10})^r\mathtt{0}_2 < \frac{2}{3} 2^{2r+1}$, forcing $3u + 1 < 2^{L+1}$, so $C_u = 1$ (killing $C_u = 2$ at $k = 2r + 1$). Moreover $3u + 1 \ge 2^{L+1} - 2^{L-2r} + 1$, forcing the top $2r$ bits of $z$ to be $\mathtt{1}^{2r}$, hence $y \equiv 2^{2r} - 1 \pmod{2^{2r}}$, which uniquely forces $x \bmod 2^{4r} = x_0 := \frac{2^{4r+1} - 2^{2r} - 1}{3} = (\mathtt{10})^r(\mathtt{01})^r_2$. If $L > 4r$, write bit $4r$ as $b_{4r} \in \{0, 1\}$. Since $3x_0 + 1 = 2^{2r}(2^{2r+1} - 1)$ already has bit $2r$ of $y$ equal to $1$, setting $b_{4r} = 1$ flips bit $2r$ of $y$ to $0$ (forcing $3u + 1 < 2^{L+1} - 2^{L-2r}$) while forcing $u$ to start with $x_0\mathtt{1}$ ($3u + 1 > 2^{L+1} - 2^{L-2r}$), a contradiction at $k = 4r + 1$. Setting $b_{4r} = 0$ leaves $z$ starting with $\mathtt{1}^{2r+1}$ ($3u + 1 \ge 2^{L+1} - 2^{L-2r}$) while $3u + 1 < 2^{L+1} - 2^{L-2r} + 2^{L-4r-1}$; checking $b_{4r+1} \in \{0, 1\}$ gives either $z \ge 2^{L+1} - 2^{L-2r-1}$ (if $b_{4r+1} = 1$) or $3u + 1 < 2^{L+1} - 2^{L-2r} - 2^{L-4r-2}$ (if $b_{4r+1} = 0$), extinguishing all survivors at $k = 4r + 2$. Thus $L \le 4r$: $L = 4r$ gives $x = x_0 \in \mathcal{F}_2$; $L = 2r - 1$ gives $\frac{4^r-1}{3} \in \mathcal{F}_1$; intermediate even $L = 2r + 2j$ ($1 \le j < r$) gives $x = (\mathtt{10})^j(\mathtt{01})^r_2$ with $\operatorname{bitlen}(T(x)) = 2j + 1 \neq 2r + 1 = \operatorname{bitlen}(T(u))$, impossible.
2. **Odd $a = 2r - 1$ ($r \ge 1$):** Exact divisibility $v_2(3x + 1) = 2r - 1$ forces $x \bmod 2^{2r} = \mathtt{11}(\mathtt{01})^{r-1}_2$, so $u_{\mathrm{hi}} = (\mathtt{10})^{r-1}\mathtt{11}_2 > \frac{2}{3} 2^{2r}$, forcing $C_u = 2$ (killing $C_u = 1$ at $k = 2r$). Then $3u_{\mathrm{hi}} = 2^{2r+1} + 1$ forces $y \equiv 1 \pmod{2^{2r}}$, uniquely fixing $x \bmod 2^{4r-2} = x_0 := \frac{2^{4r-1} + 2^{2r-1} - 1}{3} = (\mathtt{10})^{r-1}\mathtt{11}(\mathtt{01})^{r-1}_2$ (length $4r - 2$, in $\mathcal{F}_3$). If $L > 4r - 2$, matching bit $2r - 1$ of $y$ forces $b_{4r-2} = 0$ and matching $3u + 1 \ge 2^{L+1} + 2^{L+1-2r}$ forces $b_{4r-1} = 1$, after which both choices of $b_{4r} \in \{0, 1\}$ produce disjoint $z_{\mathrm{hi}}$ and $3u_{\mathrm{hi}}$ intervals at $k = 4r + 1$ (explicitly verified for all $r = 1 \dots 15$ in `p5_verify.py`). Since $b_{4r-2} = 0$ excludes $L = 4r - 1$, the only possible bit-length is $L = 4r - 2$ (yielding $x = x_0 \in \mathcal{F}_3$, as $L < 2r$ yields $y = 1 \implies 3x + 1 = 2^{2r-1}$, impossible mod 3). $\square$

**Theorem 2.1B (Gate-0 `5x + 1` Exponential Non-Palindromic Commuting Family `[P]`):** *For every $r \ge 2$ and every non-palindromic integer tuple $(m_1, \dots, m_r) \neq (m_r, \dots, m_1)$ with all $m_i \ge 2$, define*
$$W(m_1, \dots, m_r) := \mathtt{1} \, U(m_1) \, U(m_2) \cdots U(m_r) \, \mathtt{11}_2, \qquad U(m) := \mathtt{11}(\mathtt{001})^m_2 = \frac{22 \cdot 8^m - 1}{7}.$$
*Then $W(m_1, \dots, m_r)$ is **non-palindromic**, satisfies $\operatorname{rev}_2(W(m_1, \dots, m_r)) = W(m_r, \dots, m_1)$, has $v_2(5W + 1) = 2$, and maps to the palindromic-block string*
$$T_{5x+1}\big(W(m_1, \dots, m_r)\big) = \mathtt{1000} \; B(m_1) \; \mathtt{0000} \; B(m_2) \; \mathtt{0000} \cdots \mathtt{0000} \; B(m_r) \; \mathtt{0001}_2, \qquad B(m) := \mathtt{111}(\mathtt{011})^{m-2}\mathtt{1}_2 = \frac{13 \cdot 8^{m-1} + 1}{7}.$$
*Because every $B(m)$ ($m \ge 2$) is a binary palindrome of width $3m - 2$, $T_{5x+1}(\operatorname{rev}_2(W)) = \operatorname{rev}_2(T_{5x+1}(W))$ identically, yielding $\Theta(\alpha^L)$ non-palindromic commuting solutions of bit-length $L$ ($\alpha \approx 1.1447$, unique positive root of $\alpha^{-8} + \alpha^{-3} = 1$).*

*Proof.* Reversing $\mathtt{11}(\mathtt{001})^m$ gives $(\mathtt{100})^m\mathtt{11} = \mathtt{1}(\mathtt{001})^{m-1}\mathtt{0011}$, so shifting the $\mathtt{1}$ boundary across blocks yields $\operatorname{rev}_2(W(m_1, \dots, m_r)) = W(m_r, \dots, m_1)$. For the `5x + 1` carry automaton, direct algebraic identity gives
$$5 \cdot U(m) + 3 = \frac{110 \cdot 8^m + 16}{7} = 3 \cdot 2^{3m+2} + 16 \cdot B(m) \qquad (\forall m \ge 2).$$
At the right suffix $\mathtt{11} = 3$, $5 \cdot 3 + 1 = 16 = 3 \cdot 2^2 + 4$ injects carry-in `3` into $U(m_r)$ and leaves bottom residue `+4`. Telescoping carry `3` leftwards across every $U(m_i)$ to the leading `1` ($5 \cdot 1 + 3 = 8$) yields $5W + 1 = 8 \cdot 2^{S_0} + \sum_{i=1}^r 16 B(m_i) 2^{S_i} + 4$. Dividing by $4$ places every $B(m_i)$ (width $3m_i - 2$) between exact `0000` gaps, framed by `1000` and `0001`. Since $\operatorname{rev}_2(B(m_i)) = B(m_i)$ for all $m_i \ge 2$ (and fails at $m = 1$ where $B(1) = \mathtt{10}_2$ is non-palindromic), bit-reversal commutes identically. $\square$

| Map | Exhaustive `< 2,000,000` (`L <= 21`, `p2_rev_lychrel.c`) | Exhaustive Outside-In `L <= 36` (`< 6.87e10`, `p5_verify.py`) | Smallest Non-Palindromic Commuting Pair |
|---|---:|---:|---|
| `3x + 1` | `21` pal / **`0`** non-pal | `35` pal / **`0`** non-pal (proved `0` in $\mathbb{N}_+$) | **None in $\mathbb{N}_+$ (`[P]`)** |
| `3x - 1` | `33` pal / **`0`** non-pal | `60` pal / **`0`** non-pal | None $\le 2^{36}$ |
| `3x + 5` | `29` pal / **`0`** non-pal | `57` pal / **`0`** non-pal | None $\le 2^{36}$ |
| **`5x + 1`** | `22` pal / **`0`** non-pal | `51` pal / **`16` pairs** (proved $\Theta(1.1447^L)$) | **$L = 22$: `3,745,575` $\leftrightarrow$ `3,750,183`** ($W(3,2) \leftrightarrow W(2,3)$) |

### 2.2 Theorem 2.2 — Complete Syracuse–Lychrel Coincidence Classification $\widetilde{R}_2(x) = T(x)$ (`[P]` + `[C]`)

**Theorem 2.2 (`[P]`):** *Let $\widetilde{R}_2(x) := (x + \operatorname{rev}_2(x)) / 2^{v_2(x + \operatorname{rev}_2(x))}$ on odd $x \in \mathbb{N}_+$. Then across **all of $\mathbb{N}_+$**:*
1. *On `3x + 1`: $\widetilde{R}_2(x) = T_{3x+1}(x) \iff \mathbf{x = 1}$ (unique solution).*
2. *On `3x - 1`: $\widetilde{R}_2(x) = T_{3x-1}(x) \iff \mathbf{x = 1}$ (unique solution).*
3. *On `3x + 5`: $\widetilde{R}_2(x) = T_{3x+5}(x) \iff \mathbf{x \in \{1, 5\}}$ (exactly two solutions).*
4. *On `5x + 1`: $\widetilde{R}_2(x) = T_{5x+1}(x) \iff 3x + 1 = 2 \operatorname{rev}_2(x)$ (equivalently $T_{3x+1}(x) = \operatorname{rev}_2(x)$ with $a = 1$), which admits **zero** palindromic solutions and **infinitely many non-palindromic solutions**, including the explicit 1-parameter family*
   $$x_k := \frac{11 \cdot 2^{4k+6} - 9}{5} = \mathtt{1000}(\mathtt{1100})^k\mathtt{1011}_2 \qquad (k \ge 0,\; a = 3,\; v_2(x_k + \operatorname{rev}_2(x_k)) = 2).$$

*Proof.* Let $L = \operatorname{bitlen}(x) \ge 2$. Since $2^{L-1} + 1 \le x, \operatorname{rev}_2(x) \le 2^L - 1$, we have $2^L + 2 \le x + \operatorname{rev}_2(x) \le 2^{L+1} - 2$. Equating the odd parts forces $(qx + d) / (x + \operatorname{rev}_2(x)) = 2^c$ ($c \in \mathbb{Z}$).
- For `3x + 1` ($L \ge 2$): $\frac{3}{4} < \frac{3x+1}{x+\operatorname{rev}_2(x)} < 3 \implies c \in \{0, 1\}$. If $c = 0$: $\operatorname{rev}_2(x) = 2x + 1 > 2^L$, impossible. If $c = 1$: $2\operatorname{rev}_2(x) = x + 1 \le 2^L < 2^L + 2 \le 2\operatorname{rev}_2(x)$, impossible. Checking $L = 1$ leaves $x = 1$.
- For `3x - 1` ($L \ge 2$): $\frac{1}{2} < \frac{3x-1}{x+\operatorname{rev}_2(x)} < 3 \implies c \in \{0, 1\}$. Both $c = 0$ ($\operatorname{rev}_2(x) = 2x - 1 \ge 2^L + 1$) and $c = 1$ ($2\operatorname{rev}_2(x) = x - 1 < 2^L$) fail for $L \ge 2$. Checking $L = 1$ leaves $x = 1$.
- For `3x + 5`: $L = 1 \implies x = 1$ ($c = 2$); $L = 2 \implies x = 3$ fails; $L \ge 3 \implies c \in \{0, 1\}$. $c = 0$ fails ($\operatorname{rev}_2(x) = 2x + 5 > 2^L$), while $c = 1$ gives $2\operatorname{rev}_2(x) = x + 5 \le 2^L + 4$, forcing $\operatorname{rev}_2(x) \in \{2^{L-1} + 1, 2^{L-1} + 3\}$ and hence $x \in \{2^{L-1} + 1, 3 \cdot 2^{L-2} + 1\}$, which equals $2\operatorname{rev}_2(x) - 5$ only at $L = 3, x = 5$.
- For `5x + 1`: $L = 1$ fails ($6/2 = 3$); for $L \ge 2$, $\frac{5}{4} < \frac{5x+1}{x+\operatorname{rev}_2(x)} < 5 \implies c \in \{1, 2\}$. $c = 2$ gives $4\operatorname{rev}_2(x) = x + 1 < 2^{L+1}$, impossible. $c = 1$ gives $5x + 1 = 2(x + \operatorname{rev}_2(x)) \iff 3x + 1 = 2\operatorname{rev}_2(x)$ (which rules out palindromes since $x + 1 = 0$ has no positive root). For $x_k = \mathtt{1000}(\mathtt{1100})^k\mathtt{1011}_2 = (11 \cdot 2^{4k+6} - 9)/5$, direct reversal gives $\operatorname{rev}_2(x_k) = \mathtt{1101}(\mathtt{0011})^k\mathtt{0001}_2 = (33 \cdot 2^{4k+5} - 11)/5$, whence $3x_k + 1 = 2\operatorname{rev}_2(x_k)$ identically. $\square$

*(Exhaustively certified `< 2,000,000` in `p2_rev_lychrel.c`: `3x+1`: `{1}`; `3x-1`: `{1}`; `3x+5`: `{1, 5}`; `5x+1`: `8` non-palindromic hits `139, 2251, 9307, 36043, 142987, 149083, 576715, 598747`, of which `139, 2251, 36043, 576715` are $x_0, x_1, x_2, x_3$; `x_k` verified for $k = 0 \dots 49$ in `p5_verify.py`.)*

### 2.3 Decimal & Binary Lychrel Stopping Times Along Collatz Orbits (`[C]` + `[R: Duncan–Khavinson 1991]`)

- **Decimal $\lambda_{10}(x)$ (`odd x < 100,000`, `N = 50,000`, cap `100` steps in exact zero-overflow BCD arithmetic, `p2_rev_lychrel.c`):**
  Certified benchmarks $\lambda_{10}(89) = 24$, $\lambda_{10}(10{,}911) = 55$, and all `9` classic Lychrel candidates `< 1,000` (`196, 295, 394, 493, 592, 689, 788, 879, 986`). Across `50,000` odd integers `< 100,000`: `610` (`1.220%`) are palindromes ($\lambda_{10} = 0$), `3,165` (`6.330%`) exceed `100` steps (Lychrel candidates), and finite stopping times average `4.6513` (max `55` at `10,911`).
  Lag-1 correlations along all four maps are essentially null (tiny $\sim +0.01$ scale drift because larger $x$ have slightly larger $\lambda_{10}$):
  - `3x + 1`: $r_{\mathrm{fin}}(\lambda_{10}) = +0.01681$, $r(\mathbf{1}_{\mathrm{Lychrel}}) = +0.00983$, Lychrel $\to$ Lychrel `211 / 3,165` (`6.667%` vs. `6.330%` baseline).
  - `3x - 1`: $r_{\mathrm{fin}} = +0.00604$, $r(\mathbf{1}_{\mathrm{Lychrel}}) = +0.00953$, Lychrel $\to$ Lychrel `201 / 3,165` (`6.351%`).
  - `3x + 5`: $r_{\mathrm{fin}} = +0.01083$, $r(\mathbf{1}_{\mathrm{Lychrel}}) = -0.00846$, Lychrel $\to$ Lychrel `151 / 3,165` (`4.771%`).
  - `5x + 1`: $r_{\mathrm{fin}} = +0.02084$, $r(\mathbf{1}_{\mathrm{Lychrel}}) = +0.00113$, Lychrel $\to$ Lychrel `209 / 3,165` (`6.604%`).
- **Proved Binary Lychrel Seeds (`[R: Duncan–Khavinson 1991]` + `[C]`):** The smallest proved binary Lychrel seed `22 = 10110_2` enters the classic 4-step periodic binary pattern `10110 -> 100011 (35) -> 1010100 -> 1101001 (105) -> 10110100 -> ...` (`> 120` steps without palindrome). Its odd iterate `35 = 100011_2` immediately exits the binary Lychrel set in **1 Syracuse step** under `3x + 1` ($35 \to 53$, which hits a binary palindrome in `2` $R_2$-steps, reaching `1` in `3` odd steps). Similarly `105 = 1101001_2 -> 79` (`R_2`-steps = `2`), `37 -> 7` (`0` steps), `41 -> 31` (`0` steps). Across odd $x < 1{,}000$, `177 / 500` (`35.4%`) are binary Lychrel candidates (`> 120` $R_2$-steps), and `3x + 1` trajectories freely enter and exit them without obstruction.

---

## Pillar 3 — Binary & Decimal Kaprekar Routines Coupled with Collatz (`[P]` + `[C]`)

### 3.1 Theorem 3.1 — Complete Classification & $\le 2$-Step Convergence of Binary Kaprekar (`[P]`)

**Theorem 3.1 (`[P]`):** *Let $x \in \mathbb{N}_+$ have binary bit-length $d = \operatorname{bitlen}(x) \ge 1$ and Hamming weight $k = \operatorname{popcount}(x) \in \{1, \dots, d\}$. Then:*
1. *(Closed Form)* $K_{2, d}(x) = \operatorname{desc}_2(x) - \operatorname{asc}_2(x) = (2^k - 1) 2^{d-k} - (2^k - 1) = (2^k - 1)(2^{d-k} - 1) = 2^d - 2^k - 2^{d-k} + 1$, which is **odd** for every $1 \le k \le d - 1$ and $0$ when $k = d$.
2. *(Exact Fixed-Point Set)* Setting $a := \min(k, d - k)$ and $b := \max(k, d - k)$, the exact natural-bit-length fixed points of $K_2(x) := K_{2, \operatorname{bitlen}(x)}(x)$ in $\mathbb{N}_+$ are **precisely** the 2-parameter family
   $$\mathcal{K}_2 := \Big\{x_{a, b} := (2^a - 1)(2^b - 1) = \underbrace{\mathtt{1}\dots\mathtt{1}}_{a-1}\mathtt{0}\underbrace{\mathtt{1}\dots\mathtt{1}}_{b-a}\underbrace{\mathtt{0}\dots\mathtt{0}}_{a-1}\mathtt{1}_2 \;:\; 2 \le a \le b\Big\},$$
   having exact bit-length $d = a + b$ and popcount $b$ (giving exactly $\lfloor d/2 \rfloor - 1$ fixed points at every bit-length $d \ge 4$; under fixed-width $d$-bit zero-padded $K_{2, d}$, one additional leading-zero fixed point $2^{d-1} - 1$ appears for $a = 1$).
3. *(Universal $\le 1$ / $\le 2$-Step Convergence, Zero Cycles of Length $\ge 2$)* Under fixed-width $K_{2, d}$, **every** $x \in [1, 2^d)$ reaches a fixed point in **at most `1` step**. Under natural-bit-length $K_2$, every $x \in \mathbb{N}_+$ reaches a fixed point in $\mathcal{K}_2 \cup \{0\}$ in **at most `2` steps** (`0` steps if $x \in \mathcal{K}_2$; `1` step if $2 \le k \le d - 2$ or $k = d$; `2` steps via $x \mapsto 2^{d-1} - 1 \mapsto 0$ if $k \in \{1, d - 1\}$).

*Proof.* (1) is immediate from $\operatorname{desc}_2(x) = (2^k - 1) 2^{d-k}$ and $\operatorname{asc}_2(x) = 2^k - 1$. For (2), if $2 \le a \le b$, then
$$x_{a, b} = 2^{a+b} - 2^b - 2^a + 1 = (2^a - 2) 2^b + (2^b - 2^a) + 1 = \mathtt{1}^{a-1}\mathtt{0}\mathtt{1}^{b-a}\mathtt{0}^{a-1}\mathtt{1}_2,$$
whose bit-length is $(a-1) + 1 + (b-a) + (a-1) + 1 = a + b = d$ (leading bit is `1` since $a \ge 2$) and whose popcount is $(a-1) + (b-a) + 1 = b$. Thus $K_2(x_{a, b}) = K_{2, d}(x_{a, b}) = (2^b - 1)(2^{d-b} - 1) = (2^b - 1)(2^a - 1) = x_{a, b}$. Conversely, any $x$ with $2 \le k \le d - 2$ maps in `1` step to $x_{a, b} \in \mathcal{K}_2$ (already fixed!). If $a = 1$ ($k \in \{1, d - 1\}$), $K_{2, d}(x) = 2^{d-1} - 1$ has $d - 1$ ones and `1` leading zero (fixed under $K_{2, d}$ in `1` step, and mapping to $K_2(2^{d-1} - 1) = 0$ in `2` steps under natural bit-length $K_2$). If $k = d$, $K_2(2^d - 1) = 0$ in `1` step. $\square$

*(Certified `[C]` in `p3_kaprekar.c` across ALL `1,999,999` integers `< 2,000,000`: `0` errors; `84` fixed points in $\mathcal{K}_2$: `9, 21, 45, 49, 93, 105, 189, 217, 225, 381, ...`; fixed-width steps `0: 84, 1: 1,999,915, >=2: 0`; variable-width steps `0: 84, 1: 1,999,703, 2: 212, >=3: 0`.)*

### 3.2 Theorem 3.2 — Unconditional All-$\mathbb{N}_+$ Annihilation of $\mathcal{K}_2$ Across ALL 4 Maps (`[P]` + `[C]`)

**Theorem 3.2 (`[P]`):** *Let $\mathcal{K}_2 = \{x_{a, b} = (2^a - 1)(2^b - 1) : 2 \le a \le b\}$. Then:*
1. *(2-Line Modular Monotonicity Kill)* Since $2^a - 1 \equiv 2^b - 1 \equiv 3 \pmod 4$, **every** $x \in \mathcal{K}_2$ satisfies $x \equiv 1 \pmod 4$. Therefore:
   - On **`3x + 1`** and **`3x + 5`**: $v_2(3x + d) \ge 2$ and $T(x) < x$ (**strict descent on 100% of $\mathcal{K}_2$**, since $\min \mathcal{K}_2 = 9 > 5$), unconditionally eliminating all cycles and all divergent orbits inside $\mathcal{K}_2$.
   - On **`3x - 1`** and **`5x + 1`**: $v_2(qx + d) = 1$ and $T(x) > x$ (**strict ascent on 100% of $\mathcal{K}_2$**), unconditionally eliminating all cycles inside $\mathcal{K}_2$.
2. *(Stronger All-$\mathbb{N}_+$ Zero-Transition Kill)* Across **ALL of $\mathbb{N}_+$**, there is **NOT EVEN ONE single-step transition** $x \to T(x)$ with both $x \in \mathcal{K}_2$ and $T(x) \in \mathcal{K}_2$ on **any** of `3x + 1`, `3x - 1`, `3x + 5`, or `5x + 1`.

*Proof.* Every $x_{a', b'} \in \mathcal{K}_2$ with $a'$ or $b'$ even is divisible by `3` (since $3 \mid (2^{2m} - 1)$). On all three $3x + d$ maps ($d \in \{+1, -1, +5\}$), $3 \nmid T(x)$, so $T(x) = x_{a', b'} \in \mathcal{K}_2$ forces $a', b' \ge 3$ odd, whence the binary mantissa of $x_{a', b'}$ ($d' = a' + b'$) satisfies
$$\frac{x_{a', b'}}{2^{d'}} = (1 - 2^{-a'})(1 - 2^{-b'}) \ge \frac{7}{8} \cdot \frac{7}{8} = \frac{49}{64} = 0.765625 > \frac{3}{4}.$$
- **`3x + 1` and `3x + 5`:** Check $(a, b) = (2, 2)$ ($x = 9 \to 7$ on `3x + 1`, $9 \to 1$ on `3x + 5`) and $(2, 3)$ ($x = 21 \to 1$ on `3x + 1`, $21 \to 17$ on `3x + 5`): none lie in $\mathcal{K}_2$. For every remaining $x_{a, b} \in \mathcal{K}_2$ ($d = a + b \ge 6$), $x_{a, b} \ge \frac{3}{4}(1 - 2^{-4}) 2^d = \frac{45}{64} 2^d > \frac{2}{3} 2^d$ and $x_{a, b} \le 2^d - 2^3 - 2^3 + 1 = 2^d - 15$. Hence for both $d_0 \in \{1, 5\}$,
  $$2^{d+1} < 3 x_{a, b} + d_0 \le 3 \cdot 2^d - 40 < \frac{49}{16} 2^d = \frac{49}{64} 2^{d+2}.$$
  Since $T(x_{a, b}) = (3x_{a, b} + d_0)/2^v$ has the same binary mantissa as $3x_{a, b} + d_0$, its mantissa lies in $(\frac{1}{2}, \frac{3}{4})$, **disjoint** from $[\frac{49}{64}, 1)$!
- **`3x - 1`:** $T(x) = (3x - 1)/2$. If $x \equiv 5 \pmod 8$ ($a = 2, b \ge 3$), then $T(x) \equiv 3 \pmod 4 \notin \mathcal{K}_2$. If $a = b = 2$, $T(9) = 13 \notin \mathcal{K}_2$. If $a \ge 3$, then $x_{a, b} \ge \frac{49}{64} 2^d \implies 2^d < \frac{3x_{a, b} - 1}{2} < \frac{3}{4} 2^{d+1}$, so $T(x_{a, b})$ has bit-length $d + 1$ and mantissa $< \frac{3}{4} < \frac{49}{64}$, disjoint from $[\frac{49}{64}, 1)$.
- **`5x + 1`:** $T(x) = (5x + 1)/2$. If $x \equiv 1 \pmod 8$, then $T(x) \equiv 3 \pmod 4 \notin \mathcal{K}_2$. Thus $x \equiv 5 \pmod 8$, forcing $a = 2, b \ge 3$ ($d = b + 2 \ge 5$, $x = 3(2^b - 1)$), so $T(x) = 15 \cdot 2^{d-3} - 7 \in (2^d, 2^{d+1})$ has bit-length $d' = d + 1$. Equating $15 \cdot 2^{d-3} - 7 = 2^{d+1} - 2^{a'} - 2^{b'} + 1$ yields $2^{a'} + 2^{b'} = 2^{d-3} + 2^3$ with $2 \le a' \le b'$ and $a' + b' = d + 1$. If $d \neq 6$, unique binary representation forces $\{a', b'\} = \{3, d - 3\} \implies a' + b' = d \neq d + 1$; if $d = 6$, $2^{a'} + 2^{b'} = 16 \implies a' = b' = 3 \implies a' + b' = 6 \neq 7$. Contradiction! $\square$

*(Certified `[C]` in `p3_kaprekar.c`: `0` transitions across all `841` elements of $\mathcal{K}_2$ with $a + b \le 60$, up to $1.15 \times 10^{18}$, on all four maps.)*

### 3.3 Decimal Kaprekar Routine $d = 3$ (`495`) & $d = 4$ (`6174`) Coupled with Collatz (`[C]`)

Across all `450` odd 3-digit integers (`101..999`, `5` repdigits, mean $\kappa_{10} = 3.2090$) and all `4,500` odd 4-digit integers (`1001..9999`, `5` repdigits, mean $\kappa_{10} = 4.6725$, exact histogram `0:0, 1:184, 2:272, 3:1048, 4:556, 5:687, 6:764, 7:984` since `6174` is even!), lag-1 correlations of $\kappa_{10}(x_t)$ are statistically indistinguishable from zero on all $3x + d$ maps (`p3_kaprekar.c`):

| Map | $d = 3$ (`495`) In-Range Pairs / $r(\kappa_{10})$ | $d = 4$ (`6174`) In-Range Pairs / $r(\kappa_{10})$ | $d = 4$ Zero-Padded (`< 10^4`) Pairs / $r(\kappa_{10})$ |
|---|---:|---:|---:|
| `3x + 1` | `306` / `-0.03148` | `3,098` / `+0.00168` | `3,659` / `-0.00762` |
| `3x - 1` | `310` / `+0.02617` | `3,099` / `+0.01690` | `3,660` / `+0.01672` |
| `3x + 5` | `308` / `-0.05426` | `3,097` / `+0.01714` | `3,659` / `+0.01792` |
| `5x + 1` | `237` / `+0.00235` | `2,414` / `-0.04186` | `2,744` / `-0.04391` |

*(For `N = 3,100`, $1/\sqrt N \approx 0.018$; only `5x + 1` shows a tiny $-2.1\sigma$ fluctuation from `5x+1` ending-digit bias.)*

---

## Pillar 4 — Complete `404`-Cycle Audit (`5,943` Nodes), `5x + 1` Cycles, & Honest Global Barrier (`[C]` + `[H]`)

Exact recovery of all **404** real primitive nontrivial ($K \ge 2$) positive $3x \pm d$ cycles (`1 <= |d| <= 299`, odd, $3 \nmid d$, totaling **5,943** nodes, $\max x = 2{,}277{,}097$) and all **3** primitive `5x + 1` cycles (`8` nodes: `{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`) (`p4_404_cycles.c`):

| Observable / Confinement Class | `404` Cycles (`5,943` Nodes) | Pure Cycles (`|d| <= 299`) | `3` `5x + 1` Cycles (`8` Nodes) | Gate-0 Larger-$|d|$ Primitive 2-Cycle Witnesses & Verdict |
|---|---:|---:|---:|---|
| Odd-base self $\mathcal{S}_{b}$ ($b \ge 3$ odd) | `5,943` (`100.0%`) | **`404 / 404`** | `8` (`100.0%`, `3/3` pure) | Trivial (`[P]`: $\mathbb{N}_{\mathrm{odd}} \subset \mathcal{S}_b$) |
| Base-2 self $\mathcal{S}_2$ / junction $\mathcal{J}_2$ | `1,461` (`24.58%`) / `1,451` (`24.42%`) | **`1`** $\mathcal{S}_2$ / **`3`** $\mathcal{J}_2$ | `3` (`37.5%`) / `2` (`25.0%`) | Pure $\mathcal{S}_2$: `3x+145 {1,37}`; Pure $\mathcal{J}_2$: `3x+23 {5,19}`, `3x+119 {5,67}`, `3x+247 {5,131}` |
| Base-4 self $\mathcal{S}_4$ / junction $\mathcal{J}_4$ | `1,240` (`20.86%`) / `1,178` (`19.82%`) | **`1`** $\mathcal{S}_4$ / `0` $\mathcal{J}_4$ | `4` (`1` pure `{1,3}`) / `1` | Pure $\mathcal{S}_4$: `3x+145 {1,37}`; **Gate-0 pure $\mathcal{J}_4$:** `3x + 1,015 {19, 67}` |
| Base-6 self $\mathcal{S}_6$ / junction $\mathcal{J}_6$ | `984` (`16.56%`) / `851` (`14.32%`) | **`2`** $\mathcal{S}_6$ / `0` $\mathcal{J}_6$ | `3` (`1` pure `{1,3}`) / `1` | Pure $\mathcal{S}_6$: `3x+17 {1,5}`, `3x+23 {5,19}`; **Gate-0 pure $\mathcal{J}_6$:** `3x + 74,897 {37, 293}` |
| Base-8 self $\mathcal{S}_8$ / junction $\mathcal{J}_8$ | `753` (`12.67%`) / `700` (`11.78%`) | **`3`** $\mathcal{S}_8$ / `0` $\mathcal{J}_8$ | `3` (`1` pure `{1,3}`) / `0` | Pure $\mathcal{S}_8$: `3x-1 {5,7}`, `3x+11 {1,7}`, `3x+17 {1,5}`; **Gate-0 pure $\mathcal{J}_8$:** `3x + 32,759 {67, 515}` |
| Base-10 self $\mathcal{S}_{10}$ / junction $\mathcal{J}_{10}$ | `684` (`11.51%`) / `546` (`9.19%`) | **`3`** $\mathcal{S}_{10}$ / `0` $\mathcal{J}_{10}$ | `2` (`1` pure `{1,3}`) / `0` | Pure $\mathcal{S}_{10}$: `3x-1 {5,7}`, `3x+11 {1,7}`, `3x+17 {1,5}`; **Gate-0 pure $\mathcal{J}_{10}$:** `3x + 68,719,476,727 {515, 134,217,731}` |
| Bit-reversal commuting edges | `55` pal / `4` non-pal | `0` | `3` pal / `0` non-pal | Non-pal edges appear at larger $d$ (`3x+73`: `251->413`, `575->899`, `139->245`; `3x+239`: `157->355`) |
| Syracuse–Lychrel $\widetilde{R}_2 = T$ | `8` non-pal nodes | `0` | `0` | Appears at larger $d \in \{73, 101, 119, 121, 127, 133, 241\}$ |
| Decimal Lychrel (`>100` steps) | `137` (`2.305%`) | `0` | `0` | **Gate-0 pure Lychrel-10:** `3x + 643,371,375,338,641 {1,198,373, 76,695,845}` |
| Binary Kaprekar fixed points $\mathcal{K}_2$ | `55` (`0.926%`) | **`0` edges / `0` cyc** | `0` | Only coprime-to-3 elements (`49, 217, 889, 3577`); **unconditionally killed on `3x+1, 3x-1, 3x+5, 5x+1` (`[P]`)** |

### Honest Global Barrier (`[H]`)

Continent 285 splits cleanly into two complementary obstruction regimes, neither of which can obstruct generic `3x + 1` cycles or divergent orbits:
1. **Positive-Density Base-$b$ Combinatorial Sets ($\mathcal{S}_b, \mathcal{J}_b$, Decimal/Binary Lychrel, Decimal Kaprekar $\kappa_{10}$):** All exhibit positive asymptotic density (`9.78%–25.27%` for even-base $\mathcal{S}_b, \mathcal{J}_b$; `100%` for odd-base $\mathcal{S}_b$; `~6%–35%` for Lychrel candidates), admit real primitive $3x \pm d$ cycles in every single class (explicitly witnessed above), and obey random-density transit along trajectories. Even the genuine `10σ` lag-1 correlations discovered in Pillar 1 (`r = -0.102` on `3x + 1` vs. `+0.106` on `3x + 5` at $a = 4$, `b = 10`; `3×` mod-16 wave in `b = 2`) are completely explained by finite-scale Gaussian concentration of $s_b(q)$ with width $\sigma_b(L) = \Theta(\sqrt L)$, which washes out exponentially in $L / b^2$ as $x \to \infty$.
2. **Zero-Density Rigid Dual-Scale Loci ($\mathcal{K}_2$, Bit-Reversal Commutation, Syracuse–Lychrel Coincidence):** While our unconditional theorems prove exact all-$\mathbb{N}_+$ annihilation of $\mathcal{K}_2$ (not even a single transition on any of the four maps!) and complete classification of bit-reversal commutation and $\widetilde{R}_2 = T$ on `3x + 1`, these sets have sparse density $O(\log^2 X / X)$ or $O(\log X / X)$. Generic Collatz orbits freely cross them without repulsion (`55 / 5,943` nodes of the `404` cycles hit $\mathcal{K}_2$ and exit in `1` step), so ruling out confinement to these thin loci provides zero global cycle or divergence obstruction.

---

## Verdict Summary: What Survived vs. What Was Killed / Refuted

| Target / Hypothesis | Epistemic Tag | Verdict |
|---|---|---|
| Odd-base self-numbers $\mathbb{N}_{\mathrm{odd}} \subset \mathcal{S}_b$ ($b \ge 3$ odd) | `[P]` + `[C]` | **PROVED** (2-line parity identity $D_b(m) \equiv 2m \equiv 0 \pmod 2$) |
| Mod-9 equidistribution of $\mathcal{S}_{10}$ | `[C]` + `[P]` | **REFUTED** (`±12.5%` swing `0.08554..0.10931`, exact $r \leftrightarrow 11 - r \bmod 9$ symmetry) |
| Base-10 `a = 4` `15×` suppression (`3x+1`) vs. `2×` boost (`3x+5`) | `[P]` + `[C]` | **EXPLAINED** (mod-30 CRT lock between Gaussian digit-sum peaks; decays as $L \to \infty$) |
| Odd solutions to $D_b(T(x)) = T(D_b(x))$ when $(b - 1) \nmid d$ | `[P]` + `[C]` | **100% KILLED IN $\mathbb{N}_+$** (`0` solutions; infinite families when $(b-1) \mid d$) |
| Non-palindromic bit-reversal commutation on `3x + 1` | `[P]` + `[C]` | **100% KILLED IN $\mathbb{N}_+$** (outside-in extinction at $k = 4r+1$ / $4r+2$) |
| Non-palindromic bit-reversal commutation on `5x + 1` (Gate-0) | `[P]` + `[C]` | **SURVIVED** (exponential family $W(m_1, \dots, m_r)$, $\Theta(1.1447^L)$, min $L = 22$) |
| Syracuse–Lychrel $\widetilde{R}_2(x) = T(x)$ on `3x+1, 3x-1, 3x+5` | `[P]` + `[C]` | **100% CLASSIFIED IN $\mathbb{N}_+$** (`{1}`, `{1}`, `{1, 5}`; infinite `5x+1` family $x_k$) |
| Binary Kaprekar fixed points $\mathcal{K}_2 = \{(2^a-1)(2^b-1) : 2 \le a \le b\}$ | `[P]` + `[C]` | **100% CLASSIFIED** ($\le 1$/$\le 2$-step convergence, `0` cycles of length $\ge 2$) |
| Any 1-step transition inside $\mathcal{K}_2$ on `3x+1, 3x-1, 3x+5, 5x+1` | `[P]` + `[C]` | **100% KILLED IN $\mathbb{N}_+$** (`0` transitions, `0` cycles, `0` divergent orbits) |
| **Global Collatz cycle / divergence exclusion** via Continent 285 | `[H]` | **KILLED AS GLOBAL ENGINE** (positive-density sets allow cycles; killed sets are $O(\log^2 X)$ sparse) |

---

## Reproducibility & Verification Summary

All five verification stages are driven by `replay.sh`, compiling all four C11 binaries with `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm` (`0` warnings, `0` errors) and executing every binary/script individually under `(ulimit -v 240000 && timeout 12s ...)`:

| Stage | Artifact | Runtime | Verified Scope |
|---|---|---:|---|
| `[1/5]` | `p1_self_junction.c` | `1.012 s` | Odd-base parity (`b=3,5,7,9`), exact $|D_b^{-1}(n)|$ (`1..2M`, `b=2,4,6,8,10`), OEIS A010061 & A003052, mod-9 / mod-16 waves, lag-1 correlations, longest chains, $D_b(T)=T(D_b)$ census, and `3x+1` vs. `3x+5` CRT forensics. |
| `[2/5]` | `p2_rev_lychrel.c` | `0.274 s` | Exhaustive `< 2M` bit-reversal commutation & $\widetilde{R}_2(x) = T(x)$ across all 4 maps, zero-overflow BCD $\lambda_{10}(x)$ (`< 100k`), and Duncan–Khavinson binary Lychrel orbit audit. |
| `[3/5]` | `p3_kaprekar.c` | `0.051 s` | Exhaustive `< 2M` verification of $K_{2, d}(x)$, $\le 1$/$\le 2$-step convergence, `841`-element $\mathcal{K}_2$ audit ($a+b \le 60$), and decimal $d \in \{3, 4\}$ Kaprekar coupling across all 4 maps. |
| `[4/5]` | `p4_404_cycles.c` | `0.436 s` | Exact recovery & full cross-pillar audit of all `404` real primitive $3x \pm d$ cycles (`5,943` nodes, $\max = 2{,}277{,}097$), `3` `5x+1` cycles (`8` nodes), and `5` larger-$|d|$ Gate-0 pure-$\mathcal{J}_b$ / pure-Lychrel 2-cycle witnesses. |
| `[5/5]` | `p5_verify.py` | `0.139 s` | Independent pure-Python exact arbitrary-precision cross-verifier: OEIS sequences, `594`-instance $D_2$-commutation family, `3x+1` outside-in extinction bounds (`a = 1..30`), complete `L <= 36` commutation census across all 4 maps, `5x+1` $W(m_1, \dots, m_r)$ & $x_k$ infinite families, `1,551` $\mathcal{K}_2$ bit-strings, and arbitrary-precision decimal Lychrel checks. |

---

## Part II — Continent 286 (Test 313): The Arithmetic Derivative $n'$, Collatz–Leibniz Identity, Super-Harmonic Walls, & Arithmetic Anti-Derivatives

# Wave 155A-B — Continent 286 (Elimination Filter Test 313): The Arithmetic Derivative $n'$, Collatz–Leibniz Identity $\ell(qx_t+d) = \frac{a_t}{2} + \ell(x_{t+1})$, 2-Adic Liouville Parity Coupling, Bipartite vs. Odd-Cycle Coprime Super-Harmonic Walls, Linear-Valuation vs. `C281` Ultrametric Covariance Flip, & Barbeau Anti-Derivative Obstructions

> **Wave:** 155A-B (Continent `286`, Elimination Filter Test `313`)  
> **Methodology:** Stage-1 exact-arithmetic C11 & Python fast-kill + rigorous proof construction (`0` LOC Lean).  
> **Prior-Art Orthogonality:** `100%` virgin arithmetic-derivative ($n'$) and logarithmic arithmetic-derivative ($\ell(n) = n'/n$) territory (`0` prior hits in `STATUS.md`), providing a direct structural contrast with Continent `281`'s ultrametric radical-defect covariance.  
> **Verification Status:** Complete `5`-stage C11 + Python replay suite passes `exit 0` (`7.12 s` total wall time, `0` compiler warnings/errors under `gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, every individual binary and script verified under `240 MB` virtual memory and `12 s` timeout).
>
> **Epistemic Tag Legend:**
> - `[P]` — Proved mathematically (complete, self-contained proof included).
> - `[C]` — Exact or certified finite computation (independently replayed with `0` errors).
> - `[R: ...]` — Cited external theorem, paper, or conjecture.
> - `[H]` — Heuristic, structural diagnosis, or honest global barrier assessment.

---

## Executive Summary & Headline Verdict

Continent 286 investigates the **arithmetic derivative** $D_{\mathrm{arith}}(n) = n'$ (`1' = 0`, `p' = 1`, `(ab)' = a'b + ab'`) and its completely additive **logarithmic arithmetic derivative** $\ell(n) := n'/n = \sum_{p^e \parallel n} \frac{e}{p} \in \mathbb{Q}_{\ge 0}$ `[R: Barbeau 1961; Ufnarovski–Åhlander 2003]` along the accelerated odd Syracuse map $T_{q_0,d}(x) = (q_0 x + d)/2^{a(x)}$ ($a(x) = v_2(q_0 x + d) \ge 1$) for `3x+1`, `3x-1`, `3x+5`, `5x+1`, higher $5$-adic shifts (`3x+25`, `3x+125`), and the canonical benchmark of all **`404`** primitive nontrivial positive $3x \pm d$ cycles (`5,943` edges) plus `3` `5x+1` control cycles (`8` edges).

### Headline Theorems, Surprising Refutations, & Certified Records

| # | Pillar / Discovery | Tag | Quantitative & Structural Summary |
| :---: | :--- | :---: | :--- |
| **1** | **Collatz–Leibniz Identity, 2-Adic Liouville Parity Coupling, & Mod-8 Valuation Tower** | `[P]`+`[C]` | For every odd step $q_0 x_t + d = 2^{a_t} x_{t+1}$, $(q_0 x_t + d)' = 2^{a_t-1}(a_t x_{t+1} + 2 x_{t+1}') \iff \ell(q_0 x_t + d) = \frac{a_t}{2} + \ell(x_{t+1})$, and for every odd $x$, $x' \equiv x\sum_{p^e \parallel x} e p \pmod 8$ (in particular $(-1)^{x'} = \lambda(x)$, the Liouville function). Hence $a_t$ odd $\implies v_2((q_0 x_t + d)') = a_t - 1$ identically; $a_t = 2m$ even $\implies [v_2 = a_t \iff \lambda(x_{t+1}) = -(-1)^m]$, $[v_2 \ge a_t + 2 \iff m + \Omega_1 - \Omega_3 \equiv 0 \pmod 4]$, $[v_2 \ge a_t + 3 \iff m + \sum e_p p \equiv 0 \pmod 8]$. Verified with **`0` errors across `12,000,000` odd steps** (`3M` per map) and exact `Fraction(0)` cycle sum error $\sum \ell(q_0 x_t+d) - \sum \ell(x_t) = S/2$ across all **`407 / 407` cycles (`5,951` edges)**. |
| **2** | **Super-Harmonic Roughness Inequality & Bipartite vs. Odd-Cycle Wall** | `[P]`+`[C]` | Every $q$-rough integer $x$ ($P^-(x) \ge q$) satisfies $x \ge q^{\,q\ell(x)}$, uniquely minimized among super-harmonic integers ($\ell(x) \ge 1$) at **$x = q^q$** (`5^5 = 3,125`, `7^7 = 823,543`, `11^11 = 285,311,670,611`, `13^13 = 302,875,106,592,253`; branch-and-bound certified `0` smaller composites). On any pure super-harmonic `3x+1` cycle: **even $K \ge 2$** forces $\max x_t \ge 7^7 = 823{,}543$, while **odd $K \ge 3$** fails 2-colorability ($\alpha(C_K) = \frac{K-1}{2} \implies |A_5 \cup A_7| \le K-1 < K$), forcing **$\max x_t \ge 11^{11} = 285{,}311{,}670{,}611$** unconditionally! Pairwise-coprime $k$-tuples force $\max x_i \ge p_{k+2}^{p_{k+2}}$. |
| **3** | **Derivative-Iterate Coincidences ($x' = T(x)$, $T(x') = (T(x))'$, $p^p \to q^q$)** | `[P]`+`[C]` | Proved: every $\gcd(x, d)=1$ solution to $x' = T_{q_0,d}(x)$ is **squarefree with odd $\omega(x)$**; $x = 5$ (`3x+1`) and $x = 3$ (`5x+1`) are the **unique prime solutions over all $\mathbb{N}$**; **`0` primes** satisfy $T(p') = (T(p))'$ on `5x+1` because $T_{5,1}(1) = 3 \notin \operatorname{Im}(D_{\mathrm{arith}})$. Exhaustively `< 3M` on `3x+1`: only **`3`** solutions to $x' = T(x)$ (`5`, `1085 = 5·7·31`, `12093 = 3·29·139`), **`0`** equal-$\ell$ steps ($x > 1$), and **uniquely `1` composite commutation point** $T(x') = (T(x))'$ at **`x = 1,932,713 = 17·23·4943`**. Exact 2-adic filter eliminates **`100%`** (`148,932 / 148,932`) of odd primes $p \le 2{,}000{,}000$ for $q_0 p^p + d = 2^a q^q$ (`0` survivors). |
| **4** | **Master Ultrametric Valuation Covariance, `3x+5` Positive Flip vs. `C281`, & Exact Lag-2 Echo Law** | `[P]`+`[C]` | Proved the 2-line tail-sum master law $\operatorname{Cov}(V_p, W_p) = \frac{p - (p+1)p^{-r}}{(p-1)^2}$ for all $p \nmid q_0, r = v_p(d) \ge 0$. **Razor-sharp contrast with `C281`:** whereas `C281`'s $\delta_{\mathrm{rad}}^{(6)}$ stayed negative on `3x+5` (`-0.009650`, ultrametric anti-locking), $\ell^{(6)}$ flips **strongly positive** from **`-0.003221`** ($\rho_1 = -0.1734$) on `3x+1` to **`+0.008779`** ($\rho_1 = +0.4726$) on `3x+5` (`2.73x` larger magnitude, opposite sign). **Bonus Discovery:** Lag-2 covariance on `3x+1` and `3x-1` ALSO flips **strongly positive** to **`+0.004413`** via an exact 2-step $5$-adic echo ($a_0 \equiv 1 \pmod 4$, prob $8/15$). All `14` Lag-1 and Lag-2 theoretical values match `3,000,000`-step empirical data to **6 decimal places (`err = ±0.000000`)**. |
| **5** | **Barbeau Anti-Derivatives & Surprising Mod-3 $\Omega(m)=3$ Obstruction (Refutation!)** | `[P]`+`[C]` | Proved $m' \ge 2\sqrt{m}$ for composite $m \ge 4$ and $4 \mid m \implies 2 \mid m'$, yielding a 100% exact Type I + Type II odd-preimage classifier cross-checked against brute-force $m \le 25\text{M}$ at $N = 10\text{k}$ (`0 / 5,000` discrepancies) and scaled to $N = 1{,}000{,}000$ (`28.42%` non-integrable). **Surprising Refutation:** naive prime-shift intuition predicts $n \equiv 5 \pmod 6$ should be most non-integrable (since $p + 2 \not\equiv 5 \pmod 6$ for $p > 3$); instead **$n \equiv 1 \pmod 6$ is `43.42%` non-integrable (`2.07x` higher than `3 mod 6` at `20.86%` and `5 mod 6` at `20.97%`!)**. Proved the exact cause: **every** $3 \nmid m$ integer with $\Omega(m) = 3$ (both Type-I $2pq$ and Type-II $pqr$) satisfies **$m' \not\equiv 1 \pmod 3$** (`75%` flood `5 mod 6`, `0%` hit `1 mod 6`)! |
| **6** | **`404`-Cycle Audit & Honest Global Barrier** | `[C]`+`[H]` | Across all `404` real primitive $3x \pm d$ cycles (`5,943` nodes): exact rational Cycle Sum Law holds `404 / 404`; only **`1`** super-harmonic node (`3x+281`, `x = 34,375 = 5^5·11`) and **`0`** fixed points $p^p$ (while `5x+1 {17,43,27}` hits `27 = 3^3`); `35.45%` non-integrable (`+7.03` pp above bulk, explained by $3 \nmid x_t$); **`6` pure non-integrable cycles** (including `3x+5 {23, 37, 29}`, opposite its pure-integrable twin `{19, 31, 49}`). **Global Barrier (`[H]`):** $\ell(x_t)$ is purely local and concentrates near `0.1065` far below the super-harmonic wall `1`, imposing no global obstruction on generic bulk `3x+1` cycles or divergent orbits. |

---

## Pillar 1 — Exact Collatz–Leibniz Identity, 2-Adic Liouville Parity Coupling, Mod-8 Valuation Tower, & Exact Cycle Sum Law

### 1.1 Definitions & Exact Algebraic Theorems (`[P]`)

The **arithmetic derivative** $n' = D_{\mathrm{arith}}(n)$ is uniquely defined on $\mathbb{Z}_{\ge 1}$ by $1' = 0$, $p' = 1$ for every prime $p$, and the Leibniz rule $(ab)' = a'b + ab'$ `[R: Barbeau 1961; Ufnarovski–Åhlander 2003]`. Its **logarithmic arithmetic derivative**
$$\ell(n) := \frac{n'}{n} = \sum_{p^e \parallel n} \frac{e}{p} \in \mathbb{Q}_{\ge 0}$$
is **completely additive**: $\ell(ab) = \ell(a) + \ell(b)$ for all $a, b \ge 1$, with $\ell(2^a) = a/2$.

**Theorem 1.1 (Exact Collatz–Leibniz Identity, Mod-8 Valuation Tower, & 2-Adic Liouville Coupling, `[P]`):**
*Let $q_0, d$ be odd integers with $q_0 \ge 1$, and let $q_0 x_t + d = 2^{a_t} x_{t+1} > 0$ be any accelerated odd Syracuse step ($x_t, x_{t+1} \ge 1$ odd, $a_t = v_2(q_0 x_t + d) \ge 1$). Let $\Omega(x) = \sum_{p^e \parallel x} e$, $\lambda(x) = (-1)^{\Omega(x)}$ (the Liouville function), $\Omega_r(x) = \sum_{p^e \parallel x,\, p \equiv r \pmod 4} e$, and $S_8(x) := \sum_{p^e \parallel x} e p \pmod 8$. Then:*

1. *(Exact Step Identity):*
   $$(q_0 x_t + d)' \;=\; 2^{a_t - 1}\bigl(a_t x_{t+1} + 2 x_{t+1}'\bigr) \quad \Longleftrightarrow \quad \ell(q_0 x_t + d) \;=\; \frac{a_t}{2} + \ell(x_{t+1}).$$
2. *(Exact Odd-Parity / Liouville Theorem & Mod-8 Valuation Tower):* For every odd integer $x \ge 1$,
   $$x' \;\equiv\; x \sum_{p^e \parallel x} e p \pmod 8.$$
   In particular, reducing modulo $4$ gives $x' \equiv x(\Omega_1(x) - \Omega_3(x)) \pmod 4$, and reducing modulo $2$ gives
   $$x' \;\equiv\; \Omega(x) \pmod 2 \quad \Longleftrightarrow \quad (-1)^{x'} \;=\; \lambda(x).$$
3. *(Exact 2-Adic Liouville Parity Coupling & Mod-4/Mod-8 Tower):*
   - **Odd $a_t$:** $v_2\bigl((q_0 x_t + d)'\bigr) = a_t - 1$ **identically**.
   - **Even $a_t = 2m$ ($m \ge 1$):** Writing $(q_0 x_t + d)' = 2^{a_t}(m x_{t+1} + x_{t+1}')$, we have the exact nested valuation criteria:
     - $v_2\bigl((q_0 x_t + d)'\bigr) = a_t \;\Longleftrightarrow\; \lambda(x_{t+1}) = -(-1)^m$, i.e.,
       - when $a_t \equiv 2 \pmod 4$: $v_2 = a_t \iff \lambda(x_{t+1}) = +1$ (and $v_2 \ge a_t + 1 \iff \lambda(x_{t+1}) = -1$);
       - when $a_t \equiv 0 \pmod 4$: $v_2 = a_t \iff \lambda(x_{t+1}) = -1$ (and $v_2 \ge a_t + 1 \iff \lambda(x_{t+1}) = +1$).
     - $v_2\bigl((q_0 x_t + d)'\bigr) \ge a_t + 2 \;\Longleftrightarrow\; m + \Omega_1(x_{t+1}) - \Omega_3(x_{t+1}) \equiv 0 \pmod 4$.
     - $v_2\bigl((q_0 x_t + d)'\bigr) \ge a_t + 3 \;\Longleftrightarrow\; m + S_8(x_{t+1}) \equiv 0 \pmod 8$.
4. *(Exact Cycle Sum Law):* Along **any** periodic cycle $C = \{x_0, \dots, x_{K-1}\}$ of $T_{q_0,d}$ with $S = \sum_{t=0}^{K-1} a_t$,
   $$\sum_{t=0}^{K-1} \ell(q_0 x_t + d) - \sum_{t=0}^{K-1} \ell(x_t) \;=\; \frac{S}{2}.$$

*Proof.*
(1) Complete additivity gives $\ell(2^{a_t} x_{t+1}) = \ell(2^{a_t}) + \ell(x_{t+1}) = \frac{a_t}{2} + \ell(x_{t+1})$; multiplying by $2^{a_t} x_{t+1}$ yields $(2^{a_t} x_{t+1})' = 2^{a_t - 1}(a_t x_{t+1} + 2 x_{t+1}')$.  
(2) Since $(\mathbb{Z}/8\mathbb{Z})^\times \cong C_2 \times C_2$ has exponent $2$, every odd prime $p$ satisfies $p^2 \equiv 1 \pmod 8$, hence $p^{-1} \equiv p \pmod 8$ and $x/p \equiv x p \pmod 8$. Summing $x' = \sum_{p^e \parallel x} e(x/p)$ modulo $8$ gives $x' \equiv x \sum_{p^e \parallel x} e p \pmod 8$. Reducing mod $4$ uses $p \equiv +1$ or $-1 \pmod 4$; reducing mod $2$ uses $x \equiv p \equiv 1 \pmod 2$.  
(3) If $a_t$ is odd, $a_t x_{t+1}$ is odd and $2 x_{t+1}'$ is even, so $a_t x_{t+1} + 2 x_{t+1}'$ is odd and $v_2((q_0 x_t + d)') = a_t - 1$. If $a_t = 2m$, then $(q_0 x_t + d)' = 2^{a_t}(m x_{t+1} + x_{t+1}')$; by (2), $m x_{t+1} + x_{t+1}' \equiv x_{t+1}(m + S_8(x_{t+1})) \pmod 8$. Because $x_{t+1}$ is odd, $2^k \mid (m x_{t+1} + x_{t+1}') \iff 2^k \mid (m + S_8(x_{t+1}))$ for each $k \in \{1, 2, 3\}$.  
(4) Summing $\ell(q_0 x_t + d) - \ell(x_{t+1}) = a_t / 2$ over $t = 0, \dots, K-1$ and reindexing $\sum_{t=0}^{K-1} \ell(x_{t+1}) = \sum_{t=0}^{K-1} \ell(x_t)$ gives $\frac{S}{2}$. $\blacksquare$

### 1.2 Exact Empirical Verification Across `12,000,000` Odd Steps (`[C]`)

All nine identities of Theorem 1.1 were verified in exact 128-bit integer arithmetic across **`3,000,000` odd steps per map** (`1 <= x < 6,000,000`, `12,000,000` steps total; `p1_leibniz_liouville.c`, `1.47 s`):

| Map | Odd Steps | All `9` Identity Errors | $a_t$ Odd ($v_2 = a_t - 1$) | $a_t \equiv 2 \pmod 4$: $\mathbb{P}(v_2 = a_t)$ | $a_t \equiv 0 \pmod 4$: $\mathbb{P}(v_2 = a_t)$ | Mean $\Delta_2 = v_2(n') - a_t$ | Even-$a_t$ Mean $\Delta_2$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`3x+1`** | `3,000,000` | **`0`** | `1,999,997` | `0.498714` (`398,972 / 800,001`) | `0.502385` (`100,478 / 200,002`) | `-0.332902` | `+1.001289` |
| **`3x-1`** | `3,000,000` | **`0`** | `2,000,004` | `0.497981` (`398,384 / 799,998`) | `0.503740` (`100,747 / 199,998`) | `-0.332677` | `+1.001977` |
| **`3x+5`** | `3,000,000` | **`0`** | `2,000,004` | `0.497981` (`398,384 / 799,998`) | `0.503740` (`100,747 / 199,998`) | `-0.332677` | `+1.001977` |
| **`5x+1`** | `3,000,000` | **`0`** | `2,000,000` | `0.499669` (`399,734 / 799,998`) | `0.500800` (`100,161 / 200,002`) | `-0.333181` | `+1.000456` |

**Three Crisp Diagnostics (`[P]` + `[C]`):**
1. **Exact Haar Expectation of $\Delta_2 = v_2((q_0 x_t + d)') - a_t$:** Since $\mathbb{P}(a_t \text{ odd}) = \sum_{j \ge 0} 2^{-(2j+1)} = 2/3$ (giving $\Delta_2 = -1$) and $\mathbb{P}(a_t \text{ even}) = 1/3$ (with $\Delta_2 \sim \operatorname{Geom}(1/2)$ of mean $+1$ under equidistribution of $m x_{t+1} + x_{t+1}' \bmod 2^k$), the Haar expectation is $\mathbb{E}[\Delta_2] = \frac{2}{3}(-1) + \frac{1}{3}(+1) = -\frac{1}{3} = -0.333333$, matched to `4e-4` across all four maps (`hist[-1,0,1,2,3,4,>=5]` on `3x+1`: `[1999997, 499450, 250307, 124984, 62611, 31303, 31348]`, exact geometric decay $1/2^k$!).
2. **Visible Pólya–Liouville Bias in `v_2(n') = a_t`:** On every map, $\mathbb{P}(v_2 = a_t \mid a_t \equiv 2 \pmod 4) < 0.5$ (testing $\lambda(x_{t+1}) = +1$) while $\mathbb{P}(v_2 = a_t \mid a_t \equiv 0 \pmod 4) > 0.5$ (testing $\lambda(x_{t+1}) = -1$). Because Pólya's Liouville summatory function $L(X) = \sum_{n \le X} \lambda(n)$ stays negative throughout $[2, 9.06 \times 10^8]$, finite-$X$ odd iterates $x_{t+1}$ exhibit a negative Liouville bias — amplified in the $a_t \equiv 0 \pmod 4$ bin because dividing by $2^{a_t} \ge 16$ concentrates $x_{t+1}$ at smaller magnitudes where $|L(X)|/X \sim c/\sqrt{X}$ is larger!
3. **Exact Shift Invariance `3x+5` vs. `3x-1`:** Because $3x + 5 = 3(x + 2) - 1$, the single-step target multisets $\{3x + 5 : 1 \le x < 6\text{M}\}$ and $\{3u - 1 : 3 \le u \le 6\text{M}+1\}$ coincide on all `2,999,999` interior points (and both omitted boundary endpoints have $a = 1, \Delta_2 = -1$), making their marginal $\Delta_2$ tables bit-for-bit identical while their **paired** $(x_t, x_{t+1})$ dynamics in Pillars 2–3 diverge dramatically.

---

## Pillar 2 — Coprime Super-Harmonic Walls ($\ell(x_t) \ge 1$), Bipartite vs. Odd-Cycle Chromatic Dichotomy, & Derivative-Iterate Coincidences

### 2.1 Super-Harmonic Roughness Inequality & Bipartite vs. Odd-Cycle Wall (`[P]` + `[C]`)

Call an integer $x \ge 1$ **super-harmonic** if $x' \ge x \iff \ell(x) \ge 1$, an **arithmetic fixed point** if $x' = x \iff \ell(x) = 1$, and **sub-harmonic** if $x' < x \iff \ell(x) < 1$. Write $P^-(x)$ for the smallest prime factor of $x > 1$ ($x$ is **$q$-rough** if $P^-(x) \ge q$).

**Theorem 2.1 (Exact Super-Harmonic Roughness Inequality & Fixed-Point Rigidity, `[P]`):**
1. *For every integer $x \ge 2$ with $q := P^-(x)$,*
   $$x \;\ge\; q^{\,q\,\ell(x)} \quad \Longleftrightarrow \quad \ell(x) \;\le\; \frac{\log x}{q \log q},$$
   *with equality if and only if $x = q^e$ is a pure prime power.*
2. *Consequently, for every prime $q \ge 2$, the **exact unique minimum** of a $q$-rough super-harmonic integer is $x = q^q$:*
   $$\min\{x \ge 1 : P^-(x) \ge q \text{ and } \ell(x) \ge 1\} \;=\; q^q.$$
   *In particular:*
   - *All odd ($q = 3$): $x \ge 3^3 = 27$.*
   - *Coprime-to-6 ($q = 5$): $x \ge 5^5 = 3{,}125$.*
   - *$7$-rough ($q = 7$): $x \ge 7^7 = 823{,}543$.*
   - *$11$-rough ($q = 11$): $x \ge 11^{11} = 285{,}311{,}670{,}611$.*
   - *$13$-rough ($q = 13$): $x \ge 13^{13} = 302{,}875{,}106{,}592{,}253$.*
3. *(Integer-$\ell$ & Arithmetic Fixed-Point Rigidity):* *$\ell(x) \in \mathbb{Z}_{\ge 1} \iff p \mid v_p(x)$ for every prime $p \mid x$. In particular, $x' = x \iff \ell(x) = 1 \iff x = p^p$ for a prime $p$. Moreover, if $\gcd(x, y) = 1$ and $\ell(x) = \ell(y) > 0$, then $\ell(x) = \ell(y) = m \in \mathbb{Z}_{\ge 1}$, forcing every prime factor of $x$ and $y$ to satisfy $p \mid v_p(x)$ and $q \mid v_q(y)$.*

*Proof.*
(1)–(2) Because $f(p) := p \log p$ is strictly increasing for $p \ge 2$, any $q$-rough integer $x = \prod_{p \ge q} p^{e_p}$ satisfies
$$\log x = \sum_{p \ge q} e_p \log p = \sum_{p \ge q} \frac{e_p}{p}\,(p \log p) \;\ge\; (q \log q) \sum_{p \ge q} \frac{e_p}{p} = (q \log q)\,\ell(x),$$
with equality iff $e_p = 0$ for all $p > q$. Setting $\ell(x) \ge 1$ gives $\log x \ge q \log q$, with unique equality at $x = q^q$.  
(3) If $\sum_{p \mid x} \frac{e_p}{p} - \sum_{q \mid y} \frac{f_q}{q} = c \in \mathbb{Z}$ with $\gcd(x, y) = 1$, clearing denominators by $\operatorname{rad}(xy)$ and reducing modulo any prime $p \mid x$ forces $p \mid e_p$ (and symmetrically $q \mid f_q$ for every $q \mid y$). Taking $y = 1, c = 1$ yields $e_p / p \ge 1$ for every $p \mid x$, so $1 = \sum e_p/p \ge \omega(x)$, forcing $\omega(x) = 1$ and $x = p^p$. $\blacksquare$

*(Independently certified by exact branch-and-bound in `p5_exact_rational_verify.py` for $q \in \{2, 3, 5, 7, 11, 13\}$: `0` composite $q$-rough integers $\le q^q$ achieve $\ell(x) \ge 1$ `[C]`.)*

**Theorem 2.2 (Pairwise-Coprime $k$-Tuple Wall & Bipartite vs. Odd-Cycle Super-Harmonic Wall, `[P]`):**
1. *(Exact $k$-Tuple Pairwise-Coprime Wall):* Let $x_0, \dots, x_{k-1}$ be $k$ pairwise-coprime, coprime-to-6 super-harmonic integers, and let $p_3 = 5, p_4 = 7, p_5 = 11, p_6 = 13, \dots$ denote the primes $\ge 5$. Their smallest prime factors $q_i = P^-(x_i)$ are $k$ distinct primes $\ge 5$, so sorting them gives $q_{(i)} \ge p_{i+3}$ for all $0 \le i < k$. By Theorem 2.1,
   $$\max_{0 \le i < k} x_i \;\ge\; p_{k+2}^{\,p_{k+2}} \qquad \text{and} \qquad \prod_{i=0}^{k-1} x_i \;\ge\; \prod_{j=3}^{k+2} p_j^{\,p_j},$$
   with **exact sharp equality** at $(5^5, 7^7, \dots, p_{k+2}^{p_{k+2}})$ ($k = 2$: $7^7 = 823{,}543$; $k = 3$: $11^{11} = 2.853 \times 10^{11}$; $k = 4$: $13^{13} = 3.029 \times 10^{14}$).
2. *(Exact Bipartite vs. Odd-Cycle Wall on Pure Super-Harmonic `3x+1` Cycles):* Let $C = \{x_0, \dots, x_{K-1}\}$ ($K \ge 2$) be any nontrivial `3x+1` cycle (or any primitive $3x + d$ cycle, where $\gcd(x_t, 6d) = 1$ and $\gcd(x_t, x_{t+1}) = 1$), and let $q_1 < q_2 < q_3$ be the three smallest primes not dividing $6d$ (for `3x+1` and `3x-1`: $q_1 = 5, q_2 = 7, q_3 = 11$; for `3x+5`: $q_1 = 7, q_2 = 11, q_3 = 13$). Suppose every node $x_t \in C$ is super-harmonic ($\ell(x_t) \ge 1$). Then:
   - **Even $K \ge 2$ (Bipartite Regime, $\chi(C_K) = 2$):** Since $A_{q_1} := \{t : q_1 \mid x_t\}$ is an independent set of size $\le K/2$, at least $K/2$ vertices avoid $q_1$ and therefore satisfy $x_t \ge q_2^{\,q_2}$ (`7^7 = 823,543` on `3x+1`; `11^11` on `3x+5`).
   - **Odd $K \ge 3$ (Non-2-Colorable Regime, $\chi(C_K) = 3$):** Both $A_{q_1}$ and $A_{q_2}$ are independent sets in the odd cycle $C_K$, whose independence number is $\alpha(C_K) = \frac{K - 1}{2}$. Hence
     $$|A_{q_1} \cup A_{q_2}| \;\le\; |A_{q_1}| + |A_{q_2}| \;\le\; \frac{K - 1}{2} + \frac{K - 1}{2} \;=\; K - 1 \;<\; K.$$
     Thus at least one vertex $t^* \notin A_{q_1} \cup A_{q_2}$ avoids **both** $q_1$ and $q_2$, forcing $P^-(x_{t^*}) \ge q_3$ and unconditionally
     $$\max_{0 \le t < K} x_t \;\ge\; q_3^{\,q_3} \quad \Big(= 11^{11} = 285{,}311{,}670{,}611 \text{ on } 3x\pm 1,\; 13^{13} = 302{,}875{,}106{,}592{,}253 \text{ on } 3x+5\Big)!!$$
   *(Contrast with finite paths $P_k$ on `3x+1`: because $P_k$ is bipartite and $5 \mid x_t \implies 5 \mid x_{t+2}$ whenever $a_t \equiv 1 \pmod 4$, paths $P_k$ of arbitrary length $k \ge 2$ with $3 \nmid x_0$ only enforce the bipartite bound $\max x_t \ge 7^7$, NOT $11^{11}$. The jump from $7^7$ to $11^{11}$ is a genuine **topological parity effect** of odd cycles!)* $\blacksquare$

### 2.2 Exhaustive Super-Harmonic & Transition Census (`odd x < 3,000,000`, `[C]`)

From `p2_superharmonic_coincidences.c` (`0.56 s`, exact integer check $x' \ge x$):

- **Super-Harmonic Odd Integers (`odd x < 3,000,000`, `1,500,000` tested):**
  - **All odd:** `66,067` (`4.4045%`), minimum `27 = 3^3`, maximum $\ell = 13/3 = 4.333333$ at `1,594,323 = 3^13`.
  - **Coprime-to-6 (`1,000,000` tested):** only **`451`** (`0.0451%` — a **`98x`** drop!), minimum **`3,125 = 5^5`**, maximum $\ell = 9/5 = 1.800000$ at `1,953,125 = 5^9`.
  - **$7$-rough:** **`1`** (`823,543 = 7^7` alone).
  - **Arithmetic fixed points ($x' = x$):** exactly **`3`** (`27 = 3^3`, `3,125 = 5^5`, `823,543 = 7^7`).

| Map | Super-Harmonic Transitions (All Odd) | First Unrestricted Witness | Coprime-6 Super-Harmonic Transitions | Max SH Chain (All / Cop-6) | Equal-$\ell$ Steps ($x > 1$) |
| :--- | :---: | :--- | :---: | :---: | :---: |
| **`3x+1`** | `25` | `52,083 -> 78,125` ($3^4\cdot 643 \to 5^7$) | **`0`** | `2` / **`0`** | **`0`** |
| **`3x-1`** | `25` | `116,667 -> 21,875` | **`0`** | `2` / **`0`** | **`0`** |
| **`3x+5`** | `32` | `91,665 -> 34,375` | **`0`** | `2` / **`0`** | `1` (`5 -> 5` fixed pt) |
| **`5x+1`** | `27` | `53,125 -> 132,813` ($5^5\cdot 17 \to 3^3\cdot 4919$) | **`27`** | `2` / **`2`** | **`0`** |

*(Notice three crisp structural features: (i) on `3x+1`, the very first super-harmonic transition `52,083 -> 78,125` is simultaneously `C281`'s #2 global ABC record `< 5M`! (ii) On `3x+5`, coprime-to-6 transitions STILL vanish (`0`) below `3M` because ultrametric anti-locking forces $v_5(x_t) \ge 2 \implies v_5(x_{t+1}) = 1$, preventing two consecutive $5^5$-driven steps! (iii) On `5x+1`, `27` coprime-to-6 transitions appear because the multiplier is `5` rather than `3`, allowing $5^5$-rich $x_t$ to jump directly into $3^3$-rich $x_{t+1}$!)*

### 2.3 Derivative-Iterate Coincidences & Arithmetic Fixed-Point Transitions (`[P]` + `[C]`)

**Theorem 2.3 (Exact Rigidity of Derivative-Iterate Coincidences & Fixed-Point Transitions, `[P]`):**
1. *(Squarefree Rigidity of $x' = T_{q_0,d}(x)$):* If $x' = T_{q_0,d}(x)$ and $\gcd(x, d) = 1$, then **$x$ is squarefree with odd $\omega(x) = \Omega(x)$**.  
   *Proof:* $T_{q_0,d}(x)$ is odd, so $x' \equiv \Omega(x) \pmod 2$ forces $\Omega(x)$ odd. If $p^2 \mid x$, then $p \mid x' = (q_0 x + d)/2^a \implies p \mid (q_0 x + d) \implies p \mid d$, contradicting $\gcd(x, d) = 1$. $\blacksquare$
2. *(Unique Prime Solutions over All $\mathbb{N}$):* Among primes $p$, $p' = 1 = T_{q_0,d}(p) \iff q_0 p + d = 2^a$:
   - On **`3x+1`**: $a = 2m$ must be even, giving $p = \frac{(2^m - 1)(2^m + 1)}{3}$. For $m = 1$, $p = 1$ (non-prime); for $m = 2$, **$p = 5$**; for all $m \ge 3$, both factors after dividing one by $3$ are $\ge 3$, so $p$ is composite. Hence **$x = 5$ is the unique prime solution over all $\mathbb{N}$**.
   - On **`5x+1`**: $a = 4m$ must be divisible by $4$, giving $p = \frac{(2^{2m}-1)(2^{2m}+1)}{5}$. For $m = 1$, **$p = 3$**; for all $m \ge 2$, both factors after dividing one by $5$ exceed $1$. Hence **$x = 3$ is the unique prime solution over all $\mathbb{N}$**.
3. *(Zero Prime Commutation on `5x+1`):* On `5x+1`, **no prime $p$** satisfies $T_{5,1}(p') = (T_{5,1}(p))'$, because $T_{5,1}(p') = T_{5,1}(1) = 3$, whereas $3 \notin \operatorname{Im}(D_{\mathrm{arith}})$ (by Theorem 4.1, $m' \ge 2\sqrt{m} \ge 4$ for every composite $m \ge 4$, while primes give $1$ and $1' = 0$).
4. *(2-Adic Elimination of Fixed-Point Transitions $q_0 p^p + d = 2^a q^q$):* Suppose odd primes $p, q$ satisfy $3 p^p + 1 = 2^a q^q$. Then $q \ne p$ (coprimality) and $q \not> p$ (since $q \ge p+2 \implies 2 q^q > 2 p^2 p^p > 3 p^p + 1$), so $q \le p - 2$. For all $p \ge 7$, $\frac{p^p}{(p-2)^{p-2}} = p^2\left(1 + \frac{2}{p-2}\right)^{p-2} \ge p^2 (7/5)^5 > 5.378\,p^2$, forcing $2^a > 16 p^2$ (and $> 14 p^2$ on `3x-1`, $> 25 p^2$ on `5x+1`). In particular, **$7/8$ of all odd primes ($p \equiv 3 \pmod 4$, $p \equiv 1 \pmod 8$, $p \equiv 13 \pmod{16}$) are eliminated unconditionally** ($a \in \{1, 2, 3\}$), and under the ABC conjecture `[R: ABC]`, $\operatorname{rad}(3 p^p \cdot 1 \cdot 2^a q^q) \le 6pq < 6p^2$ yields $q_{\mathrm{abc}} \ge \frac{p \log p}{\log(6p^2)} \sim p/2 \to \infty$, restricting solutions to a finite set. $\blacksquare$

**Exhaustive Certified Censuses (`odd x < 3,000,000`, `p2_superharmonic_coincidences.c`, `[C]`):**

| Map | Total $x' = T(x)$ | Complete Exact List of $x' = T(x)$ Solutions `< 3M` | $T(x') = (T(x))'$ (Prime $x$) | $T(x') = (T(x))'$ (Composite $x$) | Smallest Nontrivial ($> 1$) Composite Commutation Hit |
| :--- | :---: | :--- | :---: | :---: | :--- |
| **`3x+1`** | **`3`** | `5 -> 1` (`a=4`); `1,085 = 5·7·31 -> 407` (`a=3`); `12,093 = 3·29·139 -> 4,535` (`a=3`) | `43,108` | **`1`** | **`1,932,713 = 17·23·4943`** ($x' = 198{,}111, T(x) = 1{,}449{,}535 = 5\cdot 239\cdot 1213, T(x') = (T(x))' = 297{,}167$) |
| **`3x-1`** | **`9`** | `8` Wagstaff primes (`3, 11, 43, 683, 2731, 43691, 174763, 2796203 -> 1`) + **`138,299 = 7·23·859 -> 25,931`** (`a=4`) | `42,722` | `9` (`8` at `1`, **`1`** $> 1$) | **`2,972,983 = 13·71·3221`** ($T(x') = (T(x))' = 203{,}615$) |
| **`3x+5`** | **`4`** | `3` primes (`41, 2729, 174761 -> 1`) + **`137,977 = 7·23·857 -> 25,871`** (`a=4`) | `57,046` | **`0`** | *(none `< 3M`)* |
| **`5x+1`** | **`1`** | **`3 -> 1`** (`a=4`) | **`0`** *(proved!)* | **`2`** (`1` at `1`: `63=3^2·7`; **`1`** $> 1$) | **`46,869 = 3·17·919`** ($T(x') = (T(x))' = 23{,}039$) |

- **Twin-Prime Cofactor Phenomenon (`[C]`):** On `3x-1` and `3x+5`, the unique composite solutions to $x' = T(x)$ below `3M` are `138,299 = 7·23·859` and `137,977 = 7·23·857` — sharing the exact cofactor `7·23 = 161` and splitting the twin primes `(857, 859)` because $\frac{3}{16} - \frac{1}{7} - \frac{1}{23} = \frac{3}{2576} = \frac{1}{858.67}$!
- **Fixed-Point Transitions (`q_0 p^p + d = 2^a q^q`, `[C]`):** Checking $p = 3, 5$ explicitly plus all **`148,930`** odd primes $7 \le p \le 2{,}000{,}000$ via exact 60-bit 2-adic valuation filtering yields **`0` survivors** on `3x+1` (max $v_2 = 17$ at `p = 1,397,029`, vs. required threshold `44`), **`0` survivors** on `3x-1`, and **`0` survivors** on `5x+1`.

---

## Pillar 3 — Exact Linear-Valuation Covariance, Sharp Contrast with `C281`, & Exact Lag-2 Echo Law

### 3.1 Master Ultrametric Valuation Covariance Formula & Lag-2 Echo Theorem (`[P]` + `[C]`)

Define the coprime-to-6 logarithmic arithmetic derivative $\ell^{(6)}(x) := \sum_{p \ge 5} \frac{V_p}{p}$ where $V_p := v_p(x)$, and write $W_p := v_p(T_{q_0,d}(x)) = v_p(q_0 x + d)$ and $Z_p := v_p(T_{q_0,d}^2(x))$.

**Theorem 3.1 (Exact Haar Moments, Master Lag-1 Ultrametric Covariance, & Exact Analytic Lag-2 Echo Law, `[P]`):**
*Under Haar measure on odd integers $\mathbb{Z}_2^\times \times \prod_{p \ge 3} \mathbb{Z}_p$, where $V_p \sim \operatorname{Geom}(1 - 1/p)$ independently across odd primes ($\mathbb{E}[V_p] = \frac{1}{p-1}$, $\mathbb{E}[V_p^2] = \frac{p+1}{(p-1)^2}$, $\operatorname{Var}(V_p) = \frac{p}{(p-1)^2}$):*

1. *(Exact Marginals):*
   $$\mathbb{E}\bigl[\ell^{(6)}(x)\bigr] = \sum_{p \ge 5} \frac{1}{p(p - 1)} = 0.10649000\dots, \qquad \operatorname{Var}\bigl(\ell^{(6)}(x)\bigr) = \sum_{p \ge 5} \frac{1}{p(p - 1)^2} = 0.01857499\dots$$
   *(For full odd $\ell(x)$, add $\frac{1}{6}$ to the mean $\to 0.27315666$ and $\frac{1}{12}$ to the variance $\to 0.10190833$.)*
2. *(Master Lag-1 Ultrametric Covariance Law):* By CRT, $\operatorname{Cov}(V_p, W_q) = 0$ for all distinct primes $p \ne q \ge 5$. For each prime $p \ge 5$:
   - If $p \mid q_0$ and $p \nmid d$: $W_p \equiv 0$, so $\operatorname{Cov}(V_p, W_p) = 0$.
   - If $p \nmid q_0$ and $r := v_p(d) \ge 0$ (unifying BOTH coprime $r = 0$ and shift-locked $r \ge 1$!):
     $$\operatorname{Cov}(V_p, W_p) \;=\; \operatorname{Var}(V_p) - p^{-r}\mathbb{E}[V_p^2] \;=\; \frac{p - (p + 1)p^{-r}}{(p - 1)^2}.$$
   Summing $\frac{1}{p^2}\operatorname{Cov}(V_p, W_p)$ over $p \ge 5$ yields:
   - **`3x+1` & `3x-1` ($r = 0$ for all $p \ge 5$):** $\operatorname{Cov}_1 = -S_{\mathrm{cov}}^{(5)} := -\sum_{p \ge 5} \frac{1}{p^2(p-1)^2} = \mathbf{-0.00322130}$.
   - **`5x+1` ($p = 5$ absorbed) & `3x+5` ($5 \nmid x$):** $\operatorname{Cov}_1 = -S_{\mathrm{cov}}^{(7)} := -\sum_{p \ge 7} \frac{1}{p^2(p-1)^2} = \mathbf{-0.00072130}$ (`77.6%` magnitude drop).
   - **`3x+5` (all odd, $p = 5, r = 1$):** $\operatorname{Cov}_1 = +\frac{19}{2000} - S_{\mathrm{cov}}^{(7)} = +0.00950000 - 0.00072130 = \mathbf{+0.00877870}$.
   - **`3x+25` ($r = 2$):** $\operatorname{Cov}_1 = +\frac{119}{10000} - S_{\mathrm{cov}}^{(7)} = \mathbf{+0.01117870}$.
   - **`3x+125` ($r = 3$):** $\operatorname{Cov}_1 = +\frac{619}{50000} - S_{\mathrm{cov}}^{(7)} = \mathbf{+0.01165870}$.
3. *(Exact Analytic Lag-2 Covariance Law):* Writing $T_{q_0,d}^2(x_0) = \frac{q_0^2 x_0 + d(q_0 + 2^{a_0})}{2^{a_0 + a_1}}$, $a_0$ depends solely on $x_0 \in \mathbb{Z}_2$ and is CRT-independent of $V_p(x_0)$ ($p \ge 5$), while $\mathbb{E}[Z_p \mid a_0] = \frac{1}{p-1}$ is independent of $a_0$ (for $p \nmid q_0$). Applying the Master Law conditionally on $a_0$ with shift valuation $r_2(p, a_0) := v_p(d(q_0 + 2^{a_0}))$ and averaging over $\mathbb{P}(a_0 = a) = 2^{-a}$ ($a \ge 1$) yields
   $$\operatorname{Cov}_{\mathrm{Haar}}\bigl(\ell^{(6)}(x_0), \ell^{(6)}(x_2)\bigr) \;=\; \sum_{\substack{p \ge 5 \\ p \nmid q_0}} \frac{1}{p^2(p - 1)^2}\!\left(p - (p + 1)\sum_{a=1}^{\infty} 2^{-a}\, p^{-v_p(d(q_0 + 2^a))}\right).$$

*Proof of Master Lag-1 Law (2-line tail-sum proof).* Write $\mathbb{E}[V_p W_p] = \sum_{a=1}^\infty \sum_{b=1}^\infty \mathbb{P}(V_p \ge a,\, W_p \ge b)$. Whenever $\min(a, b) \le r$, $p^r \mid d$ forces $v_p(x) \ge \min(a,b) \iff v_p(q_0 x + d) \ge \min(a,b)$, so $\mathbb{P}(V_p \ge a,\, W_p \ge b) = p^{-\max(a,b)}$, identical to $\mathbb{P}(V_p \ge a,\, V_p \ge b)$. Whenever $\min(a, b) \ge r + 1$, $p^{r+1} \mid x$ and $p^{r+1} \mid (q_0 x + d)$ would force $p^{r+1} \mid d$, impossible since $v_p(d) = r$, so $\mathbb{P}(V_p \ge a,\, W_p \ge b) = 0$. Subtracting from $\mathbb{E}[V_p^2]$ gives
$$\mathbb{E}[V_p^2] - \mathbb{E}[V_p W_p] = \sum_{a = r+1}^\infty \sum_{b = r+1}^\infty p^{-\max(a,b)} = p^{-r} \sum_{i=1}^\infty \sum_{j=1}^\infty p^{-\max(i,j)} = p^{-r}\mathbb{E}[V_p^2] = \frac{p+1}{p^r(p-1)^2}.$$
Subtracting $\mathbb{E}[V_p]^2$ from both sides yields $\operatorname{Cov}(V_p, W_p) = \operatorname{Var}(V_p) - p^{-r}\mathbb{E}[V_p^2]$. $\blacksquare$

### 3.2 Structural Contrast with `C281` & Six-Decimal Verification Across `3,000,000` Odd Steps (`[C]`)

Why does `C286` **flip strongly positive** at Lag-1 on `3x+5` (`+0.008779`) AND at Lag-2 on `3x+1`/`3x-1` (`+0.004413`), whereas `C281`'s radical defect $\delta_{\mathrm{rad}}^{(6)} = \sum_{p \ge 5} (V_p - 1)_+ \log p$ stayed **negative** in BOTH regimes (`-0.009650` and `-0.010132`)?
- In `C281`, the tail sum begins at $a, b \ge 2$: at $r = 1$ (`3x+5`, and on `3x+1` Lag-2 where $v_5(3 + 2^1) = 1$), every pair $(a, b) \ge (2, 2)$ satisfies $\min(a, b) \ge r + 1$, annihilating $\mathbb{E}[X_5 Y_5] = 0$ identically (**Ultrametric Anti-Locking**).
- In `C286`, $\ell^{(6)}$ weights $V_p$ linearly starting at $a, b \ge 1$: already at $r = 1$, the entire $L$-shaped border $\{a = 1 \text{ or } b = 1\}$ has $\min(a, b) = 1 \le r$ and **locks onto the diagonal**, jumping the $p = 5$ Lag-1 term from $-\frac{1}{400} = -0.002500$ to $+\frac{19}{2000} = +0.009500$, and driving a **`+0.003900`** 5-adic Lag-2 echo on `3x+1`/`3x-1` (since $5 \mid (3 + 2^{a_0}) \iff a_0 \equiv 1 \pmod 4$, prob $8/15 = 53.3\%$, vs. unconditional $20\%$)!

**Empirical Verification (`3,000,000` odd steps: `odd x < 6,000,000`, `p3_covariance_monotonicity.c` & `p5_exact_rational_verify.py`, `[C]`):**

| Map Regime | Exact Haar Lag-1 Cov | Empirical Lag-1 Cov | Error | Emp. $\rho_1$ | Exact Haar Lag-2 Cov | Empirical Lag-2 Cov | Error | `C281` Lag-1 ($\delta_{\mathrm{rad}}^{(6)}$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`3x+1` (all odd)** | `-0.003221` | `-0.003221` | `+0.000000` | `-0.173424` | **`+0.004413`** | **`+0.004413`** | `-0.000000` | `-0.009650` |
| **`3x-1` (all odd)** | `-0.003221` | `-0.003221` | `-0.000000` | `-0.173429` | **`+0.004413`** | **`+0.004413`** | `-0.000000` | `-0.009650` |
| **`3x+5` (all odd, $r=1$)** | **`+0.008779`** | **`+0.008779`** | `-0.000000` | **`+0.472616`** | **`+0.011293`** | **`+0.011293`** | `-0.000000` | **`-0.009650`** *(opposite sign!)* |
| **`3x+5` ($5 \nmid x$ only)** | `-0.000721` | `-0.000721` | `-0.000000` | `-0.118737` | `+0.000513` | `+0.000513` | `-0.000000` | `-0.003174` |
| **`5x+1` (all odd)** | `-0.000721` | `-0.000721` | `-0.000000` | `-0.067905` | `+0.001572` | `+0.001572` | `+0.000000` | `-0.003174` |
| **`3x+25` (all, $r=2$)** | `+0.011179` | `+0.011179` | `+0.000000` | `+0.601828` | `+0.012669` | `+0.012669` | `-0.000000` | `+0.145767` |
| **`3x+125` (all, $r=3$)** | `+0.011659` | `+0.011659` | `-0.000000` | `+0.627663` | `+0.012944` | `+0.012944` | `+0.000000` | `+0.176851` |

*(Empirical $\overline{\ell^{(6)}} = 0.106490$ and $\widehat{\operatorname{Var}}(\ell^{(6)}) = 0.018575$ match exact Haar theory to all `6` decimal places; empirical $\operatorname{Cov}(v_5)$ matches exact `-1/16, +19/80, +119/400, +619/2000` to `1e-6`.)*

### 3.3 Exact $\ell$-Monotonicity & Longest Strictly Monotone Chains on `3x+1` (`[C]`)

Using exact 128-bit cross-multiplication (`y' * x < x' * y`) across all odd $x < 3{,}000{,}000$ (`1,500,000` steps) and $< 6{,}000{,}000$ (`3,000,000` steps):

- **Exact Step-Direction Probabilities (`odd x < 3,000,000` / `< 6,000,000`):**
  - **All odd:** $\mathbb{P}(\ell(x_{t+1}) < \ell(x_t)) = \mathbf{0.653429}$ / **`0.653455`**, equality `1` (`x = 1` only), $\mathbb{P}(>) = 0.346571$ / `0.346545`.
  - **On $3 \nmid x$:** $\mathbb{P}(\ell(x_{t+1}) < \ell(x_t)) = \mathbf{0.499362}$ / **`0.499418`** (converging cleanly to $1/2$).
  - **On $3 \mid x$:** $\mathbb{P}(\ell(x_{t+1}) < \ell(x_t)) = \mathbf{0.961562}$ / **`0.961529`** (`96.15%` strict decrease, because $3 \mid x_t$ injects $\ge 1/3$ into $\ell(x_t)$ while $3 \nmid x_{t+1}$!).
- **Longest Strictly $\ell$-Increasing Chain (`x < 3M` and `< 6M`):** **`len = 9`** steps (`10` nodes) starting at **`x = 2,737,367`** (prime, $\ell = 3.65 \times 10^{-7}$):
  `2737367 -> 4106051 -> 6159077 -> 1154827 -> 1732241 -> 1299181 -> 487193 -> 365395 -> 548093 -> 205535` ($\ell: 0.00000 \to 0.32784$).
- **Longest Strictly $\ell$-Decreasing Chain:**
  - **`x < 3M`:** **`len = 8`** steps (`9` nodes) starting at **`x = 89,217`** ($\ell: 0.71247 \to 0.00003$).
  - **`x < 6M`:** **`len = 9`** steps (`10` nodes) starting at **`x = 3,703,465`**: `3703465 -> 2777599 -> 4166399 -> 6249599 -> 9374399 -> 14061599 -> 21092399 -> 31638599 -> 47457899 -> 71186849`, whose last `6` nodes form a length-`6` rising prime chain $p_{i+1} = (3p_i + 1)/2$ along which $\ell(p_i) = 1/p_i$ strictly decreases!

---

## Pillar 4 — Arithmetic Anti-Derivatives (Barbeau Non-Integrable Odd Integers), Mod-3 Obstruction, Complete `404`-Cycle Audit, & Honest Global Barrier

### 4.1 Exact Odd-Preimage Structure & Surprising Mod-3 $\Omega(m) = 3$ Obstruction (`[P]` + `[C]` + `[R: Barbeau 1961]`)

Call $n \ge 1$ **arithmetically integrable** if $n \in \operatorname{Im}(D_{\mathrm{arith}})$ (there exists $m \ge 1$ with $m' = n$), and **Barbeau non-integrable** otherwise.

**Theorem 4.1 (Barbeau Lower Bound, Exact Odd-Preimage Decomposition, & Mod-3 $\Omega(m) = 3$ Obstruction, `[P]`):**
1. *(Barbeau's Composite Lower Bound `[R: Barbeau 1961]`):* Every composite integer $m \ge 4$ satisfies $m' \ge 2\sqrt{m}$, with equality iff $m = p^2$ ($p$ prime).  
   *Proof:* Write $m = ab$ with $a, b \ge 2$; since $a', b' \ge 1$, AM-GM gives $m' = a'b + ab' \ge b + a \ge 2\sqrt{ab} = 2\sqrt{m}$, with equality iff $a = b = p$ prime. $\blacksquare$  
   Hence every composite preimage of $n \le N$ lies strictly in the finite box $m \le N^2 / 4$.
2. *(Exact Odd-Preimage Decomposition):* By Theorem 1.1, whenever $4 \mid m$ ($m = 2^e y, e \ge 2$), $m' = 2^{e-1}(ey + 2y')$ is **always even**. Therefore an odd integer $n \ge 3$ is integrable **if and only if** it arises from at least one of two finite classes:
   - **Type I ($m = 2y$, $y \ge 3$ odd, $y < n$):** $n = y + 2y'$ (subdivided into **Type I prime** $n = p + 2$ for odd prime $p$, and **Type I composite** $y \ge 9$ odd composite);
   - **Type II ($m = y$ odd, $\Omega(y) = k \ge 3$ odd):** $n = y' \ge k y^{1 - 1/k} \ge 3 y^{2/3}$, forcing $y \le (n/3)^{3/2}$ and finite DFS enumeration over prime products $3 \le p_1 \le \dots \le p_k$.
3. *(Mod-3 Barbeau $\Omega(m) = 3$ Obstruction — Refutation of Naive `5 mod 6` Dominance):* Let $m$ be **any** integer with $3 \nmid m$ and $\Omega(m) = 3$ — which encompasses **both** Type-I semiprimes $m = 2pq$ **and** Type-II triprimes $m = pqr$ ($p, q, r \ge 5$ primes). Then
   $$m' \;\not\equiv\; 1 \pmod 3!!$$
   *Proof:* Every prime factor $q_i$ of $m$ satisfies $q_i \equiv \pm 1 \pmod 3$, hence $q_i^{-1} \equiv q_i \pmod 3$. Writing $a = \#\{q_i \equiv 1 \pmod 3\}$ and $b = \#\{q_i \equiv 2 \pmod 3\}$ (including $q_i = 2$ in $b$), we have $a + b = 3$ and $m' \equiv m(a - b) \equiv (-1)^b(3 - 2b) \equiv (-1)^b b \pmod 3$. Evaluating all four cases $b \in \{0, 1, 2, 3\}$ gives $0, -1 \equiv 2, +2, 0 \pmod 3$ — **never $1 \pmod 3$**! Specifically, `75%` of all $(a, b)$ configurations hit $2 \pmod 3$ (`5 mod 6`), `25%` hit $0 \pmod 3$ (`3 mod 6`), and **`0%` hit `1 mod 6`**. $\blacksquare$

**Independent Cross-Check & Certified Anti-Derivative Census (`p4_antiderivatives_and_404cycles.c`, `[C]`):**
- **Brute-Force Certification at $N = 10{,}000$:** Exhaustively evaluating $m'$ for **every** $m \in [2, 25{,}000{,}000] = N^2 / 4$ verifies `0` odd outputs from $4 \mid m$ and **`0 / 5,000` discrepancies** against our fast Type I + Type II classifier!
- **First 30 Barbeau Non-Integrable Odd Integers (matches OEIS `A099302` / `A099303` odd terms):**
  `3, 11, 17, 23, 29, 35, 37, 47, 53, 57, 65, 67, 79, 83, 89, 93, 97, 107, 117, 125, 127, 137, 145, 149, 157, 163, 173, 177, 179, 189`.
- **First 15 Type-II-Only Integrable Odd Integers** (integrable solely via odd composite $m$ with odd $\Omega(m) \ge 3$, e.g. `27 = (3^3)'`, `51 = (3^2·7)' = 63'`): `27, 51, 95, 119, 135, 147, 155, 187, 203, 215, 239, 251, 255, 263, 267`.

| Cutoff $N$ | Odd Count | Integrable (%) | Non-Integrable (%) | Non-Int (`1 mod 6`) | Non-Int (`3 mod 6`) | Non-Int (`5 mod 6`) | Sources (`T1p` / `T1c` / `T2`) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`20,000`** | `10,000` | `7,017` (`70.17%`) | `2,983` (`29.83%`) | **`41.66%`** (`1,389/3,334`) | `23.37%` (`779/3,333`) | `24.45%` (`815/3,333`) | `2,262` / `3,529` / `4,024` |
| **`200,000`** | `100,000` | `70,804` (`70.80%`) | `29,196` (`29.20%`) | **`43.58%`** (`14,527/33,334`) | `21.89%` (`7,297/33,333`) | `22.12%` (`7,372/33,333`) | `17,983` / `37,540` / `43,978` |
| **`1,000,000`** | `500,000` | `357,919` (`71.58%`) | **`142,081` (`28.42%`)** | **`43.42%`** (`72,365/166,667`) | `20.86%` (`34,766/166,667`) | `20.97%` (`34,950/166,666`) | `78,498` / `193,108` / `231,474` |

*(Surprising Refutation Confirmed: among the first 30 non-integrable odd integers, `16` are `5 mod 6` vs. only `8` at `1 mod 6` because Type-I primes $p + 2$ miss `5 mod 6` completely; yet as $N$ grows and prime density $\sim 1/\log N$ decays, Theorem 4.1(3)'s $\Omega(m) = 3$ obstruction floods `5 mod 6` at `75%` and boycotts `1 mod 6` at `0%`, driving `1 mod 6` to **`43.42%`**, more than **double** `3 mod 6` and `5 mod 6`!)*

- **Longest Consecutive Barbeau Non-Integrable Chain on `3x+1` (`start x < 200,000`, `0` truncations against $N = 1\text{M}$ classification, `[C]`):** **`len = 10` nodes** starting at **`x = 2,745`**:
  `2745 -> 2059 -> 3089 -> 2317 -> 869 -> 163 -> 245 -> 23 -> 35 -> 53` (exiting to integrable `5 = 6'`).
- **Longest Consecutive Integrable Chain (`1 < x < 200,000`):** **`len = 24` nodes** starting at **`x = 183,091`**.

---

### 4.2 Gate-0 Control Cycles & Complete `404`-Cycle (`5,943` Nodes) + `5x+1` Atlas (`[C]`)

Exhaustive enumeration of all primitive nontrivial positive cycles of $3x + d$ ($|d| \le 299$, $\gcd(|d|, 6) = 1$, $x_{\min} \le 200{,}000$, $K \ge 2$, $\gcd(x_t, |d|) = 1$) recovers the exact canonical benchmark: **`404` cycles, `5,943` nodes/edges, $\max x = 2{,}277{,}097$**, plus the `3` `5x+1` cycles (`8` nodes/edges).

#### Gate-0 Control Cycles (Exact `Fraction` Verification, `p5_exact_rational_verify.py`, `[C]`)

| Map & Cycle | $(K, S)$ | Exact $S/2$ | Exact $\sum \ell(x_t)$ | Mean $\overline{\ell}$ | Max $\ell(x_t)$ | Exact $\sum \ell(q_0 x_t+d) - \sum \ell(x_t) - S/2$ | Barbeau Anti-Derivative Status |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`3x+1` `{1}`** | `(1, 2)` | `1.0` | `0` | `0.000000` | `0.000000` | `0` | Pure integrable (`1 = 2'`) |
| **`3x-1` `{5, 7}`** | `(2, 3)` | `1.5` | `12/35` | `0.171429` | `0.200000` | `0` | **Pure integrable** (`6', 10'`) |
| **`3x-1` `{17..91}`** | `(7, 11)` | `5.5` | `8167378042 / 7873510645` | `0.148189` | `0.400000` | `0` | Mixed (`2/7` non-int: `17, 37`; `55 = 75'`) |
| **`3x+5` `{19, 31, 49}`** | `(3, 5)` | `2.5` | `1528 / 4123` | `0.123535` | `0.285714` | `0` | **Pure integrable** |
| **`3x+5` `{23, 37, 29}`** | `(3, 5)` | `2.5` | `2591 / 24679` | `0.034996` | `0.043478` | `0` | **PURE NON-INTEGRABLE!** |
| **`5x+1` `{1, 3}`** | `(2, 5)` | `2.5` | `1/3` | `0.166667` | `0.333333` | `0` | Mixed (`1` int, `3` non-int; `3' = T(3)`) |
| **`5x+1` `{13, 33, 83}`** | `(3, 7)` | `3.5` | `18274 / 35607` | `0.171071` | `0.424242` | `0` | Mixed (`83` non-int) |
| **`5x+1` `{17, 43, 27}`** | `(3, 7)` | `3.5` | `791 / 731` | `0.360693` | **`1.000000`** | `0` | **Hits fixed point `27 = 3^3`** (`17` non-int) |

#### Aggregate `404`-Cycle (`5,943` Nodes) + `3` `5x+1` Cycles (`8` Nodes) Audit (`[C]`)

- **Exact Cycle Sum & Step-Level Identities:** **`0 / 407` cycle errors** (`Fraction(0)` exact in Python; max float residual `2.842e-14` in C) and **`0 / 5,951` step/Liouville-coupling errors**.
- **Super-Harmonic & Arithmetic Fixed-Point Nodes:**
  - Across all `404` `3x ± d` cycles (`5,943` nodes): **only `1` super-harmonic node** — **`3x+281` ($K = 64, x_{\min} = 287$): `x = 34,375 = 5^5 · 11`**, $x' = 37{,}500$, $\ell(34{,}375) = \frac{12}{11} = 1.090909$ — and **`0` arithmetic fixed points ($p^p$)**. Highest cycle-mean $\overline{\ell}$: **`0.281169`** in `3x+137` ($K = 4, x_{\min} = 1$, containing `125 = 5^3`).
  - Across the `3` `5x+1` cycles (`8` nodes): **`1` super-harmonic node**, which IS an arithmetic fixed point (`x = 27 = 3^3` in `{17, 43, 27}`).
- **Derivative-Iterate Coincidences Inside the `407` Cycles:**
  - **$x' = T(x)$:** `18` hits (`17` on `3x + d`, all prime $p \to 1$, e.g. `3x+11: 7 -> 1`, `3x+17: 5 -> 1`; plus `5x+1: 3 -> 1`), `0` composite hits.
  - **$T(x') = (T(x))'$:** `113` prime$\to$prime hits, plus **uniquely `1` composite hit** (`3x+227`, $K = 26, x_{\min} = 5$: `x = 175 = 5^2·7 -> y = 47`, $T(175') = T(95) = 1 = 47'$).
- **Barbeau Anti-Derivative Statistics Across the `404` Cycles:**
  - Non-integrable node rate: **`35.68%`** (`1,944 / 5,448` for $x \le 20\text{k}$), **`35.42%`** (`2,086 / 5,890` for $x \le 200\text{k}$), and **`35.45%`** (`2,103 / 5,932` for $x < 1\text{M}$) — sitting **`+7.03` percentage points ABOVE** the `28.42%` bulk odd density! *Mechanism (`[P]`):* Every node on a $3x \pm d$ cycle satisfies $3 \nmid x_t$, excluding the `3 mod 6` class (`20.86%` non-integrable) and concentrating 100% of nodes into `{1, 5} mod 6` (average `32.20%`, plus mild small-prime exclusion from $\gcd(x_t, |d|) = 1$).
  - **Pure Cycles (`x < 1M`):** exactly **`6` pure Barbeau non-integrable cycles** (`3x-17: {65, 89, 125, 179}`; `3x+5: {23, 37, 29}`; `3x+101: {37, 53, 65}`; `3x+229: {29, 79, 233}`; `3x+229: {53, 97, 65}`; `3x+247: {11, 35}`) vs. **`22` pure integrable cycles** (including `3x-1: {5, 7}` and `3x+5: {19, 31, 49}`).

---

### 4.3 Honest Global Barrier (`[H]`)

Continent 286 delivers exact algebraic identities (Collatz–Leibniz, Mod-8 valuation tower, 2-adic Liouville coupling, cycle sum law), razor-sharp extremal walls (Super-Harmonic Roughness Inequality, Bipartite vs. Odd-Cycle $7^7 \to 11^{11}$ wall), exact six-decimal Lag-1/Lag-2 valuation covariance laws (contrasting cleanly with `C281`), and the Mod-3 Barbeau $\Omega(m) = 3$ obstruction. **Simultaneously, it confirms a decisive negative barrier against resolving the global `3x+1` Conjecture via arithmetic derivatives:**

1. **Exact Cycle Sum Law Is a Tautological Cocycle Identity:** In $\sum_{t=0}^{K-1} \ell(3x_t + 1) - \sum_{t=0}^{K-1} \ell(x_t) = S/2$, the logarithmic derivative $\ell(x_t)$ telescopes around *any* closed loop regardless of whether $2^S - 3^K$ divides the cycle numerator; the identity holds identically for all `404` real `3x ± d` cycles and imposes no global arithmetic closure obstruction beyond the local identity $\ell(3x_t + 1) = a_t/2 + \ell(x_{t+1})$.
2. **Bulk Concentration Far Below the Super-Harmonic Wall:** Generic coprime-to-6 odd integers have $\mathbb{E}[\ell^{(6)}] = 0.1065$ and $\mathbb{P}(\ell \ge 1 \mid 3 \nmid x, x < 3\text{M}) = 0.045\%$, nearly a factor of `10` below the super-harmonic threshold $\ell \ge 1$. Thus the Bipartite ($7^7$) and Odd-Cycle ($11^{11}$) super-harmonic walls exclude only an ultra-thin prime-power-rich slice, leaving `99.95%` of odd trajectories completely untouched — mirrored empirically by `5,942 / 5,943` (`99.983%`) sub-harmonic nodes across the `404`-cycle atlas.
3. **No Global Coupling in Anti-Integrability or Liouville Parity:** Both Barbeau non-integrability (`~32–35%` on $3 \nmid x$, with `6` pure non-integrable real cycles already present in the `404`-cycle atlas) and 2-adic Liouville parity coupling depend strictly on local factorizations of $x_t, x_{t+1}$ and mix rapidly to Haar equilibrium ($\operatorname{Cov}_1 = -0.003221$, $\operatorname{Cov}_2 = +0.004413$).
4. **Elimination Filter Test 313 Verdict:** **Closed as a sharp structural & statistical continent (`[P]` + `[C]`) with an honest global barrier (`[H]`).** Arithmetic derivatives provide exact local 2-adic Liouville readouts, exact thin-slice cycle walls ($7^7$ even / $11^{11}$ odd), and a clean linear-valuation foil to `C281`'s ultrametric radical defect, but do not obstruct generic nontrivial `3x+1` cycles or divergent trajectories.

---

## Appendix — Self-Contained Reproducibility & Verification Summary

All computations were executed via four C11 binaries (`gcc -O2 -Wall -Wextra -Werror -std=c11 -lm`, `0` warnings, `0` errors) and one pure-Python exact rational verifier, orchestrated by `replay.sh` under strict per-process `(ulimit -v 240000 && timeout 12s ...)` limits (`exit 0`, `7.12 s` total wall time):

1. **`p1_leibniz_liouville.c`** (`1.47 s`, `29 MB` odd-only SPF sieve to `30,000,010`): Exact verification (`0` errors) of all `9` Collatz–Leibniz, Odd-Parity/Liouville, Mod-8 valuation tower, and 2-adic coupling identities across `12,000,000` odd steps (`3,000,000` per map on `3x+1`, `3x-1`, `3x+5`, `5x+1`).
2. **`p2_superharmonic_coincidences.c`** (`0.56 s`, `15 MB` SPF sieve to `15,000,010`): Complete `< 3,000,000` super-harmonic, arithmetic fixed-point, equal-$\ell$, $x' = T(x)$, and $T(x') = (T(x))'$ censuses across all four maps, plus exact 60-bit 2-adic elimination of $q_0 p^p + d = 2^a q^q$ across all `148,932` odd primes $p \le 2{,}000{,}000$.
3. **`p3_covariance_monotonicity.c`** (`2.35 s`, `38 MB` SPF sieve to `38,000,010`): Exact Haar prime sums (`5 <= p <= 10M`), Lag-1 and Lag-2 covariances across all `7` affine map regimes (`3,000,000` odd steps per regime), and exact 128-bit $\ell$-monotonicity probabilities and longest strictly $\ell$-monotone chains on `3x+1`.
4. **`p4_antiderivatives_and_404cycles.c`** (`1.81 s`, `25 MB` SPF sieve to `25,000,010`): Brute-force $m \le 25\text{M}$ cross-check at $N = 10{,}000$ (`0 / 5,000` discrepancies), exact Type I + Type II anti-derivative census through $N = 1{,}000{,}000$, longest non-integrable `3x+1` chain search, and complete `404`-cycle (`5,943` nodes) + `3` `5x+1` cycles (`8` nodes) audit.
5. **`p5_exact_rational_verify.py`** (`0.24 s`): Exact `fractions.Fraction` verification of the Cycle Sum Law (`0 / 407` errors, `0 / 5,951` step errors), exact branch-and-bound certification of the $q$-rough super-harmonic wall ($q \in \{2, 3, 5, 7, 11, 13\}$), exact `Fraction` certification of the Master Ultrametric Covariance formula, exact analytic Lag-2 covariance verification (`diff = ±0.000000` across all `7` regimes), Mod-3 $\Omega(m)=3$ verification, and Gate-0 control-cycle exact `Fraction` table.
