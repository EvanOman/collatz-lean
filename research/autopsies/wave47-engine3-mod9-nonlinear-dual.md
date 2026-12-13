# Wave 47 Fast-Kill Autopsy — Engine #3 Candidate (Pointwise Mod-9 Nonlinear Dual Recurrence `x_{h+1} = (c + P x_h)_+`)

> **Epistemic Status:** **`KILLED`** (Gate-0 Fast-Kill, **0 lines of Lean** per [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md)). Logged as **Test 35** in [`docs/STATUS.md`](../../docs/STATUS.md).
> **Anchor:** [`Collatz/Wave37/GramHankelPositivityAndMahlerBergman.lean`](../../Collatz/Wave37/GramHankelPositivityAndMahlerBergman.lean) (Pillar 3.2–3.6: `dualIter`, `dualIter_sup_eq_norm_l1`, `mod9_pointwise_dual_recurrence_iff_conjecture`, `mod9_pointwise_syracuse_certificate`).
> **Executable Gauntlet:** [`scripts/gauntlet_engine3_mod9_dual.py`](../../scripts/gauntlet_engine3_mod9_dual.py) (stdlib Python, exact `Fraction` parity + zero-leakage infinite-domain propagator + finite-`N` dual cone check, exit code `0`, runtime `~12.0s`).

---

## 1. Verdict Summary

The pointwise nonlinear recurrence
$$x_0(n) = 0, \qquad x_{h+1}(n) = \max\!\big(0,\; c(n) + (P x_h)(n)\big) \quad (n \ge 2), \qquad x_h(0) = x_h(1) = 0,$$
where $c(m) = +5/(m+1)^2$ on $B = \{m > 1 : \text{odd},\, m \equiv 2, 8 \pmod 9\}$, $c(m) = -1/(m+1)^2$ on $U \setminus B$, $c(m) = 0$ otherwise, and $(P x)(n) = \sum_{m \ge 2,\, T(m) = n} x(m)$, **does not provide a non-tautological contraction, Lyapunov barrier, or dual-cone obstruction**.

Although `‖x_H‖_{ℓ¹} / H` numerically separates `3n + 1` (`→ 0`) from the integer controls `3n - 1`, `3n + 5`, `5n + 1`, and Wave 45A's `Mod-768` escaping map (`→ Δ_∞ > 0`), it does so **solely by simulating the exact forward orbits of `T` until positive mass from `B` physically drains out through the sink `n = 2 → 1`**. Four independent structural theorems (Section 4) prove that the entire dual feasible cone $\mathcal{K} = \{v \ge 0 : c + P v \le v\}$ has no smooth, power-law, periodic-mod-$M$, or contractive certificate: every feasible $v \in \mathcal{K}$ must pointwise dominate $x_\infty$, which literally tracks Collatz stopping times and excursion peaks.

---

## 2. Exact Monotone Conservation Law & Dynamical Anatomy (`3n + 1`)

### 2.1 Exact Conservation Identity (`PROVED` + `Fraction`-verified to `0` error)
Because $P$ has nonnegative entries and $T(2) = 1$ is the unique transition leaving $\mathbb{N}_{\ge 2}$, we have $\|P z\|_{\ell^1} = \|z\|_{\ell^1} - z(2)$ for every $z \ge 0$. Since $0 = x_0 \le x_1 \le x_2 \le \dots$ pointwise, the increments $\delta_h := x_{h+1} - x_h \ge 0$ satisfy $0 \le \delta_{h+1} \le P \delta_h$, so $\Delta_h := \|\delta_h\|_{\ell^1} = \|x_{h+1}\|_{\ell^1} - \|x_h\|_{\ell^1}$ is **monotone non-increasing** with $\lim_{H \to \infty} \|x_H\|_{\ell^1}/H = \lim_{h \to \infty} \Delta_h =: \Delta_\infty$. Writing $r_h(n) := \max(0, -(c(n) + (P x_h)(n))) \ge 0$ (monotone decreasing: $r_0 \ge r_1 \ge \dots \ge 0$), summing $x_{h+1} = c + P x_h + r_h$ over $n \ge 2$ yields the exact balance law:
$$\Delta_h \;=\; \underbrace{\sum_{m \in B} \frac{5}{(m+1)^2}}_{\Delta_0 \approx 0.07266404} \;-\; \underbrace{x_h(2)}_{\text{mass drained into } 1 \text{ by step } h} \;-\; \underbrace{\big(\|r_0\|_{\ell^1} - \|r_h\|_{\ell^1}\big)}_{\text{negative charge on } U \setminus B \text{ absorbed by } h}.$$
Crucially, $\|r_0\|_{\ell^1} = \sum_{m \in U \setminus B} (m+1)^{-2} \approx 0.06159139$, so the global net charge is **strictly positive**:
$$C_{\mathrm{tot}} \;:=\; \Delta_0 - \|r_0\|_{\ell^1} \;=\; \sum_{m \in U} c(m) \;\approx\; +0.01107264 \;>\; 0 \quad\implies\quad \Delta_h \;\ge\; C_{\mathrm{tot}} - x_h(2) \;\;(\forall h \ge 0).$$
Even if every negative charge in $U \setminus B$ were fully cancelled ($r_h \to 0$), $\Delta_h \to 0$ is **impossible unless positive mass physically traverses the forward Collatz orbits all the way to the sink `n = 2 → 1`**. Under the invariant decomposition $\mathbb{N}_{\ge 2} = \mathrm{Basin}(1) \sqcup E$, the recurrence splits as an exact direct sum $x_h = x_h|_{\mathrm{Basin}(1)} \oplus x_h|_E$: on $\mathrm{Basin}(1)$ every seed drains out in $\sigma(m)$ steps (automatic $\Delta_h|_{\mathrm{Basin}(1)} \to 0$), while on $E$ there is no sink and Wave 37A's `mod9_pointwise_syracuse_certificate` forces $\Delta_\infty|_E > 0$ iff $E \neq \emptyset$.

### 2.2 Large-`H` Evolution & Stopping-Time Anatomy on `3n + 1` (`COMPUTATIONAL_EVIDENCE`)
Zero-leakage infinite-domain propagation (`M_0 = 1000`, analytic tail rate bound $\le 5/(9 M_0) = 0.000556$, exact negative charges everywhere on $\mathbb{N}_{\ge 2}$):

| $H$ | $\|x_H\|_{\ell^1}$ | $\|x_H\|_{\ell^1}/H$ | $\Delta_h$ | $\|x_H\|_{\ell^\infty}$ | $\|x_H\|_{\ell^2}$ | $|\mathrm{supp}(x_H)|$ | Active Truncations | $x_H(2)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | `0.072109` | `0.072109` | `0.072109` | `0.034722` | `0.038747` | 110 | 0 | `0.000000` |
| 10 | `0.613670` | `0.061367` | `0.036438` | `0.055710` | `0.154118` | 536 | 13 | `0.000000` |
| 25 | `0.846739` | `0.033870` | `0.006044` | `0.056197` | `0.171808` | 607 | 17 | `0.028568` |
| 50 | `0.993841` | `0.019877` | `0.005641` | `0.056278` | `0.174448` | 613 | 18 | `0.028652` |
| 100 | `1.242567` | `0.012426` | **`0.003988`** | `0.059219` | `0.182641` | 614 | 17 | **`0.028652`** |
| 110 | `1.262862` | `0.011481` | `0.000731` | `0.060242` | `0.186319` | 614 | 17 | `0.032617` |
| 115 | `1.262975` | `0.010982` | `0.000023` | `0.060242` | `0.186323` | 614 | 17 | **`0.032617`** |
| 200 | `1.263385` | `0.006317` | `0.000000` | `0.060265` | `0.186373` | 614 | 17 | `0.032640` |
| 500 | `1.263385` | `0.002527` | `0.000000` | `0.060265` | `0.186373` | 614 | 17 | `0.032640` |

- **Exact `27`-highway signature:** Between $H = 50$ and $H = 100$, $\Delta_h$ sits flat at `0.003988` (the positive charge from $47, 71, 83, 107, \dots \in B$ riding the $27$-orbit). At $h \approx 111$, the $27$-orbit reaches $n = 2$: $\Delta_h$ collapses to `0` while $x_h(2)$ jumps by `0.003965` (`99.43%` of $\Delta_{100}$).
- **Direct stopping-time proxy:** At $M_0 = 1000$ ($\max \sigma = 178$), $\|x_\infty\|_{\ell^1} = 1.263385 = 0.7756 \times \sum_{m \in B} \sigma(m) c(m)$ (`1.628859`), vs. linear pushforward $\sum_n (L_\infty)_+(n) = 0.694528$. Only `17` nodes are actively truncated out of `614` support nodes (`< 3%`).
- **Excursion-peak spikes:** All top 6 normalized values of $x_\infty(n)(n+1)^2$ sit on the $27$-orbit peak: $n = 9232$ has $x_\infty(9232) = 0.005910$, i.e., $x_\infty(9232) \cdot 9233^2 = 503{,}805.38$ and **$x_\infty(9232) \cdot 9233 = 54.57$**.

---

## 3. Mandatory 5-Control Gauntlet & Finite-Truncation Dual Cone (`COMPUTATIONAL_EVIDENCE`)

### 3.1 Zero-Leakage Infinite-Domain Propagator (`M_0 = 500`, `H = 400`)

| Map | $\|x_{400}\|_{\ell^1}$ | $\|x_{400}\|_{\ell^1}/400$ | $\Delta_{400}$ | $\|x_{400}\|_{\ell^\infty}$ | $|\mathrm{supp}|$ | $x_{400}(2)$ | Mechanism Observed |
|---|---:|---:|---:|---:|---:|---:|---|
| **`3n + 1` (Collatz)** | `1.24686` | `0.003117` | **`0.000000`** | `0.060076` | 312 | `0.032437` | All seeds drain into sink `2` by `h = 143`. |
| **`3n - 1`** | `5.33158` | `0.013329` | **`0.012121`** | `0.282006` | 514 | `0.043942` | `17`-cycle (`0.011996`) + preimages accumulate linearly. |
| **`3n + 5`** | `13.97894` | `0.034947` | **`0.034227`** | `1.552466` | 549 | `0.001986` | `{23,37,29}`, `{11→19,31,49}`, `187`-cycle accumulate linearly. |
| **`5n + 1`** | `19.73308` | `0.049333` | **`0.048934`** | `0.597139` | 8,718 | `0.001365` | `17`-cycle (`0.014916`) + escaping divergent orbits (`+0.034018`). |
| **Test 28: `Mod-768` escaping** | `28.62315` | `0.071558` | **`0.071558`** | `0.059582` | 7,672 | `0.000000` | Every odd step lands in $B$; `trunc = 0`, $\|x_H\|_1 = H \Delta_0$ exact. |
| **Test 28b: Sparse escaping ray** | `r_0 ≈ 1.45e25` | `Ω(1/r_0^2)` | `> 0` | — | — | — | `80/121` odd ray nodes in $B$, normalized sum $+0.395/(r_0+1)^2 > 0$; invisible on all finite $V_N$. |
| **`𝔽_2[t]`: `(t+1)p + 1`** | `0.55547` | `0.001389` | **`0.000000`** | `0.044834` | 247 | `0.044834` | Every polynomial in $\mathbb{F}_2[t]$ reaches `1` (no nontrivial cycles). |
| **`𝔽_2[t]`: `(t+1)p + 13`** | `0.49596` | `0.001240` | **`0.000000`** | `0.055680` | 255 | `0.055680` | **FALSE PASS:** misses nontrivial cycle `{13, 26}` (`c(13) = -1/196 < 0`, integer mod 9 blind to XOR!). |
| **`𝔽_2[t]`: `(t+1)p + 35`** | `2.10549` | `0.005264` | `0.004450` | `0.889405` | 242 | `0.059935` | Accidentally catches `{35, 70}` because `35 ≡ 8 (mod 9)`. |

### 3.2 Finite-Truncation Dual Cone $\mathcal{K}_N = \{v \ge 0 : c + P^{(N)} v \le v\}$ (`N = 50, 200, 1000`)

| Map | $V_{50}$ | $V_{200}$ | $V_{1000}$ | Diagnosis |
|---|---|---|---|---|
| **`3n + 1`** | `FEASIBLE` (`min ‖v‖₁ = 0.131`) | `FEASIBLE` (`0.673`, `max n v = 2.95`) | `FEASIBLE` (`0.829`, `max n v = 4.03`) | Drops `27`-orbit at top boundary (`9232 > 1000`). |
| **`3n - 1`** | `FEASIBLE` (false!) | `FEASIBLE` (false! `17`-cyc hits `272`) | **`COLLAPSED` ($\emptyset$)** | Only collapses once $N \ge 272$. |
| **`3n + 5`** | `FEASIBLE` (false!) | **`COLLAPSED` ($\emptyset$)** | **`COLLAPSED` ($\emptyset$)** | Collapses once $N \ge 116$ (`{23,37,29}`). |
| **`5n + 1`** | `FEASIBLE` (false!) | `FEASIBLE` (false! `17`-cyc hits `216`) | **`COLLAPSED` ($\emptyset$)** | Collapses once $N \ge 216$; blind to divergent orbits! |
| **Test 28: `Mod-768`** | **`FEASIBLE` (`0.131`, identical to `3n+1`!)** | **`FEASIBLE` (`0.486`, `max n v = 8.28`)** | **`FEASIBLE` (`1.042`, `max n v = 44.24`)** | **100% blind to escaping orbits on EVERY finite $V_N$** (top exit acts as fake sink!). |
| **`𝔽_2[t]` `b = 13`** | `FEASIBLE` (`0.227`) | `FEASIBLE` (`0.431`) | `FEASIBLE` (`0.495`) | Falsely feasible for all $N$ (`c(13) < 0`). |

---

## 4. Four Structural Anti-Tautology No-Go Proofs (**Test 35**)

The core failure is not numerical — it is structural. Even on the infinite domain $\mathbb{N}_{\ge 2}$, **no non-tautological dual certificate $v$ can exist**:

1. **Unique Pointwise Minimum of the Entire Dual Cone (`PROVED`):**
   For any $v \ge 0$ satisfying $c + P v \le v$ on $\mathbb{N}_{\ge 2}$ (or $V_N$), monotonicity of $x \mapsto (c + P x)_+$ forces $x_h \le v$ for every $h \ge 0$, hence **$v(n) \ge x_\infty(n)$ pointwise for all $n \ge 2$**. Consequently, $v_* = x_\infty$ simultaneously minimizes $\|v\|_{\ell^p}$ ($1 \le p \le \infty$) and **every** positive-weighted LP objective $\sum_{n \ge 2} w(n) v(n)$ over $\mathcal{K}$. No smoother or lower-complexity feasible dual can sidestep the fractal spikes of $x_\infty$.
2. **Unconditional Polynomial-Decay & Periodic-Mod-$M$ No-Go (`PROVED` + verified `k = 2..12`):**
   For every $k \ge 1$, set $m_0 := 9 \cdot 2^{k+1} - 1$. Its $k$-step Collatz trajectory $m_j = 9 \cdot 3^j \cdot 2^{k+1-j} - 1$ ($0 \le j \le k$) has $v_2(3 m_j + 1) = 1$ and $m_j \equiv 8 \pmod 9$ (odd), so **every single $m_j \in B$** with $c(m_j) > 0$. Thus every $v \in \mathcal{K}$ satisfies $v(m_k) \ge v(m_0) \ge c(m_0)$ at $m_k = 18 \cdot 3^k - 1$:
   $$v(18 \cdot 3^k - 1) \;\ge\; \frac{5}{(9 \cdot 2^{k+1})^2} \;=\; \frac{5}{324} \cdot 4^{-k} \;\asymp\; (m_k)^{-2/\log_2 3} \;=\; (m_k)^{-1.26186\dots}.$$
   - This **unconditionally kills** every power-law upper bound $v(n) \le C / n^\alpha$ with $\alpha > 2 / \log_2 3 \approx 1.26186$.
   - Worse, for **any** modulus $M \ge 1$ and **any** $\alpha > 0$, no periodic-mod-$M$ ansatz $v(n) = a_{n \bmod M}/(n+1)^\alpha$ can belong to $\mathcal{K}$: letting $a_{\min} = \min\{a_r > 0\}$ and $A_{\max} = \max a_r$, $v(m_0) \ge c(m_0) > 0$ forces $a_{m_0 \bmod M} \ge a_{\min}$, whence $A_{\max}/(18 \cdot 3^k)^\alpha \ge v(m_k) \ge v(m_0) \ge a_{\min}/(18 \cdot 2^k)^\alpha$, yielding $(3/2)^{\alpha k} \le A_{\max}/a_{\min}$ for all $k \ge 1$ — **contradiction for every $M \ge 1$ and $\alpha > 0$**.
3. **Record Glide Peaks Kill Every $O(n^{-(1+\varepsilon)})$ Envelope (`COMPUTATIONAL_EVIDENCE` + Cramér–Lundberg):**
   At any excursion peak $n = M(m_0)$ of $m_0 \in B$, $v(M(m_0)) \ge x_\infty(M(m_0)) \ge \Omega(1/m_0^2)$. Already at $m_0 = 47 \to 9232$, $c(47) \cdot 9232 = 20.035$ and $x_\infty(9232) \cdot 9233 = 54.57$. Under the exact Cramér–Lundberg exponent $\theta^* = 1$ ($\sum_{a \ge 1} 2^{-a}(3/2^a)^1 = 1$), $M(m_0) \gtrsim R m_0^2$ occurs infinitely often, forcing $v(n) \ge \Omega(R/n)$ and killing every $v(n) \le C / n^{1+\varepsilon}$.
4. **Contractive Subsolution Blowup (`(c + P v)_+ \le \theta v`, $\theta < 1$):**
   The inequality $c + P v \le \theta v$ is equivalent to $v \ge x_\infty^{(1/\theta)}$ with $P$ scaled by $\lambda = 1/\theta > 1$, which amplifies every seed by $(1/\theta)^{\sigma(m)}$. On `3n + 1` ($M_0 = 1000$), $\|x_\infty^{(1/\theta)}\|_{\ell^1}$ explodes from `1.26` ($\theta = 1.00$) to `24.12` ($\theta = 0.95$), `3,766` ($\theta = 0.90$), and `4.88 × 10^9` ($\theta = 0.80$). On $\mathbb{N}_{\ge 2}$, proving $x_\infty^{(1/\theta)} \in \ell^1$ for **any** $\theta < 1$ implies $\sigma(m) \le \frac{2}{\log(1/\theta)} \log m$ for all $m$ — strictly harder than `Collatz.Conjecture`.

**Test 35 Summary (for `docs/STATUS.md`):** *Pointwise positive-part dual recurrences $x_{h+1} = (c + P x_h)_+$ on $(P x)(n) = \sum_{T(m)=n} x(m)$ with net positive charge $C_{\mathrm{tot}} > 0$ are pure stopping-time/basin-drain tautologies: $\|P z\|_1 = \|z\|_1 - z(2)$ gives $\Delta_h \ge C_{\mathrm{tot}} - x_h(2)$, the dual cone $\mathcal{K} = \{v \ge 0 : c + P v \le v\}$ has unique pointwise minimum $x_\infty$, finite truncations $V_N$ are falsely feasible on every escaping map (`Mod-768`, Sparse Test 28b), integer mod-9 misses $\mathbb{F}_2[t]$ $b=13$, the unconditional ray $9 \cdot 2^{k+1}-1 \to 18 \cdot 3^k-1$ kills all $O(n^{-\alpha})$ ($\alpha > 2/\log_2 3$) and all periodic-mod-$M$ power laws ($\forall M \ge 1, \alpha > 0$), and contractive cones $(c + P v)_+ \le \theta v$ ($\theta < 1$) blow up exponentially in stopping time.*

---

## 5. Strongest Genuinely Non-Tautological Engine #3 Replacement Candidate

With Engine #1 fast-killed (Wave 46, Test 33) and Engine #2 active on `{12, 21}^ℕ` divergence via $K_{8/9} \cap \mathbb{Z} = \{0, 1, 8, 9\}$, the repository needs a **non-tautological cycle engine** that directly targets **bit-depths $n \in (\log_2 x_{\max}, S]$** (where Test 33's `0.05` entropy wall went slack) and avoids every barrier in Tests 1–34.

### Candidate: The $\mathbb{Z} / 2^S \mathbb{Z}$ Cycle-Weight Short-Vector / Top-Zero-Block Engine (`NoNontrivialCycles`)

- **Domain-Specific Encoder (`Nontrivial Cycle ⇒ Short-Vector Probe P`):**
  For any nontrivial Collatz cycle of length $K$ with odd elements $x_0, \dots, x_{K-1}$ and cumulative $2$-adic valuations $0 = A_0 < A_1 < \dots < A_{K-1} < S$ ($D = 2^S - 3^K > 0$, $L := \lceil \log_2 x_{\max} \rceil$), the exact identity $2^S x_r = 3^K x_r + Q(A^{(r)})$ in $\mathbb{Z}/2^S\mathbb{Z}$ forces **all $K$ cyclic rotations** to simultaneously satisfy
  $$x_r \;=\; R(A^{(r)}) \;:=\; \left(-\sum_{j=0}^{K-1} 3^{-(j+1)} 2^{A^{(r)}_j}\right) \bmod 2^S \;\in\; [1, 2^L - 1] \qquad (\forall r \in \mathrm{Fin}\, K),$$
  i.e., **all top $S - L$ bits of $R(A^{(r)})$ vanish simultaneously** across all $K$ rotations, while $x_r$ lies in the logarithmic corridor $S \ln 2 - K \ln 3 \le O(\log K)$.
- **Domain-Blind Impossibility Engine (`No such P exists`):**
  Forgets Collatz dynamics completely: let $\mathcal{W}_{K,S} := \{R(A) \in \mathbb{Z}/2^S\mathbb{Z} : 0 = A_0 < \dots < A_{K-1} < S\}$ be the sparse $3^{-1}$-weighted subset-sum set of size $\binom{S-1}{K-1} \approx 2^{0.95 S}$. Show via **integer-carry non-concentration in $\mathbb{Z}/2^S\mathbb{Z}$** (coupled across $K$ cyclic shifts) that $\mathcal{W}_{K,S}$ avoids $[1, 2^L]$ (or that its rotation-invariant subset avoids $[1, 2^L]$) for $L \le c S$ ($c > 0$).
- **Winning Scaling Margin:** $|\mathcal{W}_{K,S}| \approx 2^{0.95 S}$ inside $\mathbb{Z}/2^S\mathbb{Z}$, so the expected hit count in $[1, 2^L]$ is **$2^{-(0.05 S - L)}$** — decaying **exponentially in $S$** across the entire polynomial height regime $x_{\max} = K^A$ ($L = A \log_2 K \ll 0.05 S$) and every subexponential regime $L < 0.05 S$!
- **Why It Passes the 5-Control Kill Switch & Unifies With Engine #2:**
  1. **Pierces Test 33 directly:** The condition $R(A) < 2^L$ lives 100% at bit-depths $n \in (L, S]$ where residue entropy went slack.
  2. **Breaks all 5 controls:** `3n - 1` flips the sign to $+\sum 3^{-(j+1)} 2^{A_j}$ (hitting `5` at $K=2, S=3$ and `17` at $K=7, S=11$); `3n + 5` dilates the target box by $5$; `5n + 1` replaces $3^{-1}$ by $5^{-1}$ (hitting `13, 17` at $K=3, S=7$); carry-free $\mathbb{F}_2[t]$ eliminates cross-bit carries (allowing clean top-bit cancellation for $b = 13, 31, 35$); Test 28 / 28b ($U_*$) replaces constant $d_j \equiv 1$ with variable coefficients $d_j \in \{1, \dots, 47\}$, enlarging $|\mathcal{W}_{K,S}|$ past $2^S$ (exact analog of $D_2 \to D_8$ in Engine #2!).
  3. **Direct unification with Engine #2:** Engine #2's $S_m^{(2)} \subset \mathbb{Z}/8^m\mathbb{Z}$ is literally the **periodic `{12, 21}` slice** ($A_j = \lfloor 3j/2 \rfloor$) of $\mathcal{W}_{K,S} \subset \mathbb{Z}/2^S\mathbb{Z}$ — so any integer-carry non-concentration engine proved for Engine #2 Gap #1 transfers directly to arbitrary Collatz cycles.
