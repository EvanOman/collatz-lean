# Wave 146B — Continent 251 (Dedekind Sums, Rademacher $\mathrm{SL}_2(\mathbb{Z})$ Cocycles & $O(1)$ Euclidean Collapse, Test 278) & Continent 252 (Positive-Density Non-Modular Beatty Sequences & Circle-Rotation Sturmian Intervals Breaking $50\%$, Test 279)

> **Wave:** 146B (Continents `251–252`, Elimination Filter Tests `278–279`, **Candidate Dossier `#92`**)  
> **Methodology:** [`docs/METHODOLOGY.md`](../../docs/METHODOLOGY.md) (Stage-1 exact-arithmetic C11 & Python fast-kill + proof construction, `0` LOC Lean)  
> **Status:** Both sub-tracks independently replay-verified (`EXIT 0` under `ulimit -v 240000` and `timeout 12s` per binary/script, zero warnings, zero errors) and hygiene-clean.

---

## Part I — Continent 251 (Test 278): Dedekind Sums $s(x_{t+r}, x_t)$, Rademacher $\mathrm{SL}_2(\mathbb{Z})$ Cocycles, Universal $O(1)$ Euclidean Collapse, & Jacobi-Reciprocity Invariants

# Wave 146B-A — Continent 251 (Test 278): Dedekind Sums, Rademacher $\mathrm{SL}_2(\mathbb{Z})$ Cocycles, Exact $O(1)$ Euclidean Collapse, and Jacobi Reciprocity on Syracuse Orbits and Cycles

## Executive Summary

We explore a genuinely orthogonal modular-forms and analytic-number-theory continent for the Syracuse map $2^{a_t} x_{t+1} = 3 x_t + 1$ (and its controls $q x_t + d$ across all `412` primitive positive cycles of $3x \pm d$ for $|d| \le 299$, `404` nontrivial + `8` fixed points, plus `3` primitive cycles of $5x+1$). Because $\gcd(x_t, x_{t+1}) = 1$ identically along every primitive step, both Dedekind sums $s(x_{t+1}, x_t)$ and $s(x_t, x_{t+1})$ are always well-defined, and every $3x+1$ step lifts canonically to a strictly positive unimodular matrix $\gamma_t = \begin{pmatrix} x_{t+1} & 3 \\ x_t & 2^{a_t} \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z}_{\ge 0})$.

**Headline findings:**

1. **Unified Two-Case $\mathrm{SL}_2(\mathbb{Z}_{\ge 0})$ Word Theorem (Unifying Pillars 1, 2, and 3) `[P]` + `[C]`:** Every $3x+1$ step factors uniquely in the positive modular semigroup $\langle L, R \rangle = \mathrm{SL}_2(\mathbb{Z}_{\ge 0})$ as
   $$\gamma_t = \begin{pmatrix} x_{t+1} & 3 \\ x_t & 2^{a_t} \end{pmatrix} = \begin{cases} L^{(2^{a_t}-1)/3}\, R^3\, L^{(x_{t+1}-1)/3} & (2 \mid a_t), \\ L^{(2^{a_t}-2)/3}\, R\, L\, R\, L^{(x_{t+1}-2)/3} & (2 \nmid a_t), \end{cases}$$
   yielding in one line: (i) exact closed-form consecutive Dedekind sums with $s(x_t, 2^{a_t}) = -s(3, 2^{a_t})$ independent of $x_t$ and exact $O(x_t)$ linear cancellation; (ii) **universal $O(1)$ Euclidean-length collapse $L_{\mathrm{Eucl}}(x_t, x_{t+1}) \in \{1, 3, 4, 5\}$** (never growing with $a_t$, with exact mean $23/6 = 3.8333\ldots$ and variance $17/36 = 0.4722\ldots$); and (iii) the exact integer Rademacher $\Phi$-cocycle $\Phi(\gamma_t) = 6 - \frac{x_{t+1} + 2^{a_t} - 2(-1)^{a_t}}{3}$ and Ghys–Rademacher modular-knot linking number $\Psi(\gamma_t) = \#R - \#L = \Phi(\gamma_t) - 3$, additive along every positive orbit product $\Gamma_{0 \to r} = \prod_{t=0}^{r-1} \gamma_t$.
2. **Exact General $q x + d$ Closed Form via Rademacher 3-Term Reciprocity `[P]` + `[C]`:** Contrary to the naive expectation that $|d| > 1$ kills the $O(x_t)$ Dedekind-sum blowup, $s(x_{t+1}, x_t)$ retains linear growth with exact coefficient $\frac{1}{12 \cdot 2^{a_t} d}$ (attenuated by $1/d$), $s(x_t, x_{t+1})$ has exact coefficient $-\frac{1}{12 q d}$, and the $|d|$-Dedekind sums $s(2^{a_t} x_t^{-1}, |d|) \equiv s(q x_{t+1}^{-1}, |d|)$ cancel identically in $s(x_{t+1}, x_t) + s(x_t, x_{t+1})$. Verified in exact `Fraction` arithmetic on `5,959` steps across all `415` primitive cycles (`0` errors).
3. **Three-Scale Lag-$r$ Diophantine Locking Hierarchy & V-Shaped Bifurcation `[P]` + `[C]`:** On `100,000` uncorrelated odd starts $x_0 \in [2^{48}, 2^{49})$ over lags $r = 1 \dots 40$, the giant partial quotient $Q_{\mathrm{giant}} \approx \frac{x_0}{2^{A_r} B_3(w)}$ dies and $L_{\mathrm{Eucl}}$ collides with the Heilbronn–Dixon–Porter ceiling at **$r_1 = \frac{1}{4}\log_2 x_0 \approx 12$** (not $\frac{1}{2}\log_2 x_0 = 24$), with exact initial plunge slope **$-4$ bits/step**. For $r > r_1$, $s(\tilde{x}_r, \tilde{x}_0)$ **rebounds exponentially** at exact slope $+(2 - \log_2 3) = +0.4150$ bits/step (from `4.32` at $r=14$ to `13.50` at $r=40$) via Collatz downward drift, while the reversed sum $s(\tilde{x}_0, \tilde{x}_r)$ drops into Vardi's $O(\log x)$ bulk (`1.44`–`3.50`) modulated by reproducible 100-$\sigma$ deterministic resonances from the continued fractions of $2^{A_r}/3^r$ (prefix-locked out to $r_{\mathrm{unlock}} \approx \frac{\log_2 x_0}{2(2 - \log_2 3)} \approx 58$).
4. **Honest Global Barrier Verdict (KILL on Cycle Obstructions) `[P]` + `[C]` + `[H]`:** All four candidate obstructions—cycle Dedekind–Rademacher conservation, global Jacobi-reciprocity parity, Rademacher's mod-8 Dedekind–Jacobi congruence, and $\Phi(\gamma_t) \in \mathbb{Z}_{(6)}$—pass `500/500` non-integer rational $3x+1$ cycles $x_t = B(w_t)/D \in \mathbb{Z}_{(6)}$ with **zero** violations. The Jacobi cycle parity law collapses to a local one-step mod-8 identity on $3x+1$ (and a mod-8 + $(d/x_t)(d/x_{t+1})$ coboundary on $3x+d$), while $\Phi(\gamma_t) \in \mathbb{Z}$ is algebraically equivalent to $D \mid B(w)$ itself. No global cycle obstruction survives.

---

## Epistemic Tags & Verification Methodology

- `[P]` Proved mathematically with complete derivation.
- `[C]` Verified computationally (exact `fractions.Fraction` arithmetic for all identities, `0` floating-point trust; exact `__int128` single-pass Hickerson algorithm in strict C11 for the `100,000`-start lag-$r$ sweep).
- `[R: ...]` External mathematical reference.
- `[H]` Heuristic / barrier interpretation.

All exact Dedekind-sum routines were first cross-checked against the raw sawtooth definition $s(h, k) = \sum_{r=1}^{k-1} ((r/k))((hr/k))$ across all `1,102` coprime pairs $(h, k)$ with $1 \le k \le 60$ (`0` discrepancies between raw definition, reciprocity recursion, and single-pass Hickerson `__int128` formula) `[C]`.

---

## Pillar 1 — Exact Closed-Form Consecutive Dedekind Sums, Linear Cancellation, and Cycle Conservation

### Theorem 1A (Exact Closed-Form Consecutive Dedekind Sums for $3x+1$) `[P]` + `[C]`

Let $2^{a_t} x_{t+1} = 3 x_t + 1$ with $x_t, x_{t+1} \ge 1$ odd and $a_t \ge 1$. Then $\gcd(x_t, x_{t+1}) = 1$, $3 \nmid x_{t+1}$, $\chi_3(x_{t+1}) = (-1)^{a_t}$, and:
$$s(x_t, 2^{a_t}) = -s(3, 2^{a_t}) = \frac{1}{4} + \frac{(-1)^{a_t}}{18} - \frac{2^{a_t}}{36} - \frac{5}{18 \cdot 2^{a_t}},$$
$$s(x_{t+1}, x_t) = s(2^{a_t}, x_t) = \frac{x_t^2 + 2^{2a_t} + 1}{12 \cdot 2^{a_t} x_t} - \frac{1}{4} - s(x_t, 2^{a_t}),$$
$$s(x_t, x_{t+1}) = -s(3, x_{t+1}) = -\frac{x_{t+1}^2 + 10}{36 x_{t+1}} + \frac{1}{4} + \frac{(-1)^{a_t}}{18}.$$

**Proof `[P]`:**
1. Modulo $x_t$: $2^{a_t} x_{t+1} \equiv 1 \pmod{x_t}$, so by inversion invariance $s(x_{t+1}, x_t) = s(2^{a_t}, x_t)$. Dedekind–Rademacher reciprocity `[R: Rademacher–Grosswald 1972]` on $(2^{a_t}, x_t)$ gives $s(2^{a_t}, x_t) = \frac{x_t^2 + 2^{2a_t} + 1}{12 \cdot 2^{a_t} x_t} - \frac{1}{4} - s(x_t, 2^{a_t})$.
2. Modulo $2^{a_t}$: $3 x_t \equiv -1 \pmod{2^{a_t}}$, so $x_t \equiv -3^{-1} \pmod{2^{a_t}}$ is uniquely determined by $a_t$ alone. By parity and inversion invariance, $s(x_t, 2^{a_t}) = -s(3, 2^{a_t})$. Applying reciprocity to $(3, 2^{a_t})$ with $s(2^{a_t}, 3) = s((-1)^{a_t}, 3) = \frac{(-1)^{a_t}}{18}$ yields the exact $x_t$-independent closed form above.
3. Modulo $x_{t+1}$: $3 x_t \equiv -1 \pmod{x_{t+1}}$, so $s(x_t, x_{t+1}) = -s(3, x_{t+1})$. Reciprocity on $(3, x_{t+1})$ gives $s(3, x_{t+1}) = \frac{x_{t+1}^2 + 10}{36 x_{t+1}} - \frac{1}{4} - \frac{\chi_3(x_{t+1})}{18}$. Since $2^{a_t} x_{t+1} \equiv 1 \pmod 3$, we have $x_{t+1} \equiv (-1)^{a_t} \pmod 3$, so $\chi_3(x_{t+1}) = (-1)^{a_t}$. $\square$

**Exact $O(x_t)$ Linear Cancellation `[P]`:** Individually, $s(x_{t+1}, x_t) \sim +\frac{x_t}{12 \cdot 2^{a_t}}$ and $s(x_t, x_{t+1}) \sim -\frac{x_{t+1}}{36}$ both grow **linearly in $x_t$**, massively violating Vardi's $O(\log x)$ typical Dedekind-sum scale `[R: Vardi 1987]`. Their sum exhibits exact linear cancellation:
$$\frac{x_t}{12 \cdot 2^{a_t}} - \frac{x_{t+1}}{36} = \frac{3 x_t - 2^{a_t} x_{t+1}}{36 \cdot 2^{a_t}} = -\frac{1}{36 \cdot 2^{a_t}}.$$

**Verification `[C]`:** Checked in exact `Fraction` arithmetic on `3,160` $3x+1$ steps covering all odd $x_t < 5{,}000$, forced high-$a_t$ steps up to $a_t = 40$, and `500` 60-bit odd values: `0` mismatches.

### Theorem 1A' (Exact Generalization to $q x + d$ via Rademacher 3-Term Reciprocity) `[P]` + `[C]`

Let $2^{a_t} x_{t+1} = q x_t + d$ with $q \ge 3$ odd, $d = \varepsilon m$ ($\varepsilon = \operatorname{sgn}(d) \in \{\pm 1\}$, $m = |d| \ge 1$ odd, $\gcd(q, m) = 1$), and primitive step $\gcd(x_t, m) = 1$ (which enforces pairwise coprimality among $(x_t, x_{t+1}, q, m)$). Then:
$$s(x_{t+1}, x_t) = \frac{x_t^2 + 2^{2a_t} + d^2}{12 \cdot 2^{a_t} d x_t} - \frac{\varepsilon}{4} + s(q, 2^{a_t}) - \varepsilon\, s\!\left(2^{a_t} x_t^{-1},\, m\right),$$
$$s(x_t, x_{t+1}) = -\frac{x_{t+1}^2 + q^2 + d^2}{12 q d x_{t+1}} + \frac{\varepsilon}{4} + s(2^{a_t}, q) + \varepsilon\, s\!\left(q x_{t+1}^{-1},\, m\right),$$
with the $|d|$-modulus terms satisfying $s(2^{a_t} x_t^{-1}, m) = s(q x_{t+1}^{-1}, m)$ identically (since $2^{a_t} x_{t+1} \equiv q x_t \pmod m$).

**Proof `[P]`:** Apply Rademacher's three-term reciprocity relation `[R: Rademacher 1951]` to $(x_t, 2^{a_t}, m)$ using $x_{t+1} \equiv \varepsilon m (2^{a_t})^{-1} \pmod{x_t}$ and $x_t m^{-1} \equiv -\varepsilon q^{-1} \pmod{2^{a_t}}$; multiply by $\varepsilon$ (noting $\varepsilon(-\varepsilon) = -1$ cancels the sign on $s(q, 2^{a_t})$). Repeat on $(x_{t+1}, q, m)$ using $x_t \equiv -\varepsilon m q^{-1} \pmod{x_{t+1}}$ and $x_{t+1} m^{-1} \equiv \varepsilon 2^{-a_t} \pmod q$. $\square$

**Key Consequences for $|d| > 1$ `[P]` + `[C]`:**
- For $d = -1$ ($3x-1$), $m = 1$, $s(\cdot, 1) = 0$, and the leading linear terms flip sign to $-\frac{x_t}{12 \cdot 2^{a_t}}$ and $+\frac{x_{t+1}}{36}$.
- For **all $|d| > 1$**, $s(x_{t+1}, x_t)$ does **NOT** lose its $O(x_t)$ blowup: it retains exact leading term $+\frac{x_t}{12 \cdot 2^{a_t} d}$ (attenuated by $1/d$), while $s(x_t, x_{t+1}) \sim -\frac{x_{t+1}}{12 q d}$, and their linear sum cancels to $-\frac{1}{12 q \cdot 2^{a_t}}$ (independent of $d$!). Moreover, when adding $s(x_{t+1}, x_t) + s(x_t, x_{t+1})$, both $\pm \varepsilon/4$ and $\mp \varepsilon s(\cdot, m)$ cancel identically.
- **Verification `[C]`:** Verified in exact `Fraction` arithmetic on all `412` primitive positive cycles of $3x \pm d$ ($|d| \le 299$, $\gcd(d, 3) = 1$, scanned through $x_0 \le 200{,}000$: `404` nontrivial $K \ge 2$ cycles and `8` fixed points `(1,)`) plus `3` primitive cycles of $5x+1$: **`5,959` exact cycle steps, `0` errors**. On the `114` cycle states where the leading term exceeds $5\times$ the $O(|d| + 2^a)$ remainder, $s(x_{t+1}, x_t) / [x_t / (12 \cdot 2^{a_t} d)] \in [0.8782, 1.0275]$; on asymptotic orbit states at $x_0 \sim 10^8$ across $d \in \{\pm 1, \pm 5, \pm 17, \pm 97, \pm 299\}$, the ratio lies in $[0.999993, 1.003573]$.

### Theorem 1B (Exact Cycle Dedekind–Rademacher Conservation Law & Tautology Audit) `[P]` + `[C]`

Summing Theorem 1A around any cycle $C = (x_0, \dots, x_{K-1})$ of $3x + \varepsilon$ ($\varepsilon = \pm 1$) yields:
$$\sum_{t=0}^{K-1} s(x_t, x_{t+1}) = \frac{\varepsilon K}{4} + \frac{1}{18}\sum_{t=0}^{K-1}(-1)^{a_t} - \frac{\varepsilon}{36}\sum_{t=0}^{K-1} x_t - \frac{5\varepsilon}{18}\sum_{t=0}^{K-1}\frac{1}{x_t},$$
$$\sum_{t=0}^{K-1} \bigl(s(x_{t+1}, x_t) + s(x_t, x_{t+1})\bigr) = \sum_{t=0}^{K-1}\left(\frac{x_t^2 + x_{t+1}^2 + 1}{12 x_t x_{t+1}} - \frac{1}{4}\right)$$
$$= -\frac{K}{4} + \frac{1}{36}\sum_{t=0}^{K-1} 2^{a_t} + \frac{1}{4}\sum_{t=0}^{K-1} 2^{-a_t} + \frac{\varepsilon}{12}\sum_{t=0}^{K-1}\frac{2^{-a_t} - \frac{1}{3}}{x_t} + \frac{1}{12}\sum_{t=0}^{K-1}\frac{1}{x_t x_{t+1}}.$$

**Signature Gate-0 Cycle Table (Exact Rational Arithmetic) `[C]`:**

| System | $K$ | $S$ | $\min(x_t)$ | $\sum s(x_{t+1}, x_t)$ | $\sum s(x_t, x_{t+1})$ | Exact Joint Sum | Joint (dec.) | Cancellation |
|---|---:|---:|---:|---:|---:|---|---:|---:|
| $3x-1$ | 1 | 1 | 1 | $+0.0000$ | $+0.0000$ | $0$ | $+0.000000$ | — |
| $3x-1$ | 2 | 3 | 5 | $-0.0714$ | $-0.0714$ | $-1/7$ | $-0.142857$ | — |
| $3x-1$ | 7 | 11 | 17 | $-7.4361$ | $+7.2211$ | $-11838648/55059515$ | $-0.215015$ | $97.1\%$ |
| $3x+1$ | 1 | 2 | 1 | $+0.0000$ | $+0.0000$ | $0$ | $+0.000000$ | — |
| $3x+5$ | 3 | 5 | 19 | $-0.1445$ | $+0.0134$ | $-199/1519$ | $-0.131007$ | $9.3\%$ |
| $3x+5$ | 3 | 5 | 23 | $-0.5123$ | $+0.2913$ | $-5455/24679$ | $-0.221038$ | $56.9\%$ |
| $3x+5$ | 17 | 27 | 187 | $+114.8529$ | $-115.2710$ | (50-digit exact frac.) | $-0.418115$ | $99.64\%$ |
| $3x+5$ | 17 | 27 | 347 | $+108.1312$ | $-108.9933$ | (50-digit exact frac.) | $-0.862078$ | $99.21\%$ |
| $5x+1$ | 2 | 5 | 1 | $+0.0556$ | $+0.0556$ | $1/9$ | $+0.111111$ | — |
| $5x+1$ | 3 | 7 | 13 | $+1.7342$ | $-1.4517$ | $3353/11869$ | $+0.282501$ | $83.7\%$ |
| $5x+1$ | 3 | 7 | 17 | $+0.6156$ | $-0.7516$ | $-895/6579$ | $-0.136039$ | $81.9\%$ |

**Honest Tautology Assessment `[P]` + `[C]`:** Substituting $2^{a_t} x_{t+1} = q x_t + d$ into the polynomial identity $\frac{x_t^2 + 2^{2a_t} + d^2}{12 \cdot 2^{a_t} d x_t} - \frac{x_{t+1}^2 + q^2 + d^2}{12 q d x_{t+1}} + \frac{q^2 + 2^{2a_t} + 1}{12 q \cdot 2^{a_t}} \equiv \frac{x_t^2 + x_{t+1}^2 + 1}{12 x_t x_{t+1}}$ proves that Theorem 1B is a **pure algebraic tautology** on every rational cycle $x_t = B(w_t)/D \in \mathbb{Q}_{>0}$ (`0/500` failures on non-integer rational $3x+1$ cycles).

---

## Pillar 2 — Exact $O(1)$ Euclidean Collapse & Three-Scale Multi-Lag Phase Transition

### Theorem 2A (Universal $O(1)$ Consecutive Euclidean-Length Collapse) `[P]` + `[C]`

Let $L_{\mathrm{Eucl}}(u, v)$ denote the exact number of division steps in the Euclidean algorithm applied to $(\max(u, v), \min(u, v))$ (equivalently, the length of the canonical continued fraction $\max(u, v)/\min(u, v) = [q_0; q_1, \dots, q_{L-1}]$ with $q_{L-1} \ge 2$ when $L \ge 2$). For **every** positive odd integer $x_t$ under $2^{a_t} x_{t+1} = 3 x_t + 1$, $L_{\mathrm{Eucl}}(x_t, x_{t+1})$ does **not** grow with $a_t$ or $\log x_t$—it is **universally bounded by $5$**:

| Regime | Exact Continued Fraction | Exact $L_{\mathrm{Eucl}}$ | Asymptotic Prob. |
|---|---|---:|---:|
| $a_t = 1$, $x_t = 3$ ($x_{t+1} = 5$) | $5/3 = [1; 1, 2]$ | $3$ | $0$ |
| $a_t = 1$, $x_t \ge 7$ | $x_{t+1}/x_t = [1; 1, 1, (x_t - 1)/2]$ | **$4$** | $1/2$ |
| $a_t \ge 2$ even, $x_{t+1} = 1$ | $x_t / 1 = [(2^{a_t} - 1)/3]$ | $1$ | $0$ |
| $a_t \ge 2$ even, $x_{t+1} \ge 7$ | $x_t/x_{t+1} = [(2^{a_t}-1)/3; 3, (x_{t+1}-1)/3]$ | **$3$** | $1/3$ |
| $a_t \ge 3$ odd, $x_{t+1} = 5$ | $x_t/5 = [(2^{a_t}-2)/3; 1, 1, 2]$ | $4$ | $0$ |
| $a_t \ge 3$ odd, $x_{t+1} \ge 11$ | $x_t/x_{t+1} = [(2^{a_t}-2)/3; 1, 1, 1, (x_{t+1}-2)/3]$ | **$5$** | $1/6$ |

**Proof `[P]`:** Direct Euclidean division (equivalently read off from the first column of the exact $\mathrm{SL}_2(\mathbb{Z}_{\ge 0})$ word factorization in Theorem 3B). For even $a_t = 2m \ge 2$, $2^{a_t} = 3 Q_m + 1$ with $Q_m = (2^{a_t}-1)/3$ and $x_{t+1} = 3k + 1$, giving $x_t = Q_m(3k+1) + k$, $3k+1 = 3 \cdot k + 1$, $k = k \cdot 1$ (3 divisions for all $k \ge 2$). For odd $a_t = 2m+1 \ge 3$, $2^{a_t} = 3 P_m + 2$ with $P_m = (2^{a_t}-2)/3$ and $x_{t+1} = 3k + 2$, giving $x_t = P_m(3k+2) + (2k+1)$, $3k+2 = 1(2k+1) + (k+1)$, $2k+1 = 1(k+1) + k$, $k+1 = 1 \cdot k + 1$, $k = k \cdot 1$ (5 divisions for all $k \ge 3$). $\square$

Under the $\mathrm{Geom}(1/2)$ distribution of $a_t$ ($\mathbb{P}(a_t = k) = 2^{-k}$):
$$\mathbb{E}[L_{\mathrm{Eucl}}(x_t, x_{t+1})] = \frac{1}{2}\cdot 4 + \frac{1}{3}\cdot 3 + \frac{1}{6}\cdot 5 = \mathbf{\frac{23}{6} = 3.833333\ldots}, \qquad \mathrm{Var}(L_{\mathrm{Eucl}}) = \mathbf{\frac{17}{36} = 0.472222\ldots}$$

**Verification `[C]`:**
- Exhaustively verified in exact arithmetic on all `50,001` odd $x_t \in [1, 100{,}001]$ plus `180` synthetic high-$a_t$ states up to $a_t = 60$: `50,181/50,181` exact CF matches, `0` errors, $L_{\mathrm{Eucl}} \le 5$ everywhere.
- On `4,000,000` orbit steps in the C11 sweep ($x_0 \in [2^{48}, 2^{49})$): `0` violations; empirical proportions `(L=3: 0.333517, L=4: 0.499922, L=5: 0.166355)`, empirical mean `3.832012`, empirical variance `0.474956` (matching $23/6$ and $17/36$).
- **Gate-0 control ($3x-1$):** For $3x-1$ across all odd $x_t \in [3, 50{,}001]$, $L_{\mathrm{Eucl}}(x_t, x_{t+1})$ is even tighter: **$\max L_{\mathrm{Eucl}} = 4$** (exact distribution: $L = 3$ for $a_t = 1$ with prob $1/2$; $L = 4$ for all $a_t \ge 2$ with prob $1/2$; exact mean $7/2 = 3.5$).

### Theorem 2B (Three-Scale Lag-$r$ Diophantine Locking Hierarchy & V-Shaped Bifurcation) `[P]` + `[C]`

At lag $r \ge 1$, write $2^{A_r} x_r = 3^r x_0 + B_3(w)$ with $g = \gcd(x_0, x_r)$, $\tilde{x}_0 = x_0 / g$, $\tilde{x}_r = x_r / g$. Let $\begin{pmatrix} u & -v \\ -2^{A_r} & 3^r \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ reduce $(3^r, 2^{A_r})$ to $(1, 0)$. Applying this unimodular transformation to $(x_r, x_0)^T$ yields the exact vector $\bigl(\frac{x_0 + u B_3(w)}{2^{A_r}},\; -B_3(w)\bigr)^T$ `[P]`, exposing the giant internal partial quotient
$$Q_{\mathrm{giant}} \;\approx\; \frac{x_0}{2^{A_r} B_3(w)} \;\asymp\; \frac{x_0}{2^{4r - 2}}, \qquad \log_2 |s(\tilde{x}_r, \tilde{x}_0)| \;\approx\; \log_2\!\left(\frac{x_0}{12 \cdot 2^{A_r} B_3(w)}\right).$$

For a typical trajectory at $x_0 \sim 2^N$ ($A_r \approx 2r$, $B_3(w)/2^{A_r} \approx 2$, $x_r \approx (3/4)^r x_0$), this produces **three distinct scaling regimes** (correcting the naive $r_* = N/2$ heuristic):

1. **Regime I — Full-Fraction Locking ($1 \le r < r_1 := \frac{N}{4} \approx 12$ for $N = 48$) `[P]` + `[C]`:** Both $\log_2 |s(\tilde{x}_r, \tilde{x}_0)|$ and $\log_2 |s(\tilde{x}_0, \tilde{x}_r)|$ plunge together at slope **$-4$ bits/step** (tracking $\log_2(x_0 / (12 \cdot 2^{A_r} B_3(w)))$ to within $0.07$ bits through $r = 8$), while $L_{\mathrm{Eucl}}(\tilde{x}_0, \tilde{x}_r)$ rises at $\approx \frac{12(\ln 2)^2}{\pi^2}(2 + \log_2 3) r \approx 2.095\, r$ until colliding with the Heilbronn–Dixon–Porter ceiling at **$r_1 \approx 11\text{--}12$** (where $(2 + \log_2 3) r + (2 - \log_2 3) r = 4 r = N$).
2. **Regime II — V-Shaped Drift-Asymmetry Bifurcation & Persistent Prefix-Locking ($r_1 < r < r_{\mathrm{unlock}} := \frac{N}{2(2 - \log_2 3)} \approx 57.8$) `[P]` + `[C]`:**
   - **Forward sum $s(\tilde{x}_r, \tilde{x}_0)$:** Because $x_r \sim (3/4)^r x_0 \ll x_0$, reciprocity $s(\tilde{x}_r, \tilde{x}_0) + s(\tilde{x}_0, \tilde{x}_r) = \frac{\tilde{x}_0}{12 \tilde{x}_r} + O(1)$ forces $|s(\tilde{x}_r, \tilde{x}_0)| \sim \frac{1}{12}(4/3)^r$ to **rebound exponentially** at exact slope **$+(2 - \log_2 3) = +0.4150$ bits/step** (climbing from `4.32` at $r=14$ to `13.50` at $r=40$).
   - **Reversed sum $s(\tilde{x}_0, \tilde{x}_r)$:** Mods out $q_0 = \lfloor \tilde{x}_0 / \tilde{x}_r \rfloor$ and drops into Vardi's $O(\log x)$ bulk (`1.44`–`3.50` bits).
   - **100-$\sigma$ Deterministic $\mathrm{CF}(2^{A_r}/3^r)$ Resonances:** Because $x_r = \frac{3^r}{2^{A_r}} x_0 + O(1)$, $\left|\frac{x_0}{x_r} - \frac{2^{A_r}}{3^r}\right| \approx \frac{2}{x_0}(4/3)^{2r} \approx 2^{0.8301 r - N}$ remains $\ll 1$ all the way to $r_{\mathrm{unlock}} \approx 58$. Consequently, early partial quotients of $\frac{x_0}{x_r}$ remain locked to the deterministic dyadic-ternary fractions $\frac{2^{A_r}}{3^r}$, causing reproducible $>100\sigma$ oscillations in both $\mathbb{E}[L_{\mathrm{Eucl}}]$ and $\mathbb{E}[\log_2 |s(\tilde{x}_0, \tilde{x}_r)|]$ (e.g. $2^{28}/3^{14}$ has anomalously short CF length `14` vs `20` for $2^{30}/3^{15}$, driving the `24.63 -> 26.51` jump; $2^{78}/3^{39} = [74577; 1, 1227, \dots]$ has giant partial quotient `1227`, driving the `r = 39` spike to `mean_log2|s(x0, xr)| = 3.50` and dip to `mean_L = 18.32`).
   - **Shared-factor rate $\mathbb{P}(\gcd(x_0, x_r) > 1)$:** Jumps from exact `0` at $r=1$ to `0.1588` at $r=2$ (dominated by $\gcd(x_0, 3+2^{a_0})$: $5, 7, 11, \dots$), then settles at $1 - \prod_{p \ge 5}(1 - p^{-2}) = 1 - 9/\pi^2 = 0.088096$ (`0.0881`–`0.0883` observed for $r = 10 \dots 40$).

**Lag-$r$ Phase Transition Table (`N = 100,000` odd starts in $[2^{48}, 2^{49})$, exact `__int128` Hickerson) `[C]`:**
(Random-coprime baselines: `BASE48`: $\mathbb{E}[L] = 29.25$, $\mathbb{E}[\log_2 |s|] = 2.29$; `BASE32`: $\mathbb{E}[L] = 19.92$, $\mathbb{E}[\log_2 |s|] = 1.67$.)

| Lag $r$ | $\mathbb{E}[L_{\mathrm{Eucl}}]$ | $\mathrm{SD}(L)$ | HD Ceiling | $\mathbb{E}[\log_2 |s(\tilde{x}_r, \tilde{x}_0)|]$ | Pred. $\log_2 \frac{x_0}{12\cdot 2^{A_r} B_3}$ | $\mathbb{E}[\log_2 |s(\tilde{x}_0, \tilde{x}_r)|]$ | $\mathbb{P}(g > 1)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 3.8342 | 0.687 | 27.95 | 42.9735 | 42.9735 | 42.9735 | 0.00000 |
| 2 | 6.3310 | 1.454 | 27.45 | 38.0372 | 38.0367 | 38.0367 | 0.15877 |
| 3 | 9.4880 | 1.808 | 27.28 | 33.5229 | 33.5218 | 33.5205 | 0.06327 |
| 4 | 11.8349 | 2.984 | 26.97 | 29.1976 | 29.1897 | 29.1852 | 0.11671 |
| 6 | 16.3373 | 2.829 | 26.52 | 20.9503 | 20.8960 | 20.8058 | 0.09993 |
| 8 | 18.6623 | 4.020 | 26.06 | 13.5203 | 13.4879 | 12.8465 | 0.09444 |
| 10 | 23.9467 | 4.009 | 25.61 | 7.7381 | 7.9201 | 6.4694 | 0.08924 |
| 11 | **26.1388** | 4.176 | 25.38 | 5.8296 | 5.9086 | 4.1264 | 0.08560 |
| 12 | 25.8586 | 3.853 | 25.14 | 4.8401 | 4.3212 | 2.7713 | 0.08921 |
| 14 | 24.6275 | 3.838 | 24.67 | **4.3221** | 2.1651 | 1.9199 | 0.08862 |
| 15 | 26.5143 | 4.364 | 24.44 | 4.5772 | 1.4193 | 1.6912 | 0.08656 |
| 18 | 26.6023 | 6.118 | 23.73 | 5.0985 | 0.0000 | **1.4427** | 0.08738 |
| 24 | 24.1438 | 5.676 | 22.31 | 7.4845 | 0.0000 | 1.6652 | 0.08794 |
| 30 | 21.0778 | 5.255 | 20.88 | 9.4705 | 0.0000 | 1.8867 | 0.08834 |
| 39 | 18.3227 | 5.690 | 18.71 | 13.2246 | 0.0000 | 3.5029 | 0.08936 |
| 40 | 18.9986 | 5.658 | 18.47 | **13.5044** | 0.0000 | 2.5158 | 0.08832 |

---

## Pillar 3 — Jacobi-Reciprocity Cycle Parity & $\mathrm{SL}_2(\mathbb{Z})$ Rademacher Cocycles

### Theorem 3A (Jacobi-Reciprocity Law & Local Mod-8 Collapse) `[P]` + `[C]`

For every primitive $3x + d$ step $2^{a_t} x_{t+1} = 3 x_t + d$ ($d$ odd, $3 \nmid d$, $\gcd(x_t, d) = 1$), $\left(\frac{x_{t+1}}{x_t}\right) = \left(\frac{2}{x_t}\right)^{a_t}\left(\frac{d}{x_t}\right)$ and $\left(\frac{x_t}{x_{t+1}}\right) = \left(\frac{-3}{x_{t+1}}\right)\left(\frac{d}{x_{t+1}}\right) = \chi_3(d)(-1)^{a_t}\left(\frac{d}{x_{t+1}}\right)$. Quadratic reciprocity gives:
$$\left(\frac{2}{x_t}\right)^{a_t} \chi_3(d)\, (-1)^{a_t} \left(\frac{d}{x_t}\right)\left(\frac{d}{x_{t+1}}\right) \;=\; (-1)^{\frac{x_t - 1}{2}\cdot\frac{x_{t+1}-1}{2}}.$$

1. **Global Cycle Parity Identity (`3x + d`):** Taking the product around any primitive cycle $C = (x_0, \dots, x_{K-1})$, the coboundary $\prod_{t=0}^{K-1} \left(\frac{d}{x_t}\right)\left(\frac{d}{x_{t+1}}\right) = \prod \left(\frac{d}{x_t}\right)^2 = +1$ telescopes identically, yielding:
   $$S + K\cdot\mathbf{1}_{\chi_3(d) = -1} + \#\{t : x_t \equiv 3 \text{ or } 5 \pmod 8,\; 2 \nmid a_t\} + \#\{t : x_t \equiv x_{t+1} \equiv 3 \pmod 4\} \equiv 0 \pmod 2.$$
   For $d = 1$ ($3x+1$), $\chi_3(1) = +1$ and $x_t \equiv 3 \pmod 4 \iff a_t = 1$, giving
   $$S + \#\{t : a_t = a_{t+1} = 1\} + \#\{t : x_t \equiv 3 \text{ or } 5 \pmod 8,\; 2 \nmid a_t\} \equiv 0 \pmod 2.$$
2. **Honest Local Mod-8 Collapse Theorem (`[P]` + `[C]`):** For $3x + 1$, this parity identity holds **at every single step $t$ individually** as a pure consequence of $x_t \bmod 8$:
   - If $2 \mid a_t$: $a_t \equiv 0$, $2 \nmid a_t$ is false, and $a_t \neq 1$, giving $0 + 0 + 0 \equiv 0 \pmod 2$.
   - If $a_t \ge 3$ odd: $3x_t + 1 \equiv 0 \pmod 8 \implies x_t \equiv 5 \pmod 8$, giving $1 + 0 + 1 \equiv 0 \pmod 2$.
   - If $a_t = 1$: $x_t \equiv 3 \pmod 8 \implies x_{t+1} \equiv 1 \pmod 4$ ($a_{t+1} \ge 2$), giving $1 + 0 + 1 \equiv 0$; $x_t \equiv 7 \pmod 8 \implies x_{t+1} \equiv 3 \pmod 4$ ($a_{t+1} = 1$), giving $1 + 1 + 0 \equiv 0 \pmod 2$.
   Thus the $3x+1$ Jacobi cycle parity law carries **zero global information beyond $x_t \bmod 8$**. For general $3x+d$ ($d \neq 1$), the non-mod-8 piece at each step is precisely the $\mathbb{Z}/2\mathbb{Z}$ coboundary $\left(\frac{d}{x_t}\right)\left(\frac{d}{x_{t+1}}\right)$ (verified nontrivial on `53/100` steps of $3x-1$, `24/80` of $3x+5$, `41/86` of $3x+7$, `46/91` of $3x+11$, yet canceling identically around all `412` primitive cycles via the congruence $2^S \equiv 3^K \pmod d$).

**Verification `[C]`:** `0` failures on `100,000` single $3x+1$ steps, `256/256` mod-8 transition states, and all `412` primitive $3x \pm d$ cycles (`5,951` steps).

### Theorem 3B (Canonical $\mathrm{SL}_2(\mathbb{Z}_{\ge 0})$ Lift, Exact $L/R$ Factorization, and Rademacher $\Phi/\Psi$ Cocycles) `[P]` + `[C]`

Let $L = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, $R = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ generate the positive modular semigroup $\mathrm{SL}_2(\mathbb{Z}_{\ge 0})$.

1. **$3x + 1$ Lift:** Every step $2^{a_t} x_{t+1} - 3 x_t = 1$ lifts to $\gamma_t := \begin{pmatrix} x_{t+1} & 3 \\ x_t & 2^{a_t} \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z}_{\ge 0})$ ($\det = +1$, strictly hyperbolic $\operatorname{tr} \ge 5$) with exact factorization:
   $$\gamma_t = \begin{cases} L^{(2^{a_t}-1)/3}\, R^3\, L^{(x_{t+1}-1)/3} & (a_t \text{ even}), \\ L^{(2^{a_t}-2)/3}\, R\, L\, R\, L^{(x_{t+1}-2)/3} & (a_t \text{ odd}). \end{cases}$$
   Its exact integer Rademacher $\Phi$-cocycle and Ghys–Rademacher modular-knot linking number $\Psi(\gamma_t) = \Phi(\gamma_t) - 3 = \#R - \#L$ `[R: Rademacher 1956; Ghys 2007]` are:
   $$\Phi(\gamma_t) = 6 - \frac{x_{t+1} + 2^{a_t} - 2(-1)^{a_t}}{3} \in \mathbb{Z}, \qquad \Psi(\gamma_t) = 3 - \frac{x_{t+1} + 2^{a_t} - 2(-1)^{a_t}}{3} \in \mathbb{Z}.$$
   Since every product of positive matrices has lower-left entry $c > 0$, Rademacher's coboundary formula $\Phi(AB) = \Phi(A) + \Phi(B) - 3\operatorname{sgn}(c_A c_B c_{AB})$ simplifies to $\Phi(AB) = \Phi(A) + \Phi(B) - 3$, making $\Psi$ **strictly additive** on every orbit segment or cycle product $\Gamma_C := \prod_{t=0}^{K-1} \gamma_t$:
   $$\Psi(\Gamma_C) = \sum_{t=0}^{K-1} \Psi(\gamma_t) = 3K - \frac{1}{3}\sum_{t=0}^{K-1}\bigl(x_t + 2^{a_t} - 2(-1)^{a_t}\bigr), \qquad \Phi(\Gamma_C) = \Psi(\Gamma_C) + 3.$$
2. **Dual $3x - 1$ Lift:** Every step $3 x_t - 2^{a_t} x_{t+1} = 1$ lifts to $\gamma_t^{(-)} := \begin{pmatrix} 3 & x_{t+1} \\ 2^{a_t} & x_t \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z}_{\ge 0})$ with exact factorization:
   $$\gamma_t^{(-)} = \begin{cases} L^{(2^{a_t}-2)/3}\, R\, L^2\, R^{(x_{t+1}-1)/3} & (a_t \text{ odd}), \\ L^{(2^{a_t}-1)/3}\, R^2\, L\, R^{(x_{t+1}-2)/3} & (a_t \text{ even}), \end{cases}$$
   and exact invariants $\Psi(\gamma_t^{(-)}) = \frac{x_{t+1} - 2^{a_t} + 2(-1)^{a_t}}{3}$, $\Phi(\gamma_t^{(-)}) = \Psi(\gamma_t^{(-)}) + 3$. Notice the opposite chirality: $3x+1$ steps end in $L^k$ (strongly negative linking number $\Psi \approx -(x_{t+1}+2^{a_t})/3$), whereas $3x-1$ steps end in $R^k$ (positive linking number when $x_{t+1} > 2^{a_t}$).

**Direct Hyperbolic Product Verification (Independent Dedekind-Sum Evaluation on $\Gamma$) `[C]`:**

| System & Trajectory / Real Cycle | Length | $\operatorname{tr}(\Gamma)$ | Exact $\Phi(\Gamma)$ | Exact $\Psi(\Gamma)$ | Matches $\sum \Psi(\gamma_t)$ |
|---|---:|---:|---:|---:|:---:|
| $3x+1$ fixed point `(1)` | 1 | 5 | 5 | $+2$ | Exact |
| $3x+1$ orbit from $x_0 = 7$ | 6 | $1{,}608{,}946$ | $-7$ | $-10$ | Exact |
| $3x+1$ orbit from $x_0 = 27$ | 8 | $1{,}108{,}217{,}130{,}231{,}163$ | $-205$ | $-208$ | Exact |
| $3x-1$ real cycle `(1)` | 1 | 4 | 2 | $-1$ | Exact |
| $3x-1$ real cycle `(5, 7)` | 2 | 82 | 5 | $+2$ | Exact |
| $3x-1$ real cycle `(17, 25, 37, 55, 41, 61, 91)` | 7 | $405{,}358{,}815{,}716$ | 100 | $+97$ | Exact |

**Rational Cycle Fractions $B(w)/D$ and Dedekind Sums $s(\tilde{B}(w), |\tilde{D}|)$ `[C]`:** Across all `505` primitive cyclic parity words with $K \in [2, 7]$ and $a_t \le 3$ (`445` with $D > 0$, `60` with $D < 0$), the only integer hit ($|\tilde{D}| = 1$, $s = 0$) is $(K, S, D) = (2, 3, -1)$ (the $3x-1$ cycle `(5, 7)`), and the two $|\tilde{D}| = 5$ hits are the two $K=3, S=5$ cycles of $3x+5$ ($s = -1/5$ and $0$). On the Beatty-word convergents of $\log_2 3$:

| $(K, S)$ | $D = 2^S - 3^K$ | $\gcd(B, |D|)$ | $s(\tilde{B}(w), |\tilde{D}|)$ | $L_{\mathrm{Eucl}}(\tilde{B}, |\tilde{D}|)$ |
|---|---:|---:|---:|---:|
| $(2, 3)$ | $-1$ | 1 | $+0.0000$ | 1 |
| $(5, 8)$ | $+13$ | 1 | $+0.3077$ | 4 |
| $(12, 19)$ | $-7{,}153$ | 1 | $+1.7819$ | 8 |
| $(17, 27)$ | $+5{,}077{,}565$ | 1 | $+5.9645$ | 17 |
| $(41, 65)$ | $+420{,}491{,}770{,}248{,}316{,}829$ | 1 | $-7.1737$ | 35 |

At $(K, S) = (41, 65)$, $\ln |D| \approx 40.58$, $L_{\mathrm{Eucl}} = 35$ (vs. Heilbronn–Dixon $34.2$), and $|s| = 7.17 = O(\log |D|)$—completely indistinguishable from generic Vardi bulk behavior `[H]`.

---

## Pillar 4 — Honest Global Barrier Audit

To test whether **any** Dedekind-sum, Rademacher-cocycle, or Jacobi-reciprocity identity yields a non-tautological obstruction to hypothetical nontrivial $3x+1$ cycles, we audited all four candidate invariants across **`500` non-integer rational $3x+1$ cycles** $x_t = B(w_t)/D \in \mathbb{Q}_{>0} \cap \mathbb{Z}_{(6)}$ ($K \in [2, 8]$, $D = 2^S - 3^K > 0$, $D \nmid B(w_0)$):

1. **Cycle Dedekind–Rademacher Conservation Law (Theorem 1B):** `0/500` failures. Proved above to be an exact polynomial identity on $\mathbb{Q}$-cycles `[P]` + `[C]`.
2. **Global Jacobi-Reciprocity Cycle Parity Law (Theorem 3A):** `0/500` failures in $\mathbb{Z}_{(2)}$. Proved above to collapse to a one-step mod-8 identity `[P]` + `[C]`.
3. **Rademacher Mod-8 Dedekind–Jacobi Congruence `[R: Rademacher 1954]`:** Using $12 x_t s(x_{t+1}, x_t) = 2^{a_t} + x_{t+1} - x_t \Phi(\gamma_t)$, we checked $2^{a_t} + x_{t+1} - x_t \Phi(\gamma_t) \equiv x_t + 1 - 2(2/x_t)^{a_t} \pmod 8$ in $\mathbb{Z}_{(2)}$: **`0/500` failures**—a pure $\mathbb{Z}_{(2)}$-local tautology `[C]`.
4. **Rademacher Cocycle Integrality $\Phi(\gamma_t) \in \mathbb{Z}$:** On every rational cycle, $\Phi(\gamma_t) = 6 - \frac{x_{t+1} + 2^{a_t} - 2(-1)^{a_t}}{3} \in \mathbb{Z}_{(6)}$ (`0/500` $\mathbb{Z}_{(6)}$-failures), and $\Phi(\gamma_t) \in \mathbb{Z} \iff x_{t+1} \in \mathbb{Z} \iff D \mid B(w)$ (`500/500` exact equivalence) `[P]` + `[C]`.

**Barrier Diagnosis `[P]` + `[H]`:** Every Dedekind-sum, Jacobi-reciprocity, and Rademacher $\Phi/\Psi$ identity on consecutive Syracuse pairs reduces algebraically to (i) local congruences in $\mathbb{Z}_{(6)}$ (which hold on all rational cycles) plus (ii) the single global divisibility condition $D \mid B(w)$ itself. The $\mathrm{SL}_2(\mathbb{Z})$ cocycle machinery reveals remarkably clean exact structure for Syracuse dynamics, but it cannot bypass the core $2^S - 3^K \mid B(w)$ integrality wall.

---

## What Survived vs. What Was Killed

| Claim / Candidate | Status | Epistemic Basis & Quantitative Evidence |
|---|---|---|
| Exact closed forms for $s(x_{t+1}, x_t)$, $s(x_t, x_{t+1})$, $s(x_t, 2^{a_t}) = -s(3, 2^{a_t})$, & exact $O(x_t)$ cancellation (Thm 1A) | **SURVIVED** | `[P]` + `[C]`: `3,160` exact $3x+1$ steps (`0` errors) |
| General $q x + d$ exact closed form via Rademacher 3-term reciprocity; $1/d$ linear-blowup retention & $|d|$-term cancellation (Thm 1A') | **SURVIVED** | `[P]` + `[C]`: `5,959` exact steps across `415` primitive cycles (`0` errors); orbit ratio $[0.999993, 1.003573]$ |
| Universal $O(1)$ Euclidean collapse $L_{\mathrm{Eucl}}(x_t, x_{t+1}) \in \{1,3,4,5\}$ (mean $23/6$, var $17/36$; $3x-1$ max $4$, mean $7/2$) (Thm 2A) | **SURVIVED (STRENGTHENED)** | `[P]` + `[C]`: `50,181` exact CFs + `4,000,000` C11 steps (`0` errors); stronger than $O(a_t)$ |
| Unified 2-case $\mathrm{SL}_2(\mathbb{Z}_{\ge 0})$ word factorization of $\gamma_t$, exact $\Phi(\gamma_t), \Psi(\gamma_t)$, and additive hyperbolic $\Psi(\Gamma_C)$ (Thm 3B) | **SURVIVED** | `[P]` + `[C]`: `1,005` $3x+1$ steps + orbit segments + all `3` real $3x-1$ cycles ($\Psi = -1, +2, +97$) |
| Lag-$r$ three-scale Diophantine locking, V-shaped rebound ($+0.415$ bits/step), & 100-$\sigma$ $\mathrm{CF}(2^{A_r}/3^r)$ resonances (Thm 2B) | **SURVIVED (REVISED)** | `[P]` + `[C]`: `100,000` starts at $2^{48}$; true crossover is $r_1 = \frac{1}{4}\log_2 x_0 \approx 12$ (not $24$), slope $-4$ bits/step |
| Naive "$|d| > 1$ kills $O(x_t)$ Dedekind-sum blowup" hypothesis | **KILLED** | `[P]` + `[C]`: $|d|>1$ only scales linear slope by $1/d$; verified on $3x+5$ 17-cycles (`+114.85 / -115.27`) and $x_0 \sim 10^8$ |
| Naive "$r_* = \frac{1}{2}\log_2 x_0$ crossover & flat Vardi floor for $s(\tilde{x}_r, \tilde{x}_0)$" | **KILLED** | `[P]` + `[C]`: $2^{A_r} B_3 \asymp 2^{4r}$ forces $r_1 = \frac{1}{4}\log_2 x_0$; $s(\tilde{x}_r, \tilde{x}_0)$ rebounds at $+0.415$ bits/step (only $s(\tilde{x}_0, \tilde{x}_r)$ hits Vardi bulk) |
| Global cycle obstruction from Dedekind–Rademacher conservation, Jacobi parity, mod-8 Dedekind–Jacobi, or $\Phi(\gamma_t)$ | **KILLED** | `[P]` + `[C]`: `0/500` failures on non-integer rational $3x+1$ cycles; Jacobi parity collapses to local mod-8; $\Phi \in \mathbb{Z} \iff D \mid B(w)$ |

---

## Reproducibility

The complete C11 (`-O2 -Wall -Wextra -Werror -std=c11`) and exact Python (`fractions.Fraction`) verification suite executes cleanly from its replay harness under `ulimit -v 240000` and `timeout 12s` with exit status `0`, zero compiler warnings, and zero discrepancies.

---

## Part II — Continent 252 (Test 279): Positive-Density Non-Modular Beatty Sequences $\mathcal{B}(\alpha, \beta)$ & Circle-Rotation Sturmian Intervals Breaking the $1/3$ and $1/2$ Ceilings

# Wave 146B-B (Continent 252, Test 279): Beatty Sequences, Circle-Rotation Sturmian Interval Sets, Wythoff Complementary Partitions, and Torus Transfer-Operator Dynamics Under Collatz

**Status:** Stage-1 Exploration Complete (0 LOC Lean; exact C11 + independent Python `fractions.Fraction` verification suite passing in `6.37s` under `ulimit -v 240000` and `timeout 12s`, with 0 compiler warnings and 0 errors).  
**Epistemic Tags:** `[P]` rigorously proved; `[C]` computationally verified in exact arithmetic or certified bounds; `[R: ...]` known literature; `[H]` heuristic / conjectural.

---

## Executive Summary & Verdict

We open a genuinely orthogonal, strictly positive-density, completely non-modular torus-dynamics continent for the unrestricted Syracuse map $T(x) = (3x + 1)/2^{v_2(3x+1)}$ ($a_t = v_2(3x_t+1) \ge 1$ unrestricted, strip width $\Delta = \infty$): **Beatty sequences** $\mathcal{B}(\alpha) = \{\lfloor \alpha n \rfloor : n \in \mathbb{N}_+\}$ and **circle-rotation Sturmian interval sets**
$$S(\alpha, E) := \bigl\{x \in \mathbb{N}_+ : \{x/\alpha\} \in E\bigr\}, \qquad \alpha > 1 \text{ irrational},\quad E \subset \mathbb{T} = \mathbb{R}/\mathbb{Z}.$$
By Weyl's Equidistribution Theorem (`[R: Weyl 1916]`), for every irrational $\alpha > 1$ and every finite union of intervals $E \subset \mathbb{T}$ of Lebesgue measure $\rho = \mu(E) > 0$, the set $S(\alpha, E)$ has **strictly positive natural density $\rho > 0$** and is **100% equidistributed modulo every integer $m \ge 1$** — zero modular bias modulo $2^k$, modulo $3$, or modulo any prime $p$.

### Headline Results

1. **Exact 3-Tier Barrier Hierarchy for Single vs. Multi-Interval Circle Sets (`Theorems 1A, 1B, 4A`, `[P]`):**
   - **Single-interval 1-step $a = 1$-free ceiling:** $\rho_{\max}^{(1\text{-step},\,\text{1-int})} = \mathbf{1/5 = 20.0\%}$ (exact: $S(\alpha, (L, L+\rho))$ has zero $a = 1$ transitions iff $\phi := (\theta + L) \bmod 1 \in [2\rho, 1 - 3\rho]$).
   - **Single-interval ALL-step $a = 1$-cycle-free ceiling (Sharp $1/3$ Barrier, `[P]`):** Contrary to the naive $50\%$ antipodal intuition, the true single-interval ceiling is **$\rho_{\max}^{(\infty,\,\text{1-int})} = \mathbf{1/3 = 33.3333\%}$**! We give a **6-line Banach contraction proof** that *every* open interval $J \subset \mathbb{T}$ of length $|J| > 1/3$ contains an exact $a = 1$ periodic orbit strictly in its interior, and forces every sound bin automaton $G_N$ to have in-degree $\ge 1$ in the $a = 1$ subgraph ($\mu^*(G_N) = 1.000$ for all $N$). At $\rho > 1/2$, just **four explicit orbits of period $\le 3$** ($\{0\}$, $\{2/5, 3/5\}$, $\{4/19, 6/19, 9/19\}$, $\{10/19, 13/19, 15/19\}$) obstruct every open interval.
   - **Arbitrary measurable 1-step $a = 1$-free ceiling:** $\mu(E) \le \mathbf{1/2 = 50.0\%}$ (`[P]`, 2 lines: $\mu(2E) \ge \mu(E)$ and $\mu(3E) \ge \mu(E) \implies \mu(2E \cap 3E) \ge 2\mu(E) - 1 > 0$).
2. **Shattering Both `1/3` and `1/2` — Unconditional Cycle & Divergence Annihilation at `53.33%` Positive Density (`Theorem 1C`, `[P]` + `[C]`):**
   - Using 100%-sound exact integer-arithmetic circle-bin Karp automata $G_N$ (with universal conservative fallback weight $a_{\max}+1$ for unbounded $a_t > a_{\max}$, independently certified in Python `fractions.Fraction` via explicit Bellman-Ford integer potentials $\Phi$):
     - **Single-interval kills** push past $20\%$ (`30.00%` with zero search, $\mu^* = 23/13 = 1.7692$) up to **`32.70%` positive density** ($\mu^* = 35/22 = 1.5909 > \log_2 3$, within **`0.63%`** of the exact $1/3$ ceiling!).
     - **Multi-interval sets $E \subset \mathbb{T}$ SHATTER BOTH THE `1/3` AND `1/2` BARRIERS** (all holding uniformly for every irrational $\alpha$ with $1/\alpha \in [0.4472, 0.4473]$, including $\alpha = \sqrt{5}$, zero Baker, zero Rhin, zero Barina):
       - **2 intervals** ($E_2$, $M = 48$): **`45.83%`** (`22/48`), exact $\mu^* = 5/3 = 1.6667$, `pot_span = 11`, $x_{\min} \le 5$.
       - **13 circular intervals, ZERO FINITE SEARCH** ($E_{13}^{\text{zero}}$, $M = 120$): **`50.00%` (`60/120`, exact half of $\mathbb{N}_+$!)**, exact $\mu^* = 7/4 = 1.7500 > \log_2(10/3) = 1.7370$, `pot_span = 13`, requiring **zero** finite search ($x_{\min} < 3$!).
       - **7 circular intervals** ($E_7$, $M = 80$): **`52.50%`** (`42/80`), exact $\mu^* = 8/5 = 1.6000$, `pot_span = 14`, $x_{\min} \le 31$.
       - **9 circular intervals, RECORD** ($E_9$, $M = 120$): **`53.33%` (`64/120 = 8/15`, strictly more than half of all positive integers, 100% modularly equidistributed!)**, exact $\mu^* = 8/5 = 1.6000 > \log_2 3$, `pot_span = 15`, $x_{\min} \le 31$ (trivially closed directly up to $1001$).
3. **Uncountable Cantor Family of Unconditionally Killed *Untrimmed* Classical Beatty Sequences $\mathcal{B}(\alpha)$ (`Theorem 2A`, `[P]` + `[C]`):**
   - Although the closed interval $[1-\theta, 1]$ of every classical unshifted Beatty sequence $\mathcal{B}(\alpha)$ touches the repelling $a = 1$ fixed point $u(-1) = 1 - \theta$ (forcing closed-automaton $\mu^* = 1$), we prove in 10 elementary lines (zero computation, zero Baker/Rhin/Barina) that for **every** irrational $\gamma \in [1/3, 6/7]$ whose binary expansion is an aperiodic concatenation of blocks `01` and `011` (an uncountable Cantor set of Hausdorff dimension $s \approx 0.405685$, solving $2^{-2s} + 2^{-3s} = 1$), the classical untrimmed Beatty sequence $\mathcal{B}(64/\gamma)$ (density $\in (0.52\%, 1.34\%)$) contains **zero cycles** and **zero divergent orbits** — indeed *every* trajectory exits $\mathcal{B}(64/\gamma)$ in finitely many steps! Verified across `600,000` odd starts on three explicit Cantor irrationals (`100%` exit, max confined run $\le 7$).
   - For famous irrationals ($\varphi, \varphi^2, \sqrt 2, \sqrt 3, \sqrt 5, e, \pi, \varphi^3, 2\pi, 3e, 10\varphi$), we compute the exact left-trim kill threshold $\varepsilon_*(\alpha)$ (e.g., trimming just `0.00317` kills **`94.88%`** of $\mathcal{B}(10\varphi)$; trimming kills **`56.44%`** of Upper Wythoff $B = \mathcal{B}(\varphi^2)$ = `21.56%` of $\mathbb{N}_+$, while untrimmed Upper Wythoff $B$ strictly contains the interior period-6 $a=1$ orbit $A_6 = [32/665, 243/665]$).
4. **Exact Closed-Form Lag-1 Circle Persistence Law, Exact Wythoff $\mathbb{Q}(\sqrt 5)$ Formula, and Universal `2/9` Beatty Persistence Theorem (`Theorems 3A, 3B`, `[P]` + `[C]`):**
   - We derive an **exact finite closed-form analytic formula** (via the second Bernoulli polynomial $B_2(\{x\}) = \{x\}^2 - \{x\} + \frac{1}{6}$) for $\Pr(x \in S(\alpha, I),\, T(x) \in S(\alpha, I) \mid v_2(3x+1) = a)$ for every $(\theta, L, \rho, a)$.
   - For **Upper Wythoff $B = \mathcal{B}(\varphi^2)$**, this evaluates in closed algebraic form on $a = 1$ to
     $$\Pr\bigl(T(x) \in B \;\big|\; x \in B,\; a = 1\bigr) = \frac{7 - \sqrt{5}}{12} = 0.396994335208\dots \quad (+1.5028\% \text{ above Haar } \varphi^{-2} = 0.3819660113\dots),$$
     cross-checked to 12 digits on BOTH dual circles ($\alpha = \varphi$ and $\alpha = \varphi^2$), giving unconditional Wythoff persistence $P(B \to B) = 38.50727\%$ ($R_W(1) = +0.00503$).
   - **Universal `2/9` Asymptotic Beatty Persistence Law (`Theorem 3B`, `[P]`):** For *every* irrational $\alpha > 3$, $\Pr(T(x) \in \mathcal{B}(\alpha) \mid x \in \mathcal{B}(\alpha), a = 1) = \mathbf{1/3}$ **identically**, and as $\alpha \to \infty$ (density $1/\alpha \to 0^+$!), unconditional persistence does **not** vanish: it converges to the universal constant **$\mathbf{2/9 = 22.2222\%}$** (a $\frac{2}{9}\alpha \to \infty$ enhancement over Haar!).
   - Verified across **`2,000,000` real Syracuse steps** (`100,000` uncorrelated odd starts near $2^{48}$ with exact 128-bit fixed-point fractional parts): every single `(set, condition)` pair matches exact theory within $|z| \le 1.63$ (Upper Wythoff $B$: $z = -0.52$, $a=1$: $z = -0.25$, $a=2$: $z = +0.73$, $a=3$: $z = +0.00$; 1-step killed $S(\sqrt 5, (0, 0.18))$: **0** $a=1$ transitions in $2,000,000$ steps!).
   - **Gate-0 Controls & `404` Real Primitive `3x ± d` Cycles:** `3x - 1`'s `{5, 7}` is 100% inside Upper Wythoff $B$ (one of exactly `2/404` pure-$B$ cycles, alongside `3x + 229` `{47, 185, 49}`); `5x + 1`'s `{1, 3}` and `{17, 43, 27}` are 100% inside Lower Wythoff $A$ (`12/404` pure-$A$ cycles); and **`14/404`** real primitive `3x ± d` cycles ($d \neq +1$) lie 100% inside our `52.50%`-density `3x + 1`-killed set $E_7$, confirming genuine Gate-0 sensitivity to the exact `+1` shift $\theta$.

---

## 1. Pillar 1 — Torus Dynamics, Exact Barriers, and Certified Positive-Density Kills

### 1.1 Exact Torus Relation and Affine Coordinate Reduction `[P]`

Fix an irrational $\alpha > 1$ and set $\theta := 1/\alpha \in (0, 1)$. For any integer $x \in \mathbb{Z}$, define $u(x) := \{x\theta\} \in [0, 1) \cong \mathbb{T}$. Along any Syracuse transition $2^{a_t} x_{t+1} = 3 x_t + 1$ ($a_t \ge 1$), multiplying by $\theta$ and reducing modulo $1$ gives the exact circle relation
$$2^{a_t} u_{t+1} \;\equiv\; 3 u_t + \theta \pmod 1.$$
Passing to the shifted coordinate $w(x) := \{(x + 1)\theta\} = (u(x) + \theta) \bmod 1$ exposes a clean structural separation between $a = 1$ and $a \ge 2$:
$$2^{a_t} w_{t+1} \;\equiv\; 3 w_t + (2^{a_t} - 2)\theta \pmod 1.$$
- **For $a = 1$:** $2 w_{t+1} \equiv 3 w_t \pmod 1$ is **completely independent of $\theta$** and invariant under the reflection $w \mapsto 1 - w$. The fixed point $x = -1$ maps to $w(-1) = 0$ ($u(-1) = 1 - \theta$). If $u \in I = (L, L + \rho)$, then $w \in J = (\phi, \phi + \rho)$ where $\phi := (\theta + L) \bmod 1$ is the unique effective $a = 1$ phase.
- **For $a \ge 2$:** the inhomogeneous shift $(2^a - 2)\theta \bmod 1$ depends explicitly on $\theta$ (equivalently, shifting $L$ at fixed $\phi = \theta + L$ shifts the $a = 2$ phase by $-L$ and the $a = 3$ phase by $-5L$), making the full multi-step parameter space $(\theta, L, \rho)$ genuinely three-dimensional.

### 1.2 Theorem 1A (Exact 1-Step $a = 1$-Free Phase Diagram) `[P]`

**Statement.** *For an irrational $\alpha > 1$ and interval $I = (L, L + \rho) \subset \mathbb{T}$ with $\phi = (\theta + L) \bmod 1 \in [0, 1)$, the set $S(\alpha, I)$ admits zero $a = 1$ Syracuse transitions in $\mathbb{N}_+$ if and only if*
$$2\rho \;\le\; \phi \;\le\; 1 - 3\rho \qquad \text{(equivalently, } 2J \cap 3J = \emptyset \text{ in } \mathbb{T}\text{)}.$$
*In particular, the sharp 1-step ceiling is $\rho_{\max}^{(1)} = 1/5 = 20.0\%$ (attained in the limit $\phi = 2/5, \rho \to 1/5^-$). Whenever $2\rho \le \phi \le 1 - 3\rho$, every $S(\alpha, I)$-confined step satisfies $a_t \ge 2$, hence $x_{t+1} \le (3x_t + 1)/4 < x_t$ for all $x_t > 1$, excluding all nontrivial positive cycles and all divergent orbits unconditionally in 3 lines.*

**Proof.** In $w$-coordinates, $J = (\phi, \phi + \rho)$. An $a = 1$ transition exists between $w_0, w_1 \in J$ iff $2 w_1 \equiv 3 w_0 \pmod 1$, i.e. $2J \cap 3J \neq \emptyset$ in $\mathbb{T}$. Since $\rho < 1/3$, $2J = (2\phi, 2\phi + 2\rho)$ and $3J = (3\phi, 3\phi + 3\rho)$ are open arcs of lengths $2\rho$ and $3\rho$ whose left endpoints differ by $\phi \pmod 1$. They are disjoint in $\mathbb{T}$ iff $2\phi + 2\rho \le 3\phi$ and $3\phi + 3\rho \le 2\phi + 1$ (up to adding an integer multiple of $1$), i.e. $2\rho \le \phi \le 1 - 3\rho$. Feasibility requires $2\rho \le 1 - 3\rho \iff \rho \le 1/5$. Furthermore, $w(-1) = 0 \in \overline{J} \iff \phi \in [1-\rho, 1] \cup \{0\}$, so every $\phi \in (0, 1 - \rho)$ keeps the $-1$ fixed point strictly outside $\overline{I}$. $\square$

### 1.3 Theorem 1B (Sharp `1/3` Single-Interval Barrier & `1/2` Period-$\le 3$ Barrier) `[P]`

**Statement.** *Let $J = (a, b) \subset \mathbb{T}$ be any open interval.*
1. *(Sharp $1/3$ Barrier):* *If $|J| > 1/3$, then $J$ contains an **exact $a = 1$ periodic orbit** of $2 w_{t+1} \equiv 3 w_t \pmod 1$ strictly in its interior, and every sound circle-bin automaton $G_N$ covering $J$ has in-degree $\ge 1$ at every bin in its $a = 1$ subgraph, forcing $\mu^*(G_N) = 1.000$ for all $N \ge 1$. The constant $1/3$ is sharp: for every $\rho < 1/3$, $J = (1/3 - \rho, 1/3)$ has zero $a = 1$ periodic orbits (its $a = 1$ dynamics is a pure finite-depth DAG).*
2. *(Period-$\le 3$ Universal Obstruction for $|J| > 1/2$):* *If $|J| > 1/2$, then $J$ contains at least one of four explicit $a = 1$ periodic orbits of period $\le 3$: $\{0\}$, $\{2/5, 3/5\}$, $\{4/19, 6/19, 9/19\}$, or $\{10/19, 13/19, 15/19\}$. Moreover, every point $w \in J$ has $a = 1$ out-degree $\ge 1$ in $J$ (antipodal coverage $2J = \mathbb{T}$).*

**Proof of (1) (6-Line Banach Contraction Proof).** Since $|J| > 1/3$, choose $\delta > 0$ so small that the compact subinterval $K := [a + \delta, b - \delta] \subset J$ still satisfies $|K| > 1/3$. For any $w' \in K$, its three $a = 1$ preimages under $2w' \equiv 3w \pmod 1$ are $g_m(w') := (2w' + m)/3 \pmod 1$ ($m \in \{0, 1, 2\}$), which are spaced by exact distance $1/3$ on $\mathbb{T}$. Because $|K| > 1/3$, at least one $g_m(w')$ lies in $K$ (which already proves in-degree $\ge 1$ for every bin of every finite cover $G_N$, hence $\mu^*(G_N) = 1$). Starting from any $w_0 \in K$, construct an infinite backward orbit $w_0, w_{-1}, w_{-2}, \dots \in K$ with $w_{-(n+1)} = g_{m_n}(w_{-n})$. By compactness of $K$, there exist $0 \le s < t$ with $|w_{-t} - w_{-s}| < \delta/3$. Let $F := g_{m_{t-1}} \circ \dots \circ g_{m_s}$ ($k = t - s \ge 1$), an affine contraction of slope $(2/3)^k \le 2/3$. Its unique fixed point $w_*$ satisfies
$$|w_* - w_{-s}| = \frac{|F(w_{-s}) - w_{-s}|}{1 - (2/3)^k} < \frac{\delta/3}{1 - 2/3} = \delta.$$
By contraction, every point $w_*^{(r)} := (g_{m_{s+r-1}} \circ \dots \circ g_{m_s})(w_*)$ ($0 \le r < k$) obeys $|w_*^{(r)} - w_{-(s+r)}| \le (2/3)^r |w_* - w_{-s}| < \delta$, hence lies strictly inside $(a, b) = J$. Reversing time yields an exact period-$k$ $a = 1$ cycle strictly inside $J$. For sharpness: on $J = (1/3 - \rho, 1/3)$ ($\rho < 1/3$), every $w \in J$ has $3w \in (0, 1)$, so its two $a = 1$ images are $\frac{3}{2}w > w$ (strictly increasing, exiting at $2/9$) and $\frac{3}{2}w + \frac{1}{2} \in (1/2, 1)$ (disjoint from $J$), forming a finite-depth DAG. $\square$

**Proof of (2).** If $0 \notin J$, then $J = (a, b) \subset (0, 1)$ with $b - a > 1/2$, so $a < 1/2 < b$. Three exhaustive cases: (i) $a < 4/19$: since $b > 1/2 > 9/19$, $[4/19, 9/19] \subset J$, containing $\{4/19, 6/19, 9/19\}$; (ii) $4/19 \le a < 2/5$: then $b > 4/19 + 1/2 = 27/38 > 3/5$, so $[2/5, 3/5] \subset J$; (iii) $2/5 \le a < 1/2$: then $a < 10/19$ and $b > 9/10 > 15/19$, so $[10/19, 15/19] \subset J$, containing $\{10/19, 13/19, 15/19\}$. $\square$

### 1.4 Theorem 1C (Sound Exact Integer Circle-Bin Automaton & Certified Kills Up to `53.33%`) `[P]` + `[C]`

**Soundness Formulation (`[P]`).** Cover $E \subset \mathbb{T}$ by $K$ closed rational bins $B_i = [A_i/Q, B_i/Q]$ ($i = 0, \dots, K-1$) and enclose $\theta \in [T_{\text{lo}}/Q, T_{\text{hi}}/Q]$ over a common integer denominator $Q \in \mathbb{Z}_{>0}$. Fix $a_{\max} \ge 6$. For each pair $(i, j)$ and each $a \in \{1, \dots, a_{\max}\}$, there exist $u_t \in B_i$, $u_{t+1} \in B_j$, $\theta \in [T_{\text{lo}}/Q, T_{\text{hi}}/Q]$, and $m \in \mathbb{Z}$ solving $2^a u_{t+1} - 3 u_t - \theta = m$ **if and only if** the exact integer inequality
$$\left\lceil \frac{2^a A_j - 3 B_i - T_{\text{hi}}}{Q} \right\rceil \;\le\; \left\lfloor \frac{2^a B_j - 3 A_i - T_{\text{lo}}}{Q} \right\rfloor$$
holds. Define the complete weighted digraph $G_E$ with edge weight $w(i, j) := \min(\{a \in \{1, \dots, a_{\max}\} : \text{feasible}\} \cup \{a_{\max} + 1\})$. Because every real transition with $a_t > a_{\max}$ satisfies $a_t \ge a_{\max} + 1 \ge w(i, j)$, $G_E$ is **100% sound for unbounded $a_t \ge 1$**. Whenever an integer potential $\Phi : \{0, \dots, K-1\} \to \mathbb{Z}$ satisfies
$$\Phi(i) + q \cdot w(i, j) - p \;\ge\; \Phi(j) \qquad \forall\, 0 \le i, j < K$$
with $p/q > \log_2 3 = 1.5849625\dots$:
1. Every $S(\alpha, E)$-confined trajectory obeys $\sum_{t=0}^{T-1} a_t \ge \frac{p}{q} T - \frac{\operatorname{span}(\Phi)}{q}$, forcing **zero divergent orbits** (choosing $X_0$ with $\log_2(3 + 1/X_0) < p/q$ makes $\log_2 x_t \to -\infty$ if $x_t \ge X_0$ eventually).
2. Every nontrivial positive cycle $(x_0, \dots, x_{K-1})$ in $S(\alpha, E)$ satisfies $x_{\min} \le \bigl(2^{p/q} - 3\bigr)^{-1}$. When $p/q > \log_2(10/3) = 1.736966$, we get $x_{\min} < 3$ (**zero finite search**); otherwise direct check of odd $3 \le x \le \lfloor (2^{p/q} - 3)^{-1} \rfloor$ closes all cycles unconditionally.

**Certified Single-Interval Atlas (`[C]`, C11 exact `__int128` + independent Python `Fraction` verification):**

| Configuration | Density $\rho$ | Parameter Box ($\theta \in [\theta_{\text{lo}}, \theta_{\text{hi}}]$, $L$) | Bins $N$ | Exact $\mu^*(G_N)$ | Cert $p/q$ | Pot. Span | $x_{\min}$ Cap | Verdict |
|---|---:|---|---:|---:|---:|---:|---:|---|
| 1-step $S(\sqrt{5}, (0, 0.18))$ | `18.00%` | $[0.4472, 0.4473]$, $L = 0$ | 80 | `14/5 = 2.80000` | `2/1` | 0 | 0.3 | **KILLED (ZERO SEARCH)** |
| Single $\rho = 0.20$ | `20.00%` | $[0.3400, 0.3401]$, $L = 0$ | 100 | `5/2 = 2.50000` | `5/2` | 3 | 0.4 | **KILLED (ZERO SEARCH)** |
| Single $\rho = 0.25$ | `25.00%` | $[0.1300, 0.1301]$, $L = 0$ | 100 | `2/1 = 2.00000` | `2/1` | 2 | 1.0 | **KILLED (ZERO SEARCH)** |
| Single $\rho = 0.30$ | `30.00%` | $[0.0900, 0.0901]$, $L = 0$ | 120 | `23/13 = 1.76923` | `7/4` | 10 | 2.4 | **KILLED (ZERO SEARCH)** |
| Single $\rho = 0.32$ | `32.00%` | $[0.0135, 0.0136]$, $L = 0$ | 180 | `37/23 = 1.60870` | `8/5` | 24 | 20.1 | **KILLED** |
| Single $\rho = 0.324$ | `32.40%` | $[0.0090, 0.0091]$, $L = 0$ | 220 | `8/5 = 1.60000` | `159/100` | 531 | 31.8 | **KILLED** |
| **Single Record $\rho = 0.327$** | **`32.70%`** | $[0.00500, 0.00501]$, $L = 0.00130$ | 250 | **`35/22 = 1.59091`** | `159/100` | 611 | 80.7 | **KILLED (`0.63%` from $1/3$!)** |
| Barrier Check $\rho = 0.334$ | `33.40%` | $[0.0050, 0.0051]$, $L = 0$ | 120 | `1/1 = 1.00000` | `1/1` | 0 | — | Barrier (`> 1/3`, Thm 1B) |
| Barrier Check $\rho = 0.500$ | `50.00%` | $[0.4472, 0.4473]$, $L = 0$ | 100 | `1/1 = 1.00000` | `1/1` | 0 | — | Barrier (`= 1/2`, Thm 1B) |

*Why single-interval kills push all the way to `32.70%` using tiny $\theta$:* On $J = (\phi, \phi + \rho) \subset (0, 1/3)$, the sole obstruction as $\rho \to 1/3^-$ is $a = 2$ reinjection into the bottom of $J$, which is blocked whenever $3(\phi + \rho) + 2\theta \le 1 + 4\phi \iff 2\theta \le 1 - 3\rho + \phi$. Decoupling $\theta$ from $\phi$ via $L = \phi - \theta > 0$ allows tiny $\theta = 0.005$ while keeping $\phi = 0.0063$, blocking $a = 2$ reinjection all the way to $\rho = 32.70\%$.

**Certified Multi-Interval Kills — Shattering Both `1/3` and `1/2` (`[C]`, all valid for EVERY irrational $\alpha$ with $1/\alpha \in [0.4472, 0.4473]$, including $\alpha = \sqrt{5}$; independently verified in Python `fractions.Fraction` with `0` empirical soundness violations across 40,000 real odd integers):**

| Set $E \subset \mathbb{T}$ | Resolution $M$ | Circ. Intervals | Exact Density | Exact $\mu^*(G_E)$ | Cert $p/q$ | Pot. Span | $x_{\min}$ Cap | Verdict |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| $E_2$ | 48 | 2 | `22/48` (**`45.83%`**) | `5/3 = 1.66667` | `5/3` | 11 | 5.7 | **KILLED** (shatters `1/3` with 2 ints!) |
| **$E_{13}^{\text{zero}}$** | 120 | 13 | `60/120` (**`50.00%`**) | **`7/4 = 1.75000`** | `7/4` | 13 | **2.8** | **KILLED (ZERO SEARCH at `50%`!)** |
| $E_7$ | 80 | 7 | `42/80` (**`52.50%`**) | `8/5 = 1.60000` | `8/5` | 14 | 31.8 | **KILLED (> HALF of $\mathbb{N}_+$!)** |
| **$E_9$ (Record)** | 120 | 9 | **`64/120 = 8/15` (`53.33%`)** | **`8/5 = 1.60000`** | `8/5` | 15 | 31.8 | **KILLED (`53.33%` positive density!)** |

Explicit exact bin definitions (each bin $[b/M, (b+1)/M]$ closed):
- $E_2$ ($M = 48$): $[9, 24) \cup [41, 48)$.
- $E_{13}^{\text{zero}}$ ($M = 120$): $[3,4) \cup [5,8) \cup [21,35) \cup [40,48) \cup [50,53) \cup [54,58) \cup [61,62) \cup [63,64) \cup [73,75) \cup [80,88) \cup [101,104) \cup [105,107) \cup [108,118)$.
- $E_7$ ($M = 80$): $[77, 80) \cup [0, 2)$ (one circular arc) $\cup [5,13) \cup [19,27) \cup [33,42) \cup [47,48) \cup [50,54) \cup [59,66)$.
- $E_9$ ($M = 120$): $[116, 120) \cup [0, 3)$ (one circular arc) $\cup [4,5) \cup [6,20) \cup [30,35) \cup [36,42) \cup [51,63) \cup [69,71) \cup [75,82) \cup [90,100)$.

Direct verification confirms all 500 odd integers $3 \le x \le 1001$ reach $1$ under $T$, closing every finite cap ($x_{\min} \le 80$) with zero external dependencies.

---

## 2. Pillar 2 — Classical Beatty Sequences $\mathcal{B}(\alpha)$ & Wythoff Partitions $(\mathcal{B}(\varphi), \mathcal{B}(\varphi^2))$

For any irrational $\alpha > 1$ ($\theta = 1/\alpha$), an integer $x \in \mathbb{N}_+$ belongs to the classical unshifted Beatty sequence $\mathcal{B}(\alpha) = \{\lfloor \alpha n \rfloor : n \in \mathbb{N}_+\}$ iff $u(x) = \{x\theta\} \in I_\alpha := (1 - \theta, 1)$, equivalently $t(x) := 1 - \{x\theta\} \in (0, \theta)$ strictly. The $-1$ fixed point $u(-1) = 1 - \theta$ ($t = \theta$) sits directly on the open boundary of $I_\alpha$: no positive integer ever achieves $t(x) = \theta$, yet any closed-interval bin cover $[1 - \theta, 1]$ contains the $a = 1$ self-loop at $1 - \theta$, forcing $\mu^*(\overline{I_\alpha}) = 1.000$ identically.

### 2.1 Theorem 2A (Uncountable Cantor Family of Unconditionally Killed Untrimmed Classical Beatty Sequences $\mathcal{B}(\alpha)$) `[P]` + `[C]`

**Statement.** *Let $\mathcal{C} \subset [1/3, 6/7]$ be the uncountable Cantor set of irrational numbers $\gamma$ whose binary expansion is an aperiodic concatenation of the prefix-free blocks `01` and `011` (exact Hausdorff dimension $s = -\log_2 x_0 \approx 0.405685$, where $x_0^2 + x_0^3 = 1$). For every $\gamma \in \mathcal{C}$, let $\theta := 2^{-6}\gamma \in [1/192, 3/224]$ and $\alpha := 1/\theta = 64/\gamma \in (224/3, 192)$. Then the classical untrimmed Beatty sequence $\mathcal{B}(\alpha) = \{\lfloor \alpha n \rfloor : n \in \mathbb{N}_+\}$ (strictly positive natural density $1/\alpha \in (0.52\%, 1.34\%)$, 100% equidistributed modulo every $m \ge 1$) contains **zero cycles** and **zero divergent orbits** under the unrestricted Syracuse map $T$ — indeed, every trajectory exits $\mathcal{B}(\alpha)$ in finitely many steps!*

**Complete Elementary Proof (Zero Computation, Zero Baker/Rhin/Barina).**
1. *Uniform dyadic Diophantine separation:* In any sequence in `{01, 011}^\infty`, every `0` is followed by `1` (no `00`) and at most two `1`s occur consecutively (no `111`). Hence every binary tail $\{2^k \gamma\}$ ($k \ge 0$) is bounded below by $0.\overline{01}_2 = 1/3$ and above by $0.\overline{110}_2 = 6/7$. Thus $\|2^k \gamma\| \ge 1/7$ for all $k \ge 0$, so $\|2^a \theta\| \ge 1/7$ for all $a \ge 6$.
2. *Exact coordinate transition:* Setting $t_k := 1 - \{x_k \theta\} \in (0, \theta)$ and $\varepsilon_k := \theta - t_k \in (0, \theta)$ strictly, any $\mathcal{B}(\alpha)$-confined step $2^a x_{k+1} = 3x_k + 1$ obeys $2^a t_{k+1} - 3 t_k + \theta = m \in \mathbb{Z}$, with $m \in (-2\theta, (2^a + 1)\theta)$. Since $\theta \le 3/224 < 1/74$, for all $1 \le a \le 5$ we have $(2^a + 1)\theta \le 33 \cdot 3/224 < 1/2$, forcing $m = 0$ uniquely.
3. *Repelling $a = 1$ runs:* For $a = 1$ ($m = 0$), $\varepsilon_{k+1} = \frac{3}{2}\varepsilon_k$ grows monotonically until exiting ($\varepsilon_k \ge \theta$, i.e. $t_k \le 0$). Since $\varepsilon_0 > 0$ strictly for every $x_0 \in \mathbb{N}_+$, no orbit can stay in $a = 1$ forever (in particular, no pure-$a = 1$ cycle exists).
4. *Block decomposition:* Decompose any infinite or cyclic $\mathcal{B}(\alpha)$-confined trajectory (after its finite initial $a = 1$ prefix) into maximal blocks consisting of one step with $a \ge 2$ followed by $r \ge 0$ consecutive $a = 1$ steps. Along any $a = 1$ run of length $r$ starting at $x_0 \in \mathcal{B}(\alpha)$ (note $x_0 \ge \lfloor \alpha \rfloor \ge 74$), $x_{k} \ge (3/2)^k x_0$, so the total $+1/(3x_k)$ perturbation is uniformly bounded **independent of $r$**:
   $$\sum_{k=0}^{r} \log_2\left(1 + \frac{1}{3 x_k}\right) < \frac{1}{3 x_0 \ln 2} \sum_{k=0}^{\infty} \left(\frac{2}{3}\right)^k = \frac{1}{x_0 \ln 2} \le \frac{1}{74 \ln 2} = 0.01950 \text{ bits}.$$
5. *Block Type I ($a \ge 2$, $m \ge 1$, hence $a \ge 6$):* Rewriting $2^a t_1 - 3 t_0 + \theta = m$ via $t_1 = \theta - \varepsilon_1$ gives $2^a \varepsilon_1 = (2^a \theta - m) + (\theta - 3 t_0) > 0$. Since $|\theta - 3t_0| < 2\theta < 1/7 \le |2^a \theta - m|$, we cannot have $2^a \theta - m \le -1/7$ (which would force $2^a \varepsilon_1 < 0$); hence $2^a \theta - m \ge 1/7$, giving $2^a \varepsilon_1 \ge \frac{1}{7} - 2\theta \ge \frac{26}{224} =: \delta_0$. To survive $r$ subsequent $a = 1$ steps requires $(3/2)^r (\delta_0 / 2^a) < \theta$, i.e.
   $$3^{1+r} < \frac{3\theta}{\delta_0} \cdot 2^{a+r} \le \frac{9}{26} \cdot 2^{a+r} \implies (a + r) - (1 + r)\log_2 3 > \log_2(26/9) = +1.5305 \text{ bits}.$$
   Subtracting the $+1/(3x)$ bound ($0.0195$ bits) yields a net drop in $\log_2 x_t$ of at least **$+1.5110$ bits** per Block Type I, uniformly for all $r \ge 0$!
6. *Block Type II ($a \ge 2$, $m = 0$):* Here $t_1 = (3 t_0 - \theta)/2^a < 2\theta / 2^a$.
   - If $a \ge 3$: $t_1 < \theta/4 < \theta/3$, so $r = 0$ and the block drops $\log_2 x_t$ by at least $3 - \log_2(3 + 1/74) > +1.408$ bits.
   - If $a = 2, r = 0$: drops $\log_2 x_t$ by at least $2 - \log_2(3 + 1/74) > +0.408$ bits.
   - If $a = 2, r = 1$: the 2-step exponent deficit is at most $3 - 2\log_2(3 + 1/74) > -0.183$ bits, AND after the $a = 1$ step we have $t_2 = (3 t_1 - \theta)/2 < \theta/4 < \theta/3$. Since $3 t_2 - \theta < 0$, **no $m = 0$ step is possible from $t_2$** — the immediately following block **must** be Block Type I, paying $+1.511$ bits for a net pair drop of at least **$+1.328$ bits**!
7. *Conclusion:* Every block (or `(a=2, r=1)` + Type-I pair) strictly decreases $\log_2 x_t$ by at least $+0.408$ bits. Hence no cycle can exist (total change around a cycle is $0$) and no infinite trajectory can stay in $\mathcal{B}(\alpha)$ (since $x_t \ge 74$ prevents $\log_2 x_t \to -\infty$). $\square$

**Computational Verification of Theorem 2A (`[C]`):** On three explicit Cantor irrationals constructed by feeding the Fibonacci, Thue-Morse, and period-doubling aperiodic words into `{01, 011}` (all verified to satisfy $\{2^k \gamma\} \in [1/3, 6/7]$ for $0 \le k \le 40$):
- `Fibonacci-{01,011}` ($\gamma = 0.4196068857$, $\alpha = 152.523712$, density $0.6556\%$): `199,999` odd starts in $\mathcal{B}(\alpha)$ — **100% exit**, `max_run = 7` (at $x_0 = 28815999$).
- `ThueMorse-{01,011}` ($\gamma = 0.3568529294$, $\alpha = 179.345592$, density $0.5576\%$): `199,996` odd starts — **100% exit**, `max_run = 6` (at $x_0 = 18100991$).
- `PeriodDbl-{01,011}` ($\gamma = 0.3542086682$, $\alpha = 180.684455$, density $0.5535\%$): `199,998` odd starts — **100% exit**, `max_run = 7` (at $x_0 = 19935999$).

### 2.2 Famous Irrationals Atlas, Upper Wythoff Interior Obstruction, and Trimmed Kills `[P]` + `[C]`

For famous irrationals whose binary expansions are normal/dense (e.g. $\varphi, \varphi^2, \sqrt 2, \sqrt 3, \sqrt 5, e, \pi$), two distinct obstructions govern untrimmed $\mathcal{B}(\alpha)$:
- **Interior $a = 1$ periodic orbits when $\alpha < 3$ ($\theta > 1/3$):** By Theorem 1B, every $\mathcal{B}(\alpha)$ with $\alpha < 3$ strictly contains interior $a = 1$ cycles completely disjoint from the boundary $u(-1) = 1 - \theta$. Explicitly, **Upper Wythoff $B = \mathcal{B}(\varphi^2)$** ($\theta = \varphi^{-2} = 0.381966 > 1/3$, $J_B = (0, 0.381966)$) strictly contains the period-6 $a = 1$ orbit $A_6 = [32/665, 243/665] = [0.04812, 0.36541]$, and **Lower Wythoff $A = \mathcal{B}(\varphi)$** ($\theta = 0.618034 > 1/2$) contains $\{2/5, 3/5\}$ and $\{4/19, 6/19, 9/19\}$.
- **Left-trimmed Beatty kills $\mathcal{B}_\varepsilon(\alpha) := \{x \in \mathbb{N}_+ : \{x/\alpha\} \in [1 - \theta + \varepsilon, 1]\}$ (`[C]`, exact integer Karp $\mu^* \ge 159/100 > \log_2 3$ at $N = 120$):**

| Irrational $\alpha$ | $\alpha$ | Density $\theta = 1/\alpha$ | Closed $\mu^*$ | Critical Trim $\varepsilon_*(\alpha)$ | Killed Density $\theta - \varepsilon_*$ | Fraction of $\mathcal{B}(\alpha)$ Killed |
|---|---:|---:|---:|---:|---:|---:|
| $\varphi$ (Lower Wythoff $A$) | `1.61803` | `61.8034%` | `1.0000` | `0.403687` | `21.4347%` | `34.68%` |
| $\sqrt{2}$ | `1.41421` | `70.7107%` | `1.0000` | `0.452417` | `25.4690%` | `36.02%` |
| $\sqrt{3}$ | `1.73205` | `57.7350%` | `1.0000` | `0.366025` | `21.1325%` | `36.60%` |
| $\sqrt{5}$ | `2.23607` | `44.7214%` | `1.0000` | `0.256910` | `19.0304%` | `42.55%` |
| $\varphi^2$ (Upper Wythoff $B$) | `2.61803` | `38.1966%` | `1.0000` | `0.166373` | `21.5593%` | `56.44%` |
| $e$ | `2.71828` | `36.7879%` | `1.0000` | `0.163502` | `20.4377%` | `55.56%` |
| $\pi$ | `3.14159` | `31.8310%` | `1.0000` | `0.137281` | `18.1029%` | `56.87%` |
| $\sqrt{10}$ | `3.16228` | `31.6228%` | `1.0000` | `0.138904` | `17.7324%` | `56.07%` |
| $\varphi^3$ | `4.23607` | `23.6068%` | `1.0000` | `0.045085` | `19.0983%` | `80.90%` |
| $2\pi$ | `6.28319` | `15.9155%` | `1.0000` | `0.040726` | `11.8429%` | `74.41%` |
| $3e$ | `8.15485` | `12.2626%` | `1.0000` | `0.012735` | `10.9891%` | `89.61%` |
| $10\varphi$ | `16.18034` | `6.1803%` | `1.0000` | `0.003166` | `5.8637%` | **`94.88%`** |

---

## 3. Pillar 3 — Exact Circle-Autocorrelation Laws, Wythoff Switching, Haar Transfer Operator, and `404` Real Cycles

### 3.1 Theorem 3A (Exact Closed-Form Lag-1 Circle Persistence Formula) `[P]`

**Statement.** *For any irrational $\alpha > 1$ ($\theta = 1/\alpha$), any interval $I = (L, L + \rho) \subset \mathbb{T}$, and every $a \ge 1$, the asymptotic joint probability along odd integers $x$ with $v_2(3x + 1) = a$ equals*
$$\Pr\bigl(u(x) \in I,\; u(T(x)) \in I \;\big|\; v_2(3x+1) = a\bigr) = \rho^2 + \frac{1}{6 \cdot 2^a}\Bigl[B_2\bigl(\{\psi_a + \delta_a^-\}\bigr) + B_2\bigl(\{\psi_a - \delta_a^-\}\bigr) - B_2\bigl(\{\psi_a + \delta_a^+\}\bigr) - B_2\bigl(\{\psi_a - \delta_a^+\}\bigr)\Bigr],$$
*where $B_2(t) := t^2 - t + \frac{1}{6}$, $\psi_a := \theta + (3 - 2^a)(L + \rho/2)$, $\delta_a^- := \frac{3 - 2^a}{2}\rho$, and $\delta_a^+ := \frac{3 + 2^a}{2}\rho$. Summing with geometric weights $2^{-a}$ gives the exact unconditional lag-1 joint probability $P_{II} = \sum_{a=1}^\infty 2^{-a} \Pr(u_0 \in I, u_1 \in I \mid a)$ (with $a$-th covariance term $O(4^{-a})$).*

**Proof.** Fix $a \ge 1$. The condition $v_2(3x + 1) = a$ selects a unique odd residue class $x = 2^{a+1} m + r_a$ ($m \in \mathbb{N}$), for which $T(x) = 6m + (3r_a + 1)/2^a$. Setting $\tilde{s} := \{2m\theta + r_a\theta/2^a\} \in \mathbb{T}$, Weyl's Equidistribution Theorem (`[R: Weyl 1916]`) implies $\tilde{s}$ is uniformly distributed on $\mathbb{T}$ as $m \to \infty$, while $u(x) \equiv 2^a \tilde{s} \pmod 1$ and $u(T(x)) \equiv 3\tilde{s} + \theta/2^a \pmod 1$ (notice $r_a$ cancels identically!). Expanding $\mathbf{1}_I(u) = \sum_{k \in \mathbb{Z}} \hat{c}_k e^{2\pi i k u}$ and integrating over $\tilde{s} \in \mathbb{T}$ retains only $k \cdot 2^a + \ell \cdot 3 = 0$; since $\gcd(2^a, 3) = 1$, $(k, \ell) = (-3n, 2^a n)$ ($n \in \mathbb{Z}$), yielding
$$\Pr(u_0 \in I, u_1 \in I \mid a) = \rho^2 + 2 \sum_{n=1}^\infty \frac{\sin(3\pi n\rho)\sin(2^a \pi n\rho)}{3 \cdot 2^a \pi^2 n^2} \cos(2\pi n \psi_a).$$
Applying $4\sin A \sin B \cos C = \cos(A - B + C) + \cos(A - B - C) - \cos(A + B + C) - \cos(A + B - C)$ together with the classical Bernoulli Fourier identity $\frac{1}{\pi^2}\sum_{n=1}^\infty \frac{\cos(2\pi n x)}{n^2} = B_2(\{x\})$ yields the exact finite closed form. $\square$

**Corollary (Exact $\mathbb{Q}(\sqrt{5})$ Wythoff $a = 1$ Formula `[P]`):** For Upper Wythoff $B = \mathcal{B}(\varphi^2)$ ($\theta = \varphi^{-1}, L = 0, \rho = \varphi^{-2} = 1 - \theta$), the four arguments at $a = 1$ simplify via $\{1 - 3\varphi^{-2}\} = 1 - \varphi^{-4}$ to give
$$\Pr(x \in B, T(x) \in B \mid a = 1) = \frac{13 - 5\sqrt{5}}{12}, \qquad \Pr(T(x) \in B \mid x \in B, a = 1) = \frac{7 - \sqrt{5}}{12} = 0.396994335208\dots,$$
verified identically to 12 decimal places on both dual circle representations ($\alpha = \varphi$ and $\alpha = \varphi^2$)! Even though Upper Wythoff $B$ is 100% equidistributed modulo every integer $m \ge 1$, it exhibits a **provably nonzero $+1.5028\%$ positive persistence excess on $a = 1$ steps** (and $-1.6802\%$ deficit on $a = 2$ steps, yielding net unconditional persistence $P(B \to B) = 38.50727\%$ vs Haar $38.19660\%$, $R_W(1) = +0.005027$).

### 3.2 Theorem 3B (Universal `2/9` Asymptotic Beatty Persistence Law) `[P]` + `[C]`

**Statement.** *For every irrational $\alpha > 3$, $\Pr(T(x) \in \mathcal{B}(\alpha) \mid x \in \mathcal{B}(\alpha),\, a = 1) = \mathbf{1/3}$ identically. Furthermore, as $\alpha \to \infty$ (density $1/\alpha \to 0^+$), the unconditional lag-1 persistence of $\mathcal{B}(\alpha)$ does **not** vanish — it converges to the universal constant $\mathbf{2/9 = 22.2222\%}$:*
$$\lim_{\alpha \to \infty} \Pr\bigl(T(x) \in \mathcal{B}(\alpha) \;\big|\; x \in \mathcal{B}(\alpha)\bigr) = \frac{2}{9}, \qquad \frac{\Pr(T(x) \in \mathcal{B}(\alpha) \mid x \in \mathcal{B}(\alpha))}{d(\mathcal{B}(\alpha))} \sim \frac{2}{9}\alpha \to \infty.$$

**Proof (4 Lines).** Write $x = \lfloor \alpha n \rfloor = \alpha n - \delta$ with $\delta \in (0, 1)$ uniform by Weyl. Then $T(x) = \alpha \frac{3n}{2^a} - \frac{3\delta - 1}{2^a}$. Whenever $\delta \in (1/3, 1)$ (probability $2/3$) and $2^a \mid n$ (probability $2^{-a}$, asymptotically independent of $v_2(3x + 1) = a$ and $\delta$ by joint Weyl equidistribution), $m := 3n / 2^a \in \mathbb{N}_+$ and $0 < \frac{3\delta - 1}{2^a} < 1$, forcing $T(x) = \lfloor \alpha m \rfloor \in \mathcal{B}(\alpha)$! For $a = 1$ and $\alpha > 3$, this is the unique surviving branch, giving exact probability $\frac{1}{2} \cdot \frac{2}{3} = 1/3$. Summing over $a \ge 1$ with weights $2^{-a}$ (while non-$m=0$ wrap-around terms contribute $O(1/\alpha)$) yields $\sum_{a=1}^\infty 2^{-a} \cdot \frac{2}{3} 2^{-a} = \frac{2}{3} \cdot \frac{1}{3} = \frac{2}{9}$. $\square$

Verified numerically by the exact $B_2$ formula: at $\alpha = \pi, 10\varphi, 100\varphi, 1000\varphi$, $P(B \to B \mid a=1) = 33.333333\%$ identically, and unconditional $P(B \to B)$ converges monotonically $32.706\% \to 22.612\% \to 22.226\% \to 22.22227\%$ (an enhancement factor of **`359.6x`** over Haar at $\alpha = 1000\varphi$!).

### 3.3 Empirical Verification on `2,000,000` Real Syracuse Steps, `6` Canonical Glides, Haar Transfer Operator, and `404` Real Cycles `[C]`

**`100,000` uncorrelated odd starts near $x_0 \sim 2^{48}$ (`2,000,000` real Syracuse steps, exact 128-bit fixed-point fractional parts):**

| Set $S$ | Haar $\rho$ | Exact Analytic $P(S \mid S)$ | Empirical $P(S \mid S)$ | $z$-score | Exact $P(S \mid S, a=1)$ | Empirical $a=1$ | $z_{a=1}$ | Exact $R(1)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Upper Wythoff $B = \mathcal{B}(\varphi^2)$ | `38.197%` | `38.50727%` | `38.47832%` | `-0.52` | `39.69943%` | `39.67958%` | `-0.25` | `+0.00503` |
| Lower Wythoff $A = \mathcal{B}(\varphi)$ | `61.803%` | `61.99540%` | `61.96175%` | `-0.77` | `62.73220%` | `62.73937%` | `+0.12` | `+0.00503` |
| $\mathcal{B}(\sqrt{2})$ | `70.711%` | `71.63893%` | `71.67387%` | `+0.92` | `72.38576%` | `72.47267%` | `+1.63` | `+0.03169` |
| $\mathcal{B}(\pi)$ | `31.831%` | `32.70602%` | `32.68257%` | `-0.40` | `33.33333%` | `33.25615%` | `-0.92` | `+0.01284` |
| $S(\sqrt{5}, (0, 0.18))$ [1-step killed] | `18.000%` | `6.91154%` | `6.91687%` | `+0.13` | **`0.00000%`** | **`0.00000%`** | `+0.00` | **`-0.13523`** |

Conditional Wythoff $B$ persistence at higher $a$: $a = 2$ analytic `36.51638%` vs empirical `36.59642%` ($z = +0.73$); $a = 3$ analytic `38.10791%` vs empirical `38.10855%` ($z = +0.00$). Multi-lag Wythoff $B$ autocorrelation $R_W(1..6)$: `+0.00456`, `+0.00579` (lag-2 slightly exceeds lag-1 because the $a=1$ excess and $a=2$ deficit partially cancel at lag 1), `+0.00107`, `+0.00016`, `+0.00062`, `-0.00085`.

**Exact Haar-Markov Circle Transfer Operator Top Eigenvalue $\lambda_1(P_E)$ (`[C]`, Ulam discretization $N = 80..120$, 8-point quadrature per bin):**
- Positive-persistence unshifted Beatty sets exceed the i.i.d. baseline $\rho$: Lower Wythoff $A$ ($\lambda_1/\rho = 1.0086$), Upper Wythoff $B$ ($\lambda_1/\rho = 1.0215$), $\mathcal{B}(\pi)$ ($\lambda_1/\rho = 1.0283$).
- Killed sets exhibit massive spectral survival suppression: $S(\sqrt{5}, (0, 0.18))$ has $\lambda_1 = 0.05314$ ($\lambda_1/\rho = \mathbf{0.2952}$, `70.5%` suppression!); $E_7$ (`52.50%`) has $\lambda_1 = 0.30867$ ($\lambda_1/\rho = \mathbf{0.5879}$); $E_9$ (`53.33%`) has $\lambda_1 = 0.30322$ ($\lambda_1/\rho = \mathbf{0.5685}$).

**Six Canonical `3x + 1` Glides (`27` .. `63728127`, `[C]`):**
- Occupancy matches Haar density tightly across all 6 glides (e.g. $x_0 = 63728127$, `357` steps: `67.51%` in $A$, `32.49%` in $B$, max consecutive $A$-run `13`, $B$-run `6`; `52.38%` in $E_7$, max consecutive $E_7$-run just **`4`** — confirming rapid exit from $E_7$ on real glides!).

**Complete Census of All `404` Real Primitive `3x ± d` Cycles (`|d| <= 299`, `gcd(d, 6) = 1`, `x_min <= 200000`, `K >= 2`, `5943` odd cycle nodes) + Gate-0 Controls (`[C]`):**
- Aggregate cycle node occupancy: `62.22%` in $A$ (`3698`), `37.78%` in $B$ (`2245`), closely tracking Haar (`61.80% / 38.20%`).
- Purely contained cycles out of `404`: Lower Wythoff $A$: **`12/404`**; Upper Wythoff $B$: **`2/404`** (exact list: **`3x - 1` `{5, 7}`** and **`3x + 229` `{47, 185, 49}`**); $\mathcal{B}(\sqrt 2)$: `42/404`; $\mathcal{B}(\sqrt 3)$: `13/404`; $\mathcal{B}(\sqrt 5)$: `2/404`; $\mathcal{B}(e)$: `4/404`; $\mathcal{B}(\pi)$: `2/404`.
- **Gate-0 Controls:** `3x - 1` `{5, 7}` is pure $B$; `5x + 1` `{1, 3}` and `{17, 43, 27}` are pure $A$; `5x + 1` `{13, 33, 83}` and `3x + 5` `{19, 31, 49}`, `{23, 37, 29}` are mixed.
- **Gate-0 Sign/Shift Sensitivity on $E_7$:** Exactly **`14/404`** real primitive `3x ± d` cycles ($d \neq +1$) lie **100% inside $E_7$** (`52.50%`), even though $E_7$ is unconditionally proved to contain zero nontrivial `3x + 1` cycles! This confirms our exact circle-automaton kills are genuinely locked to the exact `+1` shift $\theta$ rather than any coarse growth artifact.

---

## 4. Pillar 4 — Honest Global Barrier & What Survived vs. What Was Killed

### 4.1 Theorem 4A (Measurable 1-Step `50%` Ceiling & Honest Confinement Barrier) `[P]` + `[H]`

1. **1-Step Measurable Ceiling (`[P]`, 2 Lines):** For *every* measurable $E \subset \mathbb{T}$ with $\mu(E) > 1/2$, since $T_m(x) = mx \bmod 1$ preserves Lebesgue measure, $\mu(mE) = \mu(T_m^{-1}(mE)) \ge \mu(E)$ for $m \in \{2, 3\}$, hence $\mu(2E \cap 3E) \ge \mu(2E) + \mu(3E) - 1 \ge 2\mu(E) - 1 > 0$. Thus no subset of measure $> 1/2$ can be 1-step $a = 1$-free (making multi-step Karp cancellation essential for our `52.50%` and `53.33%` kills!).
2. **Honest Global Confinement Barrier (`[H]`):** Even though $E_9$ annihilates all nontrivial cycles and all divergent orbits confined to a **strictly $> 50\%$ (`53.33%`), 100%-modularly-equidistributed subset of $\mathbb{N}_+$**, a general Collatz orbit need not stay confined to $S(\alpha, E_9)$: the moment a trajectory exits $S(\alpha, E_9)$ for even a single step (which happens within $\le 5$ steps on all 6 canonical glides, consistent with $\lambda_1(P_{E_9}) = 0.3032$), the invariant-set Karp potential resets. Moreover, by Weyl equidistribution, covering $\mathbb{N}_+$ by two complementary killed sets $E$ and $\mathbb{T} \setminus E$ still does not block orbits that *switch* between $E$ and $\mathbb{T} \setminus E$ (precisely as real `3x + 1` orbits switch between $E_9$ and $\mathbb{T} \setminus E_9$ on nearly every step!).

### 4.2 Brutally Honest Verdict: What Survived vs. What Was Killed

| Direction / Claim | Status | Exact Evidence |
|---|---|---|
| Single-interval `1/2` barrier conjecture | **REFINED TO SHARP `1/3`** `[P]` | True single-interval barrier is `1/3 = 33.33%` (6-line Banach contraction proof); `1/2` is the stronger period-$\le 3$ / antipodal out-degree $\ge 1$ barrier. |
| Single-interval kills past `20%` | **SURVIVED (`32.70%`)** `[P]`+`[C]` | Exact certified kills up to `32.70%` (`0.63%` from `1/3`), and `30.00%` with zero finite search. |
| Measurable `50%` barrier for ALL multi-step circle sets | **SHATTERED (`53.33%`!)** `[P]`+`[C]` | 2 intervals hit `45.83%`; 13 intervals hit `50.00%` (zero search, $\mu^* = 7/4$); 7 intervals hit `52.50%`; 9 intervals hit **`53.33%`** (`64/120`, $\mu^* = 8/5$), all 100% modularly equidistributed! |
| Unconditional kills of untrimmed classical Beatty $\mathcal{B}(\alpha)$ | **SURVIVED (CANTOR FAMILY)** `[P]`+`[C]` | Uncountable Hausdorff-dim $0.4057$ Cantor family $\mathcal{B}(64/\gamma)$ killed completely in 10 elementary lines; famous $\alpha < 3$ ($\varphi, \varphi^2, e$) obstructed by interior $a=1$ orbits ($A_6 \subset B$). |
| Nonzero analytic lag-1 correlation of irrational Beatty indicators | **SURVIVED TO 12 DIGITS** `[P]`+`[C]` | Exact $B_2$ closed form + $(7-\sqrt 5)/12$ Wythoff $a=1$ formula + universal `2/9` Beatty persistence law, verified across `2,000,000` real steps ($|z| \le 1.63$). |
| Global cycle / divergence proof for unrestricted orbits | **BLOCKED (HONEST BARRIER)** `[H]` | Confinement kills do not block orbits that alternate between $S(\alpha, E)$ and its complement; switching across $\partial E$ resets the Karp potential. |

---

## 5. Reproducibility & Verification Summary

All computations are reproduced end-to-end by `replay.sh` (`6.37s` total wall time, `ulimit -v 240000`, `timeout 12s`, `gcc -O2 -Wall -Wextra -Werror -std=c11`, 0 warnings, 0 errors):
1. `p1_karp_atlas.c`: Finite cap $3 \le x \le 1001$, single-interval atlas (`18%` $\to$ `32.70%` + `33.4%`/`50%` barriers), multi-interval records ($E_2, E_{13}^{\text{zero}}, E_7, E_9$) with exact `__int128` edge checks and Bellman-Ford integer potentials.
2. `p2_beatty_wythoff.c`: 12 famous unshifted Beatty sequences (closed $\mu^*$, exact trimmed kill thresholds $\varepsilon_*(\alpha)$) + `600,000`-start empirical verification of Theorem 2A on 3 Cantor irrationals.
3. `p3_wythoff_orbits_cycles.c`: Exact $B_2$ analytic formula, dual-circle $\varphi/\varphi^2$ 12-digit cross-check, universal `2/9` asymptotic law, `2,000,000`-step empirical $z$-score validation, `6` canonical glides, and complete `404`-cycle + Gate-0 census.
4. `verify_exact_rationals.py`: Zero-shared-code exact Python `fractions.Fraction` re-certification of all headline single- and multi-interval kills (plus zero empirical soundness violations on real odd transitions) and exact Haar-Markov transfer-operator top eigenvalues $\lambda_1(P_E)$.
