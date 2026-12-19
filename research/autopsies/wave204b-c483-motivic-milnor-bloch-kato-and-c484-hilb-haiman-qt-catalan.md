# Wave 204B (`C483–C484`, Elimination Filter Tests `518–519`, Candidate Dossier `#212`): Voevodsky Motivic Cohomology & Milnor $K$-Theory + Hilbert Schemes $\mathrm{Hilb}^n(\mathbb{C}^2)$, Nakajima Heisenberg Algebra & Macdonald–Haiman $q,t$-Catalan Numbers

**Combined Wave Verdict: `[R]` — Both Continents (`C483` & `C484`) Eliminated as `3x+1`-Specific Cycle Obstructions (`0 / 176` and `0 / 176` Bonferroni Exceedances at BOTH `3.574` & `4.026` Across All `413` Real Primitive Cycles; Exact $2$-Adic, Prime-Affine, and High-Altitude Bulk $d$-Blindness Proved & Certified at `0` Replay Errors).**

- **Part I — Continent `C483` (Test `518`):** Voevodsky motivic cohomology, Milnor $K$-theory $K_n^M(\mathbb{Q})$ (Tate constructive Euclidean Steinberg reduction, `3,174` Hilbert/Pfister pairs, `1,728` 3-fold Pfister Arason triples), Bloch–Kato norm-residue isomorphism, and Beilinson–Borel–Goncharov regulators (`8.514 s` independent C11 replay, `0` errors).
- **Part II — Continent `C484` (Test `519`):** Hilbert schemes of points $\mathrm{Hilb}^n(\mathbb{C}^2)$ (`44` torus fixed points $n \le 7$, Göttsche Betti GF $n \le 12$), `1,900` Nakajima–Grojnowski Heisenberg commutators, direct algebraic Haiman $n!$ theorem (`11` partitions $n \le 4$), and exact Garsia–Haiman $\mathrm{Hilb}^n$ localization vs Haglund $(\mathrm{area}, \mathrm{bounce}, \mathrm{dinv})$ $q,t$-Catalan & $(n+1)^{n-1}$ diagonal harmonics (`3.411 s` independent C11 replay, `0` errors).
- **Lean Budget:** `0` LOC Lean per `docs/METHODOLOGY.md`.

---

## Part I: Continent `C483` (Test `518`) — Voevodsky Motivic Cohomology, Milnor $K$-Theory, Bloch–Kato & Beilinson Regulators

# Wave 204B-A (`C483`, Elimination Filter Test `518`): Voevodsky Motivic Cohomology, Milnor $K$-Theory $K_n^M(F)$, Bloch–Kato Norm-Residue Isomorphism & Beilinson–Borel–Zagier Regulators Applied to the Collatz Map

**Verdict:** **`[R]` REFUTED / ELIMINATED** as a cycle-obstruction or $d$-discriminating mechanism for $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ (specifically $3x+1$ vs $3x-1, 3x+5, \dots$).  
**Replay Verification:** `3` standalone strict-C11 instruments (`inst1_motivic_milnor.c`, `inst2_bulk_motivic.c`, `inst3_cycle_motivic.c`) compiled via `gcc -O2 -Wall -Wextra -Werror -std=c11 ... -lm`, executed via `replay.sh` under `ulimit -v 240000` and `timeout 12s` per binary: **`0` total errors**, **`8.648s`** total wall-clock time (`0` Lean LOC touched).

---

## 1. Executive Summary & Epistemic Ledger

We test the strictly virgin (`[0-HIT]`) arithmetic-motivic bridge connecting **Voevodsky Motivic Cohomology**, **Milnor $K$-Theory** $K_n^M(F)$ (Matsumoto–Tate Steinberg relations $\{a, 1-a\} = 0$, Tate's localization exact sequence $0 \to K_2(\mathbb{Z}) \to K_2(\mathbb{Q}) \xrightarrow{\bigoplus_p \partial_p} \bigoplus_p \mathbb{F}_p^\times \to 0$, and constructive Euclidean Steinberg reduction to $K_2(\mathbb{Z}) \cong \{\pm 1\}$), **Voevodsky's Bloch–Kato Norm-Residue Isomorphism** $K_n^M(F)/2 \xrightarrow{\sim} H_{\mathrm{ét}}^n(F, \mu_2^{\otimes n}) \cong I^n(F)/I^{n+1}(F)$ (via $2$-fold and $3$-fold Pfister quadratic forms $\langle\!\langle a, b \rangle\!\rangle$, $\langle\!\langle a, b, c \rangle\!\rangle$, Hilbert symbols $(a, b)_v$, and the Arason invariant $e_3$), and **Beilinson–Borel–Zagier Regulators / Polylogarithms** (Bloch–Wigner dilogarithm $D_2$, $5$-term Bloch-group relation, single-valued Goncharov–Zagier trilogarithm $\mathcal{L}_3$, Landen/duplication/Spence–Kummer identities, and exact Dedekind zeta values $\zeta_F(2), \zeta_F(3)$ for $\mathbb{Q}(\sqrt{-3})$, $\mathbb{Q}(\sqrt{-7})$, and $\mathbb{Q}(\sqrt{5})$) to the generalized Syracuse map $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$.

| Claim ID | Tag | Statement | Quantitative Evidence |
| :--- | :--- | :--- | :--- |
| **Milnor $K_2$/$K_3$ & Bloch–Kato Foundations** | `[C]` | Exact Hilbert Product Formula $\prod_v (a, b)_v = +1$, $2$-fold Pfister Clifford-Witt identity $c_v(\langle\!\langle a,b\rangle\!\rangle) = (a,b)_v$, Steinberg vanishing $\{a, 1-a\} = 0$, constructive Tate–Steinberg reduction of $K_2^M(\mathbb{Q})$ to $K_2(\mathbb{Z}) = \langle \{-1,-1\} \rangle \cong \{\pm 1\}$, and $3$-fold Pfister $I^3(\mathbb{Q})$ / Arason invariant $e_3 : K_3^M(\mathbb{Q})/2 \xrightarrow{\sim} H^3(\mathbb{R}, \mu_2) \cong \{\pm 1\}$ | `3,174` pairs Hilbert product & $2$-fold Pfister (`0` errs); `177` rationals $\{a,1-a\}=0$ (`0` errs); `432` symbols Tate reduction (`85` in $K_2(\mathbb{Z})$, `13` nontrivial, `0` errs); `1,728` triples $3$-fold Pfister (`216` anisotropic, `0` errs) |
| **Beilinson–Borel–Zagier Regulators** | `[C]` | Exact $5$-term $D_2$ identity, Landen/duplication/Spence–Kummer $9$-term $\mathcal{L}_3$ functional equations, and exact Dedekind zeta regulators for $\mathbb{Q}(\sqrt{-3})$, $\mathbb{Q}(\sqrt{-7})$, and $\mathbb{Q}(\sqrt{5})$ ($\zeta_F(2)$ via $D_2$, $\zeta_F(3)$ via $\mathcal{L}_3$) | $D_2$ 5-term `6.38e-16`; $\mathcal{L}_3$ Landen `2.22e-16`, dupl `2.33e-15`, Spence–Kummer `2.22e-15`; $\mathbb{Q}(\sqrt{-3})$ `2.22e-16`/`4.44e-16`; $\mathbb{Q}(\sqrt{-7})$ ratio `7/8` (`2.22e-16`); $\mathbb{Q}(\sqrt{5})$ Landen `0.00e+00`, cyclotomic `1.11e-16`, Borel `25/24` (`2.22e-16`), `0` errs |
| **Prop. 0 (Motivic Identities)** | `[P]` `[C]` | Exact proofs of Tate's Euclidean Steinberg reduction identity, Pfister Clifford/Arason isomorphism formulas, Landen's golden-ratio trilogarithm identity $\mathcal{L}_3(\varphi^{-2}) = \frac{4}{5}\zeta(3)$, and the exact Bloch-group cycle $\xi_{-7} = 2[\frac{1+\sqrt{-7}}{2}] + [\frac{-1+\sqrt{-7}}{4}] \in B_2(\mathbb{Q}(\sqrt{-7}))$ | All 4 identities verified to `<= 2.22e-16` (`0` errors, `inst1_motivic_milnor.c`) |
| **Theorem 1 (`[P1a]`)** | `[P]` `[C]` | **Exact $2$-Adic Ruler-Word Milnor-$K_2$ / Hilbert / Pfister / Beilinson Monodromy Rigidity:** All odd $(q, d)$ induce strictly isomorphic $2$-adic ruler words and $k$-step parity-vector bijections $Q_{q,d}^{(k)}$, locking all continued-fraction convergent $(p_k, q_k)_2$, tame-symbol conductors, $3$-fold Pfister Arason signs, and Beilinson $D_2 + \mathcal{L}_3$ regulator sums identically across all 5 maps | `496/496` affine conjugacies, `25/25` $Q_{q,d}^{(k)}$ bijections ($k=3\dots 7$, 5 maps); $k=7$ exact `sum_H2 = 36.0`, `sum_TameC = 732.987211`, `sum_Pf3 = 96.0`, `sum_Beil = 230.426265`, `max_err = 2.27e-13`, `0` errors |
| **Theorem 2 (`[P1b]`)** | `[P]` `[C]` | **Exact Prime-Affine Schreier Tame-Symbol & Norm-Residue Rigidity:** $\tau_d(x) = dx \pmod p$ forces exact `3`-map $d$-invariance `3x+1 == 3x-1 == 3x+5` on spectra, Schreier norm-residue sums (proved closed form $\mathrm{NR}_p(q, d) = -\left(\frac{2q}{p}\right)$), directed tame-symbol phases, and spectral $\mathcal{L}_3$ regulator energies; directed tame phase breaks inverse-slope duality on `10/10` primes; Abelian `3x+p` splits $\{0\} \sqcup \mathbb{F}_p^\times$ | `10/10` primes $p \in [11, 43]$, `max_spec_err = 1.67e-15`, `max_mot_err = 1.42e-14`, `50/50` exact $\mathrm{NR}_p = -(2q/p)$, `9/10` spectral sep & **`10/10` directed tame-phase sep** vs `5x+1` & `7x+1`, `10/10` Abelian split, `0` errors |
| **Theorem 3 (`[P2a]`)** | `[P]` `[C]` | **Exact Sturmian Bloch–Kato $K_3^M(\mathbb{Q})/2$ Hyperbolicity Lock, Goncharov $\mathcal{L}_3$ & Tame-Symbol Conductor Laws, and $\mathbb{F}_2[t]$ Landen–Beilinson Phase Lock:** On 3-bit carry convergents $P_t/Q_t = [1+c_t; 1+c_{t+1}, 1+c_{t+2}]$, forbidding `111` locks $e_3(\Phi_t) \equiv +1$ identically on all six `3x+d` maps; exact Sturmian laws `B2_Gon3 = 1.04787`, `B3_Tame = (2\beta_3-1)\log 245 + (1-\beta_3)\log 3 = 1.39077`; carry-free $\mathbb{F}_2[t]$ locks full-window $\mathcal{L}_3((Q_{\mathrm{full}}/P_{\mathrm{full}})^2) = \mathcal{L}_3(\varphi^{-2}) = \frac{4}{5}\zeta(3)$ | `12,000/12,000` 512-bit windows across 6 `3x+d` maps (`0` violations), `0` Hilbert reciprocity errs across `~2.95M` symbols, $\mathbb{F}_2[t]$ Landen lock `err = 2.22e-16`, `60.83x` $\mathrm{Var}(S_{64})$ collapse, **`min sep = 103.44 sigma`** vs all 6 non-`3x+d` controls, `0` overflows |
| **Bulk $d$-Blindness (`[P2b]`)** | `[C]` `[R]` | **High-Altitude Bulk $d$-Blindness:** All six `3x+d` maps (`3x+1, 3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) are statistically indistinguishable on both Channel A (valuation Milnor-$K_2$ conductor, Bloch–Kato Hilbert/Pfister index, Beilinson $D_2+\mathcal{L}_3$ energy) and Channel B ($3$-fold Pfister lock, Goncharov $\mathcal{L}_3$, tame conductor) | `max|Z_A| = 2.24`, `max|Z_B| = 2.38`; all-12 Channel A universality `max|Z_A| = 2.47` |
| **Cycle Atlas (`[P3]`)** | `[C]` `[R]` | **Complete 413-Cycle Primitive Atlas Elimination:** `8` strictly cyclic-rotation-invariant Milnor-$K_2$/$K_3$, Tame-Symbol, Bloch–Kato & Beilinson/Goncharov observables pass every invariance (`0/6,017`), live identity (`0` Hilbert, $5$-term $D_2$, or $\mathcal{L}_3$ inversion errs), and arrangement-sensitivity (`8/8`, sorted-multiset $|Z| \in [31.4, 83.2]$) audit, yielding **zero** hits across all `176` cells at BOTH `3.574` and `4.026` | `3x±d ALL StratB` ($N=120$): `max|Z| = 0.94` ($\mathcal{P}(\mathbf{v})$), `0.87` ($\mathcal{G}(L,S)$); global `max|Z| = 2.32` ($\mathcal{P}$) and `2.27` ($\mathcal{G}$); **`0/176` hits $\ge 3.574$**, **`0/176` hits $\ge 4.026$** |

---

## 2. Instrument 1: Exact Milnor $K$-Theory, Bloch–Kato Norm-Residue Isomorphism, Beilinson Regulators & Local Collatz Rigidity (`[P1a]`, `[P1b]`)

### 2.1 Exact Milnor $K_2^M(\mathbb{Q})$, Tate Localization, Hilbert Reciprocity & Bloch–Kato $K_3^M(\mathbb{Q})/2$ (`[C]`)

For any field $F$, Milnor's $K$-ring $K_*^M(F)$ is the quotient of the tensor algebra $T^*(F^\times)$ by the Steinberg ideal generated by $a \otimes (1 - a)$ ($a \in F \setminus \{0, 1\}$). Over $F = \mathbb{Q}$, **Tate's localization exact sequence** splits canonically:
$$0 \longrightarrow K_2(\mathbb{Z}) \longrightarrow K_2^M(\mathbb{Q}) \xrightarrow{\;\bigoplus_{p \ge 3} \partial_p\;} \bigoplus_{p \ge 3} \mathbb{F}_p^\times \longrightarrow 0, \qquad K_2(\mathbb{Z}) = \bigl\langle \{-1, -1\} \bigr\rangle \cong \{\pm 1\},$$
where for each odd prime $p$ the **tame symbol** is
$$\partial_p(\{a, b\}) = (-1)^{v_p(a) v_p(b)} \frac{a^{v_p(b)}}{b^{v_p(a)}} \bmod p \in \mathbb{F}_p^\times.$$
Under **Voevodsky's Bloch–Kato norm-residue isomorphism** (Milnor's conjecture at $\ell = 2$),
$$K_n^M(F)/2 \xrightarrow{\;\sim\;} H_{\mathrm{ét}}^n(F, \mu_2^{\otimes n}) \xrightarrow{\;\sim\;} I^n(F)/I^{n+1}(F),$$
mapping $\{a_1, \dots, a_n\} \bmod 2$ to the $n$-fold Pfister quadratic form $\langle\!\langle a_1, \dots, a_n \rangle\!\rangle = \bigotimes_{j=1}^n \langle 1, -a_j \rangle$ in the Witt ring $W(F)$:
- For $n = 2$, local invariants at every place $v \in \{\infty, 2, 3, 5, \dots\}$ are the **Hilbert symbols** $(a, b)_v \in \{\pm 1\}$: $(a, b)_\infty = -1$ iff $a, b < 0$; $(a, b)_p = \left(\frac{\partial_p(\{a, b\})}{p}\right)$ for odd $p$; and for $p = 2$ with $a = 2^\alpha u, b = 2^\beta w$ ($u, w$ odd), $(a, b)_2 = (-1)^{\varepsilon(u)\varepsilon(w) + \alpha\omega(w) + \beta\omega(u)}$ where $\varepsilon(u) = \frac{u-1}{2} \bmod 2$ and $\omega(u) = \frac{u^2-1}{8} \bmod 2$. They satisfy the **Hilbert Product Formula** $\prod_v (a, b)_v = +1$ and match the Clifford/Witt invariant $c_v(\langle\!\langle a, b \rangle\!\rangle)$ at every place $v$.
- For $n = 3$ over $F = \mathbb{Q}$, since $\mathrm{cd}_2(\mathbb{Q}_p) = 2$ implies $H^3(\mathbb{Q}_p, \mu_2) = 0$ for every finite prime $p$, global-to-real restriction yields an isomorphism
  $$K_3^M(\mathbb{Q})/2 \xrightarrow{\;\sim\;} H_{\mathrm{ét}}^3(\mathbb{Q}, \mu_2) \xrightarrow{\;\sim\;} H^3(\mathbb{R}, \mu_2) \cong \{\pm 1\},$$
  sending $\{a, b, c\}$ to the **Arason invariant** $e_3(\langle\!\langle a, b, c \rangle\!\rangle) = (-1)^{\sigma_\infty/8}$, which equals $-1$ iff $a, b, c < 0$ (anisotropic over $\mathbb{R}$, signature $\sigma_\infty = 8$) and $+1$ otherwise (hyperbolic over $\mathbb{R}$ and every $\mathbb{Q}_p$, signature $0$).

**Computational Audit (`[C]`, `inst1_motivic_milnor.c`):**
- **Hilbert Product Formula:** `3,174` rational pairs (positive, negative, composite numerators & denominators), **`0` errors**.
- **$2$-Fold Pfister Clifford–Hilbert Match:** `c_v(<<a,b>>) == (a,b)_v` at every place $v \in \{\infty, 2\} \cup \{p \mid \mathrm{num}(a)\mathrm{den}(a)\mathrm{num}(b)\mathrm{den}(b)\}$ across all `3,174` pairs, **`0` errors**.
- **Steinberg Relation $\{a, 1-a\} = 0$:** `177` rationals; all tame symbols $\partial_p = 1$, all Hilbert symbols $+1$, and constructive Tate–Steinberg reduction equals $0$ identically, **`0` errors**.
- **Constructive Tate–Steinberg Euclidean Reduction:** `432` rational symbols explicitly rewritten via Steinberg relations into $\epsilon \{-1, -1\} + \sum_{r \ge 3} \{c_r, r\}$ (`85` symbols in $\ker(\bigoplus_{p \ge 3}\partial_p) = K_2(\mathbb{Z})$, of which `13` reduce to the non-trivial generator $\{-1, -1\}$ matching $h_2 = h_\infty = -1$), all reconstructed tame and Hilbert symbols match identically, **`0` errors**.
- **$3$-Fold Pfister $I^3(\mathbb{Q})$ & Bloch–Kato $K_3^M(\mathbb{Q})/2$:** `1,728` triples (`216` anisotropic with $\sigma_\infty = 8$, `1,512` hyperbolic with $\sigma_\infty = 0$); discriminant $e_1$ and Hasse–Witt invariant $s_v = +1$ verified at every place $v$ on all `1,728` triples, **`0` errors**.

---

### 2.2 Exact Beilinson–Borel–Zagier Regulators & Polylogarithm Identities (`[C]`)

For $z \in \mathbb{C} \setminus \{0, 1\}$, the **single-valued Bloch–Wigner dilogarithm** $D_2(z) = \mathrm{Im}(\mathrm{Li}_2(z)) + \arg(1-z)\log|z|$ and **single-valued Goncharov–Zagier trilogarithm**
$$\mathcal{L}_3(z) = \mathrm{Re}\!\left(\mathrm{Li}_3(z) - \log|z|\,\mathrm{Li}_2(z) - \frac{1}{3}\log^2|z|\,\log(1 - z)\right)$$
define the Beilinson–Borel regulators on algebraic $K$-groups $K_3^{\mathrm{ind}}(F)$ and $K_5(F)$ via the Bloch groups $B_2(F)$ and $B_3(F)$. Instrument 1 verifies every functional equation and number-field Dedekind zeta regulator to full IEEE-754 double precision (`0` errors):

| Identity / Regulator Law | Exact Relation | Max Error (`inst1`) |
| :--- | :--- | ---: |
| $\mathrm{Li}_2$ power-series vs Bernoulli overlap | $\sum z^n/n^2 = t - \frac{t^2}{4} + \sum_{k\ge 1}\frac{B_{2k}}{(2k+1)!}t^{2k+1}$ ($t = -\log(1-z)$) | `2.00e-16` |
| Bloch–Wigner $5$-term relation (`50` complex pairs) | $D_2(x) + D_2(y) + D_2(\frac{1-x}{1-xy}) + D_2(1-xy) + D_2(\frac{1-y}{1-xy}) = 0$ | `6.38e-16` |
| Landen $3$-term $\mathcal{L}_3$ identity (`10` points) | $\mathcal{L}_3(x) + \mathcal{L}_3(1-x) + \mathcal{L}_3(1-1/x) = \zeta(3)$ | `2.22e-16` |
| Duplication $\mathcal{L}_3$ identity (`10` points) | $\mathcal{L}_3(x^2) = 4\bigl(\mathcal{L}_3(x) + \mathcal{L}_3(-x)\bigr)$ | `2.33e-15` |
| Spence–Kummer $9$-term $\mathcal{L}_3$ (`25` pairs) | $\mathcal{L}_3\!\left(\frac{x(1-y)^2}{y(1-x)^2}\right) + \mathcal{L}_3(xy) + \mathcal{L}_3\!\left(\frac{x}{y}\right) - 2\mathcal{L}_3\!\left(\frac{x(1-y)}{y(1-x)}\right) - \cdots + 2\zeta(3) = 0$ | `2.22e-15` |
| $\mathbb{Q}(\sqrt{-3})$ weight-2 regulator | $L(2, \chi_{-3}) = \frac{2}{\sqrt{3}} D_2(e^{2\pi i/3}) = 0.781302412896$ | `2.22e-16` |
| $\mathbb{Q}(\sqrt{-3})$ weight-3 regulator | $\zeta_{\mathbb{Q}(\sqrt{-3})}(3) = -\frac{\pi^3}{9\sqrt{3}}\mathcal{L}_3(e^{2\pi i/3}) = 1.062646925472$ | `4.44e-16` |
| $\mathbb{Q}(\sqrt{-7})$ Bloch-group regulator | $2 D_2\!\left(\frac{1+\sqrt{-7}}{2}\right) + D_2\!\left(\frac{-1+\sqrt{-7}}{4}\right) = \frac{7\sqrt{7}}{8} L(2, \chi_{-7})$ (`L2 = 1.151925470544`) | `2.22e-16` |
| $\mathbb{Q}(\sqrt{5})$ Landen golden-ratio identity | $\mathcal{L}_3(\varphi^{-2}) = \frac{4}{5}\zeta(3)$ | `0.00e+00` |
| $\mathbb{Q}(\sqrt{5})$ cyclotomic weight-3 regulator | $L(3, \chi_5) = \frac{2}{\sqrt{5}}\bigl(\mathcal{L}_3(e^{2\pi i/5}) - \mathcal{L}_3(e^{4\pi i/5})\bigr) = 0.854824766649$ | `1.11e-16` |
| $\mathbb{Q}(\sqrt{5})$ Borel weight-3 regulator | $\mathcal{L}_3(\varphi^{-1}) - \mathcal{L}_3(-\varphi^{-1}) = \frac{25\sqrt{5}}{24} L(3, \chi_5)$ | `2.22e-16` |

---

### 2.3 Proposition 0 (`[P]`, `[C]`): Core Motivic & Polylogarithm Identities

> **Proposition 0 (`[P]`).**
> 1. *(Tate's Constructive Euclidean Steinberg Identity)* For any odd prime $p$ and integers $1 \le a, b < p$ with $ab = qp + r$ ($1 \le r < p$, $q \ge 1$), the Milnor $K_2^M(\mathbb{Q})$ identity
>    $$\{a, p\} + \{b, p\} - \{r, p\} = \{r, q\} - \{r, ab\} - \{ab, q\} + \{-1, ab\}$$
>    holds identically in $K_2^M(\mathbb{Q})$, with every term on the right-hand side lying in Tate's subgroup $L_{p-1}$ generated by integers whose prime factors are strictly less than $p$.
> 2. *(Pfister Clifford & Arason Invariants)* For any $a, b, c \in \mathbb{Q}^\times$, the $2$-fold Pfister form $\langle\!\langle a, b \rangle\!\rangle = \langle 1, -a, -b, ab \rangle$ has Hasse invariant $s_v(\langle\!\langle a, b \rangle\!\rangle) = (-1, -1)_v (a, b)_v$ and Clifford/Witt invariant $c_v(\langle\!\langle a, b \rangle\!\rangle) = (a, b)_v$ at every place $v$. The $3$-fold Pfister form $\langle\!\langle a, b, c \rangle\!\rangle \in I^3(\mathbb{Q})$ has trivial discriminant $e_1 = 1$, trivial Hasse–Witt invariant $s_v = +1$ at every place $v$, and real signature $\sigma_\infty = (1 - \mathrm{sgn}\,a)(1 - \mathrm{sgn}\,b)(1 - \mathrm{sgn}\,c) \in \{0, 8\}$, giving Arason invariant $e_3 = (-1)^{\sigma_\infty/8} = -1 \iff a, b, c < 0$.
> 3. *(Landen's Golden-Ratio Trilogarithm Identity)* For $\varphi = (1+\sqrt{5})/2$, $\mathcal{L}_3(\varphi^{-2}) = \frac{4}{5}\zeta(3)$.
> 4. *(Exact Bloch-Group Cycle in $B_2(\mathbb{Q}(\sqrt{-7}))$)* Let $\alpha = \frac{1+\sqrt{-7}}{2}$ and $\beta = \frac{-1+\sqrt{-7}}{4} = -\alpha^{-1}$. Then $\xi_{-7} = 2[\alpha] + [\beta]$ lies in $\ker\bigl(\delta : \mathbb{Z}[\mathbb{Q}(\sqrt{-7})^\times] \to \Lambda^2 \mathbb{Q}(\sqrt{-7})^\times \otimes \mathbb{Q}\bigr) = B_2(\mathbb{Q}(\sqrt{-7}))_\mathbb{Q}$.

*Proof.*  
(1) Since $ab = qp + r$, we have $\frac{r}{ab} + \frac{qp}{ab} = 1$, so the Steinberg relation gives $\left\{\frac{r}{ab}, \frac{qp}{ab}\right\} = 0$ in $K_2^M(\mathbb{Q})$. Expanding by bilinearity yields $\{r, qp\} - \{r, ab\} - \{ab, qp\} + \{ab, ab\} = 0$. Splitting $\{r, qp\} = \{r, q\} + \{r, p\}$, $\{ab, qp\} = \{ab, q\} + \{ab, p\}$, and using $\{ab, ab\} = \{-1, ab\}$ (from $\{x, -x\} = 0$), rearranging gives $\{a, p\} + \{b, p\} - \{r, p\} = \{ab, p\} - \{r, p\} = \{r, q\} - \{r, ab\} - \{ab, q\} + \{-1, ab\}$. Since $1 \le a, b, r < p$ and $1 \le q < \min(a, b) < p$, all prime factors of $r, q, ab$ are strictly less than $p$.  
(2) For $(d_1, d_2, d_3, d_4) = (1, -a, -b, ab)$, $s_v = \prod_{i<j}(d_i, d_j)_v = (-a,-b)_v(-a,ab)_v(-b,ab)_v$. Since $(-x, x)_v = 1$, $(-a,ab)_v = (-a,b)_v$ and $(-b,ab)_v = (-b,a)_v$, so $s_v = (-a, -b^2)_v(-b,a)_v = (-a,-1)_v(-b,a)_v = (-1,-1)_v(a,-1)_v(-1,a)_v(b,a)_v = (-1,-1)_v(a,b)_v$. Multiplying by $(-1,-1)_v$ gives the Clifford/Witt class $c_v(\langle\!\langle a,b\rangle\!\rangle) = (a,b)_v$. For $\langle\!\langle a, b, c \rangle\!\rangle = \langle 1,-a\rangle \otimes \langle 1,-b\rangle \otimes \langle 1,-c\rangle$, the product of the 8 diagonal entries is $(abc)^4$, a square ($e_1 = 1$), its Clifford algebra splits at every place since $\langle\!\langle a, b, c \rangle\!\rangle \in I^3(\mathbb{Q})$ ($s_v = c_v = +1$), and $\sigma_\infty = \prod_{u \in \{a,b,c\}}(\mathrm{sgn}(1) + \mathrm{sgn}(-u)) = (1 - \mathrm{sgn}\,a)(1 - \mathrm{sgn}\,b)(1 - \mathrm{sgn}\,c)$, which equals $8$ iff $a, b, c < 0$ and $0$ otherwise.  
(3) Since $1 - \varphi^{-2} = \varphi^{-1}$ and $1 - \varphi^2 = -\varphi$, Landen's 3-term identity at $z = \varphi^{-2}$ gives $\mathcal{L}_3(\varphi^{-2}) + \mathcal{L}_3(\varphi^{-1}) + \mathcal{L}_3(-\varphi) = \zeta(3)$. By inversion symmetry $\mathcal{L}_3(-\varphi) = \mathcal{L}_3(-\varphi^{-1})$, and by the duplication identity at $z = \varphi^{-1}$, $\mathcal{L}_3(\varphi^{-2}) = 4(\mathcal{L}_3(\varphi^{-1}) + \mathcal{L}_3(-\varphi^{-1})) = 4(\zeta(3) - \mathcal{L}_3(\varphi^{-2}))$, whence $5\mathcal{L}_3(\varphi^{-2}) = 4\zeta(3)$.  
(4) Since $\alpha^2 - \alpha + 2 = 0$, we have $1 - \alpha = \bar{\alpha}$ and $\bar{\alpha}^2 = (1-\alpha)^2 = \alpha^2 - 2\alpha + 1 = -(\alpha+1)$, so $1 - \beta = 1 + \alpha^{-1} = \frac{\alpha+1}{\alpha} = -\bar{\alpha}^2 \alpha^{-1}$. In $\Lambda^2 \mathbb{Q}(\sqrt{-7})^\times \otimes \mathbb{Q}$ (where $-1$ is $2$-torsion and vanishes), $\delta(\xi_{-7}) = 2(\alpha \wedge \bar{\alpha}) + (-\alpha^{-1}) \wedge (-\bar{\alpha}^2 \alpha^{-1}) = 2(\alpha \wedge \bar{\alpha}) - 2(\alpha \wedge \bar{\alpha}) = 0$. $\square$

---

### 2.4 Theorem 1 (`[P1a]`): Exact $2$-Adic Ruler-Word Milnor-$K_2$ / Hilbert / Pfister / Beilinson Monodromy Rigidity

> **Theorem 1 (`[P1a]`, `[P]`).** *Let $(q_1, d_1)$ and $(q_2, d_2)$ be any two pairs of odd integers, and let $k \ge 1$.*
> 1. *(One-step valuation ruler-word conjugacy)* The affine bijection $\psi(x) = q_2^{-1}(q_1 x + d_1 - d_2) \pmod{2^k}$ on $(\mathbb{Z}/2^k\mathbb{Z})^\times$ satisfies $v_2^{(k)}(q_2 \psi(x) + d_2) = v_2^{(k)}(q_1 x + d_1)$ for every odd residue $x$, where $v_2^{(k)}(y) = \min(k, v_2(y))$.
> 2. *($k$-step motivic/Milnor/Bloch–Kato/Beilinson monodromy invariance)* Let $C_{q,d}(x) = (qx+d)/2$ for odd $x$ and $x/2$ for even $x$ on $\mathbb{Z}_2$, and let $Q_{q,d}^{(k)}: \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ send $x \mapsto (C_{q,d}^j(x) \bmod 2)_{j=0}^{k-1}$. Then $Q_{q,d}^{(k)}$ is a bijection for every odd $(q, d)$. Consequently, mapping each parity word $\mathbf{b}(x) = Q_{q,d}^{(k)}(x)$ to its exact continued-fraction rational convergent $p_k(\mathbf{b})/q_k(\mathbf{b}) = [1+b_0; 1+b_1, \dots, 1+b_{k-1}]$, the exact distributions and sums of the $2$-adic Hilbert symbol $(p_k, q_k)_2 \in H^2(\mathbb{Q}_2, \mu_2)$, the Milnor $K_2$ tame-symbol conductor $C_{\mathrm{tame}}(\{p_k, q_k\}) = \sum_{p \ge 3, \partial_p \neq 1} \log p$, the $3$-fold Pfister Arason invariant $e_3(\langle\!\langle (-1)^{b_0} p_k, (-1)^{b_1} q_k, (-1)^{b_2}(p_k - q_k) \rangle\!\rangle) \in H^3(\mathbb{Q}, \mu_2)$, and the Beilinson regulator $D_2\!\left(\frac{p_k + i q_k}{p_k + q_k}\right) + \mathcal{L}_3(q_k / p_k)$ are strictly invariant across all odd $(q, d)$.

*Proof.*  
(1) Since $q_1, q_2, d_1, d_2$ are odd, $q_2 \in (\mathbb{Z}/2^k\mathbb{Z})^\times$ and $2 \mid (d_1 - d_2)$, so $\psi$ permutes odd residues mod $2^k$ and $q_2 \psi(x) + d_2 \equiv q_1 x + d_1 \pmod{2^k}$, equating $v_2^{(k)}$.  
(2) For $m \ge 1$, $C_{q,d}(x + 2^m) \equiv C_{q,d}(x) + 2^{m-1} \pmod{2^m}$ for both even and odd $x$ because $q$ is odd. By induction on $j \le k-1$, $C_{q,d}^j(x + 2^{k-1}) \equiv C_{q,d}^j(x) + 2^{k-1-j} \pmod{2^{k-j}}$, so bits $0, \dots, k-2$ depend only on $x \bmod 2^{k-1}$ while bit $k-1$ flips under $x \mapsto x + 2^{k-1}$. Hence $Q_{q,d}^{(k)}$ is a bijection onto $\{0,1\}^k$, pushing counting measure on $\mathbb{Z}/2^k\mathbb{Z}$ to uniform measure on $\{0,1\}^k$ independently of $(q, d)$ and locking every motivic/Milnor/Bloch–Kato/Beilinson functional of $\mathbf{b}(x)$ identically. $\square$

**Computational Audit (`[C]`):** Across $k = 3 \dots 7$ and all 5 maps (`3x+1, 3x-1, 3x+5, 5x+1, 7x+1`), Instrument 1 verified `496/496` affine conjugacies and `25/25` exact $Q_{q,d}^{(k)}$ bijections (`0` errors). At $k = 7$ (`128` residues), all 5 maps yield the exact identical totals $\sum (p_7, q_7)_2 = 36.0$, $\sum C_{\mathrm{tame}}(\{p_7, q_7\}) = 732.987211$, $\sum e_3 = 96.0$, and $\sum (D_2 + \mathcal{L}_3) = 230.426265$ (`max_err = 2.27e-13`, `0` errors).

---

### 2.5 Theorem 2 (`[P1b]`): Exact Prime-Affine Schreier Tame-Symbol & Norm-Residue Rigidity

> **Theorem 2 (`[P1b]`, `[P]`).** *Let $p$ be an odd prime with $p \nmid q$, and let $\Gamma_p(q, d)$ be the directed Schreier graph on $\mathbb{F}_p$ generated by $g_0(x) = 2^{-1} x$ and $g_1^{(q,d)}(x) = 2^{-1}(qx+d)$.*
> 1. *($d$-Rigidity of Spectra, Norm-Residue Sums & Directed Tame Phases)* For every $d \not\equiv 0 \pmod p$, the dilation $\tau_d(x) = dx \pmod p$ satisfies $\tau_d \circ g_0 \circ \tau_d^{-1} = g_0$ and $\tau_d \circ g_1^{(q,1)} \circ \tau_d^{-1} = g_1^{(q,d)}$, yielding an exact isomorphism $\Gamma_p(q, 1) \cong \Gamma_p(q, d)$ that preserves $0$ and preserves every nonzero multiplicative transition ratio $r_x := g_1^{(q,d)}(x)\, x^{-1} \in \mathbb{F}_p^\times$. Consequently, the symmetrized spectrum $\mathrm{Spec}(S_p)$ of $S_p = \frac{1}{4}(A_p + A_p^T)$, the spectral Beilinson regulator energy $\sum_{j=0}^{p-1} \mathcal{L}_3\!\left(\frac{1+\lambda_j}{3}\right)$, the Schreier norm-residue character sum $\mathrm{NR}_p(q, d) := \sum_{x \neq 0, g_1(x) \neq 0} (r_x, p)_p$, and the directed tame-symbol phase $\Phi_p^{\mathrm{dir}}(q, d) := \sum_{x \neq 0, g_1(x) \neq 0} \sin\!\left(\frac{2\pi r_x}{p}\right)$ are strictly $d$-invariant across all $d \not\equiv 0 \pmod p$.
> 2. *(Exact Closed-Form Norm-Residue & Directed Tame-Phase Laws)* For every $p \nmid qd$, the transition ratios $r_x$ sweep $\mathbb{F}_p^\times \setminus \{2^{-1} q \bmod p\}$ bijectively, forcing the exact closed forms
>    $$\mathrm{NR}_p(q, d) = -\left(\frac{2q}{p}\right) \in \{\pm 1\}, \qquad \Phi_p^{\mathrm{dir}}(q, d) = -\sin\!\left(\frac{2\pi (2^{-1} q \bmod p)}{p}\right).$$
>    In particular, $\Phi_p^{\mathrm{dir}}$ breaks inverse-slope symmetrized duality ($q_1 q_2 \equiv 4 \pmod p$ at $p = 11, 17$) whenever $2^{-1} q_1 \not\equiv \pm 2^{-1} q_2 \pmod p$.
> 3. *(Abelian Degeneration)* When $p \mid d$, $g_0$ and $g_1^{(q,0)}$ commute and fix $0$, splitting $\Gamma_p(q, 0)$ into $\{0\} \sqcup \mathbb{F}_p^\times$ ($\ge 2$ components, $\lambda_2 = 1$).

*Proof.*  
(1) $\tau_d(g_0(\tau_d^{-1}(y))) = d \cdot 2^{-1} d^{-1} y = g_0(y)$ and $\tau_d(g_1^{(q,1)}(\tau_d^{-1}(y))) = d \cdot 2^{-1}(q d^{-1} y + 1) = 2^{-1}(qy + d) = g_1^{(q,d)}(y)$. Setting $y = dx$ gives $g_1^{(q,d)}(dx)\,(dx)^{-1} = d g_1^{(q,1)}(x)\,d^{-1} x^{-1} = g_1^{(q,1)}(x) x^{-1}$, so the multiset of transition ratios $\{r_x\}$ is strictly independent of $d \in \mathbb{F}_p^\times$, locking $\mathrm{Spec}(S_p)$, $\mathrm{NR}_p$, $\Phi_p^{\mathrm{dir}}$, and the spectral regulator energy.  
(2) For $x \in \mathbb{F}_p^\times$ with $g_1^{(q,d)}(x) \neq 0$, $r_x = 2^{-1}(q + d x^{-1})$. Since $d \not\equiv 0 \pmod p$, as $x$ ranges over $\mathbb{F}_p^\times \setminus \{-d q^{-1}\}$, $d x^{-1}$ ranges bijectively over $\mathbb{F}_p^\times \setminus \{-q\}$, so $r_x$ ranges bijectively over $\mathbb{F}_p^\times \setminus \{2^{-1} q\}$. Because $\sum_{r \in \mathbb{F}_p^\times} (r/p) = 0$ and $\sum_{r=1}^{p-1} \sin(2\pi r/p) = 0$, omitting the single residue $2^{-1} q \pmod p$ yields $\mathrm{NR}_p(q, d) = -(2^{-1} q / p) = -(2q / p)$ (since $2^{-1} \cdot 4 = 2$ differs from $2^{-1}$ by a square) and $\Phi_p^{\mathrm{dir}}(q, d) = -\sin(2\pi (2^{-1} q \bmod p)/p)$.  
(3) When $p \mid d$, $g_0(0) = g_1^{(q,0)}(0) = 0$ and both maps preserve $\mathbb{F}_p^\times$, creating $\ge 2$ connected components and $\lambda_2 = 1$. $\square$

**Computational Audit (`[C]`):** Across all `10` primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$:
- Exact `3x+1 == 3x-1 == 3x+5` on full Jacobi spectra (`max_spec_err = 1.67e-15`) and all motivic invariants (`max_mot_err = 1.42e-14`);
- Exact closed-form norm-residue law $\mathrm{NR}_p(q, d) = -(2q/p)$ verified on all `50/50` non-Abelian pairs (`0` errors);
- Spectral separation `9/10` vs `5x+1` (duality at $p=11$, $3\cdot 5 \equiv 4$) and `9/10` vs `7x+1` (duality at $p=17$, $3\cdot 7 \equiv 4$), while the directed tame-symbol phase $\Phi_p^{\mathrm{dir}}$ achieves **`10/10` separation** vs BOTH `5x+1` and `7x+1`;
- Exact Abelian `3x+p` split (`comp >= 2`, $\lambda_2 = 1.0000$) on `10/10` primes (`0` errors).

---

## 3. Instrument 2: High-Altitude 512-Bit Bulk Milnor-$K_2$/Tame-Symbol, Bloch–Kato Pfister & Beilinson Regulator Dynamics (`[P2]`)

### 3.1 Theorem 3 (`[P2a]`): Exact Sturmian Bloch–Kato $K_3^M(\mathbb{Q})/2$ Hyperbolicity Lock, Goncharov $\mathcal{L}_3$ & Tame-Symbol Laws, and $\mathbb{F}_2[t]$ Landen Phase Lock

For a 512-bit odd integer $x$ evolving under $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$ across $W = 64$ steps, the MSB carry bit $c_t = \lfloor \log_2(q x_t + d) \rfloor - \lfloor \log_2 x_t \rfloor - \lfloor \log_2 q \rfloor \in \{0, 1\}$ obeys the mechanical Sturmian word law of slope $\beta_q = \{\log_2 q\}$ ($\beta_3 = \log_2 3 - 1 \approx 0.5849625$, $\beta_5 = \log_2(5/4) \approx 0.3219281$, $\beta_7 = \log_2(7/4) \approx 0.8073549$).

Encode each $3$-bit carry block $(c_t, c_{t+1}, c_{t+2})$ into its exact reduced continued-fraction rational $P_t / Q_t := [1 + c_t;\; 1 + c_{t+1},\; 1 + c_{t+2}] \in \mathbb{Q}_{>1}$ ($\gcd(P_t, Q_t) = 1$, $P_t > Q_t \ge 2$) and its canonical **$3$-fold Bloch–Kato Pfister quadratic form** in $I^3(\mathbb{Q})$:
$$\Phi_t := \bigl\langle\!\bigl\langle (-1)^{c_t} P_t,\; (-1)^{c_{t+1}} Q_t,\; (-1)^{c_{t+2}} (P_t - Q_t) \bigr\rangle\!\bigr\rangle.$$
Evaluating the exact Arason invariant $e_3(\Phi_t) \in K_3^M(\mathbb{Q})/2 \cong \{\pm 1\}$, the Goncharov–Zagier trilogarithm cross-ratio regulator $\mathcal{L}_3(Q_t / P_t)$, and the Milnor $K_2^M(\mathbb{Q})$ tame-symbol conductor $C_{\mathrm{tame}}(\{P_t, Q_t\}) = \sum_{p \ge 3, \partial_p \neq 1} \log p$ across all $8$ binary blocks yields:

| $3$-Factor | $P_t / Q_t$ | Bloch–Kato $e_3(\Phi_t)$ | Goncharov $\mathcal{L}_3(Q_t / P_t)$ | Milnor $K_2$ Tame Ramification | Exact $C_{\mathrm{tame}}(\{P_t, Q_t\})$ |
| :---: | :---: | :---: | ---: | :--- | ---: |
| `000` | `3/2` | `+1` (hyperbolic) | `1.136128` | Ramified at $p = 3$ ($\partial_3 = 2$) | $\log 3 = 1.098612$ |
| `001` | `5/3` | `+1` (hyperbolic) | `1.107372` | Ramified at $p = 3, 5$ | $\log 15 = 2.708050$ |
| `010` | `4/3` | `+1` (hyperbolic) | `1.164158` | **Trivial Steinberg class** ($\{4,3\}=0 \in K_2(\mathbb{Q})$) | $0.000000$ |
| `011` | `7/5` | `+1` (hyperbolic) | `1.153156` | Ramified at $p = 5, 7$ | $\log 35 = 3.555348$ |
| `100` | `5/2` | `+1` (hyperbolic) | `0.977513` | Ramified at $p = 5$ ($\partial_5 = 3$) | $\log 5 = 1.609438$ |
| `101` | `8/3` | `+1` (hyperbolic) | `0.955284` | Ramified at $p = 3$ ($\partial_3 = 2$) | $\log 3 = 1.098612$ |
| `110` | `7/3` | `+1` (hyperbolic) | `1.000983` | Unramified at $3$ ($7 \equiv 1$); ramified at $7$ | $\log 7 = 1.945910$ |
| `111` | `12/5` | **`-1` (anisotropic)** | `0.991442` | Ramified at $p = 3, 5$ | $\log 15 = 2.708050$ |

Define Channel B as the window averages of **`B1_BKPf`** ($e_3(\Phi_t)$), **`B2_Gon3`** ($\mathcal{L}_3(Q_t / P_t)$), and **`B3_Tame`** ($C_{\mathrm{tame}}(\{P_t, Q_t\})$), plus the full-window squared convergent trilogarithm $\mathcal{L}_3((Q_{\mathrm{full}}/P_{\mathrm{full}})^2)$ where $P_{\mathrm{full}}/Q_{\mathrm{full}} = [1+c_0; 1+c_1, \dots, 1+c_{63}]$.

> **Theorem 3 (`[P2a]`, `[P]`).** *Let $(c_t)_{t \ge 0}$ be any mechanical Sturmian word of slope $\beta \in (0, 1)$.*
> 1. *(Exact Bloch–Kato $K_3^M(\mathbb{Q})/2$ Hyperbolicity Lock)* For every $\beta < 2/3$ (in particular all six `3x+d` maps, `5x+1`, and carry-free $\mathbb{F}_2[t]$), the $3$-factor `111` is forbidden, so every $3$-fold Pfister form $\Phi_t$ is globally hyperbolic in the Witt ring $W(\mathbb{Q})$ ($e_3(\Phi_t) \equiv +1$, class $0 \in K_3^M(\mathbb{Q})/2$), locking **`B1_BKPf` $\equiv +1$ identically** on every window.
> 2. *(Exact Sturmian Goncharov Trilogarithm & Milnor Tame-Conductor Laws)* For $\beta \in (1/2, 2/3)$ (all `3x+d` maps),
>    $$\mathbb{E}_{\mathrm{Sturm}}[\mathrm{B2\_Gon3}] = (2 - 3\beta)\mathcal{L}_3(3/4) + (2\beta - 1)\bigl(\mathcal{L}_3(5/7) + \mathcal{L}_3(3/7)\bigr) + (1-\beta)\mathcal{L}_3(3/8) \approx 1.047870 \quad (\beta = \beta_3),$$
>    $$\mathbb{E}_{\mathrm{Sturm}}[\mathrm{B3\_Tame}] = (2\beta - 1)\log 245 + (1 - \beta)\log 3 \approx 1.390767 \quad (\beta = \beta_3).$$
>    For $\beta \in (0, 1/3)$ (`5x+1`), $\mathbb{E}_{\mathrm{Sturm}}[\mathrm{B3\_Tame}] = \log 3 + \beta_5 \log(25/9) \approx 1.427511$; for $\beta \in (2/3, 1)$ (`7x+1`), $\mathbb{E}_{\mathrm{Sturm}}[\mathrm{B1\_BKPf}] = 5 - 6\beta_7 \approx 0.155870$ and $\mathbb{E}_{\mathrm{Sturm}}[\mathrm{B3\_Tame}] = (1-\beta_7)\log 735 + (3\beta_7 - 2)\log 15 \approx 2.414405$.
> 3. *(Exact $\mathbb{F}_2[t]$ Landen–Beilinson Golden-Ratio Phase Lock)* For carry-free $\mathbb{F}_2[t]$ ($f \mapsto (t+1)f + 1$, $c_t \equiv 0$), $(\mathrm{B1\_BKPf}, \mathrm{B2\_Gon3}, \mathrm{B3\_Tame}) = (1, \mathcal{L}_3(2/3), \log 3) \approx (1.000000, 1.136128, 1.098612)$ with zero variance, while $Q_{\mathrm{full}}/P_{\mathrm{full}} = F_{64}/F_{65}$ locks the full-window squared trilogarithm to the exact Landen–Beilinson rational zeta multiple:
>    $$\mathcal{L}_3\!\left((Q_{\mathrm{full}}/P_{\mathrm{full}})^2\right) = \mathcal{L}_3(\varphi^{-2}) + O(\varphi^{-128}) = \frac{4}{5}\zeta(3) \approx 0.961645522527675.$$

*Proof.*  
In any mechanical Sturmian word of slope $\beta$, every $m$-factor has Hamming weight $w_m \in \{\lfloor m\beta \rfloor, \lceil m\beta \rceil\}$.  
(1) Since $P_t > Q_t \ge 2$, the three integers $P_t, Q_t, P_t - Q_t$ are strictly positive, so by Proposition 0(2), $e_3(\Phi_t) = -1$ iff $c_t = c_{t+1} = c_{t+2} = 1$. For $\beta < 2/3$, $3\beta < 2$ implies $w_3 \le 2$, forbidding `111` and forcing $e_3(\Phi_t) \equiv +1$.  
(2) For $\beta \in (1/2, 2/3)$, `00` and `111` are forbidden, leaving $\{010, 011, 101, 110\}$ with exact densities $\Pr(101) = 1-\beta$, $\Pr(011) = \Pr(110) = 2\beta - 1$, and $\Pr(010) = 2 - 3\beta$. Weighting the exact table values of $\mathcal{L}_3(Q_t/P_t)$ and $C_{\mathrm{tame}} \in \{0, \log 35, \log 3, \log 7\}$ (noting $\log 35 + \log 7 = \log 245$) yields the stated closed forms. For $\beta < 1/3$, $\Pr(000) = 1-3\beta$ and $\Pr(001) = \Pr(010) = \Pr(100) = \beta$ give $(1-3\beta)\log 3 + \beta(\log 15 + 0 + \log 5) = \log 3 + \beta \log(25/9)$. For $\beta > 2/3$, $\Pr(111) = 3\beta - 2$ and $\Pr(011) = \Pr(101) = \Pr(110) = 1-\beta$ give $\mathbb{E}[e_3] = 1 - 2(3\beta-2) = 5 - 6\beta$ and $\mathbb{E}[C_{\mathrm{tame}}] = (1-\beta)\log(35\cdot 3\cdot 7) + (3\beta-2)\log 15$.  
(3) For $\mathbb{F}_2[t]$, $\deg((t+1)f + 1) = \deg f + 1$ forces $c_t \equiv 0$, locking every $3$-factor to `000` ($3/2$) and the $64$-step convergent to $F_{64}/F_{65} = \varphi^{-1} + O(\varphi^{-128})$; by Proposition 0(3), $\mathcal{L}_3((F_{64}/F_{65})^2) = \mathcal{L}_3(\varphi^{-2}) + O(\varphi^{-128}) = \frac{4}{5}\zeta(3)$. $\square$

---

### 3.2 Complete 12-Ensemble 512-Bit Bulk Results & Bulk $d$-Blindness (`[P2b]`, `[R]`)

Across `12` ensembles $\times$ `2,000` independent Benford-stationary 512-bit windows ($W = 64$, `0` overflows, `0` underflows, `0` carry errors, `0` Hilbert reciprocity errors across all `~2.95M` evaluated symbols), Channel A measures 4-step valuation convergents $p_n/q_n = [v_n; v_{n+1}, v_{n+2}, v_{n+3}]$ via Milnor $K_2$ tame-symbol conductor (`A1_MK2T`), combined Bloch–Kato Hilbert/Pfister sign $\frac{1}{2}((p_n, q_n)_2 + e_3)$ (`A2_BKPf`), and Beilinson regulator energy $D_2\!\left(\frac{p_n + i q_n}{p_n + q_n}\right) + \mathcal{L}_3(q_n/p_n)$ (`A3_Beil`); Channel B measures `B1_BKPf`, `B2_Gon3`, and `B3_Tame`:

| Ensemble | `A1_MK2T` | `A2_BKPf` | `A3_Beil` | `B1_BKPf` | `B2_Gon3` | `B3_Tame` | `c_rate` | `Var(S_64)` | `StVio` | `PfVio` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+1` | `3.5835` | `0.3782` | `1.7185` | `1.0000` | `1.0479` | `1.3921` | `0.5851` | `0.247` | `0` | `0` |
| `3x-1` | `3.5876` | `0.3761` | `1.7163` | `1.0000` | `1.0479` | `1.3918` | `0.5848` | `0.244` | `0` | `0` |
| `3x+5` | `3.5910` | `0.3733` | `1.7173` | `1.0000` | `1.0479` | `1.3902` | `0.5848` | `0.245` | `0` | `0` |
| `3x-5` | `3.5927` | `0.3789` | `1.7166` | `1.0000` | `1.0479` | `1.3897` | `0.5848` | `0.245` | `0` | `0` |
| `3x+7` | `3.5944` | `0.3762` | `1.7167` | `1.0000` | `1.0478` | `1.3907` | `0.5851` | `0.247` | `0` | `0` |
| `3x+11` | `3.5851` | `0.3761` | `1.7167` | `1.0000` | `1.0479` | `1.3911` | `0.5848` | `0.245` | `0` | `0` |
| `5x+1` | `3.5922` | `0.3731` | `1.7173` | `1.0000` | `1.0848` | `1.4278` | `0.3219` | `0.240` | `0` | `0` |
| `7x+1` | `3.6022` | `0.3745` | `1.7161` | `0.1562` | `1.0175` | `2.4145` | `0.8073` | `0.222` | `0` | `2000` |
| `F2[t]` | `3.5772` | `0.3731` | `1.7178` | `1.0000` | `1.1361` | `1.0986` | `0.0000` | `0.000` | `0` | `0` |
| `SyncVM3(0.25)` | `3.5857` | `0.3775` | `1.7178` | `0.7702` | `1.0480` | `1.7731` | `0.5863` | `8.060` | `1413` | `1992` |
| `Geom(1/2)` | `3.5931` | `0.3735` | `1.7169` | `0.7473` | `1.0610` | `1.8438` | `0.4990` | `16.385` | `1811` | `1984` |
| `IID-Carry(a3)` | `3.5983` | `0.3757` | `1.7168` | `0.6028` | `1.0491` | `1.9935` | `0.5826` | `15.038` | `1604` | `2000` |

**Key Findings (`[C]` `[R]`):**
- **Exact Sturmian & $\mathbb{F}_2[t]$ Landen–Beilinson Verification:** `0 / 12,000` Sturmian or Bloch–Kato Pfister violations across all six `3x+d` maps; `3x+1` matches theory (`B2_Gon3 = 1.047890` vs `1.047870`, `B3_Tame = 1.392134` vs `1.390767`); `5x+1` (`B2_Gon3 = 1.084821` vs `1.084831`, `B3_Tame = 1.427763` vs `1.427511`); `7x+1` (`B1_BKPf = 0.156161` vs `0.155870`, `B3_Tame = 2.414504` vs `2.414405`); $\mathbb{F}_2[t]$ locks full-window $\mathcal{L}_3((Q_{\mathrm{full}}/P_{\mathrm{full}})^2) = 0.961645522527675 = \frac{4}{5}\zeta(3)$ (`err = 2.22e-16`); exact **`60.83x`** $\mathrm{Var}(S_{64})$ collapse (`0.2472` vs `15.0383`).
- **Control Separation on Channel B (`3x+1` vs all 6 non-`3x+d` controls):** **`min sep = 103.44 sigma`** (`SyncVM3(0.25)` `103.44 sigma`, `Geom(1/2)` `122.80 sigma`, `IID-Carry(a3)` `165.21 sigma`, `5x+1` `1191.72 sigma`, `F2[t]` `3063.02 sigma`, `7x+1` `3198.39 sigma`).
- **Complete Bulk $d$-Blindness (`[R]`):** Across all $\binom{6}{2} = 15$ pairs of `3x+d` maps, `max|Z_A| = 2.24` and `max|Z_B| = 2.38`; across all 12 ensembles on Channel A, `max|Z_A| = 2.47`. High-altitude Milnor $K_2$/$K_3$, Bloch–Kato Pfister, and Beilinson–Goncharov polylogarithm observables are strictly blind to the additive shift $d$.

---

## 4. Instrument 3: Complete 413-Cycle Primitive Atlas (`[P3]`, `[R]`)

### 4.1 Census, 8 Strictly Cyclic-Rotation-Invariant Motivic/Milnor/Bloch–Kato/Beilinson Observables & Self-Audits

We run the canonical primitive cycle census ($q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, d) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$), recovering the exact `413` primitive cycles (`max_L = 167`, `max_S = 393`, `0` `3x-d StratA` cycles, `11` non-empty disjoint strata, `120` in pooled `3x±d ALL StratB`, `6,017` non-trivial cyclic shifts). For each cyclic index $j \in \{0, \dots, L-1\}$, let $a_j = [\overline{v_j; v_{j+1}, \dots, v_{j+L-1}}] > 1$ denote the exact periodic continued fraction and $P_j / Q_j = [v_j; v_{j+1}, v_{j+2}]$ ($Q_j = v_{j+1} v_{j+2} + 1$, $P_j = v_j Q_j + v_{j+2}$, automatically coprime with $P_j > Q_j$) the exact local $3$-step rational convergent. We evaluate `8` strictly cyclic-rotation-invariant observables:

1. **`O1_Beil`:** Cyclic Beilinson–Bloch–Wigner dilogarithm regulator $\frac{1}{L}\sum_{j=0}^{L-1} D_2\!\left(\frac{a_j + i a_{j+1}}{a_j + a_{j+1}}\right)$.
2. **`O2_Gon3`:** Cyclic Goncharov–Zagier trilogarithm cross-ratio regulator $\frac{1}{L}\sum_{j=0}^{L-1} \mathcal{L}_3(a_j / a_{j+1})$ (exploiting exact inversion symmetry $\mathcal{L}_3(z) = \mathcal{L}_3(1/z)$).
3. **`O3_Tame`:** Cyclic Milnor $K_2^M(\mathbb{Q})$ tame-symbol conductor energy $\frac{1}{L}\sum_{j=0}^{L-1} C_{\mathrm{tame}}(\{P_j, Q_j\})$.
4. **`O4_Hlb2`:** Cyclic Bloch–Kato $2$-adic norm-residue symbol of adjacent Milnor $K_2$ sums $\frac{1}{L}\sum_{j=0}^{L-1} (P_j, Q_j)_2 (P_{j+1}, Q_{j+1})_2 = \frac{1}{L}\sum_{j=0}^{L-1} (\{P_j, Q_j\} + \{P_{j+1}, Q_{j+1}\})_2 \in [-1, 1]$.
5. **`O5_Pfs3`:** Cyclic Bloch–Kato $K_3^M(\mathbb{Q})/2$ $3$-fold Pfister Arason sign $\frac{1}{L}\sum_{j=0}^{L-1} e_3\bigl(\langle\!\langle (-1)^{\mathbf{1}[v_j \le v_{j+1}]} P_j,\; (-1)^{\mathbf{1}[v_{j+1} \le v_{j+2}]} Q_j,\; -(P_j - Q_j) \rangle\!\rangle\bigr) \in [-1, 1]$.
6. **`O6_HlbR`:** Cyclic exact Hilbert ramification count $\frac{1}{L}\sum_{j=0}^{L-1} \#\{p \text{ prime} : (P_j, Q_j)_p = -1\}$ (always an even integer per step by Hilbert reciprocity).
7. **`O7_Blc5`:** Cyclic Bloch–Wigner $5$-term $B_2(\mathbb{C})$ cocycle $L^2$ tension $\frac{1}{L}\sum_{j=0}^{L-1} \sum_{m=1}^5 D_2(w_{j,m})^2$ on the exact $5$-term tuple generated by $x_j = \frac{a_j + i}{a_j + a_{j+1}}$ and $y_j = x_{j+1}$.
8. **`O8_RegD`:** Cyclic lag-1 Goncharov trilogarithm regulator Dirichlet energy $\frac{1}{L}\sum_{j=0}^{L-1} \bigl(\mathcal{L}_3(1/a_j) - \mathcal{L}_3(1/a_{j+1})\bigr)^2$.

**Self-Audits (`0` errors):**
- **Cyclic-Shift Invariance & Live Identity Audits:** **`0 / 6,017`** shift errors (`max_diff = 2.22e-15`); live audits across all `413` primitive cycles yield `0` Hilbert reciprocity errors (every step even), `0` $5$-term Bloch–Wigner $D_2$ errors (`< 1e-12`), and `0` $\mathcal{L}_3$ inversion errors (`< 1e-13`).
- **Arrangement Sensitivity & Sorted-Multiset Positive Control (`N = 413` vs $\mathcal{P}(\mathbf{v})$):** **`8/8`** observables strongly arrangement-sensitive (`n >= 401/413` active cycles each), with sorted-multiset Stouffer $|Z| \in [31.4, 83.2]$:
  `O1_Beil = +52.1`, `O2_Gon3 = +54.4`, `O3_Tame = +31.4`, `O4_Hlb2 = +35.6`, `O5_Pfs3 = -83.2`, `O6_HlbR = +40.4`, `O7_Blc5 = +36.5`, `O8_RegD = -45.2`.

---

### 4.2 Full 176-Cell Stouffer $Z$ Matrix (`11` Disjoint Strata $\times$ `8` Observables $\times$ `2` Nulls)

#### Null 1: Exact Permutation Null $\mathcal{P}(\mathbf{v})$ ($M_{\mathrm{MC}} = 300$)

| Stratum | $N$ | `O1_Beil` | `O2_Gon3` | `O3_Tame` | `O4_Hlb2` | `O5_Pfs3` | `O6_HlbR` | `O7_Blc5` | `O8_RegD` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+d StratA` | `92` | `+0.62` | `+0.48` | `+0.34` | `+1.16` | `-1.11` | `-0.86` | `+0.19` | `-0.28` |
| `3x+d StratB` | `41` | `-0.53` | `-0.46` | `+0.29` | `+0.41` | `-0.34` | `+0.09` | `-0.47` | `+0.57` |
| `3x-d StratB` | `79` | `-0.77` | `-0.81` | `-1.06` | `-0.99` | `+0.93` | `-1.02` | `-0.56` | `+0.67` |
| `5x+d StratA` | `34` | `+0.43` | `+0.20` | `-2.10` | `+0.86` | `-0.07` | `-2.13` | `+0.51` | `-0.27` |
| `5x+d StratB` | `74` | `+0.42` | `+0.45` | `-0.00` | `+0.08` | `-0.77` | `+0.64` | `-0.14` | `-0.32` |
| `5x-d StratA` | `10` | `-1.01` | `-1.01` | `-0.55` | `-1.49` | `+1.60` | `-0.83` | `-0.87` | `+0.73` |
| `5x-d StratB` | `21` | `+1.20` | `+1.23` | `+1.27` | `+0.60` | `+0.33` | `+1.56` | `+1.01` | `-1.22` |
| `7x+d StratA` | `10` | `-0.85` | `-0.75` | `-0.80` | `-1.82` | `+1.35` | `+0.72` | `-0.67` | `+0.77` |
| `7x+d StratB` | `6` | `+1.33` | `+1.23` | `+0.43` | `+0.93` | `-0.97` | `-1.16` | `+0.92` | `-1.26` |
| `7x-d StratA` | `4` | `+1.43` | `+1.45` | `+1.47` | `-0.49` | `-1.30` | `-0.21` | `+1.53` | `-1.54` |
| `7x-d StratB` | `42` | `+0.88` | `+0.89` | `+0.23` | `+1.54` | `-1.90` | `-2.32` | `+0.78` | `-0.84` |
| **`3x±d ALL StratB`** | **`120`** | **`-0.94`** | **`-0.93`** | **`-0.69`** | **`-0.56`** | **`+0.56`** | **`-0.77`** | **`-0.73`** | **`+0.88`** |

#### Null 2: Exact Conditional Geometric Null $\mathcal{G}(L, S)$ ($M_{\mathrm{MC}} = 300$)

| Stratum | $N$ | `O1_Beil` | `O2_Gon3` | `O3_Tame` | `O4_Hlb2` | `O5_Pfs3` | `O6_HlbR` | `O7_Blc5` | `O8_RegD` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x+d StratA` | `92` | `+0.53` | `+0.38` | `+0.16` | `+1.19` | `-0.90` | `-1.13` | `+0.93` | `-0.18` |
| `3x+d StratB` | `41` | `-0.68` | `-0.52` | `+0.37` | `+0.58` | `-0.88` | `+0.75` | `+0.94` | `+0.97` |
| `3x-d StratB` | `79` | `-0.58` | `-0.67` | `-0.88` | `-1.10` | `+0.96` | `-0.43` | `-0.44` | `+0.38` |
| `5x+d StratA` | `34` | `-0.67` | `-0.75` | `-2.05` | `+0.76` | `-0.01` | `-1.52` | `+1.96` | `+0.95` |
| `5x+d StratB` | `74` | `+0.70` | `+0.70` | `+0.44` | `+0.10` | `-0.73` | `-0.32` | `-1.25` | `-0.63` |
| `5x-d StratA` | `10` | `-1.76` | `-1.63` | `-1.21` | `-0.96` | `+0.36` | `-0.98` | `+0.74` | `+1.75` |
| `5x-d StratB` | `21` | `+1.32` | `+1.42` | `+1.46` | `+0.98` | `+0.30` | `+0.33` | `+0.09` | `-1.32` |
| `7x+d StratA` | `10` | `-1.04` | `-0.97` | `-1.25` | `-1.68` | `+0.95` | `-0.96` | `-0.20` | `+1.03` |
| `7x+d StratB` | `6` | `+1.19` | `+1.08` | `+0.76` | `+1.09` | `-0.30` | `-1.29` | `-0.15` | `-1.13` |
| `7x-d StratA` | `4` | `+0.93` | `+0.95` | `+0.94` | `-0.68` | `-0.84` | `-0.37` | `+0.72` | `-0.97` |
| `7x-d StratB` | `42` | `+2.25` | `+2.26` | `+2.11` | `+1.73` | `-1.20` | `-0.69` | `-1.34` | `-2.27` |
| **`3x±d ALL StratB`** | **`120`** | **`-0.86`** | **`-0.85`** | **`-0.49`** | **`-0.55`** | **`+0.27`** | **`+0.10`** | **`+0.19`** | **`+0.87`** |

**Bonferroni Summary (`[R]`):**
- **Null $\mathcal{P}(\mathbf{v})$:** `max|Z| = 2.32` (`7x-d StratB / O6_HlbR`), **`0/88` hits $\ge 3.574$**, **`0/88` hits $\ge 4.026$**; pooled `3x±d ALL StratB` ($N = 120$): **`max|Z| = 0.94`**.
- **Null $\mathcal{G}(L, S)$:** `max|Z| = 2.27` (`7x-d StratB / O8_RegD`), **`0/88` hits $\ge 3.574$**, **`0/88` hits $\ge 4.026$**; pooled `3x±d ALL StratB` ($N = 120$): **`max|Z| = 0.87`**.
- **Combined 176-Cell Audit:** **`0 / 176` hits $\ge 3.574$** and **`0 / 176` hits $\ge 4.026$** — a completely clean global null across all 11 disjoint strata and all 8 motivic/Milnor-$K$/Bloch–Kato/Beilinson observables.

---

## 5. Structural Synthesis & Verdict (`[R]`, `[H]`)

1. **Why Voevodsky Motivic Cohomology / Milnor $K$-Theory / Bloch–Kato / Beilinson Regulators Collapse on Collatz (`[R]`):**  
   Across all three scales—$2$-adic and prime-affine local algebra (`[P1a]`, `[P1b]`), high-altitude 512-bit bulk trajectories (`[P2a]`, `[P2b]`), and the complete `413`-cycle primitive atlas (`[P3]`)—every motivic, Milnor-$K$, Bloch–Kato, and Beilinson-regulator invariant couples to $T_{q,d}$ **exclusively** through:
   - The universal $2$-adic parity-vector bijection $Q_{q,d}^{(k)}$ (strictly identical across all odd $(q, d)$, locking all Hilbert symbols, tame conductors, $3$-fold Pfister Arason signs, and $D_2 + \mathcal{L}_3$ regulators),
   - The prime-affine Schreier scaling isomorphism $\tau_d(x) = dx \pmod p$ (strictly $d$-invariant across all $d \not\equiv 0 \pmod p$, pinning $\mathrm{NR}_p(q, d) = -(2q/p)$ and $\Phi_p^{\mathrm{dir}}(q, d) = -\sin(2\pi (2^{-1}q \bmod p)/p)$),
   - The high-altitude Sturmian carry slope $\beta_q = \{\log_2 q\}$ (strictly blind to $d$ up to $O(2^{-500})$, locking Bloch–Kato $K_3^M(\mathbb{Q})/2$ hyperbolicity `B1_BKPf = +1.0000`, `B2_Gon3 = 1.04787`, and `B3_Tame = 1.39077` identically across all six `3x+d` maps, while $\mathbb{F}_2[t]$ locks to Landen's exact rational zeta value $\mathcal{L}_3(\varphi^{-2}) = \frac{4}{5}\zeta(3)$), and
   - Cycle valuation arrangements statistically indistinguishable from random permutations $\mathcal{P}(\mathbf{v})$ and conditional geometric compositions $\mathcal{G}(L, S)$ (**`0/176` hits $\ge 3.574$**, **`0/176` hits $\ge 4.026$**, `max|Z| = 0.94` ($\mathcal{P}$) and `0.87` ($\mathcal{G}$) on pooled `3x±d ALL StratB`).
2. **Epistemic Boundary (`[H]`):**  
   Although Milnor $K$-theory, Tate's localization sequence, Bloch–Kato Pfister invariants, and Beilinson–Goncharov polylogarithm regulators encode deep arithmetic reciprocity across all places of $\mathbb{Q}$—even cleanly turning $\mathbb{F}_2[t]$ into Landen's exact $\frac{4}{5}\zeta(3)$ regulator and turning the Sturmian `111` prohibition into global $I^3(\mathbb{Q})$ hyperbolicity—evaluating local or cyclic motivic symbols on valuation words $\mathbf{v}$ or carry words $\mathbf{c}$ cannot break $d$-invariance or obstruct the global Diophantine divisibility equation $(2^S - 3^L) x_0 = d \cdot C(\mathbf{v})$.

**Final Verdict for Wave 204B-A (`C483`, Elimination Filter Test `518`):** **`[R]` REFUTED / ELIMINATED** (`0` errors, `8.648s` replay, `0` Lean LOC).

---

## Part II: Continent `C484` (Test `519`) — Hilbert Schemes $\mathrm{Hilb}^n(\mathbb{C}^2)$, Nakajima Heisenberg Algebra & Macdonald–Haiman $q,t$-Catalan Numbers

# Wave 204B-B (`C484`, Elimination Filter Test `519`): Hilbert Schemes of Points on Surfaces $\mathrm{Hilb}^n(\mathbb{C}^2)$, Nakajima–Grojnowski Heisenberg Algebra, Macdonald–Haiman $n!$ Theorem, Diagonal Harmonics & $q,t$-Catalan Numbers Applied to Generalized Collatz Dynamics

**Epistemic Verdict:** **`[R]` ELIMINATED / REFUTED** as a $3x+1$-specific obstruction mechanism (`0 / 176` Bonferroni exceedances across the complete `413`-cycle primitive atlas; complete high-altitude bulk $d$-blindness across all six $3x+d$ maps; exact $2$-adic 5-map conjugacy and prime-affine 3-map $d$-invariance).

**Epistemic Tag Legend:**
- **`[P]`** Proved theorem with complete, self-contained proof in this report.
- **`[C]`** Exact or machine-precision verified computation from the three standalone strict-C11 instruments (`inst1_hilb_haiman.c`, `inst2_bulk_hilb.c`, `inst3_cycle_hilb.c`), replayed end-to-end via `replay.sh` (`3.496s` total wall time, `0` compilation warnings/errors under `-O2 -Wall -Wextra -Werror -std=c11`, `ulimit -v 240000`, `timeout 12s` per binary, `0` audit errors, `0` overflows).
- **`[R]`** Refuted/eliminated candidate mechanism for separating $3x+1$ from $3x+d$ ($d \neq 1$) or constraining primitive Collatz cycles beyond $(L, S)$.
- **`[H]`** Open structural observation.

---

## 1. Executive Summary & Architectural Verdict

Wave 204B-B (`C484`, Test `519`) evaluates whether the central algebraic-geometric and combinatorial invariants of **Hilbert schemes of points on $\mathbb{C}^2$** — **torus-fixed-point localization** on $\mathrm{Hilb}^n(\mathbb{C}^2)$, **Ellingsrud–Strømme / Białynicki-Birula Betti polynomials** and **Göttsche's generating function**, the **Nakajima–Grojnowski Heisenberg algebra** $[P_m, P_k] = m \delta_{m+k, 0} \mathrm{Id}$ on Fock space $\bigoplus_n H^*(\mathrm{Hilb}^n(\mathbb{C}^2))$, **Haiman's $n!$ theorem** ($\dim M_\mu = n!$), **Diagonal Harmonics** ($\dim \mathrm{DH}_n = (n+1)^{n-1}$), and **Garsia–Haiman / Haglund $q,t$-Catalan polynomials** $C_n(q, t)$ — detect any $d$-specific or $3x+1$-specific obstruction in the accelerated Collatz family $T_{q,d}(x) = (qx+d)/2^{v_2(qx+d)}$.

Across all three orthogonal scales (exact local/prime-affine algebra, high-altitude 512-bit bulk dynamics, and the complete 413-cycle primitive atlas), the evidence is unambiguous:

1. **Exact $\mathrm{Hilb}^n(\mathbb{C}^2)$ / Nakajima / Haiman / $q,t$-Catalan Engine & Algebraic Rigidity (`inst1_hilb_haiman.c` — `[P1a]`, `[P1b]`, `[C]`):**
   - Verified `44` torus fixed points $I_\mu \in \mathrm{Hilb}^n(\mathbb{C}^2)$ ($n = 1 \dots 7$: smoothness $\dim T_\mu = 2n$, holomorphic symplectic pairing $w_1(s) w_2(s) = t_1 t_2$, Calabi–Yau hook specialization $\pm h(s)$, and exact hook-sum identity $\sum h(s) = n + n(\mu) + n(\mu')$) and exact match of Ellingsrud–Strømme / Białynicki-Birula Betti polynomials $P_q(\mathrm{Hilb}^n) = \sum_{\mu \vdash n} q^{2(n - \ell(\mu))}$ against Göttsche's generating function $\prod_{m \ge 1}(1 - q^{2m-2} z^m)^{-1}$ for all $n = 1 \dots 12$ (`0` errors).
   - Verified `1,900` Nakajima–Grojnowski Heisenberg commutators $[P_m, P_k] = m \delta_{m+k, 0}\mathrm{Id}$, `3,600` Fock-space adjointness identities $\langle P_m u, v \rangle = \langle u, P_{-m} v \rangle$, and `139` Virasoro degree eigen-checks $L_0 |\lambda\rangle = |\lambda||\lambda\rangle$ ($n \le 10$, `0` errors).
   - Directly verified **Haiman's $n!$ theorem** $\dim M_\mu = n!$ and bigraded conjugate duality $\mathrm{Hilb}(M_{\mu'}; q, t) = \mathrm{Hilb}(M_\mu; t, q)$ across all `11` partitions of $n = 1 \dots 4$ by exact modular partial-derivative row-echelon BFS over $\mathbb{F}_{998244353}$ (`0` errors).
   - Verified exact equality between the **Garsia–Haiman $\mathrm{Hilb}^n(\mathbb{C}^2)$ rational-function localization** $C_n^{\mathrm{GH}}(q, t)$ (interpolated exactly over $\mathbb{F}_{998244353}$ with `10` off-grid pole-free checks per $n$) and independent **Haglund $(\mathrm{area}, \mathrm{bounce})$** and **$(\mathrm{area}, \mathrm{dinv})$** Dyck-path enumerations for $n = 1 \dots 6$, alongside $q \leftrightarrow t$ symmetry, Catalan specialization $C_n(1, 1) \in \{1, 2, 5, 14, 42, 132\}$, Carlitz–Riordan recurrence $C_n(q, 1)$, MacMahon specialization $q^{\binom{n}{2}} C_n(q, q^{-1}) = \frac{1}{[n+1]_q}\binom{2n}{n}_q$, and exact Parking-Function Diagonal Harmonics dimensions $(n+1)^{n-1} \in \{1, 3, 16, 125, 1296\}$ with bigraded $q \leftrightarrow t$ symmetry for $n = 1 \dots 5$ (`0` errors).
   - **`[P1a]` Exact 5-Map $2$-Adic Conjugacy:** Every $\mathrm{Hilb}^k(\mathbb{C}^2)$ Białynicki-Birula codimension, Haiman alternant degree $n(\mu')$, Nakajima centralizer norm $z_\mu$, and Dyck-path area evaluated on $k$-step $2$-adic parity words is **100% identical** across `(3x+1, 3x-1, 3x+5, 5x+1, 7x+1)` for all $k \in \{3, 4, 5, 6, 7\}$ (`0` errors).
   - **`[P1b]` Prime-Affine Schreier $\mathrm{Hilb}^p$ / $(q,t)$-Transfer Rigidity:** Across all `10` primes $p \in [11, 43]$, scaling $x \mapsto (d_2 d_1^{-1}) x \pmod p$ enforces **exact 3-map $d$-invariance** `3x+1 == 3x-1 == 3x+5` (`10/10` exact permutation similarity, exact Berkowitz characteristic polynomials of $A_p$ and $H_p(1, 2) = P_{g_0} + 2 P_{g_1}$ mod two large primes, and exact $\mathrm{Hilb}^p(\mathbb{C}^2)$ torus fixed points $(I_{\lambda(g_0 g_1)}, I_{\lambda([g_0, g_1])})$), while $H_p(1, 2)$ cleanly separates `5x+1`, `7x+1`, and Abelian `3x+p` on `10/10` primes (`0` errors).
2. **High-Altitude 512-Bit Bulk Dynamics (`inst2_bulk_hilb.c` — `[P2]`, `[C]`):**
   - Across `12` ensembles $\times$ `2,000` Benford-stationary 512-bit windows (`24,000` windows, `0` overflows, `0` audit errors):
   - **Complete Bulk $d$-Blindness Certified:** All five $3x+d$ siblings (`3x-1, 3x+5, 3x-5, 3x+7, 3x+11`) are statistically indistinguishable from `3x+1` across all `40` Welch $t$-tests on both Channel A and Channel B, with $\max |t| = 2.53$.
   - **Exact Analytical Laws & Positive Controls Confirmed:** Channel A matches exact i.i.d. $\mathrm{Geom}(1/2)$ laws ($\mathbb{E}[\mathrm{A1\_BB}] = 3/2$, $\mathbb{E}[\mathrm{A2\_Haim}] = 17/8$, $\mathbb{E}[\mathrm{A3\_Nak}] = 4/9$) while separating rate-matched correlated `SyncVM3(0.25)` at $t = +63.19, +60.97, +36.36$. Channel B confirms the exact $\mathbb{F}_2[t]$ phase lock (`0 / 128,000` nonzero carries), exact Sturmian forbidden factors (`0` occurrences of `00`, `0` of `111`, `0` balance violations across `768,000` steps of all `6` $3x+d$ maps), exact Sturmian $q,t$-Catalan Dyck laws ($\mathbb{E}[\mathrm{area}] = 25a_3 - 10 \approx 4.6241$, $\mathbb{E}[|\mathrm{bounce}-\mathrm{area}|] = 19 - 28a_3 \approx 2.6210$, $\mathbb{E}[\mathrm{dinv}] = 26 - 33a_3 \approx 6.6962$), and separates rate-matched `IID-Carry(a3)` ($t(\text{rate}) = +0.45$) at $t(\mathrm{B2\_qtDef}) = +189.48$ and $t(\mathrm{B4\_HilbV}) = +72.91$.
3. **Complete 413-Cycle Primitive Atlas (`inst3_cycle_hilb.c` — `[P3]`, `[C]`, `[R]`):**
   - Exact canonical census reproduced (`413` primitive cycles, $\max L = 167$, $\max S = 393$, `0` `3x-d StratA` cycles, `11` non-empty disjoint strata, `120` cycles in pooled `3x±d ALL StratB`).
   - All self-audits passed with `0` errors: **`0 / 6,017`** cyclic-shift invariance errors (`48,136` invariance checks, max discrepancy $< 10^{-12}$), and **`8 / 8`** arrangement sensitivity on the sorted-multiset positive control (`|Z_sorted| in [12.0, 74.9]`).
   - **Full `176`-Cell Stouffer $Z$ Matrix (`11` disjoint strata $\times$ `8` observables $\times$ `2` nulls $\mathcal{P}(\mathbf{v}), \mathcal{G}(L, S)$):** **`0 / 176`** exceedances at threshold `3.574` and **`0 / 176`** exceedances at Bonferroni $\alpha = 0.01$ threshold `4.026` ($\max |Z| = 2.99$ under $\mathcal{P}(\mathbf{v})$, $\max |Z| = 1.88$ under $\mathcal{G}(L, S)$). Pooled `3x±d ALL StratB` (`120` cycles): $\max |Z| = 1.30$ under $\mathcal{P}(\mathbf{v})$, $\max |Z| = 0.89$ under $\mathcal{G}(L, S)$.
   - **Final Verdict (`[R]`):** Mechanism **`C484` is eliminated `[R]`**.

---

## 2. Instrument 1: Exact $\mathrm{Hilb}^n(\mathbb{C}^2)$, Nakajima–Grojnowski, Haiman $n!$ & $q,t$-Catalan Engine (`[P1a]`, `[P1b]`, `[C]`)

### 2.1 Torus-Fixed-Point Localization, Białynicki-Birula Betti Polynomials & Göttsche's Formula (`[C]`)

Under the torus $T = (\mathbb{C}^*)^2$ acting on $\mathbb{C}^2$, the fixed points of $\mathrm{Hilb}^n(\mathbb{C}^2)$ are monomial ideals $I_\mu$ indexed by partitions $\mu \vdash n$ (French convention: cells $s = (i, j)$ with $0 \le i < \ell(\mu)$, $0 \le j < \mu_i$, arm $a(s) = \mu_i - 1 - j$, leg $l(s) = \mu'_j - 1 - i$, co-arm $a'(s) = j$, co-leg $l'(s) = i$). The $T$-character of the tangent space at $I_\mu$ is
$$T_\mu \mathrm{Hilb}^n(\mathbb{C}^2) = \sum_{s \in \mu} \left( t_1^{-l(s)} t_2^{a(s)+1} + t_1^{l(s)+1} t_2^{-a(s)} \right).$$
Instrument 1 exhaustively verifies for every $\mu \vdash n$ ($n = 1 \dots 12$; `44` fixed points for $n \le 7$, `272` partitions for $n \le 12$, `0` errors):
1. **Smoothness & Holomorphic Symplectic Structure:** $\dim_{\mathbb{C}} T_\mu \mathrm{Hilb}^n = 2n$ and every weight pair multiplies to $t_1 t_2$ (trivial canonical bundle on the Calabi–Yau subtorus $t_1 t_2 = 1$, where the weights specialize to $\pm h(s) u$ with $h(s) = a(s) + l(s) + 1$, satisfying $\sum_{s \in \mu} h(s) = n + n(\mu) + n(\mu')$).
2. **Ellingsrud–Strømme / Białynicki-Birula Betti Polynomials vs Göttsche's Formula:** Under the one-parameter subgroup $\lambda(t) = (t^1, t^M)$ ($M > n$), $t_1^{-l(s)} t_2^{a(s)+1}$ has positive weight $-l(s) + M(a(s)+1) > 0$, while $t_1^{l(s)+1} t_2^{-a(s)}$ has negative (repelling) weight iff $a(s) > 0$, yielding exactly $n - \ell(\mu)$ repelling directions at $I_\mu$. Thus $P_q(\mathrm{Hilb}^n(\mathbb{C}^2)) = \sum_{\mu \vdash n} q^{2(n - \ell(\mu))}$ matches the formal power-series expansion of Göttsche's generating function
   $$\sum_{n=0}^{\infty} P_q(\mathrm{Hilb}^n(\mathbb{C}^2)) z^n = \prod_{m \ge 1} \frac{1}{1 - q^{2m-2} z^m}$$
   coefficient-by-coefficient for all $n = 1 \dots 12$ (`0` errors; e.g., $P_q(\mathrm{Hilb}^4) = 1 + q^2 + 2q^4 + q^6$, $\chi(\mathrm{Hilb}^7) = 15$, $\chi(\mathrm{Hilb}^{12}) = 77$).

### 2.2 Nakajima–Grojnowski Heisenberg Algebra on Fock Space (`[C]`)

On the Fock space $\mathcal{F} = \bigoplus_{n \ge 0} H^*(\mathrm{Hilb}^n(\mathbb{C}^2)) \cong \mathbb{Q}[p_1, p_2, \dots]$ with orthogonal partition basis $|\lambda\rangle$ and inner product $\langle \lambda | \mu \rangle = \delta_{\lambda\mu} z_\lambda$ ($z_\lambda = \prod_k k^{m_k} m_k!$), the Nakajima creation ($P_{-m} = p_m$) and annihilation ($P_m = m \partial/\partial p_m$) operators are verified explicitly with `0` errors across:
- **`1,900` exact commutator checks** $[P_m, P_k] |\lambda\rangle = m \delta_{m+k, 0} |\lambda\rangle$ for all $|\lambda| \le 5$ and $1 \le |m|, |k| \le 5$;
- **`3,600` exact adjointness checks** $\langle P_m u, v \rangle = \langle u, P_{-m} v \rangle$ for all $|u|, |v| \le 6$ and $m \in \{1, 2, 3, 4\}$;
- **`139` Virasoro degree eigen-checks** $L_0 |\lambda\rangle = \left(\sum_{m \ge 1} P_{-m} P_m\right) |\lambda\rangle = |\lambda| \cdot |\lambda\rangle$ across all partitions of $n \le 10$.

### 2.3 Direct Verification of Haiman's $n!$ Theorem, $q,t$-Catalan Localization & Diagonal Harmonics (`[C]`)

1. **Direct Algebraic Proof-Check of Haiman's $n!$ Theorem ($n = 1 \dots 4$):** For every partition $\mu \vdash n$ (`11` partitions total), Instrument 1 constructs the exact alternant $\Delta_\mu(x, y) = \det\left(x_r^{a'(s_c)} y_r^{l'(s_c)}\right)_{1 \le r, c \le n}$ over $\mathbb{F}_{998244353}$ and computes the exact partial-derivative span $M_\mu = \mathrm{span}\{\partial_x^\alpha \partial_y^\beta \Delta_\mu\}$ via row-echelon BFS. Every partition yields $\dim M_\mu = n!$ (`1, 2, 6, 24`) and exact conjugate bigraded duality $\mathrm{Hilb}(M_{\mu'}; q, t) = \mathrm{Hilb}(M_\mu; t, q)$ (`0` errors).
2. **Exact Garsia–Haiman $\mathrm{Hilb}^n(\mathbb{C}^2)$ Localization vs Haglund Dyck-Path $q,t$-Catalan ($n = 1 \dots 6$):** For each $n \in \{1, \dots, 6\}$, the rational localization sum
   $$C_n^{\mathrm{GH}}(q, t) = \sum_{\mu \vdash n} \frac{t^{2 n(\mu)} q^{2 n(\mu')} (1-t)(1-q) \Pi_\mu(q, t) B_\mu(q, t)}{\prod_{s \in \mu} (q^{a(s)} - t^{l(s)+1})(t^{l(s)} - q^{a(s)+1})}$$
   is evaluated on a pole-free $(D+1)\times(D+1)$ grid in $\mathbb{F}_{998244353}^2$ ($D = \binom{n}{2}$), recovered as an exact bivariate polynomial by 2D Lagrange interpolation, verified on `10` independent off-grid points (`0` pole hits, `0` discrepancies), and verified identically equal to both independent Haglund Dyck-path enumerations $\sum_{\pi \in \mathcal{D}_n} q^{\mathrm{area}(\pi)} t^{\mathrm{bounce}(\pi)}$ and $\sum_{\pi \in \mathcal{D}_n} q^{\mathrm{dinv}(\pi)} t^{\mathrm{area}(\pi)}$ (`0` errors):

| $n$ | $C_n(1, 1)$ | GH $\equiv$ Haglund $(a,b)$ $\equiv$ $(a,d)$ | $C_n(q,t) = C_n(t,q)$ | Carlitz $C_n(q,1)$ & MacMahon $q^{\binom{n}{2}} C_n(q, q^{-1})$ | $\dim \mathrm{DH}_n = (n+1)^{n-1}$ | $\mathrm{DH}_n(q,t) = \mathrm{DH}_n(t,q)$ |
|---:|---:|:---:|:---:|:---:|---:|:---:|
| 1 | 1 | EXACT | EXACT | EXACT | 1 | EXACT |
| 2 | 2 | EXACT | EXACT | EXACT | 3 | EXACT |
| 3 | 5 | EXACT | EXACT | EXACT | 16 | EXACT |
| 4 | 14 | EXACT | EXACT | EXACT | 125 | EXACT |
| 5 | 42 | EXACT | EXACT | EXACT | 1296 | EXACT |
| 6 | 132 | EXACT | EXACT | EXACT | — | — |

### 2.4 Theorem `[P1a]`: Exact 5-Map $2$-Adic Ruler-Word $\mathrm{Hilb}^n$ / Nakajima / Dyck Conjugacy

**Theorem `[P1a]`:** *For every odd $q, d \in \mathbb{Z}_2^\times$ and every precision $k \ge 1$, the $k$-step parity-word map $\Phi_{q,d}^{(k)} : \mathbb{Z}/2^k\mathbb{Z} \to \{0,1\}^k$ induced by $C_{q,d}(x) = x/2$ ($x$ even), $(qx+d)/2$ ($x$ odd) is a bijection mapping odd residues $(\mathbb{Z}/2^k\mathbb{Z})^\times$ bijectively onto $\{1\} \times \{0,1\}^{k-1}$. Consequently, for ANY functor $w \mapsto I_{\mu(w)} \in \mathrm{Hilb}^k(\mathbb{C}^2)$ or $w \mapsto \pi(w) \in \mathcal{D}_{k+1}$ evaluated on $k$-step $2$-adic parity/ruler words, the complete multiset of Białynicki-Birula codimensions $k - \ell(\mu)$, Haiman degrees $n(\mu')$, Nakajima norms $z_\mu$, and Haglund Dyck-path areas over $(\mathbb{Z}/2^k\mathbb{Z})^\times$ is identically equal across all odd $(q, d)$.*

*Proof:* Base case $k = 1$: $\Phi_{q,d}^{(1)}(x) = x \bmod 2$ is the identity bijection on $\mathbb{Z}/2\mathbb{Z}$. Inductive step: assume $\Phi_{q,d}^{(k-1)}$ is a bijection on $\mathbb{Z}/2^{k-1}\mathbb{Z}$. Partition $\mathbb{Z}/2^k\mathbb{Z}$ into even residues $2m$ and odd residues $2m+1$ ($0 \le m < 2^{k-1}$). Then $C_{q,d}(2m) = m$ covers $\mathbb{Z}/2^{k-1}\mathbb{Z}$ bijectively with leading bit $0$, while since $q$ is odd and $q+d$ is even, $C_{q,d}(2m+1) = qm + (q+d)/2 \bmod 2^{k-1}$ is an affine bijection of $\mathbb{Z}/2^{k-1}\mathbb{Z}$ with leading bit $1$. Combining both halves yields a bijection $\Phi_{q,d}^{(k)} : \mathbb{Z}/2^k\mathbb{Z} \xrightarrow{\sim} \{0,1\}^k$, with explicit conjugacy $\pi_{q,d}^{(k)} = (\Phi_{3,1}^{(k)})^{-1} \circ \Phi_{q,d}^{(k)}$. Every word-based $\mathrm{Hilb}^k$ / Nakajima / Dyck invariant therefore has identical pushforward multiset for all odd $(q, d)$. $\square$

**Computational Audit (`[C]`):** Verified exhaustively across $k \in \{3, 4, 5, 6, 7\}$ and all `5` maps `(3x+1, 3x-1, 3x+5, 5x+1, 7x+1)` using run-length partitions $\mu(w) \vdash k$ and height-tracking Dyck paths $\pi(w) \in \mathcal{D}_{k+1}$ (`0` errors):

| Level $k$ | Odd Residues | 5-Map Multiset Match | $\sum (k - \ell(\mu))$ | $\sum n(\mu')$ | $\sum z_\mu$ | $\sum \mathrm{area}(\pi)$ |
|---:|---:|:---:|---:|---:|---:|---:|
| 3 | 4 | **5/5 EXACT** | 4 | 5 | 13 | 13 |
| 4 | 8 | **5/5 EXACT** | 12 | 17 | 54 | 37 |
| 5 | 16 | **5/5 EXACT** | 32 | 49 | 235 | 99 |
| 6 | 32 | **5/5 EXACT** | 80 | 129 | 1286 | 252 |
| 7 | 64 | **5/5 EXACT** | 192 | 321 | 8019 | 622 |

### 2.5 Theorem `[P1b]`: Prime-Affine Schreier $\mathrm{Hilb}^p$ / $(q,t)$-Transfer Rigidity

**Theorem `[P1b]`:** *Let $p$ be an odd prime with $p \nmid q$, and let $g_0(x) = 2^{-1}x$, $g_1^{(q,d)}(x) = 2^{-1}(qx+d)$ act on $\mathbb{F}_p$. For any $d_1, d_2 \in \mathbb{F}_p^\times$ and weights $q_0, t_0$, the multiplicative scaling permutation $\sigma(x) = (d_2 d_1^{-1}) x \pmod p$ conjugates $g_0 \mapsto g_0$ and $g_1^{(q, d_1)} \mapsto g_1^{(q, d_2)}$, hence:*
1. *$P_\sigma (q_0 P_{g_0} + t_0 P_{g_1^{(q, d_1)}}) P_\sigma^{-1} = q_0 P_{g_0} + t_0 P_{g_1^{(q, d_2)}}$, enforcing exact characteristic-polynomial invariance across all $d \not\equiv 0 \pmod p$.*
2. *Every group word in $\langle g_0, g_1^{(q,d)} \rangle$ has identical cycle-type partition $\lambda \vdash p$, hence identical torus fixed point $I_\lambda \in \mathrm{Hilb}^p(\mathbb{C}^2)$ across all $d \not\equiv 0 \pmod p$.*
3. *In particular, the commutator satisfies $[g_0, g_1^{(q,d)}](x) = x - d/4 \pmod p$, which yields the maximal-codimension fixed point $I_{(p)} \in \mathrm{Hilb}^p(\mathbb{C}^2)$ (BB codimension $p - 1$) for all $d \not\equiv 0 \pmod p$, collapsing to the zero-codimension fixed point $I_{(1^p)}$ (BB codimension $0$) precisely on the Abelian degeneration $d \equiv 0 \pmod p$ (`3x+p`).*

*Proof:* Direct evaluation gives $\sigma(g_0(x)) = g_0(\sigma(x))$ and $\sigma(g_1^{(q,d_1)}(x)) = (d_2 d_1^{-1}) 2^{-1}(qx + d_1) = 2^{-1}(q \sigma(x) + d_2) = g_1^{(q, d_2)}(\sigma(x))$, proving (1) and (2). For (3), $g_1^{-1}(x) = q^{-1}(2x - d)$, $g_0^{-1} g_1^{-1}(x) = q^{-1}(4x - 2d)$, $g_1 g_0^{-1} g_1^{-1}(x) = 2x - d/2$, and $g_0 g_1 g_0^{-1} g_1^{-1}(x) = x - d/4 \pmod p$. When $d \not\equiv 0 \pmod p$, translation by $-d/4$ is a single $p$-cycle of type $(p)$ (codimension $p - 1$); when $d \equiv 0 \pmod p$, it is the identity of type $(1^p)$ (codimension $0$). $\square$

**Computational Audit (`[C]`):** Across all `10` primes $p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$ via division-free Berkowitz characteristic polynomials verified modulo two large primes ($998244353$ and $1004535809$, with exact trace audit) plus direct entry-by-entry permutation similarity (`0` errors):
- **Exact 3-Map $d$-Invariance (`3x+1 == 3x-1 == 3x+5`):** **`10/10` primes EXACT** for similarity, $A_p$, $H_p(1, 2) = P_{g_0} + 2 P_{g_1}$, and $(I_{\lambda(g_0 g_1)}, I_{\lambda([g_0, g_1])}) \in \mathrm{Hilb}^p(\mathbb{C}^2)^2$.
- **Separation vs `(5x+1, 7x+1, 3x+p)`:** $H_p(1, 2)$ separates **`10/10, 10/10, 10/10`**; unweighted $A_p$ separates `9/10, 10/10, 10/10` (recovering the exact $p = 11$ unweighted coincidence $3 \cdot 5 \equiv 2^2 \pmod{11}$); the $\mathrm{Hilb}^p$ fixed-point pair $(I_{\lambda(g_0 g_1)}, I_{\lambda([g_0, g_1])})$ separates `7/10, 7/10, 10/10`.

---

## 3. Instrument 2: High-Altitude 512-Bit Bulk $\mathrm{Hilb}^n$, Nakajima & $q,t$-Catalan Dynamics (`[P2]`, `[C]`)

### 3.1 Exact Analytical Bulk Laws (`[P2]`)

Initialize $x_0$ as a Benford-stationary, $2$-adic Haar-uniform 320-bit odd integer, apply a 16-step burn-in, and record a 64-step measurement window inside exact 512-bit arithmetic (`2,000` windows $\times$ `12` ensembles = `24,000` windows, `0` overflows). At step $t$, record valuation $v_t = v_2(q x_t + d) \ge 1$ and MSB carry $c_t = (\lfloor \log_2(qx_t + d) \rfloor - \lfloor \log_2 x_t \rfloor) - \lfloor \log_2 q \rfloor \in \{0, 1\}$.

**Theorem `[P2a]` (Channel A Exact i.i.d. $\mathrm{Geom}(1/2)$ $\mathrm{Hilb}^4$ & Nakajima Laws):**
*Let $b_t = \mathbf{1}_{v_t = 1} \in \{0, 1\}$, and map each sliding 4-step word $w_t = (b_t, b_{t+1}, b_{t+2}, b_{t+3}) \in \{0,1\}^4$ to its run-length partition $\mu(w_t) \vdash 4$ (torus fixed point $I_{\mu(w_t)} \in \mathrm{Hilb}^4(\mathbb{C}^2)$). Under $2$-adic Haar stationarity ($v_t \stackrel{\text{iid}}{\sim} \mathrm{Geom}(1/2)$, so $w_t$ is uniform on $\{0, 1\}^4$):*
1. *Białynicki-Birula codimension (`A1_BB`):* $4 - \ell(\mu(w_t)) = \sum_{j=0}^2 \mathbf{1}_{b_{t+j} = b_{t+j+1}}$ has exact expectation $\mathbb{E}[\mathrm{A1\_BB}] = \frac{24}{16} = \frac{3}{2} = 1.5000$ (rising to $3 \cdot \frac{5}{8} = \frac{15}{8} = 1.8750$ on `SyncVM3(0.25)`).
2. *Haiman alternant degree (`A2_Haim`):* $n(\mu(w_t)') = \sum_r \binom{\mu_r}{2}$ takes the five distinct values $\{6, 3, 2, 1, 0\}$ on $\{(4), (3,1), (2,2), (2,1,1), (1^4)\}$ with multiplicities $(2, 4, 2, 6, 2)$ out of $16$, giving $\mathbb{E}[\mathrm{A2\_Haim}] = \frac{34}{16} = \frac{17}{8} = 2.1250$.
3. *Nakajima–Grojnowski Heisenberg two-point energy (`A3_Nak`):* By $[P_m, P_{-k}] = m \delta_{m,k} \mathrm{Id}$ and $P_m |0\rangle = 0$, the exact vacuum expectation $\langle 0 | P_{v_{t+1}} P_{-v_t} | 0 \rangle = v_t \, \delta_{v_t, v_{t+1}}$ has exact $\mathrm{Geom}(1/2)$ expectation
   $$\mathbb{E}_{\mathrm{Geom}(1/2)}[\mathrm{A3\_Nak}] = \sum_{k=1}^\infty k \cdot 2^{-2k} = \frac{1/4}{(1 - 1/4)^2} = \frac{4}{9} \approx 0.44444$$
   (rising to $\frac{5}{16} + \frac{5}{4}(\frac{4}{9} - \frac{1}{4}) = \frac{5}{9} \approx 0.55556$ on `SyncVM3(0.25)`). $\square$

**Theorem `[P2b]` (Exact $\mathbb{F}_2[t]$ Phase Lock & High-Altitude Sturmian $q,t$-Catalan Dyck Law):**
*Map each sliding 5-step carry block $w_t = (c_t, \dots, c_{t+4}) \in \{0, 1\}^5$ to a genuine Dyck path $\pi(w_t) \in \mathcal{D}_6$ via the height-tracking area sequence $a_0 = 0$, $a_j = a_{j-1} + 1$ ($c_{t+j-1} = 1$), $\max(0, a_{j-1} - 1)$ ($c_{t+j-1} = 0$).*
1. *Carry-free $\mathbb{F}_2[t]$ Phase Lock:* Since $\deg((t+1)f(t)+1) = \deg f + 1$ identically, $c_t \equiv 0$, forcing $a = (0,0,0,0,0,0)$ on 100% of blocks: $\mathrm{B1\_Area} = 0$, $\mathrm{B2\_qtDef} = |\mathrm{bounce} - \mathrm{area}| = 15$, $\mathrm{B3\_Dinv} = 15$, and $\mathrm{B4\_HilbV} = \mathrm{Var}(\log \chi(\mathrm{Hilb}^{k_b})) = 0$.
2. *Sturmian $3x+d$ Bulk Law:* For $x_t > 2^{240}$ and $|d| \le 11$, the Benford phase $\theta_t = \{\log_2 x_t\}$ rotates by $a_3 = \log_2(3/2) \approx 0.58496250$ up to $O(2^{-240})$, making $c_t = \mathbf{1}_{\theta_t \in [1 - a_3, 1)}$ a Sturmian word of slope $a_3$ (forbidding `00` and `111`, and confining every 8-step block sum $k_b$ to $\{4, 5\}$). The 5-step partition of $[0, 1)$ by $\{-k a_3 \bmod 1\}_{k=1}^5$ admits exactly `6` Sturmian factors:
   - `01010` (measure $3 - 5a_3$): $(\mathrm{area}, \mathrm{bounce}, \mathrm{dinv}) = (2, 9, 10)$, defect $7$;
   - `01011`, `01101`, `10110`, `11010` (each measure $2a_3 - 1$): $(\mathrm{area}, \mathrm{bounce}, \mathrm{dinv}) = (4, 8, 5), (6, 7, 4), (5, 5, 6), (7, 4, 7)$, defects $4, 1, 0, 3$;
   - `10101` (measure $2 - 3a_3$): $(\mathrm{area}, \mathrm{bounce}, \mathrm{dinv}) = (3, 6, 9)$, defect $3$.
   Weighting by exact interval lengths gives the exact closed-form laws on **all six $3x+d$ maps**:
   $$\mathbb{E}_{3x+d}[\mathrm{B1\_Area}] = 25 a_3 - 10 \approx 4.62406, \quad \mathbb{E}_{3x+d}[\mathrm{B2\_qtDef}] = 19 - 28 a_3 \approx 2.62105, \quad \mathbb{E}_{3x+d}[\mathrm{B3\_Dinv}] = 26 - 33 a_3 \approx 6.69624.$$
   Because the $d$-perturbation is $O(|d|/x_t) < 2^{-240}$ on $\theta_t$ and identically zero on $2$-adic Haar measure for $v_t$, **complete bulk $d$-blindness holds across all six $3x+d$ maps**. $\square$

### 3.2 Complete 12-Ensemble High-Altitude Bulk Results (`[C]`)

| Ensemble (`N=2,000`) | `A1_BB` | `A2_Haim` | `A3_Nak` | `B1_Area` | `B2_qtDf` | `B3_Dinv` | `B4_HilbV` | `B_rate` | $\max |t|$ vs `3x+1` (A / B) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`3x+1`** (baseline) | 1.4923 | 2.1072 | 0.4410 | 4.6239 | 2.6205 | 6.6955 | 0.02757 | 0.5852 | — / — |
| `3x-1` | 1.5040 | 2.1296 | 0.4425 | 4.6238 | 2.6206 | 6.6952 | 0.02777 | 0.5847 | 1.93 / 2.07 |
| `3x+5` | 1.4973 | 2.1200 | 0.4447 | 4.6247 | 2.6203 | 6.6955 | 0.02759 | 0.5852 | 1.25 / 0.54 |
| `3x-5` | 1.5026 | 2.1287 | 0.4462 | 4.6264 | 2.6196 | 6.6948 | 0.02770 | 0.5849 | 1.77 / 1.63 |
| `3x+7` | 1.4949 | 2.1105 | 0.4426 | 4.6239 | 2.6210 | 6.6960 | 0.02772 | 0.5848 | 0.57 / 1.56 |
| `3x+11` | 1.5063 | 2.1373 | 0.4438 | 4.6235 | 2.6219 | 6.6967 | 0.02765 | 0.5850 | 2.53 / 0.86 |
| `5x+1` | 1.4980 | 2.1210 | 0.4435 | 1.6096 | 8.5617 | 10.7806 | 0.04522 | 0.3218 | 1.15 / **4136.16** |
| `7x+1` | 1.4991 | 2.1226 | 0.4438 | 10.1831 | 7.2934 | 2.3120 | 0.02695 | 0.8076 | 1.26 / **3029.74** |
| `F2[t]` | 1.4986 | 2.1227 | 0.4419 | 0.0000 | 15.0000 | 15.0000 | 0.00000 | 0.0000 | 1.29 / **10507.53** |
| `SyncVM3(0.25)` | 1.8758 | 2.8995 | 0.5554 | 7.3447 | 6.5650 | 4.8516 | 0.28849 | 0.6511 | **63.19** / **182.75** |
| `Geom(1/2)` | 1.5051 | 2.1324 | 0.4447 | 4.8150 | 6.4921 | 7.1728 | 0.37161 | 0.5009 | 2.12 / **203.99** |
| `IID-Carry(a3)` | 1.5077 | 2.1415 | 0.4447 | 6.1759 | 6.3286 | 5.8704 | 0.33504 | 0.5859 | 2.84 / **189.48** |

**Bulk Audit Summary (`[C]`):** `0` 512-bit overflows; `0 / 128,000` nonzero carries in `F2[t]`; `0` occurrences of `00`, `0` of `111`, and `0` Sturmian balance violations across all `6` $3x+d$ maps (`768,000` steps); $\max |t| = 2.53$ across all `40` sibling comparisons against `3x+1` (**bulk $d$-blindness certified**); `SyncVM3(0.25)` separated across all 3 Channel A metrics ($t = +63.19, +60.97, +36.36$); rate-matched `IID-Carry(a3)` ($t(\text{rate}) = +0.45$) separated across all 4 Channel B metrics ($t = +61.17, +189.48, -36.24, +72.91$).

---

## 4. Instrument 3: Complete 413-Cycle Primitive Atlas (`[P3]`, `[C]`, `[R]`)

### 4.1 Canonical Census & Structural Theorems (`[P3]`)

Enumerating all primitive positive odd cycles ($\gcd(x_{\min}, |d|) = 1$, $x_{\min} \le 200{,}000$, $L \ge 5$) of $T_{q,d}$ across $q \in \{3, 5, 7\}$, odd $|d| \le 199$, $\gcd(q, d) = 1$ yields the exact canonical census:
- **`413` primitive cycles**, $\max L = 167$, $\max S = 393$, $\sum_{c=1}^{413} (L_c - 1) = 6{,}017$ non-trivial cyclic shifts;
- **`11` non-empty disjoint strata** (`StratA`: $x_{\min} < |d|$; `StratB`: $x_{\min} \ge |d|$), **`0` `3x-d StratA` cycles**, and **`120` cycles** in pooled `3x±d ALL StratB` (`41` in `3x+d_B` + `79` in `3x-d_B`).

**Proposition `[P3a]` (Emptiness of `3x-d StratA`):** *No primitive cycle of $T_{3,-|d|}$ with $L \ge 5$ satisfies $x_{\min} < |d|$.*
*Proof:* By minimality of $x_{\min}$ and evenness of $3x_{\min} - |d| > 0$, $x_{\min} \le (3x_{\min} - |d|)/2^{v_2} \le (3x_{\min} - |d|)/2 \implies x_{\min} \ge |d|$. Primitivity and $L \ge 5$ exclude $x_{\min} = |d| = 1$, forcing $x_{\min} > |d|$. $\square$

**Proposition `[P3b]` (Exact Cyclic-Rotation Invariance & Rational $q,t$-Catalan Construction):**
Let $\theta = \lfloor S/L \rfloor$ and $b_i = \mathbf{1}_{v_i > \theta} \in \{0, 1\}$ (indices modulo $L$). The `8` observables are:
1. **`O1_BBcod`**: Cyclic average of 4-step $\mathrm{Hilb}^4(\mathbb{C}^2)$ Białynicki-Birula codimension $4 - \ell(\mu(b^{(i)}))$.
2. **`O2_HaimD`**: Cyclic average of 5-step $\mathrm{Hilb}^5(\mathbb{C}^2)$ Haiman diagonal-harmonic alternant degree $n(\mu(b^{(i)})')$.
3. **`O3_DyckA`**: Cyclic average of 5-step Haglund Dyck-path $\mathrm{area}(\pi(b^{(i)}))$ on $\mathcal{D}_6$.
4. **`O4_qtDef`**: Cyclic average of 5-step $q,t$-Catalan symmetry defect $|\mathrm{bounce}(\pi(b^{(i)})) - \mathrm{area}(\pi(b^{(i)}))|$.
5. **`O5_Dinv`**: Cyclic average of 5-step Haglund Dyck-path $\mathrm{dinv}(\pi(b^{(i)}))$ on $\mathcal{D}_6$.
6. **`O6_NakFk`**: Cyclic Nakajima–Grojnowski Heisenberg two-point correlator $\frac{1}{L}\sum_{i=0}^{L-1} \langle 0 | P_{v_{i+1}} P_{-v_i} | 0 \rangle = \frac{1}{L}\sum_{i=0}^{L-1} v_i \delta_{v_i, v_{i+1}}$.
7. **`O7_HilbT`**: Cyclic 4-step $\mathrm{Hilb}^{|\lambda_i|}(\mathbb{C}^2)$ equivariant tangent-character second moment $\frac{1}{L}\sum_{i=0}^{L-1} \frac{1}{|\lambda_i|^3} \sum_{s \in \lambda_i} h(s)^2$, where $\lambda_i = \mathrm{sort}(\min(v_i, 8), \dots, \min(v_{i+3}, 8))$ and $e_T(T_{\lambda_i}\mathrm{Hilb}^n)|_{t_1 t_2 = 1} = (-u^2)^n \prod_{s \in \lambda_i} h(s)^2$.
8. **`O8_RatCt`**: Exact global Raney-shifted rational $(L, S)$-Dyck path $q,t$-Catalan area $\frac{1}{L^2} \sum_{j=0}^{L-1} (Y_j - \min_{0 \le r < L} Y_r)$ where $Y_j = L \sum_{r=0}^{j-1} v_r - j S$. Under cyclic rotation by $k$, $Y_j \mapsto Y_{(j+k) \bmod L} - Y_k$ (since $Y_L = Y_0 = 0$), shifting every $Y_j$ and $\min_r Y_r$ by the identical constant $-Y_k$, leaving $Y_j - \min_r Y_r$ and its sum strictly invariant.

Observables `O1`–`O7` are uniform averages over all $L$ cyclic shifts, hence strictly cyclic-rotation invariant; `O8` is strictly invariant by the constant-shift cancellation above. Under $\mathcal{G}(L, S)$, $P_{\mathrm{Geom}(1/2)}(\mathbf{w}) = 2^{-S}$ is uniform across all $\binom{S-1}{L-1}$ positive compositions of $S$ into $L$ parts, sampled exactly via Robert Floyd's $O(L)$ algorithm. $\square$

### 4.2 Self-Audits & Positive Controls (`[C]`)

- **Cyclic-Shift Invariance Audit:** **`0 / 6,017`** shift errors across all `413` cycles and all `8` observables (`48,136` invariance checks, max discrepancy $< 10^{-12}$).
- **Arrangement Sensitivity (`8 / 8` Sorted-Multiset Positive Control vs $\mathcal{P}(\mathbf{v})$, `413` cycles):**
  `O1_BBcod = +53.8`, `O2_HaimD = +69.1`, `O3_DyckA = +58.8`, `O4_qtDef = +67.5`, `O5_Dinv = -18.2`, `O6_NakFk = +74.9`, `O7_HilbT = +70.9`, `O8_RatCt = +12.0` — **all `8 / 8` observables exceed $|Z| \ge 12.0$**, certifying strong arrangement-detection power.

### 4.3 Full `176`-Cell Stouffer $Z$ Matrix (`N_MC = 500` per cycle per null, `[C]`)

#### Table 4A: Permutation Null $\mathcal{P}(\mathbf{v})$ (`11` disjoint strata $\times$ `8` observables = `88` cells + pooled `3x±d_B*`)

| Stratum ($n$) | `O1_BBcod` | `O2_HaimD` | `O3_DyckA` | `O4_qtDef` | `O5_Dinv` | `O6_NakFk` | `O7_HilbT` | `O8_RatCt` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d_A` (92) | +0.60 | +0.88 | +0.67 | -0.78 | -0.47 | +0.15 | +0.56 | +0.65 |
| `3x+d_B` (41) | -0.30 | -0.69 | -0.57 | -0.81 | -0.53 | +0.56 | -1.57 | -0.51 |
| `3x-d_B` (79) | -1.28 | -1.09 | -1.18 | -0.63 | +0.90 | -0.84 | -0.12 | -0.99 |
| `5x+d_A` (34) | -0.74 | -0.50 | -0.69 | +0.82 | +0.87 | -1.07 | +0.21 | -1.26 |
| `5x+d_B` (74) | +0.28 | +0.54 | +0.32 | +1.18 | +0.06 | +0.99 | +1.01 | +1.28 |
| `5x-d_A` (10) | -1.53 | -1.59 | -1.48 | +1.08 | +1.63 | -1.29 | -0.18 | -0.17 |
| `5x-d_B` (21) | +1.41 | +2.11 | +1.61 | +1.77 | -0.01 | +0.25 | +2.10 | +2.15 |
| `7x+d_A` (10) | -1.04 | -0.75 | -0.92 | +1.47 | +1.44 | -1.81 | -0.20 | +1.94 |
| `7x+d_B` (6) | +1.73 | +2.05 | +2.04 | +2.45 | -1.27 | +1.08 | +2.18 | +2.02 |
| `7x-d_A` (4) | +1.62 | +1.41 | +1.27 | +0.66 | -1.68 | +1.23 | +1.24 | +0.63 |
| `7x-d_B` (42) | +0.25 | +0.32 | +0.28 | +0.45 | -0.10 | +2.99 | +0.63 | +0.20 |
| **`3x±d_B*` (120)** | **-1.21** | **-1.29** | **-1.30** | **-0.98** | **+0.42** | **-0.35** | **-1.00** | **-1.10** |

#### Table 4B: Geometric-Conditioned Null $\mathcal{G}(L, S)$ (`11` disjoint strata $\times$ `8` observables = `88` cells + pooled `3x±d_B*`)

| Stratum ($n$) | `O1_BBcod` | `O2_HaimD` | `O3_DyckA` | `O4_qtDef` | `O5_Dinv` | `O6_NakFk` | `O7_HilbT` | `O8_RatCt` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3x+d_A` (92) | +0.81 | +0.89 | +0.68 | -0.33 | -0.55 | -0.38 | +0.91 | +1.01 |
| `3x+d_B` (41) | +0.02 | -0.08 | -0.76 | +0.15 | +0.58 | +0.91 | +0.45 | +0.32 |
| `3x-d_B` (79) | -1.11 | -0.86 | -0.18 | -0.59 | +0.02 | -0.41 | -0.24 | -0.75 |
| `5x+d_A` (34) | -0.15 | +0.10 | -1.21 | +1.10 | +1.20 | -1.88 | +1.59 | +0.57 |
| `5x+d_B` (74) | -0.33 | -0.42 | +1.51 | -1.09 | -1.47 | +1.20 | -0.71 | -0.40 |
| `5x-d_A` (10) | -1.04 | -0.61 | -0.90 | +0.63 | +0.96 | +0.00 | +0.89 | +0.66 |
| `5x-d_B` (21) | +1.33 | +1.70 | +1.45 | +1.12 | -0.36 | +0.58 | +0.86 | +1.58 |
| `7x+d_A` (10) | -1.43 | -1.17 | -0.01 | -0.21 | -0.03 | -1.05 | +0.13 | +1.07 |
| `7x+d_B` (6) | +1.51 | +1.39 | +1.13 | +0.33 | -0.82 | +0.64 | -0.21 | +0.94 |
| `7x-d_A` (4) | +1.58 | +1.23 | +0.68 | +0.62 | -0.65 | +0.48 | +0.19 | +0.28 |
| `7x-d_B` (42) | +0.22 | +0.30 | -0.69 | +1.03 | +0.77 | +1.76 | -1.18 | -0.94 |
| **`3x±d_B*` (120)** | **-0.89** | **-0.74** | **-0.60** | **-0.39** | **+0.36** | **+0.19** | **+0.07** | **-0.42** |

### 4.4 Bonferroni Exceedance Summary (`[C]`, `[R]`)

| Family | Cells | Exceedances $\ge 3.574$ | Exceedances $\ge 4.026$ | $\max |Z|$ (Stratum, Observable) |
|---|---:|---:|---:|---|
| Disjoint $\mathcal{P}(\mathbf{v})$ | 88 | **0** | **0** | `2.99` (`7x-d_B`, `O6_NakFk`) |
| Disjoint $\mathcal{G}(L, S)$ | 88 | **0** | **0** | `1.88` (`5x+d_A`, `O6_NakFk`) |
| **Total Disjoint Matrix** | **176** | **0** | **0** | **`2.99`** |
| Pooled `3x±d_B*` (`120` cycles, $\mathcal{P}$) | 8 | **0** | **0** | `1.30` (`O3_DyckA`) |
| Pooled `3x±d_B*` (`120` cycles, $\mathcal{G}$) | 8 | **0** | **0** | `0.89` (`O1_BBcod`) |

---

## 5. Structural Synthesis & Final Verdict (`[R]`)

Wave 204B-B (`C484`, Test `519`) establishes a **complete three-scale elimination** of Hilbert schemes of points on $\mathbb{C}^2$, Nakajima–Grojnowski Heisenberg Fock-space operators, Macdonald–Haiman $n!$ / diagonal harmonics, and $q,t$-Catalan invariants as $3x+1$-specific Collatz obstructions:

1. **Exact Local $2$-Adic & Prime-Affine Rigidity (`[P1a]`, `[P1b]`):** Every $\mathrm{Hilb}^k(\mathbb{C}^2)$, Nakajima, Haiman, or Dyck-path functor on $k$-step $2$-adic parity words is conjugate-identical across all odd $(q, d)$, while prime-affine Schreier operators and $\mathrm{Hilb}^p(\mathbb{C}^2)$ cycle-type fixed points on $\mathbb{F}_p$ ($p \nmid 2q$) are strictly invariant across all $d \not\equiv 0 \pmod p$ via multiplicative scaling.
2. **High-Altitude Bulk Dynamics (`[P2]`):** The $\mathrm{Hilb}^n$ / Nakajima / $q,t$-Catalan observables sharply recover every exact analytical law on both channels (Channel A: $3/2$, $17/8$, $4/9$; Channel B: exact $\mathbb{F}_2[t]$ phase lock and exact Sturmian $q,t$-Catalan laws $25a_3 - 10$, $19 - 28a_3$, $26 - 33a_3$) and cleanly detect `SyncVM3(0.25)` ($|t| \le 63.19$) and rate-matched `IID-Carry(a3)` ($|t| \le 189.48$) — yet exhibit complete $d$-blindness across all six $3x+d$ maps ($\max |t| = 2.53$).
3. **Complete 413-Cycle Primitive Atlas (`[P3]`):** All `8` strictly cyclic-rotation-invariant, arrangement-sensitive observables (`0 / 6,017` shift errors, `8/8` positive controls with $|Z_{\text{sorted}}| \ge 12.0$) produce **`0 / 176`** Bonferroni exceedances under both $\mathcal{P}(\mathbf{v})$ and $\mathcal{G}(L, S)$, and $\max |Z| \le 1.30$ in pooled `3x±d ALL StratB`.

**Open Structural Note (`[H]`):** $\mathrm{Hilb}^n(\mathbb{C}^2)$ localization, Nakajima Heisenberg correlators, Haiman diagonal harmonics, and rational $q,t$-Catalan invariants probe either local partition/Dyck combinatorics of the valuation/carry words or single-prime affine permutations; like prior algebraic-combinatorial candidates, they do not couple the global Diophantine divisibility $2^S - q^L \mid d \cdot C(\mathbf{v})$ to the unit $d = 1$.

**Conclusion:** **`C484` (Test `519`) — `[R]` ELIMINATED.**
